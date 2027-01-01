//! The syntax tree of composed sequences and properties (IEEE Std 1800-2017,
//! 16.9 and 16.12), with its limits and its printed form. What it means is
//! stated in the [module documentation](super).

use std::fmt;

use super::{
    error, width as repetition_width, Body, Construct, Delay, ErrorKind, Expr, Repetition,
    RepetitionKind, Sequence, SvaError, Term, MAX_EXPANSION,
};

/// The maximum nesting of a sequence or property, both as written and
/// after expanding names, and the greatest height of a [`PropertyExpr`] tree.
pub const MAX_COMPOSITION_DEPTH: usize = 64;

/// The most Boolean terms a composed property may hold.
pub const MAX_COMPOSED_TERMS: usize = 1 << 10;

/// A sequence built with parentheses or with a sequence operator.
///
/// The reader gives a [`Sequence`] wherever one says the same, so these
/// appear only in [`Body::Composed`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SequenceExpr {
    /// Boolean terms joined by delays.
    Chain(Sequence),
    /// Operands joined by delays, at least one of which is more than a
    /// Boolean term. The delay of the first is from the start.
    Concat(Vec<(Delay, SequenceExpr)>),
    /// Every operand matches from the start; ends at the latest of their
    /// ends (16.9.5).
    And(Vec<SequenceExpr>),
    /// Every operand matches from the start with one end (16.9.6).
    Intersect(Vec<SequenceExpr>),
    /// Some operand matches (16.9.7).
    Or(Vec<SequenceExpr>),
    /// `condition throughout sequence`: the sequence matches and the
    /// condition is true at every tick of the match (16.9.9). The condition
    /// is a [`SequenceExpr::Chain`] of one term without delay or repetition.
    Throughout(Box<SequenceExpr>, Box<SequenceExpr>),
    /// `inner within outer`: `outer` matches and `inner` matches somewhere
    /// inside that match (16.9.10).
    Within(Box<SequenceExpr>, Box<SequenceExpr>),
    /// The matches of the operand that end earliest (16.9.8).
    FirstMatch(Box<SequenceExpr>),
    /// Consecutive repetition of a sequence that is more than one Boolean
    /// (16.9.2): each copy starts one tick after the one before it ended.
    Repeat(Box<SequenceExpr>, Repetition),
}

/// A property built with property operators and parentheses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyExpr {
    /// A sequence used as a property, which is weak.
    Sequence(SequenceExpr),
    Implication {
        antecedent: SequenceExpr,
        /// `true` for `|->`, `false` for `|=>`.
        overlapping: bool,
        consequent: Box<PropertyExpr>,
    },
    Not(Box<PropertyExpr>),
    And(Vec<PropertyExpr>),
    Or(Vec<PropertyExpr>),
    /// `antecedent #-# consequent` or `#=#` (16.12.9).
    FollowedBy {
        antecedent: SequenceExpr,
        /// `true` for `#-#`, `false` for `#=#`.
        overlapping: bool,
        consequent: Box<PropertyExpr>,
    },
    /// `if (condition) then else otherwise` (16.12.6).
    If {
        /// A [`SequenceExpr::Chain`] of one term without delay or repetition.
        condition: SequenceExpr,
        then: Box<PropertyExpr>,
        otherwise: Option<Box<PropertyExpr>>,
    },
    /// `left implies right` (16.12.8).
    Implies(Box<PropertyExpr>, Box<PropertyExpr>),
    /// `left iff right` (16.12.8).
    Iff(Box<PropertyExpr>, Box<PropertyExpr>),
}

/// A node of either tree.
#[derive(Clone, Copy)]
enum Node<'a> {
    Sequence(&'a SequenceExpr),
    Property(&'a PropertyExpr),
}

impl<'a> Node<'a> {
    fn children(self) -> Vec<Node<'a>> {
        use Node::{Property as P, Sequence as S};
        match self {
            S(SequenceExpr::Chain(_)) => Vec::new(),
            S(SequenceExpr::Concat(parts)) => parts.iter().map(|(_, part)| S(part)).collect(),
            S(SequenceExpr::And(of) | SequenceExpr::Intersect(of) | SequenceExpr::Or(of)) => {
                of.iter().map(S).collect()
            }
            S(SequenceExpr::Throughout(a, b) | SequenceExpr::Within(a, b)) => vec![S(a), S(b)],
            S(SequenceExpr::FirstMatch(inner) | SequenceExpr::Repeat(inner, _)) => vec![S(inner)],
            P(PropertyExpr::Sequence(sequence)) => vec![S(sequence)],
            P(PropertyExpr::Implication {
                antecedent,
                consequent,
                ..
            }) => vec![S(antecedent), P(consequent)],
            P(PropertyExpr::Not(inner)) => vec![P(inner)],
            P(PropertyExpr::And(of) | PropertyExpr::Or(of)) => of.iter().map(P).collect(),
            P(PropertyExpr::FollowedBy {
                antecedent,
                consequent,
                ..
            }) => vec![S(antecedent), P(consequent)],
            P(PropertyExpr::If {
                condition,
                then,
                otherwise,
            }) => [S(condition), P(then)]
                .into_iter()
                .chain(otherwise.iter().map(|part| P(part)))
                .collect(),
            P(PropertyExpr::Implies(a, b) | PropertyExpr::Iff(a, b)) => vec![P(a), P(b)],
        }
    }
}

/// Every node under `root`, itself included, in source order, each with its
/// depth. The walk keeps its own stack, so no tree overflows the call stack.
fn walk<'a>(root: Node<'a>, mut visit: impl FnMut(Node<'a>, usize)) {
    let mut stack = vec![(root, 1)];
    while let Some((node, depth)) = stack.pop() {
        visit(node, depth);
        let children = node.children();
        stack.extend(children.into_iter().rev().map(|child| (child, depth + 1)));
    }
}

fn terms_under(root: Node<'_>) -> Vec<&Term> {
    let mut terms = Vec::new();
    walk(root, |node, _| {
        if let Node::Sequence(SequenceExpr::Chain(sequence)) = node {
            terms.extend(&sequence.terms);
        }
    });
    terms
}

impl SequenceExpr {
    /// The line of its first term, or 1 when it has none.
    pub(super) fn line(&self) -> usize {
        terms_under(Node::Sequence(self))
            .first()
            .map_or(1, |term| term.expr.line())
    }

    /// How many ways the delays, counts and `or` operands of the sequence can
    /// be chosen: a product along a concatenation, `and` and `intersect`, and
    /// a sum over `or`. Saturates.
    fn alternatives(&self) -> u64 {
        let product = |ways: u64, more: u64| ways.saturating_mul(more);
        match self {
            Self::Chain(sequence) => sequence.terms.iter().fold(1, |ways, term| {
                product(product(ways, term.delay.ways()), term.repetition.ways())
            }),
            Self::Concat(parts) => parts.iter().fold(1, |ways, (delay, part)| {
                product(product(ways, delay.ways()), part.alternatives())
            }),
            Self::And(of) | Self::Intersect(of) => of
                .iter()
                .fold(1, |ways, part| product(ways, part.alternatives())),
            Self::Or(of) => of.iter().fold(0, |ways: u64, part| {
                ways.saturating_add(part.alternatives())
            }),
            Self::Throughout(_, inner) | Self::FirstMatch(inner) => inner.alternatives(),
            Self::Within(inner, outer) => product(inner.alternatives(), outer.alternatives()),
            // One choice for every copy, added over the counts. A range
            // without an upper bound counts its smallest, as one.
            Self::Repeat(inner, repetition) => {
                let ways = inner.alternatives();
                let power = |count: u32| ways.saturating_pow(count);
                match repetition.max {
                    None => power(repetition.min),
                    Some(max) if ways <= 1 => repetition_width(repetition.min, Some(max)),
                    // Each power is at least twice the one before it, so the
                    // sum saturates within 64 steps.
                    Some(max) => (repetition.min..=max)
                        .take(65)
                        .fold(0, |sum: u64, count| sum.saturating_add(power(count))),
                }
            }
        }
    }

    /// The rules of the repetitions of sequences under this one, which
    /// stands inside `copies` copies: the copies together stay within
    /// [`MAX_EXPANSION`], a range without an upper bound repeats no empty
    /// match, and the lengths of `intersect` and of the outer sequence of
    /// `within` can be told. The height has been checked.
    fn validate_repetitions(&self, copies: u64) -> Result<(), SvaError> {
        match self {
            Self::Chain(_) => {}
            Self::Concat(parts) => {
                for (_, part) in parts {
                    part.validate_repetitions(copies)?;
                }
            }
            Self::And(of) | Self::Or(of) => {
                for part in of {
                    part.validate_repetitions(copies)?;
                }
            }
            Self::Intersect(of) => {
                for part in of {
                    part.validate_repetitions(copies)?;
                    part.require_known_lengths()?;
                }
            }
            Self::Within(inner, outer) => {
                inner.validate_repetitions(copies)?;
                outer.validate_repetitions(copies)?;
                outer.require_known_lengths()?;
            }
            Self::Throughout(_, inner) | Self::FirstMatch(inner) => {
                inner.validate_repetitions(copies)?;
            }
            Self::Repeat(inner, repetition) => {
                let line = self.line();
                if repetition.kind != RepetitionKind::Consecutive {
                    return Err(error(
                        line,
                        ErrorKind::Unsupported(Construct::Repetition),
                        "a goto or non-consecutive repetition applies to one Boolean, not to a sequence",
                    ));
                }
                if repetition.max.is_some_and(|max| max < repetition.min) {
                    return Err(error(
                        line,
                        ErrorKind::Syntax,
                        format!("the repetition {repetition} is empty: the first bound exceeds the second"),
                    ));
                }
                let count = repetition.max.unwrap_or(repetition.min).max(1);
                let copies = copies.saturating_mul(u64::from(count));
                if copies > MAX_EXPANSION as u64 {
                    return Err(error(
                        line,
                        ErrorKind::Limit,
                        format!(
                            "the repetitions make more than {MAX_EXPANSION} copies of a sequence"
                        ),
                    ));
                }
                inner.validate_repetitions(copies)?;
                // The copies within are known to be few, so the lengths can
                // be found.
                if repetition.max.is_none() && super::eval::lengths(inner).contains(0) {
                    return Err(error(
                        line,
                        ErrorKind::Syntax,
                        "a repetition without an upper bound of a sequence that can match empty is not allowed",
                    ));
                }
            }
        }
        Ok(())
    }

    /// Refuses a repetition without an upper bound whose match lengths have
    /// gaps without end, or too many to list, where lengths have to agree.
    fn require_known_lengths(&self) -> Result<(), SvaError> {
        let mut found = Ok(());
        walk(Node::Sequence(self), |node, _| {
            let Node::Sequence(sequence @ Self::Repeat(inner, repetition)) = node else {
                return;
            };
            if found.is_ok()
                && repetition.max.is_none()
                && !super::eval::lengths(inner).repeats_exactly()
            {
                found = Err(error(
                    sequence.line(),
                    ErrorKind::Unsupported(Construct::Repetition),
                    "under `intersect` or as the outer sequence of `within`, a repetition without an upper bound needs a sequence whose match lengths fill every number from some point on",
                ));
            }
        });
        found
    }

    /// Whether this is one Boolean read once, as the condition of
    /// `throughout` and of `if` has to be.
    fn is_condition(&self) -> bool {
        matches!(self, Self::Chain(sequence) if is_one_term(sequence)
            && sequence.terms[0].repetition == Repetition::ONCE)
    }
}

impl PropertyExpr {
    fn alternatives(&self) -> u64 {
        match self {
            Self::Sequence(sequence) => sequence.alternatives(),
            Self::Implication {
                antecedent,
                consequent,
                ..
            }
            | Self::FollowedBy {
                antecedent,
                consequent,
                ..
            } => antecedent
                .alternatives()
                .saturating_mul(consequent.alternatives()),
            Self::Not(inner) => inner.alternatives(),
            Self::And(of) | Self::Or(of) => of.iter().fold(0, |ways: u64, part| {
                ways.saturating_add(part.alternatives())
            }),
            Self::If {
                then, otherwise, ..
            } => then.alternatives().saturating_add(
                otherwise
                    .as_ref()
                    .map_or(0, |otherwise| otherwise.alternatives()),
            ),
            Self::Implies(a, b) | Self::Iff(a, b) => {
                a.alternatives().saturating_add(b.alternatives())
            }
        }
    }

    /// The sequences written directly in this node.
    fn sequences(&self) -> Vec<&SequenceExpr> {
        Node::Property(self)
            .children()
            .into_iter()
            .filter_map(|child| match child {
                Node::Sequence(sequence) => Some(sequence),
                Node::Property(_) => None,
            })
            .collect()
    }

    pub(super) fn terms(&self) -> Vec<&Term> {
        terms_under(Node::Property(self))
    }

    /// Whether every evaluation of the property is nonvacuous (16.14.8),
    /// whatever its expressions read: a sequence used as a property is, and
    /// an implication, a followed-by or `implies` need not be.
    pub(super) fn always_nonvacuous(&self) -> bool {
        match self {
            Self::Sequence(_) => true,
            Self::Implication { .. } | Self::FollowedBy { .. } | Self::Implies(..) => false,
            Self::Not(inner) => inner.always_nonvacuous(),
            Self::And(of) | Self::Or(of) => of.iter().any(Self::always_nonvacuous),
            Self::Iff(a, b) => a.always_nonvacuous() || b.always_nonvacuous(),
            Self::If {
                then, otherwise, ..
            } => {
                then.always_nonvacuous()
                    && otherwise
                        .as_ref()
                        .is_some_and(|otherwise| otherwise.always_nonvacuous())
            }
        }
    }

    /// Whether a delay or a repetition anywhere in the property has no upper
    /// bound.
    pub(super) fn has_open_range(&self) -> bool {
        let mut found = false;
        walk(Node::Property(self), |node, _| match node {
            Node::Sequence(SequenceExpr::Concat(parts)) => {
                found |= parts.iter().any(|(delay, _)| delay.max.is_none());
            }
            Node::Sequence(SequenceExpr::Chain(sequence)) => found |= sequence.has_open_range(),
            Node::Sequence(SequenceExpr::Repeat(_, repetition)) => {
                found |= repetition.max.is_none();
            }
            _ => {}
        });
        found
    }

    /// The height of the tree.
    pub(super) fn height(&self) -> usize {
        let mut height = 0;
        walk(Node::Property(self), |_, depth| height = height.max(depth));
        height
    }

    /// The limits of a composed property, which hold for a declaration of a
    /// sequence too: the height, the terms, each delay and repetition, and
    /// the alternatives together.
    pub(super) fn validate_expansion(&self) -> Result<(), SvaError> {
        // Nothing below may recurse before the height is known to be small.
        let height = self.height();
        let terms = self.terms();
        let line = terms.first().map_or(1, |term| term.expr.line());
        let limit = |message: String| Err(error(line, ErrorKind::Limit, message));
        if height > MAX_COMPOSITION_DEPTH || !self.fits_depth() {
            return limit(format!(
                "the property is composed more than {MAX_COMPOSITION_DEPTH} deep"
            ));
        }
        if terms.len() > MAX_COMPOSED_TERMS {
            return limit(format!(
                "a composed property holds more than {MAX_COMPOSED_TERMS} terms"
            ));
        }
        for term in &terms {
            let line = term.expr.line();
            term.delay.include_in(&mut 1, line)?;
            term.repetition.include_in(&mut 1, line)?;
        }
        let mut delays = Ok(());
        let mut empty = false;
        walk(Node::Property(self), |node, _| match node {
            Node::Sequence(SequenceExpr::Concat(parts)) => {
                empty |= parts.is_empty();
                for (delay, part) in parts {
                    if delays.is_ok() {
                        delays = delay.include_in(&mut 1, part.line());
                    }
                }
            }
            Node::Sequence(
                SequenceExpr::And(of) | SequenceExpr::Intersect(of) | SequenceExpr::Or(of),
            ) => empty |= of.is_empty(),
            Node::Property(PropertyExpr::And(of) | PropertyExpr::Or(of)) => empty |= of.is_empty(),
            Node::Sequence(SequenceExpr::Throughout(condition, _)) if delays.is_ok() => {
                delays = require_condition(condition);
            }
            Node::Property(PropertyExpr::If { condition, .. }) if delays.is_ok() => {
                delays = require_condition(condition);
            }
            _ => {}
        });
        delays?;
        if empty {
            return Err(error(line, ErrorKind::Syntax, "an operator has no operand"));
        }
        let mut repetitions = Ok(());
        walk(Node::Property(self), |node, _| {
            // The outermost sequences: each walks its own.
            if let Node::Property(property) = node {
                for sequence in property.sequences() {
                    if repetitions.is_ok() {
                        repetitions = sequence.validate_repetitions(1);
                    }
                }
            }
        });
        repetitions?;
        if self.alternatives() > MAX_EXPANSION as u64 {
            return limit(format!(
                "the delay ranges, repetitions and `or` operands of the property have more than {MAX_EXPANSION} alternatives"
            ));
        }
        Ok(())
    }

    /// Where a sequence may match no tick (16.12.22, 16.9.2.1): the rules of
    /// [`Body`], on each sequence used as a property and each antecedent.
    pub(super) fn validate_matches(&self) -> Result<(), SvaError> {
        let refuse = |sequence: &SequenceExpr, message: &str| {
            Err(error(sequence.line(), ErrorKind::Syntax, message))
        };
        match self {
            Self::Sequence(sequence) => {
                let lengths = super::eval::lengths(sequence);
                if lengths.contains(0) {
                    return refuse(
                        sequence,
                        "a sequence used as a property must not admit an empty match",
                    );
                }
                if lengths.is_empty() {
                    return refuse(sequence, "the sequence has no match");
                }
            }
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                let arrow = if *overlapping { "|->" } else { "|=>" };
                validate_antecedent(antecedent, *overlapping, arrow)?;
                consequent.validate_matches()?;
            }
            Self::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => {
                let arrow = if *overlapping { "#-#" } else { "#=#" };
                validate_antecedent(antecedent, *overlapping, arrow)?;
                consequent.validate_matches()?;
            }
            Self::If {
                then, otherwise, ..
            } => {
                then.validate_matches()?;
                if let Some(otherwise) = otherwise {
                    otherwise.validate_matches()?;
                }
            }
            Self::Implies(a, b) | Self::Iff(a, b) => {
                a.validate_matches()?;
                b.validate_matches()?;
            }
            Self::Not(inner) => inner.validate_matches()?,
            Self::And(of) | Self::Or(of) => {
                for part in of {
                    part.validate_matches()?;
                }
            }
        }
        Ok(())
    }

    /// A copy with every chain of terms replaced by what `f` gives.
    pub(super) fn try_map<E>(
        &self,
        f: &mut impl FnMut(&Sequence) -> Result<Sequence, E>,
    ) -> Result<Self, E> {
        let all = |of: &[Self], f: &mut _| {
            of.iter()
                .map(|part| part.try_map(f))
                .collect::<Result<Vec<_>, E>>()
        };
        Ok(match self {
            Self::Sequence(sequence) => Self::Sequence(sequence.try_map(f)?),
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
            } => Self::Implication {
                antecedent: antecedent.try_map(f)?,
                overlapping: *overlapping,
                consequent: Box::new(consequent.try_map(f)?),
            },
            Self::Not(inner) => Self::Not(Box::new(inner.try_map(f)?)),
            Self::And(of) => Self::And(all(of, f)?),
            Self::Or(of) => Self::Or(all(of, f)?),
            Self::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => Self::FollowedBy {
                antecedent: antecedent.try_map(f)?,
                overlapping: *overlapping,
                consequent: Box::new(consequent.try_map(f)?),
            },
            Self::If {
                condition,
                then,
                otherwise,
            } => Self::If {
                condition: condition.try_map(f)?,
                then: Box::new(then.try_map(f)?),
                otherwise: match otherwise {
                    Some(otherwise) => Some(Box::new(otherwise.try_map(f)?)),
                    None => None,
                },
            },
            Self::Implies(a, b) => Self::Implies(Box::new(a.try_map(f)?), Box::new(b.try_map(f)?)),
            Self::Iff(a, b) => Self::Iff(Box::new(a.try_map(f)?), Box::new(b.try_map(f)?)),
        })
    }

    /// The body that says this: a [`Sequence`] or an implication between two
    /// where one does, and [`Body::Composed`] otherwise.
    pub(super) fn into_body(self) -> Body {
        match self {
            Self::Sequence(SequenceExpr::Chain(sequence)) => Body::Sequence(sequence),
            Self::Implication {
                antecedent: SequenceExpr::Chain(antecedent),
                overlapping,
                consequent,
            } => match *consequent {
                Self::Sequence(SequenceExpr::Chain(consequent)) => Body::Implication {
                    antecedent,
                    overlapping,
                    consequent,
                },
                consequent => Body::Composed(Self::Implication {
                    antecedent: SequenceExpr::Chain(antecedent),
                    overlapping,
                    consequent: Box::new(consequent),
                }),
            },
            other => Body::Composed(other),
        }
    }
}

impl SequenceExpr {
    fn try_map<E>(&self, f: &mut impl FnMut(&Sequence) -> Result<Sequence, E>) -> Result<Self, E> {
        let all = |of: &[Self], f: &mut _| {
            of.iter()
                .map(|part| part.try_map(f))
                .collect::<Result<Vec<_>, E>>()
        };
        Ok(match self {
            Self::Chain(sequence) => Self::Chain(f(sequence)?),
            Self::Concat(parts) => Self::Concat(
                parts
                    .iter()
                    .map(|(delay, part)| Ok((*delay, part.try_map(f)?)))
                    .collect::<Result<_, E>>()?,
            ),
            Self::And(of) => Self::And(all(of, f)?),
            Self::Intersect(of) => Self::Intersect(all(of, f)?),
            Self::Or(of) => Self::Or(all(of, f)?),
            Self::Throughout(a, b) => {
                Self::Throughout(Box::new(a.try_map(f)?), Box::new(b.try_map(f)?))
            }
            Self::Within(a, b) => Self::Within(Box::new(a.try_map(f)?), Box::new(b.try_map(f)?)),
            Self::FirstMatch(inner) => Self::FirstMatch(Box::new(inner.try_map(f)?)),
            Self::Repeat(inner, repetition) => {
                Self::Repeat(Box::new(inner.try_map(f)?), *repetition)
            }
        })
    }
}

fn require_condition(condition: &SequenceExpr) -> Result<(), SvaError> {
    if condition.is_condition() {
        return Ok(());
    }
    Err(error(
        condition.line(),
        ErrorKind::Syntax,
        "the condition of `throughout` and of `if` is one Boolean expression",
    ))
}

/// The empty-match rules of the left side of an implication or a followed-by.
fn validate_antecedent(
    antecedent: &SequenceExpr,
    overlapping: bool,
    arrow: &str,
) -> Result<(), SvaError> {
    let refuse = |message: String| Err(error(antecedent.line(), ErrorKind::Syntax, message));
    let lengths = super::eval::lengths(antecedent);
    if overlapping && lengths.last().is_none_or(|longest| longest == 0) {
        return refuse(format!(
            "the antecedent of `{arrow}` has no match of one or more ticks"
        ));
    }
    if lengths.is_empty() {
        return refuse(format!("the antecedent of `{arrow}` has no match"));
    }
    Ok(())
}

/// How tightly the operators bind (16.9.1, 16.12.1): `##` the tightest,
/// then `throughout`, `within`, `intersect`, `not`, `and`, `or`, `iff` and
/// `implies`; the implications, followed-by and `if` come last.
const IMPLIES: u8 = 1;
const IFF: u8 = 2;
const OR: u8 = 3;
const AND: u8 = 4;
const NOT: u8 = 5;
const INTERSECT: u8 = 6;
const WITHIN: u8 = 7;
const THROUGHOUT: u8 = 8;
const CONCAT: u8 = 9;

/// Follow the same grouping decisions when checking an expansion and when
/// printing it. Checking skips all text, including the Boolean expressions
/// whose nesting the reader counts separately.
enum Spelling<'a> {
    Print(&'a mut dyn fmt::Write),
    Check(usize),
}

impl Spelling<'_> {
    fn write_fmt(&mut self, args: fmt::Arguments<'_>) -> fmt::Result {
        match self {
            Self::Print(f) => f.write_fmt(args),
            Self::Check(_) => Ok(()),
        }
    }

    /// One level at each point where the reader calls `deeper`. Siblings
    /// start at their parent's depth.
    fn deeper(&mut self) -> Result<Spelling<'_>, fmt::Error> {
        match self {
            Self::Print(f) => Ok(Spelling::Print(*f)),
            Self::Check(MAX_COMPOSITION_DEPTH) => Err(fmt::Error),
            Self::Check(depth) => Ok(Spelling::Check(*depth + 1)),
        }
    }
}

/// Writes the operands of one operator, each in parentheses unless it binds
/// tighter, so that what is printed is read back with the same grouping.
fn operands<T>(
    f: &mut Spelling<'_>,
    of: &[T],
    word: &str,
    own: u8,
    write: impl Fn(&T, &mut Spelling<'_>, u8) -> fmt::Result,
) -> fmt::Result {
    for (position, part) in of.iter().enumerate() {
        if position > 0 {
            write!(f, " {word} ")?;
        }
        write(part, f, own + 1)?;
    }
    Ok(())
}

fn grouped(
    f: &mut Spelling<'_>,
    group: bool,
    write: impl FnOnce(&mut Spelling<'_>) -> fmt::Result,
) -> fmt::Result {
    if !group {
        return write(f);
    }
    write!(f, "(")?;
    write(&mut f.deeper()?)?;
    write!(f, ")")
}

/// A chain that reads the same as a term as it does in parentheses.
fn is_one_term(sequence: &Sequence) -> bool {
    matches!(sequence.terms.as_slice(), [term] if term.delay == Delay::fixed(0))
}

impl SequenceExpr {
    /// Writes the sequence where an operator binding at least as tightly as
    /// `level` is expected.
    fn write(&self, f: &mut Spelling<'_>, level: u8) -> fmt::Result {
        let own = match self {
            Self::Chain(sequence) => {
                let plain = sequence
                    .terms
                    .first()
                    .is_none_or(|term| term.repetition == Repetition::ONCE)
                    && is_one_term(sequence);
                if plain {
                    CONCAT + 1
                } else {
                    CONCAT
                }
            }
            Self::Concat(_) | Self::Repeat(..) => CONCAT,
            Self::Intersect(_) => INTERSECT,
            Self::And(_) => AND,
            Self::Or(_) => OR,
            Self::Within(..) => WITHIN,
            Self::Throughout(..) => THROUGHOUT,
            Self::FirstMatch(_) => CONCAT + 1,
        };
        grouped(f, own < level, |f| match self {
            Self::Chain(sequence) => write!(f, "{sequence}"),
            Self::Concat(parts) => {
                for (position, (delay, part)) in parts.iter().enumerate() {
                    if position > 0 {
                        write!(f, " {delay} ")?;
                    } else if delay.max != Some(0) {
                        write!(f, "{delay} ")?;
                    }
                    // Only a single term stands bare: a longer chain in
                    // parentheses is an operand of its own.
                    match part {
                        Self::Chain(sequence) if is_one_term(sequence) => write!(f, "{sequence}")?,
                        // Its own parentheses make it a term.
                        part @ Self::Repeat(..) => part.write(f, OR)?,
                        part => grouped(f, true, |f| part.write(f, OR))?,
                    }
                }
                Ok(())
            }
            Self::Intersect(of) => operands(f, of, "intersect", own, Self::write),
            Self::And(of) => operands(f, of, "and", own, Self::write),
            Self::Or(of) => operands(f, of, "or", own, Self::write),
            // `within` groups to the left, `throughout` to the right.
            Self::Within(inner, outer) => {
                inner.write(f, WITHIN)?;
                write!(f, " within ")?;
                outer.write(f, WITHIN + 1)
            }
            Self::Throughout(condition, body) => {
                condition.write(f, CONCAT)?;
                write!(f, " throughout ")?;
                body.write(&mut f.deeper()?, THROUGHOUT)
            }
            Self::Repeat(inner, repetition) => {
                grouped(f, true, |f| inner.write(f, OR))?;
                write!(f, "{repetition}")
            }
            Self::FirstMatch(inner) => {
                write!(f, "first_match")?;
                grouped(f, true, |f| inner.write(f, OR))
            }
        })
    }
}

/// Where the rightmost branch of a property is printed. A bare `if` can
/// absorb a following operator, or an `else` if it lacks one.
#[derive(Clone, Copy)]
enum Position {
    End,
    BeforeElse,
    Operand,
}

/// Writes an implication or a followed-by. Arrows group to the right.
fn suffix(
    f: &mut Spelling<'_>,
    position: Position,
    antecedent: &SequenceExpr,
    arrow: &str,
    consequent: &PropertyExpr,
) -> fmt::Result {
    antecedent.write(f, OR)?;
    write!(f, " {arrow} ")?;
    consequent.write(&mut f.deeper()?, 0, position)
}

impl PropertyExpr {
    /// An arrow under `not`, for example, needs a group that is absent
    /// from the tree. Check the expanded spelling once the tree is bounded.
    fn fits_depth(&self) -> bool {
        self.write(&mut Spelling::Check(0), 0, Position::End)
            .is_ok()
    }

    fn operand(&self, f: &mut Spelling<'_>, level: u8) -> fmt::Result {
        self.write(f, level, Position::Operand)
    }

    fn write(&self, f: &mut Spelling<'_>, level: u8, position: Position) -> fmt::Result {
        use Position::{BeforeElse, End, Operand};

        // Extra groups cost parser depth. Both branches, arrow consequents
        // and the right operands of `implies` and `iff` accept a bare `if`.
        let group = match self {
            Self::Sequence(_) => false, // The sequence handles its own precedence.
            Self::Implication { .. } | Self::FollowedBy { .. } => level > 0,
            Self::If { otherwise, .. } => match position {
                End => false,
                BeforeElse => otherwise.is_none(),
                Operand => true,
            },
            Self::Implies(..) => IMPLIES < level,
            Self::Iff(..) => IFF < level,
            Self::Not(_) => NOT < level,
            Self::And(_) => AND < level,
            Self::Or(_) => OR < level,
        };
        let position = if group { End } else { position };
        grouped(f, group, |f| match self {
            Self::Sequence(sequence) => sequence.write(f, level),
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                let arrow = if *overlapping { "|->" } else { "|=>" };
                suffix(f, position, antecedent, arrow, consequent)
            }
            Self::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => {
                let arrow = if *overlapping { "#-#" } else { "#=#" };
                suffix(f, position, antecedent, arrow, consequent)
            }
            Self::If {
                condition,
                then,
                otherwise,
            } => {
                write!(f, "if (")?;
                condition.write(f, OR)?;
                write!(f, ") ")?;
                let f = &mut f.deeper()?;
                then.write(f, 0, if otherwise.is_some() { BeforeElse } else { End })?;
                if let Some(otherwise) = otherwise {
                    write!(f, " else ")?;
                    otherwise.write(f, 0, position)?;
                }
                Ok(())
            }
            Self::Implies(a, b) => {
                a.operand(f, IMPLIES + 1)?;
                write!(f, " implies ")?;
                b.write(&mut f.deeper()?, IMPLIES, position)
            }
            Self::Iff(a, b) => {
                a.operand(f, IFF + 1)?;
                write!(f, " iff ")?;
                b.write(&mut f.deeper()?, IFF, position)
            }
            Self::Not(inner) => {
                write!(f, "not ")?;
                inner.operand(&mut f.deeper()?, NOT)
            }
            Self::And(of) => operands(f, of, "and", AND, Self::operand),
            Self::Or(of) => operands(f, of, "or", OR, Self::operand),
        })
    }
}

impl fmt::Display for SequenceExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write(&mut Spelling::Print(f), OR)
    }
}

impl fmt::Display for PropertyExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write(&mut Spelling::Print(f), 0, Position::End)
    }
}

/// The disable condition aside, every expression of a body, in source order.
pub(super) fn body_exprs(body: &Body) -> Vec<&Expr> {
    match body {
        Body::Sequence(sequence) => sequence.terms.iter().map(|term| &term.expr).collect(),
        Body::Implication {
            antecedent,
            consequent,
            ..
        } => antecedent
            .terms
            .iter()
            .chain(&consequent.terms)
            .map(|term| &term.expr)
            .collect(),
        Body::Composed(property) => property.terms().iter().map(|term| &term.expr).collect(),
    }
}
