//! The syntax tree of composed sequences and properties (IEEE Std 1800-2017,
//! 16.9 and 16.12), with its limits and its printed form. What it means is
//! stated in the [module documentation](super).

use std::fmt;

use super::{
    error, Body, Delay, ErrorKind, Expr, Repetition, Sequence, SvaError, Term, MAX_EXPANSION,
};

/// The deepest nesting of parenthesized sequences and properties, `not` and
/// implications, and the greatest height of a [`PropertyExpr`] tree.
pub const MAX_COMPOSITION_DEPTH: usize = 64;

/// The most Boolean terms a composed property may hold.
pub const MAX_COMPOSED_TERMS: usize = 1 << 10;

/// A sequence built with parentheses or with `and`, `or` and `intersect`.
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
}

/// A property built with `not`, `and`, `or` and parentheses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyExpr {
    /// A sequence used as a property, which is weak.
    Sequence(SequenceExpr),
    Implication {
        antecedent: SequenceExpr,
        /// `true` for `|->`, `false` for `|=>`.
        overlapping: bool,
        /// Holds no implication.
        consequent: Box<PropertyExpr>,
    },
    Not(Box<PropertyExpr>),
    And(Vec<PropertyExpr>),
    Or(Vec<PropertyExpr>),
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
            P(PropertyExpr::Sequence(sequence)) => vec![S(sequence)],
            P(PropertyExpr::Implication {
                antecedent,
                consequent,
                ..
            }) => vec![S(antecedent), P(consequent)],
            P(PropertyExpr::Not(inner)) => vec![P(inner)],
            P(PropertyExpr::And(of) | PropertyExpr::Or(of)) => of.iter().map(P).collect(),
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
                product(product(ways, term.delay.width()), term.repetition.width())
            }),
            Self::Concat(parts) => parts.iter().fold(1, |ways, (delay, part)| {
                product(product(ways, delay.width()), part.alternatives())
            }),
            Self::And(of) | Self::Intersect(of) => of
                .iter()
                .fold(1, |ways, part| product(ways, part.alternatives())),
            Self::Or(of) => of.iter().fold(0, |ways: u64, part| {
                ways.saturating_add(part.alternatives())
            }),
        }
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
            } => antecedent
                .alternatives()
                .saturating_mul(consequent.alternatives()),
            Self::Not(inner) => inner.alternatives(),
            Self::And(of) | Self::Or(of) => of.iter().fold(0, |ways: u64, part| {
                ways.saturating_add(part.alternatives())
            }),
        }
    }

    pub(super) fn terms(&self) -> Vec<&Term> {
        terms_under(Node::Property(self))
    }

    pub(super) fn line(&self) -> usize {
        self.terms().first().map_or(1, |term| term.expr.line())
    }

    /// Whether some part of the property is a sequence used as a property,
    /// whose every evaluation is nonvacuous (16.14.8). Without one, the
    /// property is nonvacuous only where an antecedent matches.
    pub(super) fn has_bare_sequence(&self) -> bool {
        match self {
            Self::Sequence(_) => true,
            Self::Implication { .. } => false,
            Self::Not(inner) => inner.has_bare_sequence(),
            Self::And(of) | Self::Or(of) => of.iter().any(Self::has_bare_sequence),
        }
    }

    pub(super) fn has_implication(&self) -> bool {
        let mut found = false;
        walk(Node::Property(self), |node, _| {
            found |= matches!(node, Node::Property(Self::Implication { .. }));
        });
        found
    }

    /// The height of the tree.
    pub(super) fn height(&self) -> usize {
        let mut height = 0;
        walk(Node::Property(self), |_, depth| height = height.max(depth));
        // The root property over its sequence is one level of source.
        height
    }

    /// The limits of a composed property, which hold for a declaration of a
    /// sequence too: the height, the terms, each delay and repetition, and
    /// the alternatives together.
    pub(super) fn validate_expansion(&self) -> Result<(), SvaError> {
        // Nothing below may recurse before the height is known to be small.
        let mut height = 0;
        walk(Node::Property(self), |_, depth| height = height.max(depth));
        let terms = self.terms();
        let line = terms.first().map_or(1, |term| term.expr.line());
        let limit = |message: String| Err(error(line, ErrorKind::Limit, message));
        if height > MAX_COMPOSITION_DEPTH {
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
            Node::Property(PropertyExpr::Implication { consequent, .. })
                if delays.is_ok() && consequent.has_implication() =>
            {
                delays = Err(error(
                    consequent.line(),
                    ErrorKind::Unsupported(super::Construct::Other),
                    "a nested implication is not supported",
                ));
            }
            _ => {}
        });
        delays?;
        if empty {
            return Err(error(line, ErrorKind::Syntax, "an operator has no operand"));
        }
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
                let lengths = super::eval::lengths(antecedent);
                if *overlapping && lengths.last().is_none_or(|longest| longest == 0) {
                    return refuse(
                        antecedent,
                        "the antecedent of `|->` has no match of one or more ticks",
                    );
                }
                if lengths.is_empty() {
                    return refuse(antecedent, "the antecedent of `|=>` has no match");
                }
                consequent.validate_matches()?;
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
        })
    }
}

/// How tightly the operators bind (16.12.1, Table 16-3): `##` the tightest,
/// then `intersect`, `not`, `and` and `or`, and the implications last.
const OR: u8 = 1;
const AND: u8 = 2;
const NOT: u8 = 3;
const INTERSECT: u8 = 4;
const CONCAT: u8 = 5;

/// Writes the operands of one operator, each in parentheses unless it binds
/// tighter, so that what is printed is read back with the same grouping.
fn operands<T>(
    f: &mut fmt::Formatter<'_>,
    of: &[T],
    word: &str,
    own: u8,
    write: impl Fn(&T, &mut fmt::Formatter<'_>, u8) -> fmt::Result,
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
    f: &mut fmt::Formatter<'_>,
    group: bool,
    write: impl FnOnce(&mut fmt::Formatter<'_>) -> fmt::Result,
) -> fmt::Result {
    if group {
        write!(f, "(")?;
    }
    write(f)?;
    if group {
        write!(f, ")")?;
    }
    Ok(())
}

/// A chain that reads the same as a term as it does in parentheses.
fn is_one_term(sequence: &Sequence) -> bool {
    matches!(sequence.terms.as_slice(), [term] if term.delay == Delay::fixed(0))
}

impl SequenceExpr {
    /// Writes the sequence where an operator binding at least as tightly as
    /// `level` is expected.
    fn write(&self, f: &mut fmt::Formatter<'_>, level: u8) -> fmt::Result {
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
            Self::Concat(_) => CONCAT,
            Self::Intersect(_) => INTERSECT,
            Self::And(_) => AND,
            Self::Or(_) => OR,
        };
        grouped(f, own < level, |f| match self {
            Self::Chain(sequence) => write!(f, "{sequence}"),
            Self::Concat(parts) => {
                for (position, (delay, part)) in parts.iter().enumerate() {
                    if position > 0 {
                        write!(f, " {delay} ")?;
                    } else if delay.max > 0 {
                        write!(f, "{delay} ")?;
                    }
                    // Only a single term stands bare: a longer chain in
                    // parentheses is an operand of its own.
                    match part {
                        Self::Chain(sequence) if is_one_term(sequence) => write!(f, "{sequence}")?,
                        part => grouped(f, true, |f| part.write(f, OR))?,
                    }
                }
                Ok(())
            }
            Self::Intersect(of) => operands(f, of, "intersect", own, Self::write),
            Self::And(of) => operands(f, of, "and", own, Self::write),
            Self::Or(of) => operands(f, of, "or", own, Self::write),
        })
    }
}

impl PropertyExpr {
    fn write(&self, f: &mut fmt::Formatter<'_>, level: u8) -> fmt::Result {
        match self {
            Self::Sequence(sequence) => sequence.write(f, level),
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
            } => grouped(f, level > 0, |f| {
                antecedent.write(f, OR)?;
                write!(f, " {} ", if *overlapping { "|->" } else { "|=>" })?;
                consequent.write(f, OR)
            }),
            Self::Not(inner) => grouped(f, NOT < level, |f| {
                write!(f, "not ")?;
                inner.write(f, NOT + 1)
            }),
            Self::And(of) => grouped(f, AND < level, |f| operands(f, of, "and", AND, Self::write)),
            Self::Or(of) => grouped(f, OR < level, |f| operands(f, of, "or", OR, Self::write)),
        }
    }
}

impl fmt::Display for SequenceExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write(f, OR)
    }
}

impl fmt::Display for PropertyExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write(f, 0)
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
