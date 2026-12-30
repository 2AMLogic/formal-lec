//! Named sequences and properties (IEEE Std 1800-2017, 16.8 and 16.12): the
//! form the reader leaves them in, and their expansion into items, after
//! which nothing downstream knows of a name.
//!
//! Every declaration is expanded once, after the ones it uses, with its
//! formal arguments left in place, and a use copies that expansion with the
//! actual arguments put in. Expansion is on the syntax tree, never on text.

use std::collections::BTreeMap;

use super::composed::{body_exprs, MAX_COMPOSED_TERMS, MAX_COMPOSITION_DEPTH};
use super::{
    error, Body, Construct, Delay, Directive, Edge, ErrorKind, Expr, ExprKind, Item, Property,
    PropertyExpr, Repetition, Select, Sequence, SequenceExpr, SvaError, Term, MAX_CONSTANT_BITS,
    MAX_DEPTH,
};

/// The most the uses of named sequences and properties may copy, over the
/// whole source: one for every term and every expression node, and one more
/// for every 16 bytes of a net name.
pub const MAX_EXPANDED_SIZE: usize = 1 << 18;

/// The net name that stands for the formal argument at `position`. No source
/// name can hold a NUL, so no net is ever taken for a formal argument.
pub(super) fn formal(position: usize) -> String {
    format!("\0{position}")
}

fn formal_position(name: &str) -> Option<usize> {
    name.strip_prefix('\0')?.parse().ok()
}

/// A sequence as written.
pub(super) type Chain = Vec<Step>;

pub(super) struct Step {
    /// Whether a `##` is written before the unit.
    pub delayed: bool,
    pub delay: Delay,
    /// Whether a repetition is written after the unit.
    pub repeated: bool,
    pub repetition: Repetition,
    pub unit: Unit,
}

pub(super) enum Unit {
    Expr(Expr),
    Instance(Instance),
    /// A parenthesized sequence or property, with the line of its `(`.
    Group(Box<Node>, usize),
    /// `first_match(...)`, with the line of its keyword.
    FirstMatch(Box<Node>, usize),
}

/// A sequence or property as written.
pub(super) enum Node {
    Chain(Chain),
    Not {
        operand: Box<Node>,
        line: usize,
    },
    /// Two or more operands of one operator.
    Operands {
        operator: Operator,
        operands: Vec<Node>,
        line: usize,
    },
    /// An implication, or a followed-by when `followed_by`.
    Implication {
        antecedent: Box<Node>,
        overlapping: bool,
        followed_by: bool,
        consequent: Box<Node>,
        line: usize,
    },
    Throughout {
        condition: Box<Node>,
        body: Box<Node>,
        line: usize,
    },
    If {
        condition: Expr,
        then: Box<Node>,
        otherwise: Option<Box<Node>>,
        line: usize,
    },
    /// `implies`, or `iff` when `equivalence`.
    Property {
        equivalence: bool,
        left: Box<Node>,
        right: Box<Node>,
        line: usize,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Operator {
    Or,
    And,
    Intersect,
    Within,
}

impl Operator {
    pub(super) fn word(self) -> &'static str {
        match self {
            Self::Or => "or",
            Self::And => "and",
            Self::Intersect => "intersect",
            Self::Within => "within",
        }
    }
}

/// Every use of a name under `node`, in source order.
fn instances<'n>(node: &'n Node, found: &mut Vec<&'n Instance>) {
    match node {
        Node::Chain(chain) => {
            for step in chain {
                match &step.unit {
                    Unit::Expr(_) => {}
                    Unit::Instance(instance) => found.push(instance),
                    Unit::Group(inner, _) | Unit::FirstMatch(inner, _) => instances(inner, found),
                }
            }
        }
        Node::Not { operand, .. } => instances(operand, found),
        Node::Operands { operands, .. } => {
            for operand in operands {
                instances(operand, found);
            }
        }
        Node::Implication {
            antecedent,
            consequent,
            ..
        } => {
            instances(antecedent, found);
            instances(consequent, found);
        }
        Node::Throughout {
            condition, body, ..
        } => {
            instances(condition, found);
            instances(body, found);
        }
        Node::If {
            then, otherwise, ..
        } => {
            instances(then, found);
            if let Some(otherwise) = otherwise {
                instances(otherwise, found);
            }
        }
        Node::Property { left, right, .. } => {
            instances(left, found);
            instances(right, found);
        }
    }
}

pub(super) struct Instance {
    pub name: String,
    pub actuals: Vec<Actual>,
    pub line: usize,
}

pub(super) struct Actual {
    /// The formal argument, when the actual is given by name.
    pub name: Option<String>,
    /// A net or a constant.
    pub value: Expr,
}

/// What a statement or a declaration says, as written.
pub(super) struct Spec {
    pub clock: Option<(Edge, String)>,
    pub disable: Option<Expr>,
    pub body: Node,
}

pub(super) struct Declaration<'a> {
    pub line: usize,
    pub name: &'a str,
    /// `property`, not `sequence`.
    pub property: bool,
    /// The formal arguments and their positions.
    pub formals: BTreeMap<&'a str, usize>,
    pub spec: Spec,
}

pub(super) struct Statement {
    pub line: usize,
    pub label: Option<String>,
    pub directive: Directive,
    pub spec: Spec,
}

/// A clocking event: an edge, and a net or a formal argument.
pub(super) type Clock = (Edge, String);

/// The `default clocking` and `default disable iff` of one scope (14.12,
/// 16.15), which a statement takes where it says neither.
#[derive(Default)]
pub(super) struct Defaults {
    pub clock: Option<Clock>,
    pub disable: Option<Expr>,
}

/// A spec with every name it uses expanded.
struct Expansion {
    clock: Option<Clock>,
    /// The other clocking events written in the properties it uses. Each has
    /// to be the same as the clock, which is known only once the formal
    /// arguments are bound and an enclosing clock is inherited.
    other_clocks: Vec<Clock>,
    disable: Option<Expr>,
    body: Body,
    /// The named property the spec itself uses.
    property_name: Option<String>,
}

/// The items of `statements`, with the names of `declarations` expanded and
/// `defaults` applied, and the size of what was copied to make them. With
/// `each_alone` the limits on what is copied and on the constant bits hold for
/// each statement on its own, as for the statements of a module body, and not
/// for all together.
pub(super) fn expand(
    declarations: &[Declaration<'_>],
    statements: Vec<Statement>,
    defaults: &Defaults,
    each_alone: bool,
) -> Result<(Vec<Item>, usize), SvaError> {
    let mut expander = Expander {
        declarations,
        names: declarations
            .iter()
            .enumerate()
            .map(|(index, declaration)| (declaration.name, index))
            .collect(),
        expanded: declarations.iter().map(|_| None).collect(),
        size: 0,
        copied_bits: 0,
    };
    // Every declaration, used or not, so that each is checked.
    for index in expander.order()? {
        let declaration = &declarations[index];
        let expansion = expander.spec(&declaration.spec, declaration.property)?;
        // Unused declarations are held to the limits too.
        let checked = if declaration.property {
            expansion.body.validate_terms()
        } else {
            expansion.body.validate_expansion()
        };
        checked.map_err(|found| SvaError {
            line: declaration.line,
            ..found
        })?;
        expander.expanded[index] = Some(expansion);
    }
    let mut constant_bits = 0;
    let mut copied = 0usize;
    let declared = (expander.size, expander.copied_bits);
    let mut items = Vec::new();
    for statement in statements {
        let line = statement.line;
        if each_alone {
            (expander.size, expander.copied_bits) = declared;
            constant_bits = 0;
        }
        let before = expander.size;
        let mut expansion = expander.spec(&statement.spec, true)?;
        // An explicit clock or condition, its own or that of the property it
        // names, wins over the default.
        if expansion.clock.is_none() {
            if let Some(default) = &defaults.clock {
                let default = Some(default.clone());
                let mut unused = Vec::new();
                for other in std::mem::take(&mut expansion.other_clocks) {
                    require_clock(&default, &mut unused, other, line)?;
                }
                expansion.clock = default;
            }
        }
        if expansion.disable.is_none() {
            if let Some(condition) = &defaults.disable {
                expansion.disable = Some(expander.expr(condition, &[], line)?);
            }
        }
        copied = copied.saturating_add(expander.size - before);
        let Some((edge, clock)) = expansion.clock else {
            return Err(error(
                line,
                ErrorKind::Syntax,
                "the property has no clocking event `@(posedge ...)` or `@(negedge ...)`",
            ));
        };
        // The limits hold for the property as expanded.
        expansion
            .body
            .validate_terms()
            .map_err(|found| SvaError { line, ..found })?;
        for expr in expansion.disable.iter().chain(body_exprs(&expansion.body)) {
            constant_bits += bits_in(expr);
        }
        if constant_bits > MAX_CONSTANT_BITS {
            return Err(error(
                line,
                ErrorKind::Limit,
                format!("the expanded constants hold more than {MAX_CONSTANT_BITS} bits"),
            ));
        }
        items.push(Item {
            line,
            label: statement.label,
            directive: statement.directive,
            property_name: expansion.property_name,
            property: Property {
                edge,
                clock,
                disable: expansion.disable,
                body: expansion.body,
            },
            inline: None,
            expansion: None,
        });
    }
    Ok((items, copied))
}

/// Whether writing the terms of `used` out after the terms before it, or
/// after the `##` of `step`, matches otherwise than `used` as one operand
/// does. An empty prefix of `used` fuses with nothing (16.9.2.1): written
/// out, it instead joins what stands before it.
fn splice_changes_meaning(used: &Sequence, after_term: bool, step: &Step) -> bool {
    if !after_term && !step.delayed {
        return false;
    }
    used.terms
        .windows(2)
        .enumerate()
        .take_while(|(index, pair)| {
            let term = &pair[0];
            // The first term of an empty prefix starts it; a later one is
            // one tick after it.
            let reached = if *index == 0 {
                term.delay.min == 0
            } else {
                term.delay.min <= 1 && term.delay.max != Some(0)
            };
            reached && term.repetition.min == 0
        })
        .any(|(_, pair)| after_term && step.delay.min == 0 || pair[1].delay.min == 0)
}

/// The bits of the constants of `expr`, whose height is at most
/// [`MAX_DEPTH`].
fn bits_in(expr: &Expr) -> usize {
    match &expr.kind {
        ExprKind::Net { .. } => 0,
        ExprKind::Const(bits) => bits.len(),
        ExprKind::LogicalNot(a)
        | ExprKind::BitNot(a)
        | ExprKind::Past(a, _)
        | ExprKind::Rose(a)
        | ExprKind::Fell(a)
        | ExprKind::Stable(a)
        | ExprKind::Changed(a)
        | ExprKind::OneHot(a)
        | ExprKind::OneHot0(a)
        | ExprKind::CountOnes(a) => bits_in(a),
        ExprKind::Binary(_, a, b) => bits_in(a) + bits_in(b),
    }
}

/// What surrounds a property that is part of another.
struct Around<'a> {
    clock: &'a Option<Clock>,
    other_clocks: &'a mut Vec<Clock>,
    /// The property the consequent of the body names.
    property_name: &'a mut Option<String>,
}

fn property_of(body: Body) -> PropertyExpr {
    match body {
        Body::Sequence(sequence) => PropertyExpr::Sequence(SequenceExpr::Chain(sequence)),
        Body::Implication {
            antecedent,
            overlapping,
            consequent,
        } => PropertyExpr::Implication {
            antecedent: SequenceExpr::Chain(antecedent),
            overlapping,
            consequent: Box::new(PropertyExpr::Sequence(SequenceExpr::Chain(consequent))),
        },
        Body::Composed(property) => property,
    }
}

fn combined(operator: Operator, operands: Vec<SequenceExpr>) -> SequenceExpr {
    match operator {
        Operator::Or => SequenceExpr::Or(operands),
        Operator::And => SequenceExpr::And(operands),
        Operator::Intersect => SequenceExpr::Intersect(operands),
        // It groups to the left.
        Operator::Within => operands
            .into_iter()
            .reduce(|inner, outer| SequenceExpr::Within(Box::new(inner), Box::new(outer)))
            .expect("the reader gives two or more operands"),
    }
}

fn line_of(node: &Node) -> usize {
    match node {
        Node::Chain(chain) => chain.first().map_or(1, |step| match &step.unit {
            Unit::Expr(expr) => expr.line(),
            Unit::Instance(instance) => instance.line,
            Unit::Group(_, line) | Unit::FirstMatch(_, line) => *line,
        }),
        Node::Not { line, .. }
        | Node::Operands { line, .. }
        | Node::Implication { line, .. }
        | Node::Throughout { line, .. }
        | Node::If { line, .. }
        | Node::Property { line, .. } => *line,
    }
}

struct Expander<'d, 'a> {
    declarations: &'d [Declaration<'a>],
    names: BTreeMap<&'a str, usize>,
    /// Filled in the order of [`Expander::order`].
    expanded: Vec<Option<Expansion>>,
    /// What has been copied so far, against [`MAX_EXPANDED_SIZE`].
    size: usize,
    /// The constant bits copied so far.
    copied_bits: usize,
}

impl Expander<'_, '_> {
    fn index(&self, instance: &Instance) -> usize {
        // The reader refuses a use of an undeclared name.
        self.names[instance.name.as_str()]
    }

    /// The declarations, each after every one it uses. The walk keeps its own
    /// stack, so that no chain of references can overflow the call stack.
    fn order(&self) -> Result<Vec<usize>, SvaError> {
        let uses: Vec<Vec<(usize, usize)>> = self
            .declarations
            .iter()
            .map(|declaration| {
                let mut found = Vec::new();
                instances(&declaration.spec.body, &mut found);
                found
                    .into_iter()
                    .map(|instance| (self.index(instance), instance.line))
                    .collect()
            })
            .collect();
        // The longest chain of references from each declaration, once the
        // walk has left it.
        let mut depth: Vec<Option<usize>> = vec![None; uses.len()];
        let mut open = vec![false; uses.len()];
        let mut order = Vec::new();
        for root in 0..uses.len() {
            if depth[root].is_some() {
                continue;
            }
            // A declaration and how many of its uses have been walked.
            let mut stack = vec![(root, 0)];
            open[root] = true;
            while let Some(&(at, next)) = stack.last() {
                if let Some(&(used, line)) = uses[at].get(next) {
                    let last = stack.len() - 1;
                    stack[last].1 += 1;
                    if open[used] {
                        return Err(error(
                            line,
                            ErrorKind::BadReference,
                            format!(
                                "{} is recursive, which is not supported",
                                self.declarations[used].name
                            ),
                        ));
                    }
                    if depth[used].is_none() {
                        open[used] = true;
                        stack.push((used, 0));
                    }
                    continue;
                }
                let mut longest = 0;
                for &(used, line) in &uses[at] {
                    let through = 1 + depth[used].unwrap_or(0);
                    if through > MAX_DEPTH {
                        return Err(error(
                            line,
                            ErrorKind::Limit,
                            format!("a chain of references is more than {MAX_DEPTH} long"),
                        ));
                    }
                    longest = longest.max(through);
                }
                depth[at] = Some(longest);
                open[at] = false;
                order.push(at);
                stack.pop();
            }
        }
        Ok(order)
    }

    /// Expands `spec`, which stands where a property may when `property`, and
    /// is the body of a sequence declaration otherwise.
    fn spec(&mut self, spec: &Spec, property: bool) -> Result<Expansion, SvaError> {
        let mut clock = spec.clock.clone();
        let mut other_clocks = Vec::new();
        let mut disable = spec.disable.clone();
        let mut property_name = None;
        let whole = match &spec.body {
            Node::Chain(chain) if property => self.property_use(chain),
            _ => None,
        };
        let body = match whole {
            // The body is a property by name, whose clock and disable
            // condition become those here.
            Some(instance) => {
                let used = self.instantiate(instance)?;
                match used.clock {
                    Some(found) if clock.is_some() => {
                        require_clock(&clock, &mut other_clocks, found, instance.line)?;
                    }
                    None => {}
                    found => clock = found,
                }
                for found in used.other_clocks {
                    require_clock(&clock, &mut other_clocks, found, instance.line)?;
                }
                if used.disable.is_some() {
                    if disable.is_some() {
                        return Err(error(
                            instance.line,
                            ErrorKind::Unsupported(Construct::DisableIff),
                            format!(
                                "`disable iff` cannot be nested: {} has one of its own",
                                instance.name
                            ),
                        ));
                    }
                    disable = used.disable;
                }
                property_name = Some(instance.name.clone());
                used.body
            }
            None => {
                let mut around = Around {
                    clock: &clock,
                    other_clocks: &mut other_clocks,
                    property_name: &mut property_name,
                };
                match &spec.body {
                    node if !property => PropertyExpr::Sequence(self.sequence(node)?).into_body(),
                    // The consequent of the whole body gives its name.
                    Node::Implication {
                        antecedent,
                        overlapping,
                        followed_by,
                        consequent,
                        line,
                    } => self
                        .implication(
                            antecedent,
                            (*overlapping, *followed_by),
                            consequent,
                            *line,
                            &mut around,
                        )?
                        .into_body(),
                    node => {
                        let found = self.node(node, &mut around)?;
                        // Only a consequent names the property of an
                        // implication.
                        property_name = None;
                        found.into_body()
                    }
                }
            }
        };
        Ok(Expansion {
            clock,
            other_clocks,
            disable,
            body,
            property_name,
        })
    }

    /// The instance, when `chain` is one use of a property and nothing else.
    fn property_use<'s>(&self, chain: &'s Chain) -> Option<&'s Instance> {
        match chain.as_slice() {
            [Step {
                delayed: false,
                repeated: false,
                unit: Unit::Instance(instance),
                ..
            }] if self.declarations[self.index(instance)].property => Some(instance),
            _ => None,
        }
    }

    fn implication(
        &mut self,
        antecedent: &Node,
        (overlapping, followed_by): (bool, bool),
        consequent: &Node,
        line: usize,
        around: &mut Around<'_>,
    ) -> Result<PropertyExpr, SvaError> {
        let antecedent = self.sequence(antecedent)?;
        let used = match consequent {
            Node::Chain(chain) => self.property_use(chain),
            _ => None,
        };
        // An error about a named consequent is at the line of its use.
        let line = used.map_or(line, |used| used.line);
        let name = used.map(|used| used.name.clone());
        let found = self.node(consequent, around)?;
        if found.has_implication() {
            return Err(error(
                line,
                ErrorKind::Unsupported(Construct::Other),
                match name {
                    Some(name) => {
                        format!("a nested implication is not supported: {name} is an implication")
                    }
                    None => "a nested implication is not supported".to_string(),
                },
            ));
        }
        *around.property_name = name;
        let consequent = Box::new(found);
        Ok(if followed_by {
            PropertyExpr::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            }
        } else {
            PropertyExpr::Implication {
                antecedent,
                overlapping,
                consequent,
            }
        })
    }

    /// A property that is part of another: a named one has to have the clock
    /// written around it, and no `disable iff`.
    fn node(&mut self, node: &Node, around: &mut Around<'_>) -> Result<PropertyExpr, SvaError> {
        let found = match node {
            Node::Chain(chain) => match self.property_use(chain) {
                Some(instance) => {
                    let used = self.instantiate(instance)?;
                    if used.disable.is_some() {
                        return Err(error(
                            instance.line,
                            ErrorKind::Unsupported(Construct::DisableIff),
                            format!(
                                "{} has a `disable iff`, so it cannot be a consequent or an operand",
                                instance.name
                            ),
                        ));
                    }
                    // Only the clock written around it, here or further out.
                    for found in used.clock.into_iter().chain(used.other_clocks) {
                        require_clock(around.clock, around.other_clocks, found, instance.line)?;
                    }
                    property_of(used.body)
                }
                None => PropertyExpr::Sequence(self.sequence(node)?),
            },
            Node::Not { operand, .. } => PropertyExpr::Not(Box::new(self.node(operand, around)?)),
            Node::Operands {
                operator: Operator::Intersect | Operator::Within,
                ..
            }
            | Node::Throughout { .. } => PropertyExpr::Sequence(self.sequence(node)?),
            Node::Operands {
                operator,
                operands,
                line,
            } => {
                let mut found = Vec::new();
                for operand in operands {
                    found.push(self.node(operand, around)?);
                }
                // Between sequences it is the sequence operator, which an
                // antecedent may use too.
                if found
                    .iter()
                    .all(|part| matches!(part, PropertyExpr::Sequence(_)))
                {
                    let sequences = found
                        .into_iter()
                        .map(|part| match part {
                            PropertyExpr::Sequence(sequence) => sequence,
                            _ => unreachable!("checked above"),
                        })
                        .collect();
                    PropertyExpr::Sequence(combined(*operator, sequences))
                } else if *operator == Operator::Or {
                    PropertyExpr::Or(found)
                } else {
                    debug_assert!(*operator == Operator::And, "line {line}");
                    PropertyExpr::And(found)
                }
            }
            Node::Implication {
                antecedent,
                overlapping,
                followed_by,
                consequent,
                line,
            } => {
                // The name kept is that of the consequent of the whole body.
                let mut property_name = None;
                let mut inner = Around {
                    clock: around.clock,
                    other_clocks: around.other_clocks,
                    property_name: &mut property_name,
                };
                let kind = (*overlapping, *followed_by);
                self.implication(antecedent, kind, consequent, *line, &mut inner)?
            }
            Node::If {
                condition,
                then,
                otherwise,
                ..
            } => PropertyExpr::If {
                condition: SequenceExpr::Chain(Sequence {
                    terms: vec![Term {
                        delay: Delay::fixed(0),
                        repetition: Repetition::ONCE,
                        expr: condition.clone(),
                    }],
                }),
                then: Box::new(self.node(then, around)?),
                otherwise: match otherwise {
                    Some(otherwise) => Some(Box::new(self.node(otherwise, around)?)),
                    None => None,
                },
            },
            Node::Property {
                equivalence,
                left,
                right,
                ..
            } => {
                let left = Box::new(self.node(left, around)?);
                let right = Box::new(self.node(right, around)?);
                if *equivalence {
                    PropertyExpr::Iff(left, right)
                } else {
                    PropertyExpr::Implies(left, right)
                }
            }
        };
        self.bounded_height(found, node)
    }

    /// Names can nest properties further than any one source text does.
    fn bounded_height(&self, found: PropertyExpr, node: &Node) -> Result<PropertyExpr, SvaError> {
        let mut terms = 0;
        let height = found.height();
        if height <= MAX_COMPOSITION_DEPTH {
            terms = found.terms().len();
        }
        if height > MAX_COMPOSITION_DEPTH
            || terms > MAX_COMPOSED_TERMS
                && !matches!(&found, PropertyExpr::Sequence(SequenceExpr::Chain(_)))
        {
            return Err(error(
                line_of(node),
                ErrorKind::Limit,
                format!(
                    "a property is composed more than {MAX_COMPOSITION_DEPTH} deep, or of more than {MAX_COMPOSED_TERMS} terms"
                ),
            ));
        }
        Ok(found)
    }

    /// The sequence `node` says.
    fn sequence(&mut self, node: &Node) -> Result<SequenceExpr, SvaError> {
        let found =
            match node {
                Node::Chain(chain) => self.chain(chain)?,
                Node::Operands {
                    operator, operands, ..
                } => {
                    let mut found = Vec::new();
                    for operand in operands {
                        found.push(self.sequence(operand)?);
                    }
                    combined(*operator, found)
                }
                Node::Throughout {
                    condition,
                    body,
                    line,
                } => {
                    // An expression, not a sequence or a name for one.
                    let boolean = matches!(
                        condition.as_ref(),
                        Node::Chain(chain) if matches!(
                            chain.as_slice(),
                            [Step {
                                delayed: false,
                                repeated: false,
                                unit: Unit::Expr(_),
                                ..
                            }]
                        )
                    );
                    if !boolean {
                        return Err(error(
                            *line,
                            ErrorKind::Syntax,
                            "the left operand of `throughout` must be a Boolean expression",
                        ));
                    }
                    SequenceExpr::Throughout(
                        Box::new(self.sequence(condition)?),
                        Box::new(self.sequence(body)?),
                    )
                }
                Node::Not { line, .. }
                | Node::Implication { line, .. }
                | Node::If { line, .. }
                | Node::Property { line, .. } => {
                    return Err(error(
                        *line,
                        ErrorKind::Unsupported(Construct::Other),
                        "`not`, `if`, `implies`, `iff`, implications and followed-by give a property, which cannot be used as a sequence",
                    ))
                }
            };
        let property = self.bounded_height(PropertyExpr::Sequence(found), node)?;
        let PropertyExpr::Sequence(found) = property else {
            unreachable!("made above")
        };
        Ok(found)
    }

    /// The sequence a sequence declaration stands for, when `instance` uses
    /// one.
    fn used_sequence(
        &mut self,
        instance: &Instance,
        repeat: Option<Repetition>,
    ) -> Result<SequenceExpr, SvaError> {
        let line = instance.line;
        if self.declarations[self.index(instance)].property {
            return Err(error(
                line,
                ErrorKind::BadReference,
                format!(
                    "the property {} cannot be used as a sequence",
                    instance.name
                ),
            ));
        }
        let PropertyExpr::Sequence(mut used) = property_of(self.instantiate(instance)?.body) else {
            unreachable!("a sequence declaration holds a sequence");
        };
        if let Some(repetition) = repeat {
            used = self.repetition_of(used, repetition, line)?;
        }
        Ok(used)
    }

    /// `used` repeated, with `line` that of the repeated name or group: the
    /// repetition of the term when it is one Boolean, and otherwise of the
    /// whole sequence.
    fn repetition_of(
        &self,
        mut used: SequenceExpr,
        repetition: Repetition,
        line: usize,
    ) -> Result<SequenceExpr, SvaError> {
        if let SequenceExpr::Chain(sequence) = &mut used {
            if let [term] = sequence.terms.as_mut_slice() {
                if term.delay == Delay::fixed(0) && term.repetition == Repetition::ONCE {
                    term.repetition = repetition;
                    return Ok(used);
                }
            }
        }
        let found = PropertyExpr::Sequence(SequenceExpr::Repeat(Box::new(used), repetition));
        found
            .validate_expansion()
            .map_err(|found| SvaError { line, ..found })?;
        let PropertyExpr::Sequence(found) = found else {
            unreachable!("made above")
        };
        Ok(found)
    }

    /// The terms of `chain`, with every sequence it names or groups spliced
    /// in where writing it out means the same. A chain with an operand that
    /// is more than terms keeps each operand on its own.
    fn chain(&mut self, chain: &Chain) -> Result<SequenceExpr, SvaError> {
        // The operand each step stands for, `None` for a Boolean.
        let mut operands = Vec::new();
        for step in chain {
            let repeat = step.repeated.then_some(step.repetition);
            operands.push(match &step.unit {
                Unit::Expr(_) => None,
                Unit::Instance(instance) => Some(self.used_sequence(instance, repeat)?),
                Unit::Group(node, line) => {
                    let found = self.sequence(node)?;
                    Some(match repeat {
                        Some(repetition) => self.repetition_of(found, repetition, *line)?,
                        None => found,
                    })
                }
                Unit::FirstMatch(node, _) => {
                    Some(SequenceExpr::FirstMatch(Box::new(self.sequence(node)?)))
                }
            });
        }
        let composite =
            chain
                .iter()
                .zip(&operands)
                .enumerate()
                .any(|(position, (step, operand))| match (&step.unit, operand) {
                    (_, Some(SequenceExpr::Chain(used))) => {
                        matches!(step.unit, Unit::Group(..))
                            && (splice_changes_meaning(used, position > 0, step)
                                || position > 0
                                    && step.delay.min == 0
                                    && used
                                        .terms
                                        .first()
                                        .is_some_and(|first| first.delay.max != Some(0)))
                    }
                    (_, Some(_)) => true,
                    (_, None) => false,
                });
        let term = |step: &Step, expr: &Expr, delay: Delay| Term {
            delay,
            repetition: step.repetition,
            expr: expr.clone(),
        };
        if composite {
            let mut parts: Vec<(Delay, SequenceExpr)> = chain
                .iter()
                .zip(operands)
                .map(|(step, operand)| {
                    let operand = match (&step.unit, operand) {
                        (Unit::Expr(expr), _) => SequenceExpr::Chain(Sequence {
                            terms: vec![term(step, expr, Delay::fixed(0))],
                        }),
                        (_, operand) => operand.expect("every other step is an operand"),
                    };
                    (step.delay, operand)
                })
                .collect();
            // One operand with no delay is that operand.
            return Ok(match parts.as_slice() {
                [(delay, _)] if delay.max == Some(0) => parts.remove(0).1,
                _ => SequenceExpr::Concat(parts),
            });
        }
        let mut terms = Vec::new();
        for (position, (step, operand)) in chain.iter().zip(operands).enumerate() {
            let mut used = match (&step.unit, operand) {
                (Unit::Expr(expr), _) => {
                    terms.push(term(step, expr, step.delay));
                    continue;
                }
                (_, Some(SequenceExpr::Chain(used))) => used,
                _ => unreachable!("not composite"),
            };
            let line = match &step.unit {
                Unit::Instance(instance) => instance.line,
                Unit::Group(_, line) | Unit::FirstMatch(_, line) => *line,
                Unit::Expr(expr) => expr.line(),
            };
            if let Unit::Instance(instance) = &step.unit {
                if splice_changes_meaning(&used, position > 0, step) {
                    return Err(error(
                        line,
                        ErrorKind::Unsupported(Construct::Repetition),
                        format!(
                            "{} can begin with an empty match, which is not supported next to a delay of 0",
                            instance.name
                        ),
                    ));
                }
                // An empty `r` does not fuse under `r ##0 s` (16.9.2.1).
                // Adding the delay `s` starts with to the 0 would let it
                // match.
                let leads = used
                    .terms
                    .first()
                    .is_some_and(|first| first.delay.max != Some(0));
                if position > 0 && step.delay.min == 0 && leads {
                    let before = Sequence {
                        terms: terms.clone(),
                    };
                    if before.matches().empty {
                        return Err(error(
                            line,
                            ErrorKind::Unsupported(Construct::Repetition),
                            format!(
                                "{} starts with a delay, which is not supported after a delay of 0 where the terms before it can match no tick",
                                instance.name
                            ),
                        ));
                    }
                }
            }
            // `r ##N s` reads the first term of `s` N ticks after `r`, on
            // top of the delay `s` itself starts with (16.7).
            if let Some(first) = used.terms.first_mut() {
                let add = |a: u32, b: u32| {
                    a.checked_add(b)
                        .ok_or_else(|| error(line, ErrorKind::Limit, "a delay is not below 2^32"))
                };
                first.delay = Delay {
                    min: add(step.delay.min, first.delay.min)?,
                    max: match (step.delay.max, first.delay.max) {
                        (Some(a), Some(b)) => Some(add(a, b)?),
                        _ => None,
                    },
                };
            }
            terms.append(&mut used.terms);
        }
        Ok(SequenceExpr::Chain(Sequence { terms }))
    }

    /// The expansion of the declaration `instance` uses, with its actual
    /// arguments put in.
    fn instantiate(&mut self, instance: &Instance) -> Result<Expansion, SvaError> {
        let index = self.index(instance);
        let actuals = bind(&self.declarations[index], instance)?;
        // Taken out while it is copied: no declaration uses itself.
        let used = self.expanded[index]
            .take()
            .expect("a declaration is expanded before its uses");
        let copy = self.copy(&used, &actuals, instance.line);
        self.expanded[index] = Some(used);
        copy
    }

    fn copy(
        &mut self,
        used: &Expansion,
        actuals: &[&Expr],
        line: usize,
    ) -> Result<Expansion, SvaError> {
        let clock = match &used.clock {
            None => None,
            Some(clock) => Some(self.clock(clock, actuals, line)?),
        };
        let mut other_clocks = Vec::new();
        for clock in &used.other_clocks {
            other_clocks.push(self.clock(clock, actuals, line)?);
        }
        let disable = match &used.disable {
            None => None,
            Some(condition) => Some(self.expr(condition, actuals, line)?),
        };
        let body = match &used.body {
            Body::Sequence(sequence) => Body::Sequence(self.terms(sequence, actuals, line)?),
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => Body::Implication {
                antecedent: self.terms(antecedent, actuals, line)?,
                overlapping: *overlapping,
                consequent: self.terms(consequent, actuals, line)?,
            },
            Body::Composed(property) => Body::Composed(property.try_map(&mut |sequence| {
                self.charge(1, line)?;
                self.terms(sequence, actuals, line)
            })?),
        };
        Ok(Expansion {
            clock,
            other_clocks,
            disable,
            body,
            property_name: None,
        })
    }

    /// A copy of the clocking event with a formal argument replaced.
    fn clock(
        &mut self,
        (edge, name): &Clock,
        actuals: &[&Expr],
        line: usize,
    ) -> Result<Clock, SvaError> {
        let name = match formal_position(name) {
            None => name,
            Some(position) => match &actuals[position].kind {
                ExprKind::Net { name, select: None } => name,
                _ => {
                    return Err(error(
                        line,
                        ErrorKind::BadReference,
                        "the actual argument for a clock must be a net name without a select",
                    ))
                }
            },
        };
        self.charge(1 + name.len() / 16, line)?;
        Ok((*edge, name.clone()))
    }

    fn terms(
        &mut self,
        sequence: &Sequence,
        actuals: &[&Expr],
        line: usize,
    ) -> Result<Sequence, SvaError> {
        let mut terms = Vec::new();
        for term in &sequence.terms {
            self.charge(1, line)?;
            terms.push(Term {
                delay: term.delay,
                repetition: term.repetition,
                expr: self.expr(&term.expr, actuals, line)?,
            });
        }
        Ok(Sequence { terms })
    }

    fn charge(&mut self, size: usize, line: usize) -> Result<(), SvaError> {
        self.size = self.size.saturating_add(size);
        if self.size > MAX_EXPANDED_SIZE {
            return Err(error(
                line,
                ErrorKind::Limit,
                format!("the named sequences and properties expand to more than {MAX_EXPANDED_SIZE} nodes"),
            ));
        }
        Ok(())
    }

    fn charge_bits(&mut self, bits: usize, line: usize) -> Result<(), SvaError> {
        self.copied_bits = self.copied_bits.saturating_add(bits);
        if self.copied_bits > MAX_CONSTANT_BITS {
            return Err(error(
                line,
                ErrorKind::Limit,
                format!("the expanded constants hold more than {MAX_CONSTANT_BITS} bits"),
            ));
        }
        Ok(())
    }

    /// A copy of `expr` with the formal arguments replaced. A leaf is
    /// replaced by a leaf, so the height stays.
    fn expr(&mut self, expr: &Expr, actuals: &[&Expr], line: usize) -> Result<Expr, SvaError> {
        let mut leaf = None;
        if let ExprKind::Net { name, select } = &expr.kind {
            if let Some(position) = formal_position(name) {
                leaf = Some(match (&actuals[position].kind, *select) {
                    (ExprKind::Net { name, select: None }, outer) => (name, outer),
                    (ExprKind::Net { name, select }, None) => (name, *select),
                    (ExprKind::Const(_), None) => return self.expr(actuals[position], &[], line),
                    (ExprKind::Const(bits), Some(select)) => {
                        let bits = selected(bits, select, line)?;
                        self.charge(1, line)?;
                        self.charge_bits(bits.len(), line)?;
                        return Ok(Expr::new(
                            ExprKind::Const(bits.to_vec()),
                            expr.line,
                            expr.height,
                        ));
                    }
                    _ => {
                        return Err(error(
                            line,
                            ErrorKind::BadReference,
                            "a select cannot be applied to a selected actual argument",
                        ))
                    }
                });
            } else {
                leaf = Some((name, *select));
            }
        }
        let mut boxed = |a: &Expr| Ok::<_, SvaError>(Box::new(self.expr(a, actuals, line)?));
        let kind = match &expr.kind {
            ExprKind::Net { .. } => {
                let (name, select) = leaf.expect("set for a net above");
                self.charge(1 + name.len() / 16, line)?;
                ExprKind::Net {
                    name: name.clone(),
                    select,
                }
            }
            ExprKind::Const(bits) => {
                self.charge(1, line)?;
                self.charge_bits(bits.len(), line)?;
                ExprKind::Const(bits.clone())
            }
            ExprKind::LogicalNot(a) => ExprKind::LogicalNot(boxed(a)?),
            ExprKind::BitNot(a) => ExprKind::BitNot(boxed(a)?),
            ExprKind::Past(a, ticks) => ExprKind::Past(boxed(a)?, *ticks),
            ExprKind::Rose(a) => ExprKind::Rose(boxed(a)?),
            ExprKind::Fell(a) => ExprKind::Fell(boxed(a)?),
            ExprKind::Stable(a) => ExprKind::Stable(boxed(a)?),
            ExprKind::Changed(a) => ExprKind::Changed(boxed(a)?),
            ExprKind::OneHot(a) => ExprKind::OneHot(boxed(a)?),
            ExprKind::OneHot0(a) => ExprKind::OneHot0(boxed(a)?),
            ExprKind::CountOnes(a) => ExprKind::CountOnes(boxed(a)?),
            ExprKind::Binary(op, a, b) => {
                let a = boxed(a)?;
                ExprKind::Binary(*op, a, boxed(b)?)
            }
        };
        if !matches!(expr.kind, ExprKind::Net { .. } | ExprKind::Const(_)) {
            self.charge(1, line)?;
        }
        Ok(Expr::new(kind, expr.line, expr.height))
    }
}

/// The bits `select` reads of a constant, whose range is `[size-1:0]` and
/// whose bits are held most significant first.
fn selected(bits: &[bool], select: Select, line: usize) -> Result<&[bool], SvaError> {
    let (high, low) = match select {
        Select::Bit(index) => (index, index),
        Select::Part(high, low) => (high, low),
    };
    let (high, low) = (high as usize, low as usize);
    if high < low || high >= bits.len() {
        return Err(error(
            line,
            ErrorKind::BadReference,
            format!(
                "a select of a constant argument is outside [{}:0] or runs against it",
                bits.len() - 1
            ),
        ));
    }
    Ok(&bits[bits.len() - 1 - high..bits.len() - low])
}

/// Holds `other`, a clocking event written inside a property, to its `clock`:
/// refused when the two can never be the same, and kept in `others` while a
/// formal argument or a clock still to be inherited can make them so.
fn require_clock(
    clock: &Option<Clock>,
    others: &mut Vec<Clock>,
    other: Clock,
    line: usize,
) -> Result<(), SvaError> {
    if let Some(own) = clock {
        if *own == other {
            return Ok(());
        }
        let nets = formal_position(&own.1).is_none() && formal_position(&other.1).is_none();
        if own.0 != other.0 || nets {
            return Err(error(
                line,
                ErrorKind::Unsupported(Construct::Other),
                "a second clocking event is not supported",
            ));
        }
    }
    if !others.contains(&other) {
        others.push(other);
    }
    Ok(())
}

/// The actual argument of each formal argument of `declaration`, in order:
/// first those given by position, then those given by name (16.8.1).
fn bind<'i>(
    declaration: &Declaration<'_>,
    instance: &'i Instance,
) -> Result<Vec<&'i Expr>, SvaError> {
    let wrong = |message: String| error(instance.line, ErrorKind::BadReference, message);
    let count = || {
        wrong(format!(
            "{} takes {} arguments: {} are given",
            declaration.name,
            declaration.formals.len(),
            instance.actuals.len()
        ))
    };
    if instance.actuals.len() != declaration.formals.len() {
        return Err(count());
    }
    let mut bound: Vec<Option<&Expr>> = vec![None; declaration.formals.len()];
    let mut named = false;
    for (position, actual) in instance.actuals.iter().enumerate() {
        let position = match &actual.name {
            None if named => {
                return Err(wrong(
                    "an argument by position cannot follow one by name".to_string(),
                ))
            }
            None => position,
            Some(name) => {
                named = true;
                *declaration.formals.get(name.as_str()).ok_or_else(|| {
                    wrong(format!(
                        "{} has no formal argument {name}",
                        declaration.name
                    ))
                })?
            }
        };
        if bound[position].replace(&actual.value).is_some() {
            return Err(wrong(format!(
                "an argument of {} is given twice",
                declaration.name
            )));
        }
    }
    bound
        .into_iter()
        .map(|actual| actual.ok_or_else(count))
        .collect()
}
