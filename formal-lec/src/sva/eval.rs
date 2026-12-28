//! The trace evaluator. The rules it follows are in the
//! [module documentation](super).

use std::collections::BTreeMap;
use std::fmt;

use super::{
    error, BinaryOp, Body, Delay, ErrorKind, Expr, ExprKind, Property, Repetition, Select,
    Sequence, SvaError, INT_BITS,
};

/// The verdict on the attempt that starts at one tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    /// The antecedent did not match, or the attempt is disabled.
    Vacuous,
    /// A required term was false at `tick`.
    Fails {
        tick: usize,
    },
    /// The trace ended before the attempt was decided.
    Pending,
}

/// The values of named nets over a number of clock ticks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    ticks: usize,
    nets: BTreeMap<String, NetValues>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NetValues {
    range: Option<(i64, i64)>,
    /// One value per tick, its bits from the left range bound to the right.
    values: Vec<Vec<bool>>,
}

/// A net that cannot be added to a trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceError {
    pub message: String,
}

impl fmt::Display for TraceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "trace: {}", self.message)
    }
}

impl std::error::Error for TraceError {}

impl Trace {
    /// A trace of `ticks` ticks with no net yet.
    pub fn new(ticks: usize) -> Self {
        Trace {
            ticks,
            nets: BTreeMap::new(),
        }
    }

    /// The number of ticks.
    pub fn ticks(&self) -> usize {
        self.ticks
    }

    /// Adds a scalar net with its value at each tick.
    pub fn add_bit(&mut self, name: &str, values: &[bool]) -> Result<(), TraceError> {
        let values = values.iter().map(|&bit| vec![bit]).collect();
        self.add(name, None, values)
    }

    /// Adds a bus declared `[range.0:range.1]`, each value from the left
    /// bound to the right.
    pub fn add_bus(
        &mut self,
        name: &str,
        range: (u32, u32),
        values: Vec<Vec<bool>>,
    ) -> Result<(), TraceError> {
        self.add(name, Some((range.0.into(), range.1.into())), values)
    }

    /// Adds a bus using its signed Verilog range. Each value runs from the
    /// left bound to the right in declaration order.
    pub fn add_bus_with_signed_bounds(
        &mut self,
        name: &str,
        range: (i32, i32),
        values: Vec<Vec<bool>>,
    ) -> Result<(), TraceError> {
        self.add(name, Some((range.0.into(), range.1.into())), values)
    }

    fn add(
        &mut self,
        name: &str,
        range: Option<(i64, i64)>,
        values: Vec<Vec<bool>>,
    ) -> Result<(), TraceError> {
        let fail = |message: String| Err(TraceError { message });
        let width = range.map_or(1, |(left, right)| left.abs_diff(right) + 1);
        let width = usize::try_from(width).map_err(|_| TraceError {
            message: format!("the range of {name} is too wide"),
        })?;
        if values.len() != self.ticks {
            return fail(format!(
                "{name} has {} values for {} ticks",
                values.len(),
                self.ticks
            ));
        }
        if values.iter().any(|value| value.len() != width) {
            return fail(format!("a value of {name} does not have {width} bits"));
        }
        if self.nets.contains_key(name) {
            return fail(format!("{name} is added twice"));
        }
        self.nets
            .insert(name.to_string(), NetValues { range, values });
        Ok(())
    }
}

/// The bits of a value, most significant first; `None` is `x`.
type Value = Vec<Option<bool>>;

/// An expression over the whole trace.
struct Column {
    /// The value at every tick before the first.
    before: Value,
    ticks: Vec<Value>,
}

impl Column {
    /// The value `back` ticks before `tick`.
    fn past(&self, tick: usize, back: usize) -> &Value {
        match tick.checked_sub(back) {
            Some(earlier) => &self.ticks[earlier],
            None => &self.before,
        }
    }

    fn map(self, f: impl Fn(&Value) -> Value) -> Column {
        Column {
            before: f(&self.before),
            ticks: self.ticks.iter().map(f).collect(),
        }
    }
}

/// Whether a value is true as a condition: any bit 1. `None` when it has no
/// 1 and some `x`.
fn truth(value: &[Option<bool>]) -> Option<bool> {
    if value.contains(&Some(true)) {
        Some(true)
    } else if value.contains(&None) {
        None
    } else {
        Some(false)
    }
}

fn and(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

fn or(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    and(a.map(|a| !a), b.map(|b| !b)).map(|c| !c)
}

fn xor(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    Some(a? ^ b?)
}

/// `==`: false once a known bit differs, else `x` if any bit is `x`.
fn equal(a: &[Option<bool>], b: &[Option<bool>]) -> Option<bool> {
    let differences: Value = a.iter().zip(b).map(|(&a, &b)| xor(a, b)).collect();
    truth(&differences).map(|differ| !differ)
}

/// `value` in `width` bits, each bit above its own being `fill`.
fn extend(value: &Value, width: usize, fill: bool) -> Value {
    let mut extended = vec![Some(fill); width.saturating_sub(value.len())];
    extended.extend_from_slice(value);
    extended
}

/// `a < b` of two values of one width, as two's complement numbers when
/// `signed`: `x` when any bit of either is `x` (11.4.4).
fn less(a: &[Option<bool>], b: &[Option<bool>], signed: bool) -> Option<bool> {
    let number = |value: &[Option<bool>]| -> Option<Vec<bool>> {
        let mut bits = value.iter().copied().collect::<Option<Vec<bool>>>()?;
        // Inverting the sign bit orders two's complement as unsigned.
        if let Some(sign) = bits.first_mut() {
            *sign ^= signed;
        }
        Some(bits)
    };
    // Bits of one width, most significant first, order as their numbers do.
    Some(number(a)? < number(b)?)
}

fn binary(op: BinaryOp, a: &Value, b: &Value, signed: bool) -> Value {
    let bitwise = |f: fn(Option<bool>, Option<bool>) -> Option<bool>| {
        a.iter().zip(b).map(|(&a, &b)| f(a, b)).collect()
    };
    match op {
        BinaryOp::And => bitwise(and),
        BinaryOp::Or => bitwise(or),
        BinaryOp::Xor => bitwise(xor),
        BinaryOp::Less => vec![less(a, b, signed)],
        BinaryOp::LessEqual => vec![less(b, a, signed).map(|greater| !greater)],
        BinaryOp::Greater => vec![less(b, a, signed)],
        BinaryOp::GreaterEqual => vec![less(a, b, signed).map(|less| !less)],
        BinaryOp::Equal => vec![equal(a, b)],
        BinaryOp::NotEqual => vec![equal(a, b).map(|same| !same)],
        BinaryOp::LogicalAnd => vec![and(truth(a), truth(b))],
        BinaryOp::LogicalOr => vec![or(truth(a), truth(b))],
    }
}

/// The least significant bit of `column` went to `to` at each tick. Nothing
/// changes before the first tick.
fn changed(column: &Column, to: bool) -> Column {
    let lsb = |value: &Value| value.last().copied().flatten();
    Column {
        before: vec![Some(false)],
        ticks: (0..column.ticks.len())
            .map(|tick| {
                let now = lsb(&column.ticks[tick]);
                let was = lsb(column.past(tick, 1));
                vec![Some(now == Some(to) && was != Some(to))]
            })
            .collect(),
    }
}

/// `$stable`: the whole value is what it was one tick earlier, each bit
/// equal to what it was, an `x` equal to an `x` (16.9.3). The result is a
/// bit, never `x`. Before the first tick a value is its own default, so
/// nothing changes there.
fn stable(column: &Column) -> Column {
    let same = |now: &Value, was: &Value| vec![Some(identical(now, was))];
    Column {
        before: same(&column.before, &column.before),
        ticks: (0..column.ticks.len())
            .map(|tick| same(&column.ticks[tick], column.past(tick, 1)))
            .collect(),
    }
}

/// `===` of two values of one width: each bit equal, `x` included.
fn identical(a: &[Option<bool>], b: &[Option<bool>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(&a, &b)| a == b)
}

/// The bits of `value` that are 1 (20.7): a bit that is `x` is not.
fn ones(value: &Value) -> usize {
    value.iter().filter(|&&bit| bit == Some(true)).count()
}

/// Whether the bits that are 1 satisfy `judge` (20.7). The result is a bit,
/// never `x`.
fn counted(column: Column, judge: impl Fn(usize) -> bool) -> Column {
    column.map(|value| vec![Some(judge(ones(value)))])
}

/// `$countones`: the number of bits that are 1 (20.7), in the bits of an
/// `int`, most significant first.
fn count_ones(column: Column) -> Column {
    let count = |value: &Value| -> Value {
        let count = ones(value);
        (0..INT_BITS)
            .rev()
            .map(|bit| Some(count >> bit & 1 == 1))
            .collect()
    };
    Column {
        before: count(&column.before),
        ticks: column.ticks.iter().map(count).collect(),
    }
}

/// Evaluates every node once over the whole trace, so that nested sampled
/// value functions cost no more than other operators.
fn column(expr: &Expr, trace: &Trace) -> Result<Column, SvaError> {
    Ok(match &expr.kind {
        ExprKind::Net { name, select } => net(expr.line, name, *select, trace)?,
        ExprKind::Const(bits) => {
            let value: Value = bits.iter().map(|&bit| Some(bit)).collect();
            Column {
                before: value.clone(),
                ticks: vec![value; trace.ticks],
            }
        }
        ExprKind::LogicalNot(a) => column(a, trace)?.map(|v| vec![truth(v).map(|t| !t)]),
        ExprKind::BitNot(a) => {
            column(a, trace)?.map(|v| v.iter().map(|bit| bit.map(|b| !b)).collect())
        }
        ExprKind::Binary(op, left, right) => {
            let (a, b) = (column(left, trace)?, column(right, trace)?);
            // The operands of `&&` and `||` are self-determined, and those
            // of every other operator are extended to the wider (11.6.1).
            let logical = matches!(op, BinaryOp::LogicalAnd | BinaryOp::LogicalOr);
            let width = a.before.len().max(b.before.len());
            let signed = left.signed && right.signed;
            let apply = |a: &Value, b: &Value| {
                if logical {
                    binary(*op, a, b, signed)
                } else {
                    let a = extend(a, width, left.extension);
                    let b = extend(b, width, right.extension);
                    binary(*op, &a, &b, signed)
                }
            };
            Column {
                before: apply(&a.before, &b.before),
                ticks: a
                    .ticks
                    .iter()
                    .zip(&b.ticks)
                    .map(|(a, b)| apply(a, b))
                    .collect(),
            }
        }
        ExprKind::Past(a, back) => {
            let a = column(a, trace)?;
            let back = back.map_or(1, |back| back as usize);
            Column {
                ticks: (0..trace.ticks)
                    .map(|tick| a.past(tick, back).clone())
                    .collect(),
                before: a.before,
            }
        }
        ExprKind::Rose(a) => changed(&column(a, trace)?, true),
        ExprKind::Fell(a) => changed(&column(a, trace)?, false),
        ExprKind::Stable(a) => stable(&column(a, trace)?),
        ExprKind::Changed(a) => {
            let same = stable(&column(a, trace)?);
            same.map(|value| vec![value[0].map(|same| !same)])
        }
        ExprKind::OneHot(a) => counted(column(a, trace)?, |ones| ones == 1),
        ExprKind::OneHot0(a) => counted(column(a, trace)?, |ones| ones <= 1),
        ExprKind::CountOnes(a) => count_ones(column(a, trace)?),
    })
}

fn net(line: usize, name: &str, select: Option<Select>, trace: &Trace) -> Result<Column, SvaError> {
    let net = trace.nets.get(name).ok_or_else(|| {
        error(
            line,
            ErrorKind::UnknownNet,
            format!("{name} is not a net of the trace"),
        )
    })?;
    let bad = |message: String| error(line, ErrorKind::BadSelect, message);
    // The positions, counted from the left bound, that are read.
    let positions = match (select, net.range) {
        (None, range) => 0..=range.map_or(0, |(l, r)| l.abs_diff(r)),
        (Some(_), None) => return Err(bad(format!("{name} is a scalar and has no bits"))),
        (Some(select), Some((left, right))) => {
            let (high, low) = match select {
                Select::Bit(index) => (index, index),
                Select::Part(high, low) => (high, low),
            };
            let (high, low) = (i64::from(high), i64::from(low));
            let within = |i: i64| left.min(right) <= i && i <= left.max(right);
            if !within(high) || !within(low) {
                return Err(bad(format!(
                    "a select of {name} is outside [{left}:{right}]"
                )));
            }
            if high != low && (high > low) != (left > right) {
                return Err(bad(format!(
                    "a part select of {name} runs against [{left}:{right}]"
                )));
            }
            left.abs_diff(high)..=left.abs_diff(low)
        }
    };
    let take = |value: &[bool]| -> Value {
        value[*positions.start() as usize..=*positions.end() as usize]
            .iter()
            .map(|&bit| Some(bit))
            .collect()
    };
    Ok(Column {
        before: vec![None; (positions.end() - positions.start()) as usize + 1],
        ticks: net.values.iter().map(|value| take(value)).collect(),
    })
}

/// The delay, the repetition and whether the expression is true at each
/// tick, for each term.
type Terms = Vec<(Delay, Repetition, Vec<bool>)>;

fn terms(sequence: &Sequence, trace: &Trace) -> Result<Terms, SvaError> {
    sequence
        .terms
        .iter()
        .map(|term| {
            let column = column(&term.expr, trace)?;
            let holds = column.ticks.iter().map(|v| truth(v) == Some(true));
            Ok((term.delay, term.repetition, holds.collect()))
        })
        .collect()
}

/// How the attempt of a sequence that starts at one tick ends. An
/// alternative is one choice of a delay for each range and of a count for
/// each repetition of the sequence.
enum Outcome {
    /// Some alternatives matched, the earliest ending at `ends[0]`; `cut`
    /// says another lies past the end of the trace.
    Matched { ends: Vec<usize>, cut: bool },
    /// Every alternative has a false term, the last one read at `tick`.
    Failed(usize),
    /// No alternative matched and one lies past the end of the trace.
    Cut,
}

fn attempt(terms: &Terms, start: usize, ticks: usize) -> Outcome {
    // The ticks at which the alternatives that still can match read the
    // term before, in order.
    let mut ends = vec![start];
    let (mut cut, mut died) = (false, 0);
    for (delay, repetition, holds) in terms {
        let mut next = Vec::new();
        for from in ends {
            for later in delay.min..=delay.max {
                // A tick past the end of the trace, or of the numbers,
                // cannot be read: nor can any later one.
                let Some(first) = from
                    .checked_add(later as usize)
                    .filter(|&first| first < ticks)
                else {
                    cut = true;
                    break;
                };
                // The term is read at `first` and at each tick after it,
                // once per count. The first false read ends every longer
                // count at its tick, and the end of the trace cuts them.
                for count in 1..=repetition.max as usize {
                    let Some(tick) = first.checked_add(count - 1).filter(|&tick| tick < ticks)
                    else {
                        cut = true;
                        break;
                    };
                    if !holds[tick] {
                        died = died.max(tick);
                        break;
                    }
                    if count >= repetition.min as usize {
                        next.push(tick);
                    }
                }
            }
        }
        if next.is_empty() {
            return if cut {
                Outcome::Cut
            } else {
                Outcome::Failed(died)
            };
        }
        next.sort_unstable();
        next.dedup();
        ends = next;
    }
    Outcome::Matched { ends, cut }
}

impl Property {
    /// The verdict on the attempt that starts at each tick of `trace`.
    ///
    /// Delay ranges, repetitions and their combined expansion are checked
    /// first, even for properties built or edited in Rust. Such an error
    /// uses the line of its term's expression. Every name and select is
    /// checked against the nets of the trace, however short it is. The
    /// clock need not be one of them.
    pub fn evaluate(&self, trace: &Trace) -> Result<Vec<Verdict>, SvaError> {
        self.body.validate_terms()?;
        let ticks = trace.ticks;
        // Whether the disable condition is true at each tick.
        let disable: Vec<bool> = match &self.disable {
            Some(expr) => column(expr, trace)?
                .ticks
                .iter()
                .map(|v| truth(v) == Some(true))
                .collect(),
            None => Vec::new(),
        };
        let (antecedent, consequent) = match &self.body {
            Body::Sequence(sequence) => (None, terms(sequence, trace)?),
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => (
                Some((terms(antecedent, trace)?, *overlapping)),
                terms(consequent, trace)?,
            ),
        };
        // At each start, judge exactly the prefix before its next disable.
        // Decisions on that prefix stand. Only unfinished work is aborted.
        let mut end = ticks;
        let mut verdicts = vec![Verdict::Vacuous; ticks];
        for start in (0..ticks).rev() {
            if disable.get(start) == Some(&true) {
                end = start;
                continue;
            }
            let unfinished = if end == ticks {
                Verdict::Pending
            } else {
                Verdict::Vacuous
            };
            verdicts[start] = match &antecedent {
                None => match attempt(&consequent, start, end) {
                    Outcome::Matched { .. } => Verdict::Holds,
                    Outcome::Failed(tick) => Verdict::Fails { tick },
                    Outcome::Cut => unfinished,
                },
                Some((antecedent, overlapping)) => match attempt(antecedent, start, end) {
                    Outcome::Failed(_) => Verdict::Vacuous,
                    Outcome::Cut => unfinished,
                    Outcome::Matched { ends, cut } => {
                        let mut pending = cut;
                        let mut fail = None::<usize>;
                        for matched in ends {
                            let from = matched + usize::from(!*overlapping);
                            match attempt(&consequent, from, end) {
                                Outcome::Failed(tick) => {
                                    fail = Some(fail.map_or(tick, |first| first.min(tick)))
                                }
                                Outcome::Cut => pending = true,
                                Outcome::Matched { .. } => {}
                            }
                        }
                        match fail {
                            Some(tick) => Verdict::Fails { tick },
                            None if pending => unfinished,
                            None => Verdict::Holds,
                        }
                    }
                },
            };
        }
        Ok(verdicts)
    }
}
