//! The trace evaluator. The rules it follows are in the
//! [module documentation](super).

mod composed;

use std::collections::BTreeMap;
use std::fmt;

pub(super) use composed::lengths;

use super::{
    error, BinaryOp, Body, Delay, ErrorKind, Expr, ExprKind, Property, Repetition, RepetitionKind,
    Select, Sequence, SvaError, INT_BITS,
};

/// The verdict on the attempt that starts at one tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The property is true and the attempt is nonvacuous.
    Holds,
    /// The attempt is disabled or true vacuously, including when every
    /// match of an implication starts a vacuous consequent.
    Vacuous,
    /// The property was decided false at `tick`.
    Fails { tick: usize },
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

/// The delay, the repetition and the truth of the expression at each tick,
/// for each term; `None` is `x`, which is neither true nor false.
type Terms = Vec<(Delay, Repetition, Vec<Option<bool>>)>;

fn terms(sequence: &Sequence, trace: &Trace) -> Result<Terms, SvaError> {
    sequence
        .terms
        .iter()
        .map(|term| {
            let column = column(&term.expr, trace)?;
            let holds = column.ticks.iter().map(|v| truth(v));
            Ok((term.delay, term.repetition, holds.collect()))
        })
        .collect()
}

/// How the attempt of a sequence that starts at one tick ends. An
/// alternative is one choice of a delay for each range and of a count for
/// each repetition of the sequence.
enum Outcome {
    /// Some alternatives matched. `ends` holds, in order, the tick after
    /// each match, which for an empty match is the start itself; `cut` says
    /// another alternative lies past the end of the trace.
    Matched { ends: Vec<usize>, cut: bool },
    /// No alternative is left, the last one gone at `tick`.
    Failed(usize),
    /// No alternative matched and one lies past the end of the trace.
    Cut,
}

/// What the alternatives of one term add to those of the terms before it.
#[derive(Default)]
struct Step {
    /// The tick after each prefix that ends with this term.
    next: Vec<usize>,
    /// Some alternative needs a tick past the end of the trace.
    cut: bool,
    /// The last tick at which an alternative was found false.
    died: usize,
}

fn attempt(terms: &Terms, start: usize, ticks: usize) -> Outcome {
    if terms.is_empty() {
        // A sequence without a term matches at its start, reading nothing.
        return Outcome::Matched {
            ends: vec![start + 1],
            cut: false,
        };
    }
    // The tick after each prefix that still can match, in order. The empty
    // prefix is at the start, one tick after its end.
    let mut ends = vec![start];
    let (mut cut, mut died) = (false, 0);
    for (position, (delay, repetition, holds)) in terms.iter().enumerate() {
        let mut step = Step::default();
        // The ticks at which this term can be read for the first time.
        let mut firsts = Vec::new();
        // A leading `##d` is `##(d+1)` after the empty prefix.
        let lead = u64::from(position == 0);
        // Without an upper bound, the earliest end of the prefix reaches
        // every tick the later ones do.
        let prefixes = match delay.max {
            Some(_) => &ends[..],
            None => &ends[..ends.len().min(1)],
        };
        for &after in prefixes {
            for later in u64::from(delay.min) + lead..=delay.most().saturating_add(lead) {
                // `empty ##0 s` does not match (16.9.2.1).
                if later == 0 && after == start {
                    continue;
                }
                // `later` ticks after the end of the prefix. A tick past the
                // end of the trace, or of the numbers, cannot be read: nor
                // can any later one.
                // The sum is taken in `u64`: `usize` may have 32 bits.
                let Some(first) = (after as u64 + later)
                    .checked_sub(1)
                    .and_then(|first| usize::try_from(first).ok())
                    .filter(|&first| first <= ticks)
                else {
                    step.cut = true;
                    break;
                };
                // `s ##d empty` ends at the tick before the one `d` after
                // `s`, and `s ##0 empty` does not match.
                if repetition.min == 0 && later > 0 {
                    step.next.push(first);
                }
                if repetition.max == Some(0) {
                    continue;
                }
                if first == ticks {
                    step.cut = true;
                    break;
                }
                firsts.push(first);
            }
        }
        firsts.sort_unstable();
        firsts.dedup();
        // Only the ticks before the end of the attempt's trace are read.
        let holds = &holds[..ticks];
        match repetition.kind {
            RepetitionKind::Consecutive => consecutive(*repetition, holds, &firsts, &mut step),
            RepetitionKind::Goto | RepetitionKind::NonConsecutive => {
                counting(*repetition, holds, &firsts, &mut step)
            }
        }
        cut |= step.cut;
        died = died.max(step.died);
        if step.next.is_empty() {
            return if cut {
                Outcome::Cut
            } else {
                Outcome::Failed(died)
            };
        }
        step.next.sort_unstable();
        step.next.dedup();
        ends = step.next;
    }
    Outcome::Matched { ends, cut }
}

/// The term is read at each first tick and at each tick after it, once per
/// count. The first false read ends every longer count at its tick, and the
/// end of the trace cuts them.
fn consecutive(repetition: Repetition, holds: &[Option<bool>], firsts: &[usize], step: &mut Step) {
    let most = usize::try_from(repetition.most()).unwrap_or(usize::MAX);
    // The tick at which the last run read without an upper bound ended. A
    // first read before it adds no end, no death and no cut of its own.
    let mut scanned = 0;
    for &first in firsts {
        if repetition.max.is_none() && first < scanned {
            continue;
        }
        for count in 1..=most {
            let Some(tick) = first
                .checked_add(count - 1)
                .filter(|&tick| tick < holds.len())
            else {
                step.cut = true;
                scanned = holds.len();
                break;
            };
            if holds[tick] != Some(true) {
                scanned = tick;
                step.died = step.died.max(tick);
                break;
            }
            if count >= repetition.min as usize {
                step.next.push(tick + 1);
            }
        }
    }
}

/// A goto or non-consecutive repetition waits only through ticks at which
/// its expression is false, so an `x` ends every alternative that reads it.
/// The ticks between two of those are counted on their own.
fn counting(repetition: Repetition, holds: &[Option<bool>], firsts: &[usize], step: &mut Step) {
    let mut rest = firsts;
    let mut from = 0;
    while let Some(&first) = rest.first() {
        // The next `x` at or after the first read left, if there is one.
        from = from.max(first);
        let unknown = holds[from..].iter().position(Option::is_none);
        let end = unknown.map_or(holds.len(), |offset| from + offset);
        let (here, later) = rest.split_at(rest.partition_point(|&first| first < end));
        if !here.is_empty() {
            let known: Vec<bool> = holds[first..end].iter().map(|&v| v == Some(true)).collect();
            let here: Vec<usize> = here.iter().map(|&tick| tick - first).collect();
            let mut part = Step::default();
            let alive = counting_known(repetition, &known, &here, &mut part);
            step.next.extend(part.next.iter().map(|&next| next + first));
            // Only a non-consecutive one dies at a known tick.
            if repetition.kind == RepetitionKind::NonConsecutive && part.died > 0 {
                step.died = step.died.max(part.died + first);
            }
            if alive {
                match unknown {
                    Some(_) => step.died = step.died.max(end),
                    None => step.cut = true,
                }
            }
        }
        // A first read at an `x` dies there.
        let (gone, later) = later.split_at(later.partition_point(|&first| first <= end));
        if !gone.is_empty() {
            step.died = step.died.max(end);
        }
        rest = later;
        from = end + 1;
    }
}

/// A goto or non-consecutive repetition counts the true ticks from each
/// first read, of which `firsts` are in order. In time and memory linear in
/// the ticks but for a logarithm, whatever the counts. Whether some
/// alternative still waits after the last of the ticks.
fn counting_known(
    repetition: Repetition,
    holds: &[bool],
    firsts: &[usize],
    step: &mut Step,
) -> bool {
    let Some(&last) = firsts.last() else {
        return false;
    };
    let goto = repetition.kind == RepetitionKind::Goto;
    let max = usize::try_from(repetition.most()).unwrap_or(usize::MAX);
    let min = repetition.min as usize;
    // The true ticks, and how many lie before each tick.
    let mut trues = Vec::new();
    let mut before = vec![0];
    for (tick, &holds) in holds.iter().enumerate() {
        if holds {
            trues.push(tick);
        }
        before.push(trues.len());
    }
    // A match ends at `tick` when some first read at or before it has from
    // `min` to `max` true ticks from there through `tick`.
    let mut read = 0;
    for tick in firsts[0]..holds.len() {
        while firsts.get(read).is_some_and(|&first| first <= tick) {
            read += 1;
        }
        let seen = before[tick + 1];
        let Some(most) = seen.checked_sub(min) else {
            continue;
        };
        let least = seen.saturating_sub(max);
        let found = firsts[..read].partition_point(|&first| before[first] < least);
        if found < read && before[firsts[found]] <= most && (!goto || holds[tick]) {
            step.next.push(tick + 1);
        }
    }
    // The latest first read has counted the least: it waits longest. A goto
    // repetition is done at its `max`th true tick, a non-consecutive one
    // fails at the true tick after that.
    let counted = trues.len() - before[last];
    let alive = counted < max || !goto && counted == max;
    if !goto {
        for &first in firsts {
            if let Some(&tick) = trues.get(before[first].saturating_add(max)) {
                step.died = step.died.max(tick);
            }
        }
    }
    alive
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
            Body::Composed(property) => {
                let judge = composed::judge(property, trace)?;
                return Ok(attempts(
                    ticks,
                    &disable,
                    |start, end, unfinished| match judge(start, end) {
                        Some((true, _, true)) => Verdict::Holds,
                        Some((true, _, false)) => Verdict::Vacuous,
                        Some((false, tick, _)) => Verdict::Fails { tick },
                        None => unfinished,
                    },
                ));
            }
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
        Ok(attempts(ticks, &disable, |start, end, unfinished| {
            match &antecedent {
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
                        let mut obliged = false;
                        let mut fail = None::<usize>;
                        for after in ends {
                            // An empty match starts nothing under `|->`, and
                            // starts the consequent at `start` under `|=>`.
                            if *overlapping && after == start {
                                continue;
                            }
                            obliged = true;
                            let from = after - usize::from(*overlapping);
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
                            None if obliged => Verdict::Holds,
                            None => Verdict::Vacuous,
                        }
                    }
                },
            }
        }))
    }
}

/// The verdict on the attempt that starts at each of `ticks` ticks. Each is
/// judged by `judge` on exactly the ticks before the next one at which
/// `disable` is true, given the verdict of an attempt those leave undecided.
/// Decisions on that prefix stand. Only unfinished work is aborted.
fn attempts(
    ticks: usize,
    disable: &[bool],
    mut judge: impl FnMut(usize, usize, Verdict) -> Verdict,
) -> Vec<Verdict> {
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
        verdicts[start] = judge(start, end, unfinished);
    }
    verdicts
}
