//! The reference meaning of composed properties on one trace.
//!
//! A sequence that starts at a tick is judged with a horizon: the ticks
//! before it are read, and at each tick from it on every expression may still
//! read either way. Its [`Ends`] are then the ticks after each match that the
//! trace so far allows: those up to the horizon have happened, those past it
//! still can, and an empty set says the attempt has failed. Each operator of
//! 16.9 is a plain operation on these sets.

use std::cell::RefCell;
use std::collections::BTreeMap;

use super::super::ends::{Ends, UNBOUNDED};
use super::super::{
    Delay, PropertyExpr, Repetition, RepetitionKind, Sequence, SequenceExpr, SvaError,
};
use super::{column, truth, Trace};

/// The truth of the expression of each term of a composed property at each
/// tick, by the address of the chain that holds it.
#[derive(Default)]
struct Samples {
    columns: BTreeMap<*const Sequence, Vec<Vec<Option<bool>>>>,
    /// The ends of each operand by start and horizon, so that operands nested
    /// in concatenations are not judged once per way of reaching them.
    ends: RefCell<BTreeMap<(*const SequenceExpr, u64, u64), Ends>>,
}

impl Samples {
    fn add_sequence(&mut self, sequence: &SequenceExpr, trace: &Trace) -> Result<(), SvaError> {
        match sequence {
            SequenceExpr::Chain(chain) => {
                let columns = chain
                    .terms
                    .iter()
                    .map(|term| {
                        let column = column(&term.expr, trace)?;
                        Ok(column.ticks.iter().map(|value| truth(value)).collect())
                    })
                    .collect::<Result<_, SvaError>>()?;
                self.columns.insert(chain, columns);
            }
            SequenceExpr::Concat(parts) => {
                for (_, part) in parts {
                    self.add_sequence(part, trace)?;
                }
            }
            SequenceExpr::And(of) | SequenceExpr::Intersect(of) | SequenceExpr::Or(of) => {
                for part in of {
                    self.add_sequence(part, trace)?;
                }
            }
            SequenceExpr::Throughout(a, b) | SequenceExpr::Within(a, b) => {
                self.add_sequence(a, trace)?;
                self.add_sequence(b, trace)?;
            }
            SequenceExpr::FirstMatch(inner) | SequenceExpr::Repeat(inner, _) => {
                self.add_sequence(inner, trace)?;
            }
        }
        Ok(())
    }

    /// The truth of a condition at a tick that has been read.
    fn condition(&self, condition: &SequenceExpr, tick: u64) -> Option<bool> {
        let SequenceExpr::Chain(chain) = condition else {
            unreachable!("validated: a Boolean")
        };
        self.columns[&(chain as *const Sequence)][0][tick as usize]
    }

    fn add(&mut self, property: &PropertyExpr, trace: &Trace) -> Result<(), SvaError> {
        match property {
            PropertyExpr::Sequence(sequence) => self.add_sequence(sequence, trace)?,
            PropertyExpr::Implication {
                antecedent,
                consequent,
                ..
            }
            | PropertyExpr::FollowedBy {
                antecedent,
                consequent,
                ..
            } => {
                self.add_sequence(antecedent, trace)?;
                self.add(consequent, trace)?;
            }
            PropertyExpr::Not(inner) => self.add(inner, trace)?,
            PropertyExpr::And(of) | PropertyExpr::Or(of) => {
                for part in of {
                    self.add(part, trace)?;
                }
            }
            PropertyExpr::If {
                condition,
                then,
                otherwise,
            } => {
                self.add_sequence(condition, trace)?;
                self.add(then, trace)?;
                if let Some(otherwise) = otherwise {
                    self.add(otherwise, trace)?;
                }
            }
            PropertyExpr::Implies(a, b) | PropertyExpr::Iff(a, b) => {
                self.add(a, trace)?;
                self.add(b, trace)?;
            }
        }
        Ok(())
    }
}

/// The lengths of the matches of `sequence` when its expressions are free to
/// read either way: its ends from tick 0 with nothing read.
pub(in super::super) fn lengths(sequence: &SequenceExpr) -> Ends {
    ends(&Samples::default(), sequence, 0, 0)
}

/// The ticks after the matches of `sequence` from `start`, with the ticks
/// before `horizon` read. An empty match ends at `start`.
fn ends(samples: &Samples, sequence: &SequenceExpr, start: u64, horizon: u64) -> Ends {
    let key = (sequence as *const SequenceExpr, start, horizon);
    if let Some(found) = samples.ends.borrow().get(&key) {
        return found.clone();
    }
    let found = operator_ends(samples, sequence, start, horizon);
    samples.ends.borrow_mut().insert(key, found.clone());
    found
}

fn operator_ends(samples: &Samples, sequence: &SequenceExpr, start: u64, horizon: u64) -> Ends {
    let of = |part: &SequenceExpr| ends(samples, part, start, horizon);
    match sequence {
        SequenceExpr::Chain(chain) => {
            let columns = samples.columns.get(&(chain as *const Sequence));
            let mut all = Ends::one(start);
            for (index, term) in chain.terms.iter().enumerate() {
                // With no tick read, no column is looked at.
                let column = columns.map_or(&[][..], |columns| &columns[index][..]);
                all = joined(&all, term.delay, index == 0, start, horizon, |from, h| {
                    term_ends(column, term.repetition, from, h)
                });
            }
            all
        }
        SequenceExpr::Concat(parts) => {
            let mut all = Ends::one(start);
            for (index, (delay, part)) in parts.iter().enumerate() {
                all = joined(&all, *delay, index == 0, start, horizon, |from, h| {
                    ends(samples, part, from, h)
                });
            }
            all
        }
        SequenceExpr::Or(parts) => Ends::union(parts.iter().map(of)),
        SequenceExpr::Intersect(parts) => parts
            .iter()
            .map(of)
            .reduce(|a, b| a.intersection(&b))
            .unwrap_or_default(),
        // The later of one end of each.
        SequenceExpr::And(parts) => parts
            .iter()
            .map(of)
            .reduce(|a, b| match (a.first(), b.first()) {
                (Some(first_a), Some(first_b)) => {
                    Ends::union([a.at_least(first_b), b.at_least(first_a)])
                }
                _ => Ends::default(),
            })
            .unwrap_or_default(),
        // The ends up to the first tick at which the condition is not true.
        SequenceExpr::Throughout(condition, body) => {
            let held = (start..horizon)
                .find(|&tick| samples.condition(condition, tick) != Some(true))
                .unwrap_or(UNBOUNDED);
            of(body).intersection(&Ends::range(start, held))
        }
        // An end of `outer` no earlier than some end of `inner`, started at
        // this tick or later. A start past the horizon only ends later than
        // one at it.
        SequenceExpr::Within(inner, outer) => {
            let earliest = (start..=horizon.max(start))
                .filter_map(|from| ends(samples, inner, from, horizon).first())
                .min();
            earliest.map_or_else(Ends::default, |earliest| of(outer).at_least(earliest))
        }
        // Once a match has happened, the earliest is the only one; until
        // then any end still possible may turn out to be it. An empty match
        // needs nothing read.
        SequenceExpr::FirstMatch(inner) => {
            let all = of(inner);
            match all.first() {
                Some(first) if first <= horizon || first == start => Ends::one(first),
                _ => all,
            }
        }
        SequenceExpr::Repeat(inner, repetition) => {
            repeated_ends(samples, inner, *repetition, start, horizon)
        }
    }
}

/// The ends of `operand[*min:max]`: those of each count of copies, every copy
/// one tick after the one before (16.9.2). The counts are few, and without an
/// upper bound no copy is empty, so the copies soon start past the horizon,
/// where only their lengths are left to add.
fn repeated_ends(
    samples: &Samples,
    operand: &SequenceExpr,
    repetition: Repetition,
    start: u64,
    horizon: u64,
) -> Ends {
    let min = u64::from(repetition.min);
    let mut all = Ends::one(start);
    let mut found = Vec::new();
    if min == 0 {
        found.push(all.clone());
    }
    for count in 1..=repetition.most() {
        all = joined(&all, Delay::fixed(1), false, start, horizon, |from, h| {
            ends(samples, operand, from, h)
        });
        let Some(first) = all.first() else {
            break;
        };
        if count >= min {
            found.push(all.clone());
            if repetition.max.is_none() && first > horizon {
                let more = ends(samples, operand, 0, 0).repeated(0, UNBOUNDED);
                found.push(all.sum(&more));
                break;
            }
        }
    }
    Ends::union(found)
}

/// The ends of `prefix ##delay operand`, where `operand` gives the ends of
/// the operand from a tick under a horizon. A leading delay counts from the
/// start itself.
fn joined(
    prefix: &Ends,
    delay: Delay,
    leading: bool,
    start: u64,
    horizon: u64,
    operand: impl Fn(u64, u64) -> Ends,
) -> Ends {
    let (min, max) = (u64::from(delay.min), delay.most());
    let open = delay.max.is_none();
    let mut found = Vec::new();
    // An operand that starts at or past the horizon reads nothing: only the
    // lengths of its matches count there, so all the waits of an open range
    // that reach that far are one set.
    let waits = |found: &mut Vec<Ends>, first: u64, from: u64| {
        // `from` is the start of the operand after a wait of 0.
        let last = if open {
            first.max(horizon.saturating_sub(from))
        } else {
            max
        };
        for wait in first..=last {
            found.push(operand(from.saturating_add(wait), horizon));
        }
        if open {
            let past = from.saturating_add(last).saturating_add(1);
            found.push(Ends::range(past, UNBOUNDED).sum(&operand(0, 0)));
        }
    };
    if leading {
        waits(&mut found, min, start);
        return Ends::union(found);
    }
    // A prefix that ends this far out, and all after it, lies past every
    // tick read: only the lengths of the operand count there.
    let far = prefix.at_least(horizon.saturating_add(2));
    if !far.is_empty() {
        let free = operand(0, 0);
        if min == 0 {
            found.push(far.sum(&free.at_least(1)).less(1));
        }
        if max > 0 {
            let most = if open { UNBOUNDED } else { max - 1 };
            let waits = Ends::range(min.max(1) - 1, most);
            found.push(far.sum(&waits).sum(&free));
        }
    }
    // Without an upper bound, the earliest end of the prefix reaches every
    // tick the later ones do.
    let prefixes = if open { 1 } else { usize::MAX };
    for after in prefix.through(horizon.saturating_add(1)).take(prefixes) {
        // `##0` reads the last tick of the prefix again, and both sides have
        // to match at least one tick (16.9.2.1).
        if min == 0 && after > start {
            found.push(operand(after - 1, horizon).at_least(after));
        }
        if max > 0 {
            // The operand starts `wait - 1` ticks after `after`.
            if open {
                waits(&mut found, min.max(1) - 1, after);
            } else {
                for wait in min.max(1)..=max {
                    found.push(operand(after.saturating_add(wait - 1), horizon));
                }
            }
        }
    }
    Ends::union(found)
}

/// The ends of one term from `from`. `holds` is its expression at each tick;
/// an `x` is neither true nor false.
fn term_ends(holds: &[Option<bool>], repetition: Repetition, from: u64, horizon: u64) -> Ends {
    let (min, max) = (u64::from(repetition.min), repetition.most());
    let read = |tick: u64| holds[tick as usize];
    let mut found = Vec::new();
    match repetition.kind {
        RepetitionKind::Consecutive => {
            // The reads that can all be true: unbounded when none of the
            // first `max` ticks read is otherwise.
            let most = (from..horizon.min(from.saturating_add(max)))
                .find(|&tick| read(tick) != Some(true))
                .map_or(UNBOUNDED, |tick| tick - from);
            if min == 0 {
                found.push(Ends::one(from));
            }
            let (low, high) = (min.max(1), max.min(most));
            if low <= high {
                found.push(Ends::range(
                    from.saturating_add(low),
                    from.saturating_add(high),
                ));
            }
        }
        RepetitionKind::Goto | RepetitionKind::NonConsecutive => {
            let goto = repetition.kind == RepetitionKind::Goto;
            let mut count = 0;
            let mut waiting = true;
            for tick in from..horizon {
                match read(tick) {
                    Some(true) => count += 1,
                    Some(false) => {}
                    None => waiting = false,
                }
                if count > max || !waiting {
                    waiting = false;
                    break;
                }
                if count >= min && (!goto || read(tick) == Some(true)) {
                    found.push(Ends::one(tick + 1));
                }
                if goto && count == max {
                    waiting = false;
                    break;
                }
            }
            if waiting {
                let unread = from.max(horizon);
                let needed = min.saturating_sub(count).max(1);
                found.push(Ends::range(unread.saturating_add(needed), UNBOUNDED));
            }
        }
    }
    Ends::union(found)
}

/// What an attempt of a property has decided by a horizon: whether it is
/// true, and the tick that decided it.
type Decision = Option<(bool, u64)>;

/// A consequent, its start and the horizon set by the trace or disable.
type Attempt = (*const PropertyExpr, u64, u64);

struct Judge<'p> {
    samples: Samples,
    property: &'p PropertyExpr,
    consequents: RefCell<BTreeMap<Attempt, (Decision, bool)>>,
}

impl Judge<'_> {
    /// The smallest horizon from `start` through `horizon` at which `done`
    /// holds, which once true stays true, and does at `horizon`.
    fn first_horizon(start: u64, horizon: u64, done: impl Fn(u64) -> bool) -> u64 {
        let (mut low, mut high) = (start.min(horizon), horizon);
        while low < high {
            let middle = low + (high - low) / 2;
            if done(middle) {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        low
    }

    /// Several paths through nested ranges can start the same consequent.
    /// Judge its truth and vacuity once, including when it is still pending.
    fn consequent(&self, property: &PropertyExpr, start: u64, horizon: u64) -> (Decision, bool) {
        if start >= horizon {
            return (None, property.always_nonvacuous());
        }
        let key = (property as *const PropertyExpr, start, horizon);
        if let Some(&found) = self.consequents.borrow().get(&key) {
            return found;
        }
        let found = (
            self.decide(property, start, horizon),
            self.nonvacuous(property, start, horizon),
        );
        self.consequents.borrow_mut().insert(key, found);
        found
    }

    fn decide(&self, property: &PropertyExpr, start: u64, horizon: u64) -> Decision {
        // The last tick read under a horizon.
        let tick = |horizon: u64| horizon.saturating_sub(1).max(start);
        match property {
            PropertyExpr::Sequence(sequence) => {
                let all = ends(&self.samples, sequence, start, horizon);
                match all.first() {
                    // A weak sequence holds at its first match (16.12.2).
                    Some(first) if first <= horizon => Some((true, tick(first))),
                    Some(_) => None,
                    None => {
                        let gone = Self::first_horizon(start, horizon, |h| {
                            ends(&self.samples, sequence, start, h).is_empty()
                        });
                        Some((false, tick(gone)))
                    }
                }
            }
            PropertyExpr::Implication {
                antecedent,
                overlapping,
                consequent,
            } => self.implication(antecedent, *overlapping, start, horizon, |from| {
                self.consequent(consequent, from, horizon).0
            }),
            // `r #-# p` is `not (r |-> not p)` (16.12.9).
            PropertyExpr::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => negated(
                self.implication(antecedent, *overlapping, start, horizon, |from| {
                    negated(self.consequent(consequent, from, horizon).0)
                }),
            ),
            PropertyExpr::Not(inner) => negated(self.decide(inner, start, horizon)),
            PropertyExpr::And(parts) => combine(self.decisions(parts, start, horizon), false),
            PropertyExpr::Or(parts) => combine(self.decisions(parts, start, horizon), true),
            PropertyExpr::If {
                condition,
                then,
                otherwise,
            } => {
                if start >= horizon {
                    return None;
                }
                if self.samples.condition(condition, start) == Some(true) {
                    self.decide(then, start, horizon)
                } else {
                    match otherwise {
                        Some(otherwise) => self.decide(otherwise, start, horizon),
                        None => Some((true, start)),
                    }
                }
            }
            // `p implies q` is `(not p) or q` (16.12.8).
            PropertyExpr::Implies(left, right) => {
                let left = negated(self.decide(left, start, horizon));
                combine(vec![left, self.decide(right, start, horizon)], true)
            }
            PropertyExpr::Iff(left, right) => {
                let (a, at) = self.decide(left, start, horizon)?;
                let (b, bt) = self.decide(right, start, horizon)?;
                Some((a == b, at.max(bt)))
            }
        }
    }

    /// `antecedent |-> consequent` or `|=>`, where `consequent` decides the
    /// consequent started at a tick.
    fn implication(
        &self,
        antecedent: &SequenceExpr,
        overlapping: bool,
        start: u64,
        horizon: u64,
        consequent: impl Fn(u64) -> Decision,
    ) -> Decision {
        // The last tick read under a horizon.
        let tick = |horizon: u64| horizon.saturating_sub(1).max(start);
        let all = ends(&self.samples, antecedent, start, horizon);
        let mut pending = all.last().is_some_and(|last| last > horizon);
        let mut failed: Option<u64> = None;
        let mut held = start;
        for after in all.through(horizon) {
            // An empty match starts nothing under `|->`.
            if overlapping && after == start {
                continue;
            }
            let from = after - u64::from(overlapping);
            match consequent(from) {
                Some((true, at)) => held = held.max(at),
                Some((false, at)) => failed = Some(failed.map_or(at, |f| f.min(at))),
                None => pending = true,
            }
        }
        match failed {
            Some(at) => Some((false, at)),
            None if pending => None,
            None => {
                // When no further match could come.
                let settled = Self::first_horizon(start, horizon, |h| {
                    ends(&self.samples, antecedent, start, h)
                        .last()
                        .is_none_or(|last| last <= h)
                });
                Some((true, held.max(tick(settled))))
            }
        }
    }

    fn decisions(&self, parts: &[PropertyExpr], start: u64, horizon: u64) -> Vec<Decision> {
        parts
            .iter()
            .map(|part| self.decide(part, start, horizon))
            .collect()
    }

    /// Whether the evaluation is nonvacuous (16.14.8): a sequence always is;
    /// an implication or a followed-by when a match of its antecedent has
    /// started a nonvacuous consequent; `not`, `and`, `or` and `iff` when an
    /// operand is; `if` when the branch taken is; and `implies` when its left
    /// side is true and both sides are nonvacuous.
    fn nonvacuous(&self, property: &PropertyExpr, start: u64, horizon: u64) -> bool {
        let of = |part: &PropertyExpr| self.nonvacuous(part, start, horizon);
        match property {
            PropertyExpr::Sequence(_) => true,
            PropertyExpr::Implication {
                antecedent,
                overlapping,
                consequent,
            }
            | PropertyExpr::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => ends(&self.samples, antecedent, start, horizon)
                .through(horizon)
                .filter(|&after| !*overlapping || after > start)
                .any(|after| {
                    let from = after - u64::from(*overlapping);
                    self.consequent(consequent, from, horizon).1
                }),
            PropertyExpr::Not(inner) => of(inner),
            PropertyExpr::And(parts) | PropertyExpr::Or(parts) => parts.iter().any(of),
            PropertyExpr::If {
                condition,
                then,
                otherwise,
            } => {
                if start >= horizon {
                    false
                } else if self.samples.condition(condition, start) == Some(true) {
                    of(then)
                } else {
                    otherwise.as_ref().is_some_and(|otherwise| of(otherwise))
                }
            }
            PropertyExpr::Implies(left, right) => {
                matches!(self.decide(left, start, horizon), Some((true, _)))
                    && of(left)
                    && of(right)
            }
            PropertyExpr::Iff(left, right) => of(left) || of(right),
        }
    }
}

fn negated(decision: Decision) -> Decision {
    decision.map(|(value, at)| (!value, at))
}

/// `or` when `decisive` is true and `and` when it is false: an operand with
/// that value decides at once, and otherwise all have to be decided.
fn combine(decisions: Vec<Decision>, decisive: bool) -> Decision {
    let deciding = decisions
        .iter()
        .filter_map(|&decision| decision.filter(|&(value, _)| value == decisive))
        .map(|(_, at)| at)
        .min();
    if let Some(at) = deciding {
        return Some((decisive, at));
    }
    let all = decisions.into_iter().collect::<Option<Vec<_>>>()?;
    Some((!decisive, all.iter().map(|&(_, at)| at).max()?))
}

/// The judge of one attempt: from its start and the number of ticks it may
/// read.
type Attempts<'p> = Box<dyn Fn(usize, usize) -> Option<(bool, usize, bool)> + 'p>;

/// How the attempts of a composed property are judged on `trace`: given a
/// start and the number of ticks before its disable condition next is true,
/// whether it is true, the tick that decided it, and whether it is
/// nonvacuous.
pub(super) fn judge<'p>(
    property: &'p PropertyExpr,
    trace: &Trace,
) -> Result<Attempts<'p>, SvaError> {
    let mut samples = Samples::default();
    samples.add(property, trace)?;
    let judge = Judge {
        samples,
        property,
        consequents: RefCell::default(),
    };
    Ok(Box::new(move |start: usize, end: usize| {
        let (start, horizon) = (start as u64, end as u64);
        let (value, tick) = judge.decide(judge.property, start, horizon)?;
        let nonvacuous = judge.nonvacuous(judge.property, start, horizon);
        Some((value, tick as usize, nonvacuous))
    }))
}
