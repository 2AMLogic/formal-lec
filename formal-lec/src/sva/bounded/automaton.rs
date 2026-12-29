//! The compilation of a property with an empty match, a goto or a
//! non-consecutive repetition: each sequence attempt is a state machine,
//! stepped once per cycle, with one literal per state saying that some
//! alternative is in it.
//!
//! A state is held only while its literal is not constant false, and each of
//! its numbers, a delay waited or a count reached, is at most the number of
//! cycles stepped. So the work does not grow with the bounds written. In a
//! range without an upper bound, every number from the lower bound on means
//! the same, and they are one state. Each state stepped is charged to the
//! [`Work`] of the property.

use std::collections::BTreeMap;

use super::super::{Body, Property, RepetitionKind, Sequence, Term};
use super::{Compiler, Expr, Work};
use crate::aig::{Aig, Lit};

/// Literals by state number, false ones left out.
type States = BTreeMap<u64, Lit>;

fn add(aig: &mut Aig, states: &mut States, key: u64, lit: Lit) {
    if lit != Lit::ZERO {
        let entry = states.entry(key).or_insert(Lit::ZERO);
        *entry = aig.or(*entry, lit);
    }
}

/// The states of one term in one attempt.
#[derive(Clone, Default)]
struct Slot {
    /// By `w`: the terms before this one ended `w` cycles before the one
    /// being stepped, and its delay may still run.
    waiting: States,
    /// By the count so far: the term is being read.
    reading: States,
}

/// The attempt of one sequence from one cycle.
struct Attempt {
    slots: Vec<Slot>,
    /// Some alternative can still match after the last cycle stepped.
    alive: Lit,
    /// Some alternative has matched by the last cycle stepped.
    done: Lit,
    /// Some alternative matches at the last cycle stepped.
    matching: Lit,
    /// Per cycle from the start: some alternative matches there.
    ends: Vec<Lit>,
}

/// One sequence, with the terms the empty prefix reaches.
#[derive(Clone, Copy)]
struct Machine<'p> {
    terms: &'p [Term],
    /// Whether the whole sequence can match no tick.
    empty: bool,
}

impl<'p> Machine<'p> {
    fn new(sequence: &'p Sequence) -> Self {
        let terms = sequence.terms.as_slice();
        Self {
            terms,
            empty: !terms.is_empty() && sequence.matches().empty,
        }
    }

    /// The attempt before its first cycle is stepped. The empty prefix ends
    /// one cycle before it, and reaches each term after ones that can all
    /// match it: a leading `##0`, and later delays that can be 1.
    fn start(&self) -> Attempt {
        let mut slots = vec![Slot::default(); self.terms.len()];
        for (position, slot) in slots.iter_mut().enumerate() {
            slot.waiting.insert(1, Lit::ONE);
            let term = &self.terms[position];
            // A leading `##d` is `##(d+1)` after the empty prefix.
            let lead = u64::from(position == 0);
            let empty = term.repetition.min == 0
                && u64::from(term.delay.min) + lead <= 1
                && term.delay.most().saturating_add(lead) >= 1;
            if !empty {
                break;
            }
        }
        Attempt {
            slots,
            alive: Lit::ONE,
            done: Lit::ZERO,
            matching: Lit::ZERO,
            ends: Vec::new(),
        }
    }

    /// Steps `attempt` through the cycle `tick`, and gives the literal that
    /// is 1 when its last alternative goes there without a match ever.
    fn step(
        &self,
        compiler: &mut Compiler<'_>,
        work: &mut Work,
        attempt: &mut Attempt,
        tick: i64,
    ) -> Lit {
        // The terms are taken in order, so that a prefix that ends at this
        // cycle can be read on by the next term in it, after `##0`.
        let mut ended = if self.terms.is_empty() && attempt.ends.is_empty() {
            Lit::ONE
        } else {
            Lit::ZERO
        };
        let mut alive = Lit::ZERO;
        for (position, term) in self.terms.iter().enumerate() {
            let lead = u64::from(position == 0);
            let (min, max) = (
                u64::from(term.delay.min) + lead,
                term.delay.most().saturating_add(lead),
            );
            let (least, most) = (u64::from(term.repetition.min), term.repetition.most());
            let slot = &mut attempt.slots[position];
            add(compiler.aig, &mut slot.waiting, 0, ended);
            ended = Lit::ZERO;
            let mut reading = std::mem::take(&mut slot.reading);
            let waiting = std::mem::take(&mut slot.waiting);
            // Past the limit the states are dropped: nothing this property
            // gives from here on is used.
            if !work.charge(waiting.len() + reading.len()) {
                continue;
            }
            for (w, lit) in waiting {
                // A first read `w` cycles after the prefix.
                if most > 0 && (min..=max).contains(&w) {
                    add(compiler.aig, &mut reading, 0, lit);
                }
                // `s ##d empty` ends at the cycle `d - 1` after `s`.
                if least == 0 && (min..=max).contains(&(w + 1)) {
                    ended = compiler.aig.or(ended, lit);
                }
                if most > 0 && w < max || least == 0 && w + 1 < max {
                    let next = match term.delay.max {
                        Some(_) => w + 1,
                        None => (w + 1).min(min),
                    };
                    add(compiler.aig, &mut slot.waiting, next, lit);
                    alive = compiler.aig.or(alive, lit);
                }
            }
            if !reading.is_empty() {
                // An `x` is neither: it is not counted and not waited
                // through.
                let (holds, fails) = compiler.sample_at(&term.expr, tick);
                for (count, lit) in reading {
                    let held = compiler.aig.and(lit, holds);
                    let next = match term.repetition.max {
                        Some(_) => count + 1,
                        None => (count + 1).min(least.max(1)),
                    };
                    // The paths that stay, by their new count, and whether
                    // the term can end here with it.
                    let mut moves = [(next, held), (count, Lit::ZERO)];
                    if term.repetition.kind != RepetitionKind::Consecutive {
                        moves[1].1 = compiler.aig.and(lit, fails);
                    }
                    for (index, (count, lit)) in moves.into_iter().enumerate() {
                        if lit == Lit::ZERO || count > most {
                            continue;
                        }
                        let ends = match term.repetition.kind {
                            RepetitionKind::Consecutive => count >= least.max(1),
                            RepetitionKind::Goto => index == 0 && count >= least,
                            RepetitionKind::NonConsecutive => count >= least,
                        };
                        if ends {
                            ended = compiler.aig.or(ended, lit);
                        }
                        // A non-consecutive one at its largest count still
                        // ends at later false cycles.
                        if count < most || term.repetition.kind == RepetitionKind::NonConsecutive {
                            add(compiler.aig, &mut slot.reading, count, lit);
                            alive = compiler.aig.or(alive, lit);
                        }
                    }
                }
            }
        }
        // `ended` is now the end of the whole sequence.
        let done = compiler.aig.or(attempt.done, ended);
        let gone = compiler.aig.and(attempt.alive, !alive);
        let fails = compiler.aig.and(gone, !done);
        attempt.alive = alive;
        attempt.done = done;
        attempt.matching = ended;
        attempt.ends.push(ended);
        fails
    }
}

/// A property compiled by state machines.
pub(in crate::sva) struct Automata<'p> {
    pub(super) disable: Option<&'p Expr>,
    /// The antecedent and whether its match starts the consequent in the
    /// same cycle.
    antecedent: Option<(Machine<'p>, bool)>,
    /// An empty match of the antecedent starts the consequent at the
    /// attempt's cycle: it can match no tick, under `|=>`.
    empty_starts: bool,
    consequent: Machine<'p>,
    /// The antecedent attempts, by start.
    antecedents: Vec<Attempt>,
    /// The consequent attempts, by their own start. `None` where no match of
    /// the antecedent can start one.
    consequents: Vec<Option<Attempt>>,
    /// Some enabled attempt has matched the antecedent.
    matched: Lit,
    /// Some attempt has been decided while enabled.
    decided: Lit,
    pub(super) work: Work,
}

impl<'p> Automata<'p> {
    pub(super) fn new(property: &'p Property, work: Work) -> Self {
        let mut empty_starts = false;
        let (antecedent, consequent) = match &property.body {
            Body::Composed(_) => unreachable!("compiled by derivatives"),
            Body::Sequence(sequence) => (None, sequence),
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                let machine = Machine::new(antecedent);
                // Taken from the arrow as written, before the timing below.
                empty_starts = machine.empty && !*overlapping;
                // As in the columns, an empty consequent reads no sample.
                let same_cycle = *overlapping || consequent.terms.is_empty();
                (Some((machine, same_cycle)), consequent)
            }
        };
        Self {
            disable: property.disable.as_ref(),
            antecedent,
            empty_starts,
            consequent: Machine::new(consequent),
            antecedents: Vec::new(),
            consequents: Vec::new(),
            matched: Lit::ZERO,
            decided: Lit::ZERO,
            work,
        }
    }

    pub(super) fn has_antecedent(&self) -> bool {
        self.antecedent.is_some()
    }

    /// Steps every attempt through `tick`, the next cycle, and gives the
    /// failures of the consequent attempts there, by their start.
    fn advance(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<(usize, Lit)> {
        let now = usize::try_from(tick).expect("a cycle is not negative");
        debug_assert_eq!(now, self.consequents.len(), "each cycle is stepped once");
        let start = match self.antecedent {
            None => true,
            Some((machine, _)) => {
                self.antecedents.push(machine.start());
                for attempt in &mut self.antecedents {
                    machine.step(compiler, &mut self.work, attempt, tick);
                }
                // Some match starts the consequent here.
                (0..=now).any(|s| self.obliged(s, now) != Lit::ZERO)
            }
        };
        self.consequents
            .push(start.then(|| self.consequent.start()));
        let mut fails = Vec::new();
        for (from, attempt) in self.consequents.iter_mut().enumerate() {
            if let Some(attempt) = attempt {
                let fail = self
                    .consequent
                    .step(compiler, &mut self.work, attempt, tick);
                if fail != Lit::ZERO {
                    fails.push((from, fail));
                }
            }
        }
        fails
    }

    /// Whether a match of the antecedent attempt from `start` starts a
    /// consequent at `from`.
    fn obliged(&self, start: usize, from: usize) -> Lit {
        let (_, same_cycle) = self.antecedent.expect("an implication");
        let ends = &self.antecedents[start].ends;
        if from == start && self.empty_starts {
            return Lit::ONE;
        }
        from.checked_sub(start + usize::from(!same_cycle))
            .map_or(Lit::ZERO, |offset| ends[offset])
    }

    /// Whether the attempt from `start` has every alternative of its
    /// antecedent decided and every consequent it started matched, and
    /// whether it started any.
    fn settled(&self, aig: &mut Aig, start: usize) -> (Lit, Lit) {
        let mut holds = !self.antecedents[start].alive;
        let mut any = Lit::ZERO;
        for (from, consequent) in self.consequents.iter().enumerate().skip(start) {
            let obliged = self.obliged(start, from);
            if obliged == Lit::ZERO {
                continue;
            }
            any = aig.or(any, obliged);
            let done = consequent.as_ref().map_or(Lit::ZERO, |a| a.done);
            let satisfied = aig.or(!obliged, done);
            holds = aig.and(holds, satisfied);
        }
        // A match that ends at the last cycle of a `|=>` antecedent has a
        // consequent that has not started yet.
        if let Some((_, false)) = self.antecedent {
            let last = self.antecedents[start].matching;
            any = aig.or(any, last);
            holds = aig.and(holds, !last);
        }
        (holds, any)
    }

    fn enabled(&self, compiler: &mut Compiler<'_>, lit: Lit, start: usize, tick: i64) -> Lit {
        match self.disable {
            Some(expr) if lit != Lit::ZERO => {
                let free = compiler.not_disabled(expr, start as i64, tick);
                compiler.aig.and(lit, free)
            }
            _ => lit,
        }
    }

    /// The failing attempts due at this cycle, in start order.
    pub(super) fn failures(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<(usize, Lit)> {
        let fails = self.advance(compiler, tick);
        let failures: Vec<(usize, Lit)> = if self.antecedent.is_none() {
            fails
        } else {
            (0..self.antecedents.len())
                .map(|start| {
                    let mut any = Lit::ZERO;
                    for &(from, fail) in &fails {
                        let obliged = self.obliged(start, from);
                        let failure = compiler.aig.and(obliged, fail);
                        any = compiler.aig.or(any, failure);
                    }
                    (start, any)
                })
                .collect()
        };
        let failures = failures
            .into_iter()
            .filter_map(|(start, fails)| {
                let fails = self.enabled(compiler, fails, start, tick);
                (fails != Lit::ZERO).then_some((start, fails))
            })
            .collect();
        self.record_vacuity(compiler, tick);
        failures
    }

    /// Gathers, cycle by cycle, what [`Self::vacuity`] reports.
    fn record_vacuity(&mut self, compiler: &mut Compiler<'_>, tick: i64) {
        let now = self.consequents.len() - 1;
        if self.antecedent.is_some() {
            for start in 0..=now {
                let mut matched = self.antecedents[start].matching;
                if start == now && self.empty_starts {
                    matched = Lit::ONE;
                }
                let matched = self.enabled(compiler, matched, start, tick);
                self.matched = compiler.aig.or(self.matched, matched);
            }
        }
        if self.disable.is_none() {
            return;
        }
        for start in 0..=now {
            let decided = match (self.antecedent, &self.consequents[start]) {
                // A sequence completes on its first match.
                (None, attempt) => attempt.as_ref().map_or(Lit::ZERO, |a| a.done),
                (Some(_), _) => self.settled(compiler.aig, start).0,
            };
            let decided = self.enabled(compiler, decided, start, tick);
            self.decided = compiler.aig.or(self.decided, decided);
        }
    }

    /// At the bound, whether some enabled attempt has matched the
    /// antecedent, and for a property with a disable condition whether some
    /// attempt escapes it: decided while enabled, or enabled at the bound.
    pub(super) fn vacuity(&self, compiler: &mut Compiler<'_>, depth: i64) -> (Lit, Option<Lit>) {
        let free = self.disable.map(|expr| {
            let at_bound = !compiler.holds_at(expr, depth);
            compiler.aig.or(at_bound, self.decided)
        });
        (self.matched, free)
    }

    /// Per start, whether its attempt is still undecided after the last
    /// cycle stepped, `tick`, and enabled through it.
    pub(super) fn pending(&self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<Lit> {
        let open = |aig: &mut Aig, attempt: &Attempt| aig.and(attempt.alive, !attempt.done);
        (0..self.consequents.len())
            .filter_map(|start| {
                let pending = match self.antecedent {
                    None => self.consequents[start]
                        .as_ref()
                        .map_or(Lit::ZERO, |attempt| open(compiler.aig, attempt)),
                    Some((_, same_cycle)) => {
                        let attempt = &self.antecedents[start];
                        let mut any = attempt.alive;
                        // A match that ends now under `|=>` has a consequent
                        // that has not started yet.
                        if !same_cycle {
                            any = compiler.aig.or(any, attempt.matching);
                        }
                        for (from, consequent) in self.consequents.iter().enumerate().skip(start) {
                            let obliged = self.obliged(start, from);
                            let Some(consequent) = consequent else {
                                continue;
                            };
                            if obliged != Lit::ZERO {
                                let waiting = open(compiler.aig, consequent);
                                let waiting = compiler.aig.and(obliged, waiting);
                                any = compiler.aig.or(any, waiting);
                            }
                        }
                        any
                    }
                };
                let pending = self.enabled(compiler, pending, start, tick);
                (pending != Lit::ZERO).then_some(pending)
            })
            .collect()
    }

    /// Per start, whether its attempt has succeeded at this cycle, enabled
    /// through it.
    pub(super) fn hits(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<(usize, Lit)> {
        self.advance(compiler, tick);
        (0..self.consequents.len())
            .filter_map(|start| {
                let hit = if self.antecedent.is_none() {
                    self.consequents[start]
                        .as_ref()
                        .map_or(Lit::ZERO, |attempt| attempt.matching)
                } else {
                    let (holds, any) = self.settled(compiler.aig, start);
                    compiler.aig.and(holds, any)
                };
                let hit = self.enabled(compiler, hit, start, tick);
                (hit != Lit::ZERO).then_some((start, hit))
            })
            .collect()
    }
}
