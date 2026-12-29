//! The compilation of a composed property. Each sequence is turned into a
//! small regular expression over ticks, by the definitions of IEEE Std
//! 1800-2017, 16.9, and an attempt is the set of its derivatives (residuals)
//! reached so far, one literal each. The property operators then combine,
//! per start and cycle, a literal for "true by now" and one for "false by
//! now".
//!
//! A residual is kept only while some length of match is left to it, the
//! expressions taken to be free, so that `intersect` operands whose lengths
//! can no longer agree do not keep an attempt alive. Counts are numbers in
//! the residuals, so the work does not grow with the bounds written. Each
//! move of a residual taken or derived is charged to the [`Work`] of the
//! property.
//!
//! This shares no matching code with the trace evaluator, only its sets of
//! numbers.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::super::ends::{Ends, UNBOUNDED};
use super::super::{Delay, Property, PropertyExpr, RepetitionKind, Sequence, SequenceExpr, Term};
use super::{Compiler, Expr, Work};
use crate::aig::Lit;

/// What one tick must read.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Read {
    Any,
    /// The expression with this index is true.
    True(usize),
    /// The expression with this index is false.
    False(usize),
    /// The `first_match` with this number, started at this cycle, has had no
    /// match before the cycle read, or, when the last field is set, through
    /// it.
    Unmatched(usize, i64, bool),
}

type Id = usize;

/// A regular expression over ticks. The operands are earlier nodes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Never,
    Empty,
    Tick(Read),
    /// One after the other.
    Then(Id, Id),
    /// `##0`: the last tick of the first is the first of the second.
    Fuse(Id, Id),
    Either(Id, Id),
    /// Both, over the same ticks.
    Both(Id, Id),
    /// From `min` to `max` in a row, of an expression with no empty match.
    Repeat(Id, u64, u64),
    /// `first_match` with this number, of an expression with no empty match,
    /// before its first cycle.
    First(usize, Id),
    /// Inside `first_match` with this number, started at this cycle, with
    /// this residual of its operand.
    Inside(usize, i64, Id),
}

/// The ticks read, and the residual after them.
type Moves = Rc<[(Vec<Read>, Id)]>;

/// The nodes of the expressions of one property, each held once.
#[derive(Default)]
struct Pool<'p> {
    nodes: Vec<Node>,
    /// The lengths of match of each node.
    lengths: Vec<Ends>,
    ids: BTreeMap<Node, Id>,
    moves: BTreeMap<Id, Moves>,
    exprs: Vec<&'p Expr>,
    /// The operands of the `first_match`es, inner ones before outer ones.
    firsts: Vec<Id>,
    /// The cycle being stepped.
    now: i64,
    work: Work,
}

impl<'p> Pool<'p> {
    fn intern(&mut self, node: Node) -> Id {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let of = |id: Id| &self.lengths[id];
        let lengths = match node {
            Node::Never => Ends::default(),
            Node::Empty => Ends::one(0),
            Node::Tick(_) => Ends::one(1),
            Node::Then(a, b) => of(a).sum(of(b)),
            Node::Fuse(a, b) => of(a).at_least(1).sum(&of(b).at_least(1)).less(1),
            Node::Either(a, b) => Ends::union([of(a).clone(), of(b).clone()]),
            Node::Both(a, b) => of(a).intersection(of(b)),
            Node::First(_, a) | Node::Inside(_, _, a) => of(a).clone(),
            // The operand is one tick, or any number up to one, so the
            // lengths of `n` in a row are those from `n` times the shortest.
            Node::Repeat(a, min, max) => {
                let (short, long) = (of(a).first().unwrap_or(0), of(a).last().unwrap_or(0));
                let most = if long == UNBOUNDED && max > 0 {
                    UNBOUNDED
                } else {
                    long.saturating_mul(max)
                };
                let some = Ends::range(short.saturating_mul(min.max(1)), most);
                if min == 0 {
                    Ends::union([Ends::one(0), some])
                } else {
                    some
                }
            }
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        self.lengths.push(lengths);
        self.ids.insert(node, id);
        id
    }

    /// `node`, or `Never` when it has no match, or `Empty` when that is all.
    fn simplest(&mut self, node: Node) -> Id {
        let id = match node {
            Node::Then(a, b) if self.nodes[a] == Node::Empty => return b,
            Node::Then(a, b) if self.nodes[b] == Node::Empty => return a,
            Node::Either(a, b) if a == b => return a,
            Node::Either(a, b) if self.nodes[a] == Node::Never => return b,
            Node::Either(a, b) if self.nodes[b] == Node::Never => return a,
            node => self.intern(node),
        };
        match (self.lengths[id].first(), self.lengths[id].last()) {
            (None, _) => self.intern(Node::Never),
            (_, Some(0)) => self.intern(Node::Empty),
            _ => id,
        }
    }

    fn then(&mut self, a: Id, b: Id) -> Id {
        self.simplest(Node::Then(a, b))
    }

    fn either(&mut self, a: Id, b: Id) -> Id {
        self.simplest(Node::Either(a, b))
    }

    fn both(&mut self, a: Id, b: Id) -> Id {
        self.simplest(Node::Both(a, b))
    }

    /// From `min` to `max` ticks of anything.
    fn ticks(&mut self, read: Read, min: u64, max: u64) -> Id {
        let tick = self.intern(Node::Tick(read));
        self.simplest(Node::Repeat(tick, min, max))
    }

    /// `prefix ##delay next` (16.9.2.1). Without a prefix, the delay is
    /// counted from the start.
    fn joined(&mut self, prefix: Option<Id>, delay: Delay, next: Id) -> Id {
        let (min, max) = (u64::from(delay.min), delay.most());
        let Some(prefix) = prefix else {
            let wait = self.ticks(Read::Any, min, max);
            return self.then(wait, next);
        };
        let fused = (min == 0).then(|| self.simplest(Node::Fuse(prefix, next)));
        let apart = (max > 0).then(|| {
            let most = if max == UNBOUNDED { max } else { max - 1 };
            let wait = self.ticks(Read::Any, min.max(1) - 1, most);
            let rest = self.then(wait, next);
            self.then(prefix, rest)
        });
        match (fused, apart) {
            (Some(a), Some(b)) => self.either(a, b),
            (a, b) => a.or(b).expect("a delay is 0 or more"),
        }
    }

    fn term(&mut self, term: &'p Term) -> Id {
        let index = self.exprs.len();
        self.exprs.push(&term.expr);
        let (min, max) = (u64::from(term.repetition.min), term.repetition.most());
        if term.repetition.kind == RepetitionKind::Consecutive {
            return self.ticks(Read::True(index), min, max);
        }
        // `b[->n]` is `(!b[*0:$] ##1 b)[*n]`, and `b[=n]` is that with
        // `!b[*0:$]` after it (16.9.2).
        let waits = self.ticks(Read::False(index), 0, UNBOUNDED);
        let hit = self.intern(Node::Tick(Read::True(index)));
        let next = self.then(waits, hit);
        let goto = self.simplest(Node::Repeat(next, min, max));
        if term.repetition.kind == RepetitionKind::Goto {
            goto
        } else {
            self.then(goto, waits)
        }
    }

    /// The index under which the Boolean of a condition is read.
    fn condition(&mut self, condition: &'p SequenceExpr) -> usize {
        let SequenceExpr::Chain(chain) = condition else {
            unreachable!("validated: a Boolean")
        };
        self.exprs.push(&chain.terms[0].expr);
        self.exprs.len() - 1
    }

    fn chain(&mut self, chain: &'p Sequence) -> Id {
        let mut all = None;
        for term in &chain.terms {
            let next = self.term(term);
            all = Some(self.joined(all, term.delay, next));
        }
        all.unwrap_or_else(|| self.intern(Node::Empty))
    }

    fn sequence(&mut self, sequence: &'p SequenceExpr) -> Id {
        match sequence {
            SequenceExpr::Chain(chain) => self.chain(chain),
            SequenceExpr::Concat(parts) => {
                let mut all = None;
                for (delay, part) in parts {
                    let next = self.sequence(part);
                    all = Some(self.joined(all, *delay, next));
                }
                all.expect("validated: an operand")
            }
            SequenceExpr::And(of) => {
                let parts: Vec<Id> = of.iter().map(|part| self.sequence(part)).collect();
                // `a and b` is `((a ##1 1[*0:$]) intersect b) or
                // (a intersect (b ##1 1[*0:$]))` (16.9.5).
                let rest = self.ticks(Read::Any, 0, UNBOUNDED);
                parts
                    .into_iter()
                    .reduce(|a, b| {
                        let (longer_a, longer_b) = (self.then(a, rest), self.then(b, rest));
                        let (a_first, b_first) = (self.both(a, longer_b), self.both(longer_a, b));
                        self.either(a_first, b_first)
                    })
                    .expect("validated: an operand")
            }
            SequenceExpr::Intersect(of) => {
                let parts: Vec<Id> = of.iter().map(|part| self.sequence(part)).collect();
                parts
                    .into_iter()
                    .reduce(|a, b| self.both(a, b))
                    .expect("validated: an operand")
            }
            SequenceExpr::Or(of) => {
                let parts: Vec<Id> = of.iter().map(|part| self.sequence(part)).collect();
                parts
                    .into_iter()
                    .reduce(|a, b| self.either(a, b))
                    .expect("validated: an operand")
            }
            // `b throughout r` is `b[*0:$] intersect r` (16.9.9).
            SequenceExpr::Throughout(condition, body) => {
                let index = self.condition(condition);
                let held = self.ticks(Read::True(index), 0, UNBOUNDED);
                let body = self.sequence(body);
                self.both(held, body)
            }
            // `r within s` is `(1[*0:$] ##1 r ##1 1[*0:$]) intersect s`
            // (16.9.10).
            SequenceExpr::Within(inner, outer) => {
                let inner = self.sequence(inner);
                let outer = self.sequence(outer);
                let any = self.ticks(Read::Any, 0, UNBOUNDED);
                let before = self.then(any, inner);
                let around = self.then(before, any);
                self.both(around, outer)
            }
            SequenceExpr::FirstMatch(inner) => {
                let operand = self.sequence(inner);
                // An empty match is the first, whatever is read.
                if self.lengths[operand].contains(0) {
                    return self.intern(Node::Empty);
                }
                let number = self.firsts.len();
                self.firsts.push(operand);
                self.simplest(Node::First(number, operand))
            }
        }
    }

    /// The derivatives of `id` by one tick.
    fn moves(&mut self, id: Id) -> Moves {
        if let Some(moves) = self.moves.get(&id) {
            return Rc::clone(moves);
        }
        // An operand always has a smaller id. Follow only the operands needed
        // this tick, saving their parents on the heap even for long chains.
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            match self.derive(self.nodes[current]) {
                Ok(moves) => {
                    if !self.work.charge(moves.len()) {
                        // Nothing this property gives from here on is used.
                        return Vec::new().into();
                    }
                    self.moves.insert(current, moves);
                }
                Err(operand) => pending.extend([current, operand]),
            }
        }
        Rc::clone(&self.moves[&id])
    }

    fn operand_moves(&self, id: Id) -> Result<Moves, Id> {
        self.moves.get(&id).cloned().ok_or(id)
    }

    /// Derive one tick using cached operand moves. On a miss, visit that
    /// operand first and retry. Any residuals already interned are reused.
    fn derive(&mut self, node: Node) -> Result<Moves, Id> {
        let mut found: Vec<(Vec<Read>, Id)> = Vec::new();
        match node {
            Node::Never | Node::Empty => {}
            Node::Tick(read) => {
                let reads = if read == Read::Any {
                    Vec::new()
                } else {
                    vec![read]
                };
                let empty = self.intern(Node::Empty);
                found.push((reads, empty));
            }
            Node::Then(a, b) => {
                for (reads, rest) in self.operand_moves(a)?.iter() {
                    found.push((reads.clone(), self.then(*rest, b)));
                }
                if self.lengths[a].contains(0) {
                    found.extend(self.operand_moves(b)?.iter().cloned());
                }
            }
            Node::Fuse(a, b) => {
                let (left, right) = (self.operand_moves(a)?, self.operand_moves(b));
                // Refused before the product is built, not after.
                let pairs = right
                    .map_or(0, |right| right.len())
                    .saturating_mul(left.len());
                if !self.work.charge(pairs) {
                    return Ok(Vec::new().into());
                }
                for (reads, rest) in left.iter() {
                    found.push((reads.clone(), self.simplest(Node::Fuse(*rest, b))));
                    // `a` can end with this tick, which `b` reads too.
                    if self.lengths[*rest].contains(0) {
                        for (more, next) in self.operand_moves(b)?.iter() {
                            found.push((union(reads, more), *next));
                        }
                    }
                }
            }
            Node::Either(a, b) => {
                found.extend(self.operand_moves(a)?.iter().cloned());
                found.extend(self.operand_moves(b)?.iter().cloned());
            }
            Node::Both(a, b) => {
                let (left, right) = (self.operand_moves(a)?, self.operand_moves(b)?);
                if !self.work.charge(left.len().saturating_mul(right.len())) {
                    return Ok(Vec::new().into());
                }
                for (reads, x) in left.iter() {
                    for (more, y) in right.iter() {
                        found.push((union(reads, more), self.both(*x, *y)));
                    }
                }
            }
            Node::First(number, a) => {
                let moves = self.operand_moves(a)?;
                self.first_moves(number, self.now, &moves, &mut found);
            }
            Node::Inside(number, start, a) => {
                let moves = self.operand_moves(a)?;
                self.first_moves(number, start, &moves, &mut found);
            }
            Node::Repeat(a, min, max) => {
                if max > 0 {
                    let fewer = |n: u64| {
                        if n == UNBOUNDED {
                            n
                        } else {
                            n.saturating_sub(1)
                        }
                    };
                    let after = self.simplest(Node::Repeat(a, fewer(min), fewer(max)));
                    for (reads, rest) in self.operand_moves(a)?.iter() {
                        found.push((reads.clone(), self.then(*rest, after)));
                    }
                }
            }
        }
        found.retain(|&(_, rest)| self.nodes[rest] != Node::Never);
        found.sort();
        found.dedup();
        Ok(found.into())
    }

    /// The moves of a `first_match` from those of its operand: a match ends
    /// it, so it goes on only where there has been none.
    fn first_moves(
        &mut self,
        number: usize,
        start: i64,
        operand: &[(Vec<Read>, Id)],
        found: &mut Vec<(Vec<Read>, Id)>,
    ) {
        for (reads, rest) in operand {
            let matches = self.lengths[*rest].contains(0);
            let next = if matches {
                self.intern(Node::Empty)
            } else {
                self.simplest(Node::Inside(number, start, *rest))
            };
            let guard = Read::Unmatched(number, start, !matches);
            found.push((union(reads, &[guard]), next));
        }
    }
}

fn union(a: &[Read], b: &[Read]) -> Vec<Read> {
    let mut all = [a, b].concat();
    all.sort_unstable();
    all.dedup();
    all
}

/// The attempt of one sequence from one cycle.
struct Attempt {
    /// The residuals that can still match, each with the literal that is 1
    /// when some alternative is in it.
    states: BTreeMap<Id, Lit>,
    /// Some alternative has matched by the last cycle stepped.
    done: Lit,
    /// Some alternative matches at the last cycle stepped.
    matching: Lit,
    /// Per cycle from the start: some alternative matches there.
    ends: Vec<Lit>,
    /// Per cycle from the start: some alternative has matched by then.
    done_by: Vec<Lit>,
}

impl Attempt {
    fn step(
        &mut self,
        compiler: &mut Compiler<'_>,
        pool: &mut Pool<'_>,
        firsts: &[Machine],
        tick: i64,
    ) {
        let mut states = BTreeMap::new();
        let mut ended = Lit::ZERO;
        for (id, lit) in std::mem::take(&mut self.states) {
            let moves = pool.moves(id);
            // Past the limit the states are dropped: nothing this property
            // gives from here on is used.
            if !pool.work.charge(moves.len().max(1)) {
                break;
            }
            for (reads, rest) in moves.iter() {
                let mut taken = lit;
                for &read in reads {
                    if taken == Lit::ZERO {
                        break;
                    }
                    let held = match read {
                        Read::Any => Lit::ONE,
                        Read::True(index) => compiler.sample_at(pool.exprs[index], tick).0,
                        Read::False(index) => compiler.sample_at(pool.exprs[index], tick).1,
                        Read::Unmatched(number, start, through) => {
                            let done_by = &firsts[number].attempts[start as usize].done_by;
                            let cycles = (tick - start) as usize + usize::from(through);
                            cycles
                                .checked_sub(1)
                                .map_or(Lit::ONE, |last| !done_by[last])
                        }
                    };
                    taken = compiler.aig.and(taken, held);
                }
                if taken == Lit::ZERO {
                    continue;
                }
                if pool.lengths[*rest].contains(0) {
                    ended = compiler.aig.or(ended, taken);
                }
                if pool.lengths[*rest]
                    .last()
                    .is_some_and(|longest| longest > 0)
                {
                    let entry = states.entry(*rest).or_insert(Lit::ZERO);
                    *entry = compiler.aig.or(*entry, taken);
                }
            }
        }
        self.states = states;
        self.done = compiler.aig.or(self.done, ended);
        self.matching = ended;
        self.ends.push(ended);
        self.done_by.push(self.done);
    }

    fn alive(&self, compiler: &mut Compiler<'_>) -> Lit {
        self.states
            .values()
            .fold(Lit::ZERO, |any, &lit| compiler.aig.or(any, lit))
    }
}

/// One sequence, with its attempts by start.
struct Machine {
    root: Id,
    /// Whether the sequence has an empty match, which reads nothing.
    empty: Lit,
    attempts: Vec<Attempt>,
}

impl Machine {
    fn new(root: Id, pool: &Pool<'_>) -> Self {
        Self {
            root,
            empty: if pool.lengths[root].contains(0) {
                Lit::ONE
            } else {
                Lit::ZERO
            },
            attempts: Vec::new(),
        }
    }

    fn step(
        &mut self,
        compiler: &mut Compiler<'_>,
        pool: &mut Pool<'_>,
        firsts: &[Machine],
        tick: i64,
    ) {
        self.attempts.push(Attempt {
            states: BTreeMap::from([(self.root, Lit::ONE)]),
            done: Lit::ZERO,
            matching: Lit::ZERO,
            ends: Vec::new(),
            done_by: Vec::new(),
        });
        for attempt in &mut self.attempts {
            attempt.step(compiler, pool, firsts, tick);
        }
    }
}

/// The property tree over the machines of its sequences.
enum Tree {
    Sequence(Machine),
    Implication {
        antecedent: Machine,
        overlapping: bool,
        consequent: Box<Tree>,
        /// The consequent is nonvacuous whatever it reads.
        always_nonvacuous: bool,
    },
    Not(Box<Tree>),
    And(Vec<Tree>),
    Or(Vec<Tree>),
    If {
        /// The index of the condition among the expressions.
        condition: usize,
        /// Per start, whether the condition is true there.
        taken: Vec<Lit>,
        then: Box<Tree>,
        otherwise: Option<Box<Tree>>,
    },
    Implies(Box<Tree>, Box<Tree>),
    Iff(Box<Tree>, Box<Tree>),
}

/// What an attempt has decided by a cycle.
#[derive(Clone, Copy)]
struct Value {
    true_by: Lit,
    false_by: Lit,
    nonvacuous: Lit,
}

impl Tree {
    fn new<'p>(property: &'p PropertyExpr, pool: &mut Pool<'p>) -> Self {
        let machine = |sequence: &'p SequenceExpr, pool: &mut Pool<'p>| {
            let root = pool.sequence(sequence);
            Machine::new(root, pool)
        };
        match property {
            PropertyExpr::Sequence(sequence) => Self::Sequence(machine(sequence, pool)),
            PropertyExpr::Implication {
                antecedent,
                overlapping,
                consequent,
            } => Self::Implication {
                antecedent: machine(antecedent, pool),
                overlapping: *overlapping,
                always_nonvacuous: consequent.always_nonvacuous(),
                consequent: Box::new(Self::new(consequent, pool)),
            },
            // `r #-# p` is `not (r |-> not p)` (16.12.9).
            PropertyExpr::FollowedBy {
                antecedent,
                overlapping,
                consequent,
            } => Self::Not(Box::new(Self::Implication {
                antecedent: machine(antecedent, pool),
                overlapping: *overlapping,
                always_nonvacuous: consequent.always_nonvacuous(),
                consequent: Box::new(Self::Not(Box::new(Self::new(consequent, pool)))),
            })),
            PropertyExpr::Not(inner) => Self::Not(Box::new(Self::new(inner, pool))),
            PropertyExpr::And(of) => Self::And(of.iter().map(|p| Self::new(p, pool)).collect()),
            PropertyExpr::Or(of) => Self::Or(of.iter().map(|p| Self::new(p, pool)).collect()),
            PropertyExpr::If {
                condition,
                then,
                otherwise,
            } => Self::If {
                condition: pool.condition(condition),
                taken: Vec::new(),
                then: Box::new(Self::new(then, pool)),
                otherwise: otherwise
                    .as_ref()
                    .map(|otherwise| Box::new(Self::new(otherwise, pool))),
            },
            PropertyExpr::Implies(a, b) => {
                Self::Implies(Box::new(Self::new(a, pool)), Box::new(Self::new(b, pool)))
            }
            PropertyExpr::Iff(a, b) => {
                Self::Iff(Box::new(Self::new(a, pool)), Box::new(Self::new(b, pool)))
            }
        }
    }

    fn step(
        &mut self,
        compiler: &mut Compiler<'_>,
        pool: &mut Pool<'_>,
        firsts: &[Machine],
        tick: i64,
    ) {
        match self {
            Self::Sequence(machine) => machine.step(compiler, pool, firsts, tick),
            Self::Implication {
                antecedent,
                consequent,
                ..
            } => {
                antecedent.step(compiler, pool, firsts, tick);
                consequent.step(compiler, pool, firsts, tick);
            }
            Self::Not(inner) => inner.step(compiler, pool, firsts, tick),
            Self::And(of) | Self::Or(of) => {
                for part in of {
                    part.step(compiler, pool, firsts, tick);
                }
            }
            Self::If {
                condition,
                taken,
                then,
                otherwise,
            } => {
                taken.push(compiler.sample_at(pool.exprs[*condition], tick).0);
                then.step(compiler, pool, firsts, tick);
                if let Some(otherwise) = otherwise {
                    otherwise.step(compiler, pool, firsts, tick);
                }
            }
            Self::Implies(a, b) | Self::Iff(a, b) => {
                a.step(compiler, pool, firsts, tick);
                b.step(compiler, pool, firsts, tick);
            }
        }
    }

    /// The value at the last cycle stepped of the attempt from each start.
    fn values(&self, compiler: &mut Compiler<'_>) -> Vec<Value> {
        match self {
            Self::Sequence(machine) => machine
                .attempts
                .iter()
                .map(|attempt| {
                    let alive = attempt.alive(compiler);
                    Value {
                        true_by: attempt.done,
                        false_by: compiler.aig.and(!alive, !attempt.done),
                        nonvacuous: Lit::ONE,
                    }
                })
                .collect(),
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
                always_nonvacuous,
            } => {
                let consequents = consequent.values(compiler);
                antecedent
                    .attempts
                    .iter()
                    .enumerate()
                    .map(|(start, attempt)| {
                        let mut holds = !attempt.alive(compiler);
                        let mut fails = Lit::ZERO;
                        let mut any = Lit::ZERO;
                        for (from, value) in consequents.iter().enumerate().skip(start) {
                            // The match that starts the consequent at `from`
                            // ends there under `|->`, and the cycle before
                            // under `|=>`, where an empty one ends before the
                            // start.
                            let obliged = if *overlapping {
                                attempt.ends[from - start]
                            } else if from == start {
                                antecedent.empty
                            } else {
                                attempt.ends[from - start - 1]
                            };
                            if obliged == Lit::ZERO {
                                continue;
                            }
                            let nonvacuous = compiler.aig.and(obliged, value.nonvacuous);
                            any = compiler.aig.or(any, nonvacuous);
                            let failed = compiler.aig.and(obliged, value.false_by);
                            fails = compiler.aig.or(fails, failed);
                            let satisfied = compiler.aig.or(!obliged, value.true_by);
                            holds = compiler.aig.and(holds, satisfied);
                        }
                        // A match that ends now under `|=>` starts its
                        // consequent in the next cycle.
                        if !*overlapping {
                            if *always_nonvacuous {
                                any = compiler.aig.or(any, attempt.matching);
                            }
                            holds = compiler.aig.and(holds, !attempt.matching);
                        }
                        Value {
                            true_by: compiler.aig.and(holds, !fails),
                            false_by: fails,
                            nonvacuous: any,
                        }
                    })
                    .collect()
            }
            Self::Not(inner) => inner
                .values(compiler)
                .into_iter()
                .map(|value| Value {
                    true_by: value.false_by,
                    false_by: value.true_by,
                    nonvacuous: value.nonvacuous,
                })
                .collect(),
            Self::And(of) | Self::Or(of) => {
                let all = matches!(self, Self::And(_));
                let mut parts = of.iter().map(|part| part.values(compiler));
                let first = parts.next().expect("validated: an operand");
                let rest: Vec<_> = parts.collect();
                let mut values = first;
                for part in rest {
                    for (value, other) in values.iter_mut().zip(part) {
                        let aig = &mut *compiler.aig;
                        value.true_by = if all {
                            aig.and(value.true_by, other.true_by)
                        } else {
                            aig.or(value.true_by, other.true_by)
                        };
                        value.false_by = if all {
                            aig.or(value.false_by, other.false_by)
                        } else {
                            aig.and(value.false_by, other.false_by)
                        };
                        value.nonvacuous = aig.or(value.nonvacuous, other.nonvacuous);
                    }
                }
                values
            }
            Self::If {
                taken,
                then,
                otherwise,
                ..
            } => {
                let thens = then.values(compiler);
                let others = otherwise.as_ref().map(|part| part.values(compiler));
                // Without an `else` the attempt is true and vacuous.
                let absent = Value {
                    true_by: Lit::ONE,
                    false_by: Lit::ZERO,
                    nonvacuous: Lit::ZERO,
                };
                thens
                    .into_iter()
                    .enumerate()
                    .map(|(start, then)| {
                        let other = others.as_ref().map_or(absent, |values| values[start]);
                        let taken = taken[start];
                        let mut choose = |a: Lit, b: Lit| {
                            let a = compiler.aig.and(taken, a);
                            let b = compiler.aig.and(!taken, b);
                            compiler.aig.or(a, b)
                        };
                        Value {
                            true_by: choose(then.true_by, other.true_by),
                            false_by: choose(then.false_by, other.false_by),
                            nonvacuous: choose(then.nonvacuous, other.nonvacuous),
                        }
                    })
                    .collect()
            }
            // `p implies q` is `(not p) or q` (16.12.8), with its own vacuity.
            Self::Implies(a, b) => {
                let (left, right) = (a.values(compiler), b.values(compiler));
                left.into_iter()
                    .zip(right)
                    .map(|(a, b)| {
                        let aig = &mut *compiler.aig;
                        let held = aig.and(a.true_by, a.nonvacuous);
                        Value {
                            true_by: aig.or(a.false_by, b.true_by),
                            false_by: aig.and(a.true_by, b.false_by),
                            nonvacuous: aig.and(held, b.nonvacuous),
                        }
                    })
                    .collect()
            }
            Self::Iff(a, b) => {
                let (left, right) = (a.values(compiler), b.values(compiler));
                left.into_iter()
                    .zip(right)
                    .map(|(a, b)| {
                        let aig = &mut *compiler.aig;
                        let both_true = aig.and(a.true_by, b.true_by);
                        let both_false = aig.and(a.false_by, b.false_by);
                        let left_only = aig.and(a.true_by, b.false_by);
                        let right_only = aig.and(a.false_by, b.true_by);
                        Value {
                            true_by: aig.or(both_true, both_false),
                            false_by: aig.or(left_only, right_only),
                            nonvacuous: aig.or(a.nonvacuous, b.nonvacuous),
                        }
                    })
                    .collect()
            }
        }
    }
}

/// A composed property under compilation.
pub(in crate::sva) struct Composed<'p> {
    disable: Option<&'p Expr>,
    pool: Pool<'p>,
    tree: Tree,
    /// The attempts of the operand of each `first_match`, inner ones first.
    firsts: Vec<Machine>,
    /// Whether the property is nonvacuous only where an antecedent matches.
    antecedent: bool,
    /// Per start, whether its attempt was false by the cycle before.
    failed: Vec<Lit>,
    /// Some enabled attempt has been nonvacuous.
    matched: Lit,
    /// Some attempt has been decided while enabled.
    decided: Lit,
}

impl<'p> Composed<'p> {
    pub(super) fn new(property: &'p Property, body: &'p PropertyExpr, work: Work) -> Self {
        let mut pool = Pool {
            work,
            ..Pool::default()
        };
        let tree = Tree::new(body, &mut pool);
        let firsts = pool
            .firsts
            .iter()
            .map(|&root| Machine::new(root, &pool))
            .collect();
        Self {
            disable: property.disable.as_ref(),
            pool,
            tree,
            firsts,
            antecedent: !body.always_nonvacuous(),
            failed: Vec::new(),
            matched: Lit::ZERO,
            decided: Lit::ZERO,
        }
    }

    pub(super) fn has_antecedent(&self) -> bool {
        self.antecedent
    }

    pub(super) fn exceeded(&self) -> bool {
        self.pool.work.exceeded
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

    fn advance(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<Value> {
        self.pool.now = tick;
        // The moves of a `first_match` name the cycle it starts at.
        if !self.firsts.is_empty() {
            self.pool.moves.clear();
        }
        for number in 0..self.firsts.len() {
            let (inner, rest) = self.firsts.split_at_mut(number);
            rest[0].step(compiler, &mut self.pool, inner, tick);
        }
        self.tree.step(compiler, &mut self.pool, &self.firsts, tick);
        let values = self.tree.values(compiler);
        for (start, value) in values.iter().enumerate() {
            let matched = self.enabled(compiler, value.nonvacuous, start, tick);
            self.matched = compiler.aig.or(self.matched, matched);
            if self.disable.is_some() {
                let decided = compiler.aig.or(value.true_by, value.false_by);
                let decided = self.enabled(compiler, decided, start, tick);
                self.decided = compiler.aig.or(self.decided, decided);
            }
        }
        values
    }

    /// The attempts that first fail at this cycle, in start order.
    pub(super) fn failures(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<(usize, Lit)> {
        let values = self.advance(compiler, tick);
        let mut failures = Vec::new();
        for (start, value) in values.into_iter().enumerate() {
            let before = self.failed.get(start).copied().unwrap_or(Lit::ZERO);
            let now = compiler.aig.and(value.false_by, !before);
            match self.failed.get_mut(start) {
                Some(failed) => *failed = value.false_by,
                None => self.failed.push(value.false_by),
            }
            let now = self.enabled(compiler, now, start, tick);
            if now != Lit::ZERO {
                failures.push((start, now));
            }
        }
        failures
    }

    /// Per start, whether its attempt is still undecided after the last
    /// cycle stepped, `tick`, and enabled through it.
    pub(super) fn pending(&self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<Lit> {
        let mut pending = Vec::new();
        for (start, value) in self.tree.values(compiler).into_iter().enumerate() {
            let open = compiler.aig.and(!value.true_by, !value.false_by);
            let open = self.enabled(compiler, open, start, tick);
            if open != Lit::ZERO {
                pending.push(open);
            }
        }
        pending
    }

    /// Per start, whether its attempt has held by this cycle, nonvacuously
    /// and enabled through it.
    pub(super) fn hits(&mut self, compiler: &mut Compiler<'_>, tick: i64) -> Vec<(usize, Lit)> {
        let values = self.advance(compiler, tick);
        let mut hits = Vec::new();
        for (start, value) in values.into_iter().enumerate() {
            let hit = compiler.aig.and(value.true_by, value.nonvacuous);
            let hit = self.enabled(compiler, hit, start, tick);
            if hit != Lit::ZERO {
                hits.push((start, hit));
            }
        }
        hits
    }

    pub(super) fn vacuity(&self, compiler: &mut Compiler<'_>, depth: i64) -> (Lit, Option<Lit>) {
        let free = self.disable.map(|expr| {
            let at_bound = !compiler.holds_at(expr, depth);
            compiler.aig.or(at_bound, self.decided)
        });
        (self.matched, free)
    }
}
