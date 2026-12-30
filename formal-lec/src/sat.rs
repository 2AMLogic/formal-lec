//! Incremental conflict-driven clause learning for propositional CNF.
//!
//! A clean-room implementation based on Marques-Silva and Sakallah, *GRASP*
//! (1999), Moskewicz et al., *Chaff* (DAC 2001) for watches and VSIDS,
//! and Zhang et al., *Efficient Conflict Driven Learning in a Boolean
//! Satisfiability Solver* (ICCAD 2001) for first-UIP learning. Further
//! references are Sörensson and Biere, *Minimizing Learned Clauses* (2009),
//! Pipatsrisawat and Darwiche, *A Lightweight Component Caching Scheme for
//! Satisfiability Solvers* (2007) for phase saving, and Luby, Sinclair and
//! Zuckerman, *Optimal Speedup of Las Vegas Algorithms* (1993) for restarts.
//!
//! The interchange format follows the DIMACS *Satisfiability Suggested Format*
//! (1993). [`Cnf`] retains the input for serialization or independent model
//! evaluation. [`Solver`] can also be populated directly, clause by clause.
//!
//! [`Proof`] holds the learned clauses in the DRAT format of Wetzler, Heule and
//! Hunt, *DRAT-trim: Efficient Checking and Trimming Using Expressive Clausal
//! Proofs* (SAT 2014). [`crate::rup`] checks one without consulting the solver.
//!
//! ```
//! use formal_lec::sat::{Solver, SolveResult};
//!
//! let mut solver = Solver::new();
//! let a = solver.new_var();
//! let b = solver.new_var();
//! solver.add_clause(&[a, b]);
//! assert_eq!(solver.solve_with_assumptions(&[!a, !b]), SolveResult::Unsat);
//! let SolveResult::Sat(model) = solver.solve_with_assumptions(&[!a]) else {
//!     panic!("b can satisfy the clause");
//! };
//! assert!(model.value(!a) && model.value(b));
//! ```

use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::{fmt, io, ops};

use crate::limit::Budget;

/// A signed, one-based variable number. Use `!lit` to negate a literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Lit(i32);

impl Lit {
    /// Zero terminates a DIMACS clause. Both polarities must fit in an i32.
    pub fn from_dimacs(n: i32) -> Option<Self> {
        (n != 0 && n != i32::MIN).then_some(Self(n))
    }

    pub fn to_dimacs(self) -> i32 {
        self.0
    }

    fn positive(index: usize) -> Self {
        assert!(index < i32::MAX as usize, "exhausted DIMACS variables");
        Self(index as i32 + 1)
    }

    fn var(self) -> usize {
        self.0.unsigned_abs() as usize - 1
    }

    fn watch(self) -> usize {
        2 * self.var() + usize::from(self.0 < 0)
    }
}

impl ops::Not for Lit {
    type Output = Self;

    fn not(self) -> Self {
        Self(-self.0)
    }
}

/// An input formula, including empty clauses, repeated literals and unused variables.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cnf {
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
}

/// A syntax or consistency error in a DIMACS formula or a DRAT proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DimacsError {
    pub line: usize,
    pub message: &'static str,
}

impl fmt::Display for DimacsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DIMACS line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for DimacsError {}

impl Cnf {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn clauses(&self) -> &[Vec<Lit>] {
        &self.clauses
    }

    /// Allocate a fresh variable and return its positive literal.
    pub fn new_var(&mut self) -> Lit {
        let lit = Lit::positive(self.num_vars);
        self.num_vars += 1;
        lit
    }

    /// Append a clause, extending the variable range if necessary.
    pub fn add_clause(&mut self, clause: &[Lit]) {
        for l in clause {
            self.num_vars = self.num_vars.max(l.var() + 1);
        }
        self.clauses.push(clause.to_vec());
    }

    /// Read a single `p cnf` problem. A zero ends a clause even across lines.
    pub fn parse_dimacs(input: &str) -> Result<Self, DimacsError> {
        let mut cnf = Self::new();
        let mut expected = None;
        let mut clause = Vec::new();
        let mut line = 0;
        for raw in input.lines() {
            line += 1;
            let error = |message| DimacsError { line, message };
            let raw = raw.trim();
            if raw.is_empty() || raw.starts_with('c') {
                continue;
            }
            let mut fields = raw.split_ascii_whitespace();
            let Some(count) = expected else {
                if fields.next() != Some("p") || fields.next() != Some("cnf") {
                    return Err(error("expected a p cnf header"));
                }
                let mut number = || fields.next().and_then(|s| s.parse::<usize>().ok());
                cnf.num_vars = number().ok_or_else(|| error("invalid variable count"))?;
                expected = Some(number().ok_or_else(|| error("invalid clause count"))?);
                if cnf.num_vars > i32::MAX as usize || fields.next().is_some() {
                    return Err(error("invalid problem header"));
                }
                continue;
            };
            for token in fields {
                let n = token.parse::<i32>().map_err(|_| error("invalid literal"))?;
                if n == 0 {
                    if cnf.clauses.len() == count {
                        return Err(error("more clauses than declared"));
                    }
                    cnf.clauses.push(std::mem::take(&mut clause));
                } else {
                    let lit = Lit::from_dimacs(n)
                        .filter(|l| l.var() < cnf.num_vars)
                        .ok_or_else(|| error("literal outside declared variable range"))?;
                    clause.push(lit);
                }
            }
        }
        let eof = |message| DimacsError {
            line: line + 1,
            message,
        };
        if !clause.is_empty() {
            return Err(eof("missing clause terminator"));
        }
        if cnf.clauses.len() != expected.ok_or_else(|| eof("missing problem header"))? {
            return Err(eof("fewer clauses than declared"));
        }
        Ok(cnf)
    }

    /// Write canonical DIMACS with one clause per line.
    pub fn write_dimacs(&self, mut out: impl io::Write) -> io::Result<()> {
        writeln!(out, "p cnf {} {}", self.num_vars, self.clauses.len())?;
        for clause in &self.clauses {
            write_clause(&mut out, clause)?;
        }
        Ok(())
    }
}

fn write_clause(out: &mut impl io::Write, clause: &[Lit]) -> io::Result<()> {
    for lit in clause {
        write!(out, "{} ", lit.to_dimacs())?;
    }
    writeln!(out, "0")
}

/// One line of a DRAT proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofStep {
    /// A lemma that follows from the formula and the earlier lemmas.
    Add(Vec<Lit>),
    /// A clause that no later step relies on.
    Delete(Vec<Lit>),
}

/// A clausal proof in DRAT form. A refutation ends with the empty clause.
///
/// Pass [`Proof::add`] as the sink of [`Solver::solve_with_sink`], starting
/// with the solver's first call. Every learned clause then follows by unit
/// propagation from the formula and the lemmas before it, which
/// [`crate::rup::check`] confirms without consulting the solver.
///
/// The lemmas hold for the formula alone, so a verdict that rests on
/// assumptions leaves the proof without the empty clause. To certify one,
/// add the assumptions to the formula as unit clauses and append the empty
/// clause to the proof.
///
/// ```
/// use formal_lec::rup;
/// use formal_lec::sat::{Cnf, Proof, SolveResult, Solver};
///
/// let cnf = Cnf::parse_dimacs("p cnf 2 4\n1 2 0 -1 2 0 1 -2 0 -1 -2 0").unwrap();
/// let mut proof = Proof::new();
/// let result = Solver::from(&cnf).solve_with_sink(&[], |lemma| proof.add(lemma));
/// assert_eq!(result, SolveResult::Unsat);
/// assert_eq!(rup::check(&cnf, &proof), Ok(()));
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    steps: Vec<ProofStep>,
}

impl Proof {
    pub fn new() -> Self {
        Self::default()
    }

    /// All steps in derivation order.
    pub fn steps(&self) -> &[ProofStep] {
        &self.steps
    }

    /// Append a lemma.
    pub fn add(&mut self, clause: &[Lit]) {
        self.steps.push(ProofStep::Add(clause.to_vec()));
    }

    /// Append the deletion of a clause.
    pub fn delete(&mut self, clause: &[Lit]) {
        self.steps.push(ProofStep::Delete(clause.to_vec()));
    }

    /// Read text DRAT. A zero ends a step even across lines, and a leading
    /// `d` makes the step a deletion.
    pub fn parse_drat(input: &str) -> Result<Self, DimacsError> {
        let mut proof = Self::new();
        let mut clause = Vec::new();
        // Whether a step has started, and whether it started with `d`.
        let (mut open, mut delete) = (false, false);
        let mut line = 0;
        for raw in input.lines() {
            line += 1;
            let error = |message| DimacsError { line, message };
            for token in raw.split_ascii_whitespace() {
                if token == "d" {
                    if open {
                        return Err(error("deletion marker inside a step"));
                    }
                    (open, delete) = (true, true);
                    continue;
                }
                let n = token.parse::<i32>().map_err(|_| error("invalid literal"))?;
                if n == 0 {
                    let clause = std::mem::take(&mut clause);
                    proof.steps.push(if delete {
                        ProofStep::Delete(clause)
                    } else {
                        ProofStep::Add(clause)
                    });
                    (open, delete) = (false, false);
                } else {
                    clause.push(Lit::from_dimacs(n).ok_or_else(|| error("invalid literal"))?);
                    open = true;
                }
            }
        }
        if open {
            return Err(DimacsError {
                line: line + 1,
                message: "missing step terminator",
            });
        }
        Ok(proof)
    }

    /// Write text DRAT with one step per line.
    pub fn write_drat(&self, mut out: impl io::Write) -> io::Result<()> {
        for step in &self.steps {
            let clause = match step {
                ProofStep::Add(clause) => clause,
                ProofStep::Delete(clause) => {
                    write!(out, "d ")?;
                    clause
                }
            };
            write_clause(&mut out, clause)?;
        }
        Ok(())
    }
}

/// A total assignment, owned independently of subsequent solver calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model(Vec<bool>);

impl Model {
    /// Variable values in increasing DIMACS order, starting with variable 1.
    pub fn values(&self) -> &[bool] {
        &self.0
    }

    /// Evaluate a literal. Panics if the variable was unknown at solve time.
    pub fn value(&self, lit: Lit) -> bool {
        self.assigned_value(lit)
            .expect("variable was unknown at solve time")
    }

    /// The value of a literal that existed when this model was produced.
    pub(crate) fn assigned_value(&self, lit: Lit) -> Option<bool> {
        self.0.get(lit.var()).map(|&value| value == (lit.0 > 0))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SolveResult {
    Sat(Model),
    Unsat,
}

/// Cumulative search counts recorded on one [`Solver`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Stats {
    /// Clauses falsified during watched-literal unit propagation.
    pub conflicts: u64,
    /// Heuristic branch decisions made outside unit assumptions.
    pub decisions: u64,
    /// Assigned trail literals inspected during propagation.
    pub propagations: u64,
}

#[derive(Default)]
struct Variable {
    value: Option<bool>,
    level: usize,
    reason: Option<usize>,
    phase: bool,
    activity: f64,
    marked: bool,
}

// Activities are finite and nonnegative, so their bit patterns sort in the
// same order. Prefer the smallest variable number on a tie.
type Priority = (u64, Reverse<usize>);

impl Variable {
    fn priority(&self, index: usize) -> Priority {
        (self.activity.to_bits(), Reverse(index))
    }
}

/// An incremental CDCL solver. Clauses are permanent and assumptions last one call.
/// Variable storage is dense up to the largest DIMACS number encountered.
pub struct Solver {
    vars: Vec<Variable>,
    // Only non-unit clauses need watches. Their first two literals are watched.
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>,
    // Between calls, only permanent consequences at level zero remain.
    trail: Vec<Lit>,
    head: usize,
    // Trail offset at which each decision level starts, including assumptions.
    limits: Vec<usize>,
    inconsistent: bool,
    unassigned: BTreeSet<Priority>,
    bump: f64,
    stats: Stats,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl From<&Cnf> for Solver {
    fn from(cnf: &Cnf) -> Self {
        let mut solver = Self::new();
        solver.ensure_vars(cnf.num_vars());
        for clause in cnf.clauses() {
            solver.add_clause(clause);
        }
        solver
    }
}

impl Solver {
    pub fn new() -> Self {
        Self {
            vars: Vec::new(),
            clauses: Vec::new(),
            watches: Vec::new(),
            trail: Vec::new(),
            head: 0,
            limits: Vec::new(),
            inconsistent: false,
            unassigned: BTreeSet::new(),
            bump: 1.0,
            stats: Stats::default(),
        }
    }

    /// Cumulative search statistics recorded on this solver so far.
    pub fn stats(&self) -> Stats {
        self.stats
    }

    /// Allocate a fresh variable and return its positive literal.
    pub fn new_var(&mut self) -> Lit {
        let index = self.vars.len();
        let lit = Lit::positive(index);
        let var = Variable::default();
        self.unassigned.insert(var.priority(index));
        self.vars.push(var);
        self.watches.extend([Vec::new(), Vec::new()]);
        lit
    }

    fn ensure_vars(&mut self, count: usize) {
        while self.vars.len() < count {
            self.new_var();
        }
    }

    fn value(&self, lit: Lit) -> Option<bool> {
        self.vars[lit.var()].value.map(|v| v == (lit.0 > 0))
    }

    /// Add a permanent clause. Fresh DIMACS numbers implicitly allocate variables.
    pub fn add_clause(&mut self, clause: &[Lit]) {
        debug_assert!(self.limits.is_empty());
        let mut lits = clause.to_vec();
        lits.sort_unstable_by_key(|l| l.watch());
        if let Some(last) = lits.last() {
            self.ensure_vars(last.var() + 1);
        }
        lits.dedup();
        // Complementary literals are adjacent. Simplify at level zero so a
        // new clause never starts watching a previously propagated false literal.
        if lits.windows(2).any(|w| w[0] == !w[1])
            || lits.iter().any(|&l| self.value(l) == Some(true))
        {
            return;
        }
        lits.retain(|&l| self.value(l).is_none());
        match lits.as_slice() {
            [] => self.inconsistent = true,
            &[unit] => self.enqueue(unit, None),
            _ => {
                self.attach(lits);
            }
        }
    }

    fn attach(&mut self, clause: Vec<Lit>) -> usize {
        let id = self.clauses.len();
        for lit in &clause[..2] {
            self.watches[lit.watch()].push(id);
        }
        self.clauses.push(clause);
        id
    }

    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) {
        let var = &mut self.vars[lit.var()];
        debug_assert!(var.value.is_none());
        self.unassigned.remove(&var.priority(lit.var()));
        var.value = Some(lit.0 > 0);
        var.phase = lit.0 > 0;
        var.level = self.limits.len();
        var.reason = reason;
        self.trail.push(lit);
    }

    fn backtrack(&mut self, level: usize) {
        if level >= self.limits.len() {
            return;
        }
        for lit in self.trail.drain(self.limits[level]..) {
            let var = &mut self.vars[lit.var()];
            var.value = None;
            var.reason = None;
            self.unassigned.insert(var.priority(lit.var()));
        }
        self.limits.truncate(level);
        self.head = self.head.min(self.trail.len());
    }

    /// Process newly falsified watches. On conflict, untouched entries must
    /// stay on this watch list for future branches and incremental calls.
    fn propagate(&mut self) -> Option<usize> {
        while self.head < self.trail.len() {
            let falsified = !self.trail[self.head];
            self.head += 1;
            self.stats.propagations += 1;
            let key = falsified.watch();
            let mut pos = 0;
            while pos < self.watches[key].len() {
                let id = self.watches[key][pos];
                let c = &mut self.clauses[id];
                if c[0] == falsified {
                    c.swap(0, 1);
                }
                debug_assert_eq!(c[1], falsified);
                let other = c[0];
                if self.value(other) == Some(true) {
                    pos += 1;
                    continue;
                }
                let replacement = self.clauses[id][2..]
                    .iter()
                    .position(|&l| self.value(l) != Some(false));
                if let Some(offset) = replacement {
                    let c = &mut self.clauses[id];
                    c.swap(1, offset + 2);
                    self.watches[key].swap_remove(pos);
                    self.watches[c[1].watch()].push(id);
                    continue;
                }
                if self.value(other) == Some(false) {
                    self.stats.conflicts += 1;
                    return Some(id);
                }
                self.enqueue(other, Some(id));
                pos += 1;
            }
        }
        None
    }

    /// Resolve the conflict backwards along the trail until just one
    /// current-level variable (the first unique implication point) remains.
    fn analyze(&mut self, conflict: usize) -> (Vec<Lit>, usize) {
        let level = self.limits.len();
        let mut trail = self.trail.iter().rev();
        let mut pending = 0;
        let mut lower = Vec::new();
        let mut antecedents = self.clauses[conflict].as_slice();
        let uip = loop {
            for &lit in antecedents {
                let v = &mut self.vars[lit.var()];
                if v.level == 0 || v.marked {
                    continue;
                }
                v.marked = true;
                v.activity += self.bump;
                if v.level == level {
                    pending += 1;
                } else {
                    lower.push(lit);
                }
            }

            let &pivot = trail
                .find(|l| self.vars[l.var()].marked)
                .expect("a conflict must involve the current level");
            let v = &mut self.vars[pivot.var()];
            v.marked = false;
            pending -= 1;
            if pending == 0 {
                break pivot;
            }
            // The implied literal is always the first watch in its reason.
            let reason = &self.clauses[v.reason.expect("only the UIP may be a decision")];
            debug_assert_eq!(reason[0], pivot);
            antecedents = &reason[1..];
        };

        // A lower-level literal is redundant if resolving its reason would
        // introduce only root facts or literals already in the learned clause.
        let mut learned = vec![!uip];
        let mut jump = 0;
        for &lit in &lower {
            let v = &self.vars[lit.var()];
            let redundant = v.reason.is_some_and(|id| {
                self.clauses[id][1..].iter().all(|l| {
                    let parent = &self.vars[l.var()];
                    parent.level == 0 || parent.marked
                })
            });
            if !redundant {
                learned.push(lit);
                if v.level > jump {
                    jump = v.level;
                    // Watch the highest remaining level alongside the UIP.
                    let last = learned.len() - 1;
                    learned.swap(1, last);
                }
            }
        }
        for lit in lower {
            self.vars[lit.var()].marked = false;
        }
        self.decay();
        (learned, jump)
    }

    fn decay(&mut self) {
        // Increasing the next VSIDS increment decays all prior bumps relative
        // to it. Bumped variables are assigned, hence absent from the set.
        self.bump /= 0.95;
        if self.bump > 1e100 {
            self.bump *= 1e-100;
            self.unassigned.clear();
            for (i, v) in self.vars.iter_mut().enumerate() {
                v.activity *= 1e-100;
                if v.value.is_none() {
                    self.unassigned.insert(v.priority(i));
                }
            }
        }
    }

    /// Solve the permanent formula.
    pub fn solve(&mut self) -> SolveResult {
        self.solve_with_assumptions(&[])
    }

    /// Solve under temporary unit assumptions. Learned clauses are consequences
    /// of the permanent formula and remain valid across calls.
    pub fn solve_with_assumptions(&mut self, assumptions: &[Lit]) -> SolveResult {
        self.solve_with_sink(assumptions, |_| {})
    }

    /// Observe learned clauses in derivation order. Use the same sink from the
    /// first call to retain the full history. Only a contradiction at level
    /// zero emits the empty clause. Failed assumptions alone never emit it.
    /// Collect the clauses in a [`Proof`] to obtain a DRAT certificate.
    pub fn solve_with_sink(
        &mut self,
        assumptions: &[Lit],
        sink: impl FnMut(&[Lit]),
    ) -> SolveResult {
        self.search(assumptions, None, None, sink)
            .expect("a search without a budget ends")
    }

    /// Solve as [`Solver::solve_with_sink`] does, drawing on `budget` for
    /// every conflict that is resolved by learning a clause. `None` when the
    /// budget ran out first, here or in an earlier query on it: the query
    /// then has no answer. The solver stays usable.
    pub fn solve_limited(
        &mut self,
        assumptions: &[Lit],
        budget: &Budget,
        sink: impl FnMut(&[Lit]),
    ) -> Option<SolveResult> {
        let result = if budget.exhausted() {
            None
        } else {
            self.search(assumptions, Some(budget), None, sink)
        };
        if result.is_none() {
            budget.stop_query();
        }
        result
    }

    /// [`Solver::solve_limited`] that also gives up after `cap` conflicts of
    /// its own, for a caller that has more to try on a hard query. `None`
    /// then, and when the budget ran out, which alone counts as a stopped
    /// query.
    pub(crate) fn solve_capped(
        &mut self,
        assumptions: &[Lit],
        budget: &Budget,
        cap: u64,
    ) -> Option<SolveResult> {
        let result = if budget.exhausted() {
            None
        } else {
            self.search(assumptions, Some(budget), Some(cap), |_| {})
        };
        if result.is_none() && budget.exhausted() {
            budget.stop_query();
        }
        result
    }

    fn search(
        &mut self,
        assumptions: &[Lit],
        budget: Option<&Budget>,
        mut cap: Option<u64>,
        mut sink: impl FnMut(&[Lit]),
    ) -> Option<SolveResult> {
        for lit in assumptions {
            self.ensure_vars(lit.var() + 1);
        }
        let mut restarts = Restarts::default();
        let result = loop {
            if self.inconsistent {
                sink(&[]);
                break Some(SolveResult::Unsat);
            }
            if let Some(conflict) = self.propagate() {
                if self.limits.is_empty() {
                    self.inconsistent = true;
                    continue;
                }
                if let Some(left) = &mut cap {
                    if *left == 0 {
                        break None;
                    }
                    *left -= 1;
                }
                if budget.is_some_and(|budget| !budget.spend()) {
                    break None;
                }
                let (learned, jump) = self.analyze(conflict);
                sink(&learned);
                let restart = restarts.observe(learned.len());
                self.backtrack(jump);
                let unit = learned[0];
                let reason = (learned.len() > 1).then(|| self.attach(learned));
                self.enqueue(unit, reason);
                if restart {
                    self.backtrack(0);
                }
                continue;
            }

            // Reserve one level per assumption even if it already holds.
            // A backjump or restart then replays precisely the missing suffix.
            if let Some(&lit) = assumptions.get(self.limits.len()) {
                let value = self.value(lit);
                if value == Some(false) {
                    break Some(SolveResult::Unsat);
                }
                self.limits.push(self.trail.len());
                if value.is_none() {
                    self.enqueue(lit, None);
                }
            } else if let Some(&(_, Reverse(index))) = self.unassigned.last() {
                self.stats.decisions += 1;
                let lit = Lit::positive(index);
                let decision = if self.vars[index].phase { lit } else { !lit };
                self.limits.push(self.trail.len());
                self.enqueue(decision, None);
            } else {
                let values = self.vars.iter().map(|v| v.value.unwrap()).collect();
                break Some(SolveResult::Sat(Model(values)));
            }
        };
        self.backtrack(0);
        result
    }
}

/// Use Luby conflict budgets, restarting early if the short moving average
/// of learned clause lengths rises substantially above the long one.
#[derive(Default)]
struct Restarts {
    round: usize,
    conflicts: usize,
    fast: f64,
    slow: f64,
}

impl Restarts {
    fn observe(&mut self, length: usize) -> bool {
        let sample = length as f64;
        if self.slow == 0.0 {
            self.fast = sample;
            self.slow = sample;
        }
        self.fast += (sample - self.fast) / 16.0;
        self.slow += (sample - self.slow) / 256.0;
        self.conflicts += 1;
        if self.conflicts >= 32 * luby(self.round + 1)
            || (self.conflicts >= 16 && self.fast > 1.25 * self.slow)
        {
            self.round += 1;
            self.conflicts = 0;
            true
        } else {
            false
        }
    }
}

// One-based. Each block repeats the preceding block twice, then doubles
// its final term, giving 1, 1, 2, 1, 1, 2, 4, ...
fn luby(mut i: usize) -> usize {
    loop {
        let end = (i + 1).next_power_of_two() - 1;
        if i == end {
            return i.div_ceil(2);
        }
        i -= end / 2;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rup::{self, Rejection};

    fn lit(n: i32) -> Lit {
        Lit::from_dimacs(n).unwrap()
    }

    // Use the input's signed literal numbers, independent of the solver's
    // watch order, simplifications and internal assignment representation.
    fn satisfied(cnf: &Cnf, assumptions: &[Lit], values: &[bool]) -> bool {
        let holds = |l: &Lit| {
            let n = l.to_dimacs();
            values[n.unsigned_abs() as usize - 1] == (n > 0)
        };
        assumptions.iter().all(holds) && cnf.clauses().iter().all(|c| c.iter().any(holds))
    }

    // Solve, then validate the verdict without trusting the solver. A model
    // is evaluated on the input formula. A refutation goes to the independent
    // checker as DRAT text. The solver never blames the formula for failed
    // assumptions, so they join the formula as unit clauses and the empty
    // clause is appended for the checker to derive from them. `proof` must
    // have observed every call on `solver`.
    fn check(
        cnf: &Cnf,
        solver: &mut Solver,
        proof: &mut Proof,
        assumptions: &[Lit],
        expect_sat: bool,
    ) {
        match solver.solve_with_sink(assumptions, |lemma| proof.add(lemma)) {
            SolveResult::Sat(model) => {
                assert!(model.values().len() >= cnf.num_vars());
                assert!(satisfied(cnf, assumptions, model.values()));
                assert!(assumptions.iter().all(|&l| model.value(l)));
                assert!(
                    expect_sat,
                    "unexpected model for {cnf:?} under {assumptions:?}"
                );
            }
            SolveResult::Unsat => {
                assert!(!expect_sat, "lost model for {cnf:?} under {assumptions:?}");
                let (mut cnf, mut proof) = (cnf.clone(), proof.clone());
                for &lit in assumptions {
                    cnf.add_clause(&[lit]);
                }
                if !assumptions.is_empty() {
                    proof.add(&[]);
                }
                let parsed = Proof::parse_drat(&drat(&proof)).unwrap();
                assert_eq!(parsed, proof);
                assert_eq!(rup::check(&cnf, &parsed), Ok(()));
            }
        }
    }

    fn round_trip(cnf: &Cnf) -> Cnf {
        let mut bytes = Vec::new();
        cnf.write_dimacs(&mut bytes).unwrap();
        let parsed = Cnf::parse_dimacs(std::str::from_utf8(&bytes).unwrap()).unwrap();
        assert_eq!(&parsed, cnf);
        parsed
    }

    fn drat(proof: &Proof) -> String {
        let mut bytes = Vec::new();
        proof.write_drat(&mut bytes).unwrap();
        String::from_utf8(bytes).unwrap()
    }

    #[test]
    fn dimacs_preserves_clause_boundaries_and_unused_variables() {
        let cnf =
            Cnf::parse_dimacs("c before\r\n p cnf 5 3\r\n 1 -2\nc between\n3 0 2 2 0\n 4 -4 0\n")
                .unwrap();
        assert_eq!(cnf.num_vars(), 5);
        assert_eq!(
            cnf.clauses(),
            &[
                vec![lit(1), lit(-2), lit(3)],
                vec![lit(2), lit(2)],
                vec![lit(4), lit(-4)]
            ]
        );
        let mut solver = Solver::from(&round_trip(&cnf));
        check(&cnf, &mut solver, &mut Proof::new(), &[], true);
    }

    #[test]
    fn rejects_malformed_dimacs() {
        for input in [
            "",
            "1 0",
            "p sat 1 1\n1 0",
            "p cnf 1",
            "p cnf 1 0 extra",
            "p cnf -1 0",
            "p cnf 1 -1",
            "p cnf 2147483648 0",
            "p cnf 1 0\np cnf 1 0",
            "p cnf 1 1\n2 0",
            "p cnf 1 1\n-2147483648 0",
            "p cnf 1 1\nx 0",
            "p cnf 1 1\n1",
            "p cnf 1 2\n1 0",
            "p cnf 1 0\n0",
        ] {
            assert!(Cnf::parse_dimacs(input).is_err(), "accepted {input:?}");
        }
    }

    #[test]
    fn dimacs_verdicts() {
        for (input, sat) in [
            ("p cnf 0 0", true),
            ("p cnf 0 1\n0", false),
            ("p cnf 2 2\n1 1 0 -1 0", false),
            ("p cnf 3 3\n1 2 3 0 -1 0 -2 0", true),
            ("p cnf 3 4\n1 2 3 0 -1 0 -2 0 -3 0", false),
            ("p cnf 2 4\n1 2 0 -1 2 0 1 -2 0 -1 -2 0", false),
        ] {
            let cnf = Cnf::parse_dimacs(input).unwrap();
            let mut solver = Solver::from(&round_trip(&cnf));
            check(&cnf, &mut solver, &mut Proof::new(), &[], sat);
        }
    }

    #[test]
    fn assumptions_and_new_clauses_are_incremental() {
        // If a is true, the four clauses exclude all valuations of b and c.
        let mut cnf =
            Cnf::parse_dimacs("p cnf 3 4\n-1 2 3 0\n-1 -2 3 0\n-1 2 -3 0\n-1 -2 -3 0").unwrap();
        let mut solver = Solver::from(&cnf);
        let mut proof = Proof::new();
        let (a, b, c) = (lit(1), lit(2), lit(3));
        for (assumptions, sat) in [
            (vec![!a, b], true),
            (vec![a], false),
            (vec![!b, c], true),
            (vec![b, !b], false),
            (vec![!a, !a, !c], true),
            (vec![], true),
        ] {
            check(&cnf, &mut solver, &mut proof, &assumptions, sat);
        }
        let fresh = solver.new_var();
        assert_eq!(fresh, cnf.new_var());
        for clause in [vec![a, fresh], vec![!fresh, c]] {
            solver.add_clause(&clause);
            cnf.add_clause(&clause);
        }
        check(&cnf, &mut solver, &mut proof, &[!c], false);
        check(&cnf, &mut solver, &mut proof, &[], true);
        solver.add_clause(&[!c]);
        cnf.add_clause(&[!c]);
        check(&cnf, &mut solver, &mut proof, &[], false);
    }

    fn pigeonhole(pigeons: usize, holes: usize) -> Cnf {
        let mut cnf = Cnf::new();
        let mut rows: Vec<Vec<Lit>> = Vec::new();
        for _ in 0..pigeons {
            let row: Vec<_> = (0..holes).map(|_| cnf.new_var()).collect();
            cnf.add_clause(&row);
            for previous in &rows {
                for (&x, &y) in row.iter().zip(previous) {
                    cnf.add_clause(&[!x, !y]);
                }
            }
            rows.push(row);
        }
        cnf
    }

    #[test]
    fn pigeonhole_dimacs_benchmarks() {
        for holes in 3..=5 {
            for pigeons in [holes, holes + 1] {
                let cnf = pigeonhole(pigeons, holes);
                let mut solver = Solver::from(&round_trip(&cnf));
                let mut proof = Proof::new();
                check(&cnf, &mut solver, &mut proof, &[], pigeons == holes);
                // Only a refutation may end with the empty clause. Without
                // one, the lemmas of a satisfiable search certify nothing.
                if pigeons == holes {
                    assert_eq!(rup::check(&cnf, &proof), Err(Rejection::NoRefutation));
                } else {
                    assert_eq!(proof.steps().last(), Some(&ProofStep::Add(Vec::new())));
                }
            }
        }
    }

    #[test]
    fn drat_text_keeps_step_order_and_deletions() {
        let mut proof = Proof::new();
        proof.add(&[lit(1), lit(-2)]);
        proof.delete(&[lit(3), lit(3)]);
        proof.add(&[]);
        proof.delete(&[]);
        assert_eq!(drat(&proof), "1 -2 0\nd 3 3 0\n0\nd 0\n");
        assert_eq!(Proof::parse_drat(&drat(&proof)).unwrap(), proof);
        let spread = Proof::parse_drat(" 1\r\n-2 0 d\n3 3 0 0\n\nd 0").unwrap();
        assert_eq!(spread, proof);
        assert_eq!(Proof::parse_drat("").unwrap(), Proof::new());
    }

    #[test]
    fn rejects_malformed_drat() {
        for (input, line) in [
            ("1", 2),
            ("1 0\nd", 3),
            ("1 0\n2 d 3 0", 2),
            ("d d 1 0", 1),
            ("x 0", 1),
            ("1 0\n\n1.5 0", 3),
            ("-2147483648 0", 1),
            ("p cnf 1 1\n1 0", 1),
        ] {
            let error = Proof::parse_drat(input).unwrap_err();
            assert_eq!(error.line, line, "{input:?}: {error}");
        }
    }

    #[test]
    fn corrupted_proofs_are_rejected() {
        let cnf = pigeonhole(5, 4);
        let mut proof = Proof::new();
        check(&cnf, &mut Solver::from(&cnf), &mut proof, &[], false);
        let text = drat(&proof);
        let lines: Vec<_> = text.lines().collect();
        assert!(lines.len() > 2 && lines.last() == Some(&"0"));
        let verdict = |text: &str| rup::check(&cnf, &Proof::parse_drat(text).unwrap());
        assert_eq!(verdict(&text), Ok(()));

        // Cut off before the contradiction.
        let truncated = lines[..lines.len() - 1].join("\n");
        assert_eq!(verdict(&truncated), Err(Rejection::NoRefutation));
        // Claim the contradiction without the lemmas that lead to it.
        assert_eq!(verdict("0"), Err(Rejection::NotImplied { step: 0 }));
        // Replace the first lemma with a fact about an unconstrained variable.
        let forged = format!("{} 0\n{}", cnf.num_vars() + 1, lines[1..].join("\n"));
        assert_eq!(verdict(&forged), Err(Rejection::NotImplied { step: 0 }));
        // Retract a clause that was never there.
        let unknown = format!("d 1 -1 0\n{text}");
        assert_eq!(
            verdict(&unknown),
            Err(Rejection::UnknownDeletion { step: 0 })
        );
        // Without the first pigeon's clause the others fit, so no sound
        // checker can accept any refutation of what is left.
        let dropped = format!("d 1 2 3 4 0\n{text}");
        assert!(matches!(
            verdict(&dropped),
            Err(Rejection::NotImplied { step }) if step > 0
        ));
    }

    #[test]
    fn a_capped_query_gives_up_without_stopping_the_budget() {
        let cnf = pigeonhole(6, 5);
        let budget = Budget::new(None);
        let mut solver = Solver::from(&cnf);
        assert_eq!(solver.solve_capped(&[], &budget, 3), None);
        assert_eq!(budget.conflicts(), 3);
        assert!(!budget.exhausted());
        assert_eq!(budget.stopped_queries(), 0);
        let result = solver.solve_limited(&[], &budget, |_| {});
        assert_eq!(result, Some(SolveResult::Unsat));

        // The budget, when it is the lower of the two, stops the query.
        let budget = Budget::new(Some(2));
        assert_eq!(Solver::from(&cnf).solve_capped(&[], &budget, 3), None);
        assert!(budget.exhausted());
        assert_eq!(budget.stopped_queries(), 1);
    }

    #[test]
    fn a_budget_stops_a_query_without_an_answer_and_is_shared() {
        let cnf = pigeonhole(6, 5);
        let needed = {
            let budget = Budget::new(None);
            let mut solver = Solver::from(&cnf);
            let result = solver.solve_limited(&[], &budget, |_| {});
            assert_eq!(result, Some(SolveResult::Unsat));
            budget.conflicts()
        };
        for limit in [0, 1, needed / 2, needed - 1] {
            let budget = Budget::new(Some(limit));
            let mut solver = Solver::from(&cnf);
            assert_eq!(solver.solve_limited(&[], &budget, |_| {}), None);
            assert!(budget.exhausted());
            assert_eq!(budget.conflicts(), limit);
            // Even a query that needs no conflict is stopped from then on.
            assert_eq!(Solver::new().solve_limited(&[], &budget, |_| {}), None);
            // The stopped solver still decides the formula.
            assert_eq!(solver.solve(), SolveResult::Unsat);
        }
        let budget = Budget::new(Some(needed));
        for (solver, expected) in [
            (&mut Solver::from(&cnf), Some(SolveResult::Unsat)),
            (&mut Solver::from(&cnf), None),
        ] {
            assert_eq!(solver.solve_limited(&[], &budget, |_| {}), expected);
        }
    }

    #[test]
    fn proof_hook_distinguishes_a_failed_assumption_from_root_conflict() {
        let mut solver = Solver::new();
        let a = solver.new_var();
        let mut proof = Proof::new();
        check(&Cnf::new(), &mut solver, &mut proof, &[a, !a], false);
        assert!(proof.steps().is_empty());
        let cnf = pigeonhole(4, 3);
        check(&cnf, &mut Solver::from(&cnf), &mut proof, &[], false);
        assert!(proof.steps().len() > 1);
        assert_eq!(proof.steps().last(), Some(&ProofStep::Add(Vec::new())));
    }

    #[test]
    fn learns_at_first_uip_and_removes_a_redundant_antecedent() {
        // a implies b. Later d implies x, which forces y and !y under a and b.
        // Stop at x (before d), resolve away b and jump past the unused level.
        let cnf = Cnf::parse_dimacs("p cnf 6 4\n-1 2 0\n-3 4 0\n-1 -4 5 0\n-2 -4 -5 0").unwrap();
        let mut solver = Solver::from(&cnf);
        let mut proof = Proof::new();
        let (a, d, x) = (lit(1), lit(3), lit(4));
        check(&cnf, &mut solver, &mut proof, &[a, lit(6), d], false);
        assert_eq!(proof.steps(), [ProofStep::Add(vec![!x, !a])]);
        check(&cnf, &mut solver, &mut proof, &[d], true);
    }

    #[test]
    fn restart_budgets_and_early_trigger() {
        let mut restarts = Restarts::default();
        for factor in [1, 1, 2, 1, 1, 2, 4] {
            for _ in 1..32 * factor {
                assert!(!restarts.observe(1));
            }
            assert!(restarts.observe(1));
        }
        for _ in 0..15 {
            assert!(!restarts.observe(1));
        }
        assert!(restarts.observe(32));
    }

    #[test]
    fn restarts_replay_assumptions_without_making_them_permanent() {
        let mut cnf = pigeonhole(6, 5);
        let enable = cnf.new_var();
        for clause in &mut cnf.clauses {
            clause.push(!enable);
        }
        let mut solver = Solver::from(&cnf);
        let mut proof = Proof::new();
        check(&cnf, &mut solver, &mut proof, &[enable], false);
        let learned = proof.steps();
        assert!(!learned.contains(&ProofStep::Add(Vec::new())));
        assert!(learned.len() > 32, "must cross the first restart budget");
        check(&cnf, &mut solver, &mut proof, &[!enable], true);
    }

    #[test]
    fn incremental_search_agrees_with_truth_tables() {
        let mut seed = 17_u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            seed >> 8
        };
        for _ in 0..100 {
            let mut cnf = Cnf::new();
            let vars: Vec<_> = (0..6).map(|_| cnf.new_var()).collect();
            let mut solver = Solver::from(&cnf);
            let mut proof = Proof::new();
            let mut random_lit = || {
                let l = vars[next() as usize % vars.len()];
                if next() % 2 == 0 {
                    l
                } else {
                    !l
                }
            };
            for round in 0..8 {
                for _ in 0..3 {
                    let clause = [random_lit(), random_lit(), random_lit()];
                    cnf.add_clause(&clause);
                    solver.add_clause(&clause);
                }
                let assumptions: Vec<_> = (0..round % 4).map(|_| random_lit()).collect();
                let sat = (0..64).any(|bits| {
                    let values: [bool; 6] = std::array::from_fn(|i| bits & (1 << i) != 0);
                    satisfied(&cnf, &assumptions, &values)
                });
                check(&cnf, &mut solver, &mut proof, &assumptions, sat);
            }
        }
    }
}
