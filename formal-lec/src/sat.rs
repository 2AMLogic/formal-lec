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

/// A syntax or consistency error in a DIMACS formula.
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
            for lit in clause {
                write!(out, "{} ", lit.to_dimacs())?;
            }
            writeln!(out, "0")?;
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
        self.0[lit.var()] == (lit.0 > 0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SolveResult {
    Sat(Model),
    Unsat,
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
        }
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
    pub fn solve_with_sink(
        &mut self,
        assumptions: &[Lit],
        mut sink: impl FnMut(&[Lit]),
    ) -> SolveResult {
        for lit in assumptions {
            self.ensure_vars(lit.var() + 1);
        }
        let mut restarts = Restarts::default();
        let result = loop {
            if self.inconsistent {
                sink(&[]);
                break SolveResult::Unsat;
            }
            if let Some(conflict) = self.propagate() {
                if self.limits.is_empty() {
                    self.inconsistent = true;
                    continue;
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
                    break SolveResult::Unsat;
                }
                self.limits.push(self.trail.len());
                if value.is_none() {
                    self.enqueue(lit, None);
                }
            } else if let Some(&(_, Reverse(index))) = self.unassigned.last() {
                let lit = Lit::positive(index);
                let decision = if self.vars[index].phase { lit } else { !lit };
                self.limits.push(self.trail.len());
                self.enqueue(decision, None);
            } else {
                let values = self.vars.iter().map(|v| v.value.unwrap()).collect();
                break SolveResult::Sat(Model(values));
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

    fn check(cnf: &Cnf, assumptions: &[Lit], result: SolveResult, expect_sat: bool) {
        match result {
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
                assert!(!expect_sat, "lost model for {cnf:?} under {assumptions:?}")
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
        check(&cnf, &[], Solver::from(&round_trip(&cnf)).solve(), true);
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
            check(&cnf, &[], Solver::from(&round_trip(&cnf)).solve(), sat);
        }
    }

    #[test]
    fn assumptions_and_new_clauses_are_incremental() {
        // If a is true, the four clauses exclude all valuations of b and c.
        let mut cnf =
            Cnf::parse_dimacs("p cnf 3 4\n-1 2 3 0\n-1 -2 3 0\n-1 2 -3 0\n-1 -2 -3 0").unwrap();
        let mut solver = Solver::from(&cnf);
        let (a, b, c) = (lit(1), lit(2), lit(3));
        for (assumptions, sat) in [
            (vec![!a, b], true),
            (vec![a], false),
            (vec![!b, c], true),
            (vec![b, !b], false),
            (vec![!a, !a, !c], true),
            (vec![], true),
        ] {
            check(
                &cnf,
                &assumptions,
                solver.solve_with_assumptions(&assumptions),
                sat,
            );
        }
        let fresh = solver.new_var();
        assert_eq!(fresh, cnf.new_var());
        for clause in [vec![a, fresh], vec![!fresh, c]] {
            solver.add_clause(&clause);
            cnf.add_clause(&clause);
        }
        check(&cnf, &[!c], solver.solve_with_assumptions(&[!c]), false);
        check(&cnf, &[], solver.solve(), true);
        solver.add_clause(&[!c]);
        cnf.add_clause(&[!c]);
        check(&cnf, &[], solver.solve(), false);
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
                check(&cnf, &[], solver.solve(), pigeons == holes);
            }
        }
    }

    #[test]
    fn proof_hook_distinguishes_a_failed_assumption_from_root_conflict() {
        let mut solver = Solver::new();
        let a = solver.new_var();
        let mut steps = Vec::new();
        let result = solver.solve_with_sink(&[a, !a], |c| steps.push(c.to_vec()));
        check(&Cnf::new(), &[a, !a], result, false);
        assert!(steps.is_empty());
        let cnf = pigeonhole(4, 3);
        let result = Solver::from(&cnf).solve_with_sink(&[], |c| steps.push(c.to_vec()));
        check(&cnf, &[], result, false);
        assert!(steps.len() > 1);
        assert!(steps.last().unwrap().is_empty());
    }

    #[test]
    fn learns_at_first_uip_and_removes_a_redundant_antecedent() {
        // a implies b. Later d implies x, which forces y and !y under a and b.
        // Stop at x (before d), resolve away b and jump past the unused level.
        let cnf = Cnf::parse_dimacs("p cnf 6 4\n-1 2 0\n-3 4 0\n-1 -4 5 0\n-2 -4 -5 0").unwrap();
        let mut solver = Solver::from(&cnf);
        let (a, d, x) = (lit(1), lit(3), lit(4));
        let assumptions = [a, lit(6), d];
        let mut steps = Vec::new();
        let result = solver.solve_with_sink(&assumptions, |c| steps.push(c.to_vec()));
        check(&cnf, &assumptions, result, false);
        assert_eq!(steps, [vec![!x, !a]]);
        check(&cnf, &[d], solver.solve_with_assumptions(&[d]), true);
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
        let mut learned = 0;
        let result = solver.solve_with_sink(&[enable], |c| {
            assert!(!c.is_empty());
            learned += 1;
        });
        check(&cnf, &[enable], result, false);
        assert!(learned > 32, "must cross the first restart budget");
        check(
            &cnf,
            &[!enable],
            solver.solve_with_assumptions(&[!enable]),
            true,
        );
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
                check(
                    &cnf,
                    &assumptions,
                    solver.solve_with_assumptions(&assumptions),
                    sat,
                );
            }
        }
    }
}
