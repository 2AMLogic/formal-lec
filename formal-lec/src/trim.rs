//! Which lemmas of a proof one of its clauses rests on.
//!
//! After the trimming of clausal proofs of Heule, Hunt and Wetzler,
//! *Trimming while Checking Clausal Proofs* (FMCAD 2013): each lemma follows
//! by unit propagation from the clauses before it, and the clauses that the
//! conflict was reached through are all it needs. [`Trace`] notes them as
//! each lemma is added, so that the part of a long proof behind one clause
//! can be read off without propagating again.
//!
//! Nothing is trusted on the word of this module: a trimmed proof is checked
//! by [`crate::rup::check`] as any other.

use crate::sat;

/// The clauses of a formula and the lemmas learnt from it, in order.
#[derive(Debug, Default)]
pub(crate) struct Trace {
    clauses: Vec<Vec<sat::Lit>>,
    /// Per clause: the clauses it follows from, and none for one of the
    /// formula.
    uses: Vec<Vec<usize>>,
    /// Per clause: whether it is a lemma.
    lemma: Vec<bool>,
    /// The literals as they are watched: two per clause of two or more.
    watches: Vec<Vec<usize>>,
    /// Per variable: the value it has, and the clause that gave it, or none
    /// for one assumed.
    values: Vec<Option<(bool, Option<usize>)>>,
    trail: Vec<sat::Lit>,
    head: usize,
    /// A clause that no assignment of the facts keeps, once there is one.
    conflict: Option<usize>,
}

fn variable(lit: sat::Lit) -> usize {
    lit.to_dimacs().unsigned_abs() as usize - 1
}

fn slot(lit: sat::Lit) -> usize {
    variable(lit) * 2 + usize::from(lit.to_dimacs() < 0)
}

impl Trace {
    fn value(&self, lit: sat::Lit) -> Option<bool> {
        self.values[variable(lit)].map(|(value, _)| value == (lit.to_dimacs() > 0))
    }

    fn assign(&mut self, lit: sat::Lit, reason: Option<usize>) {
        self.values[variable(lit)] = Some((lit.to_dimacs() > 0, reason));
        self.trail.push(lit);
    }

    /// Takes a clause of the formula.
    pub(crate) fn clause(&mut self, clause: &[sat::Lit]) {
        self.insert(clause, Vec::new(), false);
    }

    /// Takes a lemma that follows by unit propagation from what is held. One
    /// that does not is left out, and a proof that needs it is rejected by
    /// the checker.
    pub(crate) fn lemma(&mut self, lemma: &[sat::Lit]) {
        if let Some(uses) = self.derive(lemma) {
            self.insert(lemma, uses, true);
        }
    }

    fn reserve(&mut self, clause: &[sat::Lit]) {
        let variables = clause.iter().map(|&lit| variable(lit) + 1).max();
        if let Some(variables) = variables.filter(|&count| count > self.values.len()) {
            self.values.resize(variables, None);
            self.watches.resize(variables * 2, Vec::new());
        }
    }

    fn insert(&mut self, clause: &[sat::Lit], uses: Vec<usize>, lemma: bool) {
        self.reserve(clause);
        let id = self.clauses.len();
        let mut clause = clause.to_vec();
        // Watch two literals that are not false, where there are two.
        let mut open = 0;
        for position in 0..clause.len() {
            if open < 2 && self.value(clause[position]) != Some(false) {
                clause.swap(open, position);
                open += 1;
            }
        }
        if clause.len() > 1 {
            self.watches[slot(clause[0])].push(id);
            self.watches[slot(clause[1])].push(id);
        }
        let unit = match (open, clause.first()) {
            (0, _) => {
                self.conflict.get_or_insert(id);
                None
            }
            (1, Some(&first)) if self.value(first).is_none() => Some(first),
            _ => None,
        };
        self.clauses.push(clause);
        self.uses.push(uses);
        self.lemma.push(lemma);
        if let Some(unit) = unit {
            self.assign(unit, Some(id));
            if let Some(conflict) = self.propagate() {
                self.conflict.get_or_insert(conflict);
            }
        }
    }

    /// A clause that unit propagation leaves no literal of, if it comes to
    /// one.
    fn propagate(&mut self) -> Option<usize> {
        while self.head < self.trail.len() {
            let falsified = !self.trail[self.head];
            self.head += 1;
            let key = slot(falsified);
            let mut position = 0;
            while position < self.watches[key].len() {
                let id = self.watches[key][position];
                if self.clauses[id][0] == falsified {
                    self.clauses[id].swap(0, 1);
                }
                let other = self.clauses[id][0];
                if self.value(other) == Some(true) {
                    position += 1;
                    continue;
                }
                let replacement = self.clauses[id][2..]
                    .iter()
                    .position(|&lit| self.value(lit) != Some(false));
                if let Some(offset) = replacement {
                    self.clauses[id].swap(1, offset + 2);
                    self.watches[key].swap_remove(position);
                    let watched = slot(self.clauses[id][1]);
                    self.watches[watched].push(id);
                    continue;
                }
                if self.value(other) == Some(false) {
                    return Some(id);
                }
                self.assign(other, Some(id));
                position += 1;
            }
        }
        None
    }

    /// The clauses that make `lemma` follow, or `None` when it does not.
    fn derive(&mut self, lemma: &[sat::Lit]) -> Option<Vec<usize>> {
        self.reserve(lemma);
        if let Some(conflict) = self.conflict {
            return Some(self.reasons(conflict, None));
        }
        let root = self.trail.len();
        let mut found = None;
        for &lit in lemma {
            match self.value(lit) {
                // The clauses that made it true contradict its negation.
                Some(true) => {
                    let reason = self.values[variable(lit)].and_then(|(_, reason)| reason);
                    found = Some(match reason {
                        Some(reason) => self.reasons(reason, Some(variable(lit))),
                        // It contradicts an earlier literal of the lemma.
                        None => Vec::new(),
                    });
                    break;
                }
                Some(false) => {}
                None => self.assign(!lit, None),
            }
        }
        if found.is_none() {
            found = self
                .propagate()
                .map(|conflict| self.reasons(conflict, None));
        }
        for lit in self.trail.drain(root..) {
            self.values[variable(lit)] = None;
        }
        self.head = root;
        found
    }

    /// `start` and the clauses that gave the values its literals have, but
    /// for that of `implied`, and so on back.
    fn reasons(&self, start: usize, implied: Option<usize>) -> Vec<usize> {
        let mut seen = vec![false; self.values.len()];
        if let Some(implied) = implied {
            seen[implied] = true;
        }
        let mut found = vec![start];
        let mut next = 0;
        while next < found.len() {
            for &lit in &self.clauses[found[next]] {
                let var = variable(lit);
                if !std::mem::replace(&mut seen[var], true) {
                    if let Some((_, Some(reason))) = self.values[var] {
                        found.push(reason);
                    }
                }
            }
            next += 1;
        }
        found
    }

    /// The lemmas that `clause` follows through, in the order they were
    /// taken, and none when it does not follow from what is held.
    pub(crate) fn cone(&mut self, clause: &[sat::Lit]) -> Vec<&[sat::Lit]> {
        let mut pending = self.derive(clause).unwrap_or_default();
        let mut needed = vec![false; self.clauses.len()];
        while let Some(id) = pending.pop() {
            if !std::mem::replace(&mut needed[id], true) {
                pending.extend_from_slice(&self.uses[id]);
            }
        }
        needed
            .iter()
            .enumerate()
            .filter(|&(id, &needed)| needed && self.lemma[id])
            .map(|(id, _)| self.clauses[id].as_slice())
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sat::Lit;

    fn lits(clause: &[i32]) -> Vec<Lit> {
        clause
            .iter()
            .map(|&lit| Lit::from_dimacs(lit).unwrap())
            .collect()
    }

    #[test]
    fn a_cone_holds_the_lemmas_a_clause_rests_on_and_no_other() {
        let mut trace = Trace::default();
        for clause in [[-1, 2], [-2, 3], [-4, 5], [-5, 6]] {
            trace.clause(&lits(&clause));
        }
        let (first, other) = (lits(&[-1, 3]), lits(&[-4, 6]));
        trace.lemma(&first);
        trace.lemma(&other);
        // It follows from nothing held, so it is left out.
        trace.lemma(&lits(&[1, 4]));
        // Watching reorders the literals of a clause.
        for lemma in [first, other] {
            let cone = trace.cone(&lemma);
            assert_eq!(cone.len(), 1);
            assert!(cone[0].len() == 2 && lemma.iter().all(|lit| cone[0].contains(lit)));
        }
        assert!(trace.cone(&lits(&[1, 4])).is_empty());
    }
}
