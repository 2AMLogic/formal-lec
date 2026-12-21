//! Independent checking of clausal refutations by reverse unit propagation.
//!
//! A lemma has the RUP property if falsifying all of its literals lets unit
//! propagation over the clauses so far reach a conflict (Goldberg and Novikov,
//! *Verification of Proofs of Unsatisfiability for CNF Formulas*, DATE 2003;
//! Van Gelder, *Verifying RUP Proofs of Propositional Unsatisfiability*,
//! ISAIM 2008). Such a lemma holds in every model of those clauses, so a
//! chain of them that reaches the empty clause refutes the formula. Proofs
//! arrive in the DRAT format of Wetzler, Heule and Hunt, *DRAT-trim: Efficient
//! Checking and Trimming Using Expressive Clausal Proofs* (SAT 2014).
//!
//! The checker is the trusted half of a certificate and shares nothing with
//! [`crate::sat::Solver`]. It reads signed DIMACS numbers, keeps no watches
//! or decision levels, and propagates from scratch for each lemma.
//!
//! Where it has a choice, the checker rejects. A lemma that is RAT but not
//! RUP fails, since clause learning alone never produces one. Every deletion
//! takes effect, even that of a unit clause, so deleting can only make later
//! lemmas harder to derive. Deleting a clause that is not present is an error.

use std::collections::HashMap;
use std::fmt;

use crate::sat::{Cnf, Lit, Proof, ProofStep};

/// Why a proof is not a refutation. Steps index [`Proof::steps`] from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// The lemma added at this step does not follow by unit propagation.
    NotImplied { step: usize },
    /// The clause deleted at this step is not present.
    UnknownDeletion { step: usize },
    /// Every step holds, but none of them adds the empty clause.
    NoRefutation,
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotImplied { step } => {
                write!(f, "proof step {step}: lemma lacks the RUP property")
            }
            Self::UnknownDeletion { step } => {
                write!(f, "proof step {step}: deleted clause is not present")
            }
            Self::NoRefutation => write!(f, "proof never adds the empty clause"),
        }
    }
}

impl std::error::Error for Rejection {}

/// Accept `proof` only if it refutes `cnf`.
///
/// Steps apply in order. Each added lemma must have the RUP property with
/// respect to the formula, the earlier lemmas and the deletions so far. The
/// first such lemma that is empty completes the refutation, and any steps
/// after it are not read.
pub fn check(cnf: &Cnf, proof: &Proof) -> Result<(), Rejection> {
    let mut clauses = Clauses::default();
    for clause in cnf.clauses() {
        clauses.insert(normalize(clause));
    }
    for (step, entry) in proof.steps().iter().enumerate() {
        match entry {
            ProofStep::Add(lemma) => {
                let lemma = normalize(lemma);
                if !clauses.refutes(&lemma) {
                    return Err(Rejection::NotImplied { step });
                }
                if lemma.is_empty() {
                    return Ok(());
                }
                clauses.insert(lemma);
            }
            ProofStep::Delete(clause) => {
                if !clauses.remove(&normalize(clause)) {
                    return Err(Rejection::UnknownDeletion { step });
                }
            }
        }
    }
    Err(Rejection::NoRefutation)
}

// Signed DIMACS numbers in increasing order, each at most once.
fn normalize(clause: &[Lit]) -> Vec<i32> {
    let mut lits: Vec<_> = clause.iter().map(|lit| lit.to_dimacs()).collect();
    lits.sort_unstable();
    lits.dedup();
    lits
}

// Adjacent slots hold the two polarities of one variable.
fn slot(lit: i32) -> usize {
    2 * (lit.unsigned_abs() as usize - 1) + usize::from(lit < 0)
}

#[derive(Default)]
struct Clauses {
    // A deleted clause keeps its position and is no longer live.
    clauses: Vec<Vec<i32>>,
    live: Vec<bool>,
    // Live copies of each clause, as positions in `clauses`.
    copies: HashMap<Vec<i32>, Vec<usize>>,
    // Clauses of at most one literal. All others stay silent until an
    // assignment falsifies one of their literals.
    short: Vec<usize>,
    // The clauses that contain each literal, by slot.
    occurrences: Vec<Vec<usize>>,
    // The literals that the propagation in progress has made true, by slot.
    assigned: Vec<bool>,
}

impl Clauses {
    fn reserve(&mut self, clause: &[i32]) {
        let slots = clause
            .iter()
            .map(|&lit| slot(lit) | 1)
            .max()
            .map_or(0, |s| s + 1);
        if self.assigned.len() < slots {
            self.assigned.resize(slots, false);
            self.occurrences.resize(slots, Vec::new());
        }
    }

    fn insert(&mut self, clause: Vec<i32>) {
        self.reserve(&clause);
        let id = self.clauses.len();
        if clause.len() <= 1 {
            self.short.push(id);
        }
        for &lit in &clause {
            self.occurrences[slot(lit)].push(id);
        }
        self.copies.entry(clause.clone()).or_default().push(id);
        self.clauses.push(clause);
        self.live.push(true);
    }

    fn remove(&mut self, clause: &[i32]) -> bool {
        let id = self.copies.get_mut(clause).and_then(Vec::pop);
        if let Some(id) = id {
            self.live[id] = false;
        }
        id.is_some()
    }

    /// Make `lit` true. Fails if it is false already.
    fn assign(&mut self, lit: i32, trail: &mut Vec<i32>) -> bool {
        if self.assigned[slot(-lit)] {
            return false;
        }
        if !self.assigned[slot(lit)] {
            self.assigned[slot(lit)] = true;
            trail.push(lit);
        }
        true
    }

    /// Assign the only unassigned literal of a clause whose other literals
    /// are all false. Fails if every literal is false.
    fn propagate(&mut self, id: usize, trail: &mut Vec<i32>) -> bool {
        if !self.live[id] {
            return true;
        }
        let mut open = None;
        for &lit in &self.clauses[id] {
            if self.assigned[slot(lit)] {
                return true;
            }
            if !self.assigned[slot(-lit)] {
                if open.is_some() {
                    return true;
                }
                open = Some(lit);
            }
        }
        open.is_some_and(|lit| self.assign(lit, trail))
    }

    /// The RUP property: whether falsifying `lemma` leads unit propagation
    /// over the live clauses into a conflict.
    fn refutes(&mut self, lemma: &[i32]) -> bool {
        self.reserve(lemma);
        let mut trail = Vec::new();
        let mut consistent = lemma.iter().all(|&lit| self.assign(-lit, &mut trail));
        for position in 0..self.short.len() {
            consistent = consistent && self.propagate(self.short[position], &mut trail);
        }
        // Each assignment can only affect the clauses it falsifies a literal of.
        let mut head = 0;
        while consistent && head < trail.len() {
            let falsified = slot(-trail[head]);
            head += 1;
            for position in 0..self.occurrences[falsified].len() {
                let id = self.occurrences[falsified][position];
                consistent = consistent && self.propagate(id, &mut trail);
            }
        }
        for lit in trail {
            self.assigned[slot(lit)] = false;
        }
        !consistent
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cnf(clauses: &[&[i32]]) -> Cnf {
        let mut cnf = Cnf::new();
        for clause in clauses {
            let lits: Vec<_> = clause
                .iter()
                .map(|&n| Lit::from_dimacs(n).unwrap())
                .collect();
            cnf.add_clause(&lits);
        }
        cnf
    }

    fn verdict(clauses: &[&[i32]], proof: &str) -> Result<(), Rejection> {
        check(&cnf(clauses), &Proof::parse_drat(proof).unwrap())
    }

    // All four clauses over two variables.
    const SQUARE: &[&[i32]] = &[&[1, 2], &[1, -2], &[-1, 2], &[-1, -2]];
    // These entail 1, but falsifying it leaves two literals in every clause.
    const CUBE_FACE: &[&[i32]] = &[&[1, 2, 3], &[1, 2, -3], &[1, -2, 3], &[1, -2, -3]];

    #[test]
    fn a_refutation_needs_each_lemma_to_follow_and_the_empty_clause_to_appear() {
        assert_eq!(verdict(SQUARE, "1 0\n0"), Ok(()));
        assert_eq!(verdict(SQUARE, "-2 0\n0"), Ok(()));
        assert_eq!(verdict(SQUARE, "0"), Err(Rejection::NotImplied { step: 0 }));
        assert_eq!(verdict(SQUARE, "1 0"), Err(Rejection::NoRefutation));
        assert_eq!(verdict(SQUARE, ""), Err(Rejection::NoRefutation));
        // Nothing after the refutation is read.
        assert_eq!(verdict(SQUARE, "1 0\n0\nd 7 0\n5 0"), Ok(()));
        // An inconsistent formula still has to be called out by the proof.
        assert_eq!(verdict(&[&[]], "0"), Ok(()));
        assert_eq!(verdict(&[&[]], ""), Err(Rejection::NoRefutation));
        assert_eq!(verdict(&[&[1], &[-1]], "0"), Ok(()));
    }

    #[test]
    fn propagation_chains_through_implications_and_earlier_lemmas() {
        // 4 fails through 3, 2 and 1 in turn. Then 4 forces both signs of 5.
        let chain: &[&[i32]] = &[&[-1, 2], &[-2, 3], &[-3, 4], &[1, 4], &[-4, 5], &[-4, -5]];
        assert_eq!(verdict(chain, "4 0\n0"), Ok(()));
        assert_eq!(verdict(chain, "0"), Err(Rejection::NotImplied { step: 0 }));

        // An entailed lemma can still need a stepping stone.
        assert_eq!(
            verdict(CUBE_FACE, "1 0"),
            Err(Rejection::NotImplied { step: 0 })
        );
        assert_eq!(
            verdict(CUBE_FACE, "1 2 0\n1 0"),
            Err(Rejection::NoRefutation)
        );
        assert_eq!(
            verdict(CUBE_FACE, "1 2 0\n1 0\n0"),
            Err(Rejection::NotImplied { step: 2 })
        );
        let mut refutable = CUBE_FACE.to_vec();
        refutable.push(&[-1]);
        assert_eq!(verdict(&refutable, "1 2 0\n0"), Ok(()));
        assert_eq!(
            verdict(&refutable, "0"),
            Err(Rejection::NotImplied { step: 0 })
        );
    }

    #[test]
    fn deletions_take_effect_and_must_name_a_present_clause() {
        // Literal order and repeats do not matter when naming a clause.
        assert_eq!(
            verdict(SQUARE, "d 2 1 2 0\n1 0\n0"),
            Err(Rejection::NotImplied { step: 1 })
        );
        assert_eq!(verdict(SQUARE, "1 0\nd 1 2 0\nd -2 1 0\n0"), Ok(()));
        // Even a unit lemma can be retracted.
        assert_eq!(
            verdict(SQUARE, "1 0\nd 1 0\n0"),
            Err(Rejection::NotImplied { step: 2 })
        );
        assert_eq!(
            verdict(SQUARE, "d 1 3 0\n1 0\n0"),
            Err(Rejection::UnknownDeletion { step: 0 })
        );
        assert_eq!(
            verdict(SQUARE, "d 1 2 0\nd 1 2 0"),
            Err(Rejection::UnknownDeletion { step: 1 })
        );
        // One deletion removes one copy.
        let mut doubled = SQUARE.to_vec();
        doubled.push(&[2, 1]);
        assert_eq!(verdict(&doubled, "d 1 2 0\n1 0\n0"), Ok(()));
        assert_eq!(
            verdict(&doubled, "d 1 2 0\nd 1 2 0\n1 0\n0"),
            Err(Rejection::NotImplied { step: 2 })
        );
    }

    #[test]
    fn repeated_complementary_and_fresh_literals() {
        // A repeated literal does not hide a unit clause.
        assert_eq!(verdict(&[&[1, 1], &[-1, -1, -1]], "0"), Ok(()));
        // A tautology never propagates, and it follows from anything.
        assert_eq!(
            verdict(&[&[1, -1, 2], &[-2]], "0"),
            Err(Rejection::NotImplied { step: 0 })
        );
        assert_eq!(verdict(SQUARE, "3 -3 0\n1 0\n0"), Ok(()));
        // A lemma may be weaker than necessary and mention a new variable.
        assert_eq!(verdict(SQUARE, "1 9 0\n1 0\n0"), Ok(()));
        // A definition of a new variable is RAT, but it is not RUP.
        assert_eq!(verdict(&[], "1 0"), Err(Rejection::NotImplied { step: 0 }));
        assert_eq!(
            verdict(SQUARE, "9 0\n1 0\n0"),
            Err(Rejection::NotImplied { step: 0 })
        );
    }

    #[test]
    fn display_names_the_step() {
        let not_implied = Rejection::NotImplied { step: 3 }.to_string();
        let unknown = Rejection::UnknownDeletion { step: 4 }.to_string();
        assert!(not_implied.contains("step 3") && unknown.contains("step 4"));
        assert_ne!(not_implied, Rejection::NoRefutation.to_string());
    }

    #[test]
    fn accepted_lemmas_hold_in_every_model_of_random_formulas() {
        const VARS: u32 = 4;
        let mut seed = 5_u32;
        let mut next = |bound: u32| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) % bound
        };
        let mut clause = |max_len: u32| -> Vec<i32> {
            (0..1 + next(max_len))
                .map(|_| {
                    let var = 1 + next(VARS) as i32;
                    if next(2) == 0 {
                        var
                    } else {
                        -var
                    }
                })
                .collect()
        };
        let holds = |model: u32, clause: &[i32]| {
            clause
                .iter()
                .any(|&l| ((model >> (l.unsigned_abs() - 1)) & 1 != 0) == (l > 0))
        };
        let (mut refuted, mut rejected) = (0, 0);
        for round in 0..400 {
            let formula: Vec<_> = (0..4 + round % 8).map(|_| clause(3)).collect();
            let mut lemmas: Vec<_> = (0..round % 5).map(|_| clause(2)).collect();
            lemmas.push(Vec::new());
            let text: String = lemmas
                .iter()
                .map(|lemma| lemma.iter().map(|l| format!("{l} ")).collect::<String>() + "0\n")
                .collect();
            let formula: Vec<&[i32]> = formula.iter().map(Vec::as_slice).collect();
            let accepted = match verdict(&formula, &text) {
                Ok(()) => {
                    refuted += 1;
                    lemmas.len()
                }
                Err(Rejection::NotImplied { step }) => {
                    rejected += 1;
                    step
                }
                Err(other) => panic!("{other} for {formula:?} and {text:?}"),
            };
            // Soundness: unit propagation only derives consequences. The
            // final lemma is empty, so accepting it leaves no model at all.
            for model in (0..1 << VARS).filter(|&m| formula.iter().all(|c| holds(m, c))) {
                for lemma in &lemmas[..accepted] {
                    assert!(holds(model, lemma), "{lemma:?} from {formula:?}");
                }
            }
        }
        assert!(refuted > 20 && rejected > 20, "{refuted} {rejected}");
    }
}
