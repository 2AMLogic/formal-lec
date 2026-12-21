//! Tseitin encoding of AIG cones into CNF.
//!
//! After Tseitin, *On the Complexity of Derivation in Propositional Calculus*
//! (1968). Every node in a cone gets a variable, and three clauses make the
//! variable of an AND equal the conjunction of its fanins. Each input
//! assignment then extends to exactly one model, in which every variable
//! carries the simulated value of its node. A unit clause on a root literal
//! therefore asks whether any input assignment sets that root, which is the
//! question an equivalence miter poses.
//!
//! ```
//! use formal_lec::aig::Aig;
//! use formal_lec::sat::{Cnf, SolveResult, Solver};
//! use formal_lec::tseitin::Encoder;
//!
//! let mut aig = Aig::new();
//! let a = aig.new_input();
//! let b = aig.new_input();
//! let only_b = aig.and(!a, b);
//!
//! let mut cnf = Cnf::new();
//! let mut encoder = Encoder::new();
//! let root = encoder.encode(&aig, only_b, &mut cnf);
//! cnf.add_clause(&[root]);
//! let SolveResult::Sat(model) = Solver::from(&cnf).solve() else {
//!     panic!("a = 0 and b = 1 set the root");
//! };
//! let values = aig.evaluate(|input| model.value(encoder.lit(input).unwrap()));
//! assert!(only_b.eval(&values) && !a.eval(&values) && b.eval(&values));
//! ```

use crate::aig::{self, Aig, Node};
use crate::sat::{self, Cnf};

/// Encodes cones of one graph into one formula, a root at a time. A node
/// that several cones share is encoded once.
#[derive(Debug, Default)]
pub struct Encoder {
    // The variable of each encoded node, by node ID.
    vars: Vec<Option<sat::Lit>>,
}

impl Encoder {
    pub fn new() -> Self {
        Self::default()
    }

    /// The SAT literal equal to `lit`, if its node has been encoded.
    pub fn lit(&self, lit: aig::Lit) -> Option<sat::Lit> {
        let var = self.vars.get(lit.node_id()).copied().flatten()?;
        Some(if lit.is_complemented() { !var } else { var })
    }

    /// Define every node in the cone of `root` that `cnf` lacks, and return
    /// the SAT literal equal to `root`. Each call allocates its variables in
    /// node order. Pass the same graph and formula on every call.
    pub fn encode(&mut self, aig: &Aig, root: aig::Lit, cnf: &mut Cnf) -> sat::Lit {
        let nodes = aig.nodes();
        self.vars.resize(self.vars.len().max(nodes.len()), None);
        for node in aig.cone_of_influence(root) {
            let id = node.node_id();
            if self.vars[id].is_some() {
                continue;
            }
            let out = cnf.new_var();
            self.vars[id] = Some(out);
            match nodes[id] {
                // Folding leaves the constant without fanouts, so only a
                // constant root reaches this arm.
                Node::Const0 => cnf.add_clause(&[!out]),
                Node::Input => {}
                Node::And(lhs, rhs) => {
                    let fanin = |lit| self.lit(lit).expect("fanins precede their fanouts");
                    let (lhs, rhs) = (fanin(lhs), fanin(rhs));
                    cnf.add_clause(&[!out, lhs]);
                    cnf.add_clause(&[!out, rhs]);
                    cnf.add_clause(&[out, !lhs, !rhs]);
                }
            }
        }
        self.lit(root).expect("a cone contains its root")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aig::Lit;
    use crate::rup;
    use crate::sat::{Model, Proof, SolveResult, Solver};

    fn or(aig: &mut Aig, a: Lit, b: Lit) -> Lit {
        !aig.and(!a, !b)
    }

    fn xor(aig: &mut Aig, a: Lit, b: Lit) -> Lit {
        let (only_a, only_b) = (aig.and(a, !b), aig.and(!a, b));
        or(aig, only_a, only_b)
    }

    // The same function from other gates: (a | b) & !(a & b).
    fn xor_alt(aig: &mut Aig, a: Lit, b: Lit) -> Lit {
        let (any, both) = (or(aig, a, b), aig.and(a, b));
        aig.and(any, !both)
    }

    // True for the input assignments on which some output pair differs.
    fn miter(aig: &mut Aig, lhs: &[Lit], rhs: &[Lit]) -> Lit {
        assert_eq!(lhs.len(), rhs.len());
        let mut differs = Lit::ZERO;
        for (&l, &r) in lhs.iter().zip(rhs) {
            let pair = xor(aig, l, r);
            differs = or(aig, differs, pair);
        }
        differs
    }

    // Ripple-carry sum, low bit first, with the carry out as the last bit.
    fn ripple_adder(aig: &mut Aig, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let mut carry = Lit::ZERO;
        let mut sum = Vec::new();
        for (&x, &y) in a.iter().zip(b) {
            let half = xor(aig, x, y);
            sum.push(xor(aig, half, carry));
            let (generated, propagated) = (aig.and(x, y), aig.and(half, carry));
            carry = or(aig, generated, propagated);
        }
        sum.push(carry);
        sum
    }

    // The same sum from majority carries and the other XOR. At the `fault`
    // bit, the carry forgets the term that pairs `b` with the carry in.
    fn majority_adder(aig: &mut Aig, a: &[Lit], b: &[Lit], fault: Option<usize>) -> Vec<Lit> {
        let mut carry = Lit::ZERO;
        let mut sum = Vec::new();
        for (bit, (&x, &y)) in a.iter().zip(b).enumerate() {
            let inner = xor_alt(aig, y, carry);
            sum.push(xor_alt(aig, x, inner));
            let (xy, xc, yc) = (aig.and(x, y), aig.and(x, carry), aig.and(y, carry));
            let two = or(aig, xy, xc);
            carry = if fault == Some(bit) {
                two
            } else {
                or(aig, two, yc)
            };
        }
        sum.push(carry);
        sum
    }

    fn word(aig: &mut Aig, width: usize) -> Vec<Lit> {
        (0..width).map(|_| aig.new_input()).collect()
    }

    fn number(bits: &[Lit], values: &[bool]) -> u32 {
        let bit = |(i, lit): (usize, &Lit)| u32::from(lit.eval(values)) << i;
        bits.iter().enumerate().map(bit).sum()
    }

    // A model, or `None` once the independent checker has accepted the
    // solver's refutation in its DRAT text form.
    fn solve(cnf: &Cnf) -> Option<Model> {
        let mut proof = Proof::new();
        match Solver::from(cnf).solve_with_sink(&[], |lemma| proof.add(lemma)) {
            SolveResult::Sat(model) => Some(model),
            SolveResult::Unsat => {
                let mut text = Vec::new();
                proof.write_drat(&mut text).unwrap();
                let parsed = Proof::parse_drat(std::str::from_utf8(&text).unwrap()).unwrap();
                assert_eq!(rup::check(cnf, &parsed), Ok(()));
                None
            }
        }
    }

    // Ask whether any input assignment sets `root`. `None` is a checked
    // refutation. Otherwise the model's inputs are replayed through
    // simulation, which must agree with the model on the whole cone, and
    // the simulated value of every node is returned.
    fn satisfy(aig: &Aig, root: Lit) -> Option<Vec<bool>> {
        let mut cnf = Cnf::new();
        let mut encoder = Encoder::new();
        let goal = encoder.encode(aig, root, &mut cnf);
        cnf.add_clause(&[goal]);
        let model = solve(&cnf)?;
        // An input outside the cone has no variable and cannot matter.
        let values = aig.evaluate(|input| encoder.lit(input).is_some_and(|l| model.value(l)));
        for node in aig.cone_of_influence(root) {
            assert_eq!(model.value(encoder.lit(node).unwrap()), node.eval(&values));
        }
        assert!(root.eval(&values));
        Some(values)
    }

    #[test]
    fn an_and_gets_three_clauses_and_shared_nodes_are_encoded_once() {
        let mut aig = Aig::new();
        let [a, b, c] = [(); 3].map(|_| aig.new_input());
        let shared = aig.and(a, !b);
        let first = aig.and(shared, c);
        let second = aig.and(!shared, !c);
        let mut cnf = Cnf::new();
        let mut encoder = Encoder::new();
        assert_eq!(encoder.lit(a), None);

        let dimacs = |cnf: &Cnf| -> Vec<Vec<i32>> {
            let numbers = |clause: &Vec<sat::Lit>| clause.iter().map(|l| l.to_dimacs()).collect();
            cnf.clauses().iter().map(numbers).collect()
        };
        let not_first = encoder.encode(&aig, !first, &mut cnf);
        assert_eq!(not_first.to_dimacs(), -5);
        assert_eq!(encoder.lit(first), Some(!not_first));
        assert_eq!(encoder.lit(!b).map(sat::Lit::to_dimacs), Some(-2));
        assert_eq!(encoder.lit(second), None);
        assert_eq!(cnf.num_vars(), 5);
        // Variables 4 and 5 are a & !b and c & shared.
        let expected = [
            vec![-4, 1],
            vec![-4, -2],
            vec![4, -1, 2],
            vec![-5, 3],
            vec![-5, 4],
            vec![5, -3, -4],
        ];
        assert_eq!(dimacs(&cnf), expected);

        // A second root adds only what the first cone did not cover, also
        // when the graph has grown in the meantime.
        let late = aig.new_input();
        let third = aig.and(second, late);
        assert_eq!(encoder.encode(&aig, second, &mut cnf).to_dimacs(), 6);
        assert_eq!((cnf.num_vars(), cnf.clauses().len()), (6, 9));
        assert_eq!(encoder.encode(&aig, !third, &mut cnf).to_dimacs(), -8);
        assert_eq!((cnf.num_vars(), cnf.clauses().len()), (8, 12));
        assert_eq!(encoder.encode(&aig, !first, &mut cnf), not_first);
        assert_eq!((cnf.num_vars(), cnf.clauses().len()), (8, 12));
    }

    #[test]
    fn constant_roots_are_pinned() {
        let aig = Aig::new();
        assert_eq!(satisfy(&aig, Lit::ZERO), None);
        assert_eq!(satisfy(&aig, Lit::ONE), Some(vec![false]));
        let mut cnf = Cnf::new();
        let mut encoder = Encoder::new();
        let zero = encoder.encode(&aig, Lit::ZERO, &mut cnf);
        assert_eq!(encoder.encode(&aig, Lit::ONE, &mut cnf), !zero);
        assert_eq!(cnf.clauses(), &[vec![!zero]]);
    }

    #[test]
    fn every_input_assignment_extends_to_exactly_the_simulated_values() {
        let mut seed = 99_u32;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % bound
        };
        let mut aig = Aig::new();
        let inputs = word(&mut aig, 4);
        let mut lits = inputs.clone();
        lits.push(Lit::ZERO);
        for _ in 0..14 {
            let mut pick = || {
                let lit = lits[next(lits.len())];
                if next(2) == 0 {
                    lit
                } else {
                    !lit
                }
            };
            let (lhs, rhs) = (pick(), pick());
            lits.push(aig.and(lhs, rhs));
        }
        assert!(aig.nodes().len() > 10, "most random gates must survive");

        let mut cnf = Cnf::new();
        let mut encoder = Encoder::new();
        let vars: Vec<_> = lits
            .iter()
            .map(|&lit| encoder.encode(&aig, lit, &mut cnf))
            .collect();
        for bits in 0..1 << inputs.len() {
            let column = |input| inputs.iter().position(|&i| i == input).unwrap();
            let values = aig.evaluate(|input| (bits >> column(input)) & 1 != 0);
            let mut pinned = cnf.clone();
            for &input in &inputs {
                let var = encoder.lit(input).unwrap();
                pinned.add_clause(&[if input.eval(&values) { var } else { !var }]);
            }
            // The clauses admit each node's simulated value and refute the
            // opposite one.
            for (&lit, &var) in lits.iter().zip(&vars) {
                for claim in [false, true] {
                    let mut cnf = pinned.clone();
                    cnf.add_clause(&[if claim { var } else { !var }]);
                    assert_eq!(solve(&cnf).is_some(), lit.eval(&values) == claim);
                }
            }
        }
    }

    #[test]
    fn equivalent_cones_are_refuted_with_checked_proofs() {
        // Structurally identical cones fold to a constant miter.
        let mut aig = Aig::new();
        let (a, b) = (word(&mut aig, 6), word(&mut aig, 6));
        let ripple = ripple_adder(&mut aig, &a, &b);
        let again = ripple_adder(&mut aig, &a, &b);
        assert_eq!(miter(&mut aig, &ripple, &again), Lit::ZERO);

        // Two adders whose outputs are all structurally distinct.
        let majority = majority_adder(&mut aig, &a, &b, None);
        assert!(ripple.iter().zip(&majority).all(|(l, r)| l != r));
        let differs = miter(&mut aig, &ripple, &majority);
        assert_eq!(satisfy(&aig, differs), None);
        // Each output on its own, and the miter's complement.
        for (&l, &r) in ripple.iter().zip(&majority) {
            let pair = xor(&mut aig, l, r);
            assert_eq!(satisfy(&aig, pair), None);
        }
        assert!(satisfy(&aig, !differs).is_some());

        // A parity chain against a balanced tree of the other XOR.
        let mut aig = Aig::new();
        let bits = word(&mut aig, 8);
        let chain = bits[1..]
            .iter()
            .fold(bits[0], |acc, &bit| xor(&mut aig, acc, bit));
        let mut layer = bits;
        while layer.len() > 1 {
            let pairs = layer.chunks(2);
            layer = pairs.map(|p| xor_alt(&mut aig, p[0], p[1])).collect();
        }
        let differs = miter(&mut aig, &[chain], &layer);
        assert_ne!(differs, Lit::ZERO);
        assert_eq!(satisfy(&aig, differs), None);

        // Absorption and distribution: a & (a | b) and (a & b) | (a & c).
        let mut aig = Aig::new();
        let [a, b, c] = [(); 3].map(|_| aig.new_input());
        let either = or(&mut aig, a, b);
        let absorbed = aig.and(a, either);
        let (ab, ac, b_or_c) = (aig.and(a, b), aig.and(a, c), or(&mut aig, b, c));
        let lhs = [absorbed, or(&mut aig, ab, ac)];
        let rhs = [a, aig.and(a, b_or_c)];
        let differs = miter(&mut aig, &lhs, &rhs);
        assert_eq!(satisfy(&aig, differs), None);
    }

    #[test]
    fn inequivalent_cones_yield_models_that_simulate_to_a_difference() {
        const WIDTH: usize = 6;
        for fault in 1..WIDTH {
            let mut aig = Aig::new();
            let (a, b) = (word(&mut aig, WIDTH), word(&mut aig, WIDTH));
            let good = ripple_adder(&mut aig, &a, &b);
            let bad = majority_adder(&mut aig, &a, &b, Some(fault));
            let differs = miter(&mut aig, &good, &bad);
            let values = satisfy(&aig, differs).expect("the fault is observable");
            // The reference adds. The faulty carry drops a carry into `fault`.
            let (x, y) = (number(&a, &values), number(&b, &values));
            assert_eq!(number(&good, &values), x + y);
            assert_ne!(number(&bad, &values), x + y);
            let low = (1 << fault) - 1;
            assert!((x & low) + (y & low) > low, "no carry into bit {fault}");
            assert_eq!(((x >> fault) & 1, (y >> fault) & 1), (0, 1));
            // Output by output: a model shows that pair differing, and a
            // refuted pair agrees on the counterexample found above.
            for (&l, &r) in good.iter().zip(&bad) {
                let pair = xor(&mut aig, l, r);
                match satisfy(&aig, pair) {
                    Some(values) => assert_ne!(l.eval(&values), r.eval(&values)),
                    None => assert_eq!(l.eval(&values), r.eval(&values)),
                }
            }
        }

        // One assignment in 128 separates this conjunction from constant zero.
        let mut aig = Aig::new();
        let bits = word(&mut aig, 7);
        let all = bits.iter().fold(Lit::ONE, |acc, &bit| aig.and(acc, bit));
        let differs = miter(&mut aig, &[all], &[Lit::ZERO]);
        let values = satisfy(&aig, differs).expect("all ones sets the conjunction");
        assert!(bits.iter().all(|bit| bit.eval(&values)));
    }
}
