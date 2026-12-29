//! SAT sweeping: merging the nodes of a graph that compute one function.
//!
//! Structural hashing ([`crate::aig`]) shares a node between cones built
//! from the same gates. [`sweep`] also shares it between cones that differ
//! in structure and agree in function, after Kuehlmann, Paruthi, Krohm and
//! Ganai, *Robust Boolean Reasoning for Equivalence Checking and Functional
//! Property Verification* (IEEE TCAD 21(12), 2002), and Mishchenko,
//! Chatterjee, Jiang and Brayton, *FRAIGs: A Unifying Representation for
//! Logic Synthesis and Verification* (2005):
//!
//! 1. **Simulation proposes.** [`Aig::simulation_classes`] groups the nodes
//!    that agree on 64 pseudorandom assignments, as they are or complemented.
//!    The earliest node of a class leads it, and every other member is a
//!    candidate for a merge into the leader.
//! 2. **SAT decides.** The AND nodes are visited in node order. A candidate
//!    and its leader are encoded ([`crate::tseitin`]), and the solver is
//!    asked for an assignment that gives the two different values. Without
//!    one, the node is merged: it is not rebuilt, and whatever read it reads
//!    the leader, complemented if the class listed the node so.
//! 3. **A counterexample refines.** An assignment that separates the two is
//!    evaluated on the whole graph, and each class is split by it: the
//!    members that disagree with their leader leave for a class of their
//!    own, led by the earliest of them. The node is then compared with the
//!    leader of the class it landed in, until a comparison is proved or the
//!    node leads its class.
//!
//! Nothing is merged on the word of simulation. A node that matches another
//! on every sample and differs from it on some other assignment is refuted
//! by the solver and stays a node of its own.
//!
//! One solver serves every query, through the incremental interface of Eén
//! and Sörensson, *An Extensible SAT-solver* (SAT 2003). The formula only
//! defines gates, so it implies each implication between two nodes that it
//! cannot break, and such an implication is added as a clause for the
//! queries that follow.
//!
//! # The swept graph
//!
//! [`Swept::aig`] holds the inputs of the original in their order, and
//! [`Swept::image`] takes a literal of the original to the literal of the
//! swept graph that computes its function. An input is never merged, since
//! no node before an input depends on it. The solver runs every query to its
//! end, so two literals of the original that compute one function have one
//! image, and two that compute complementary functions have complementary
//! images. [`Stats`] counts what the solver settled, and is where a merge or
//! a refuted candidate shows.
//!
//! The pass is deterministic. The seed decides which candidates simulation
//! proposes, and so the counts. It does not decide the swept graph: of the
//! nodes that compute one function, as they are or complemented, the
//! earliest is kept and the others are merged into it, whatever was
//! proposed first.
//!
//! ```
//! use formal_lec::aig::Aig;
//! use formal_lec::lec::sweep::{sweep, Stats};
//!
//! let mut aig = Aig::new();
//! let [a, b, c] = [(); 3].map(|_| aig.new_input());
//! let (ab, bc) = (aig.and(a, b), aig.and(b, c));
//! // One conjunction of three, associated from either end.
//! let (left, right) = (aig.and(ab, c), aig.and(a, bc));
//! assert_ne!(left, right);
//!
//! let swept = sweep(&aig, 0);
//! assert_eq!(swept.image(left), swept.image(right));
//! assert_eq!(swept.stats, Stats { merged: 1, refuted: 0 });
//! ```

use std::collections::BTreeMap;

use crate::aig::{Aig, Lit, Node};
use crate::limit::Budget;
use crate::sat::{self, Cnf, SolveResult, Solver};
use crate::tseitin::Encoder;

#[cfg(test)]
use std::cell::Cell;

// The merge that a test forces on the next sweeps: a node and the literal it
// is merged into, whatever the solver would say.
#[cfg(test)]
thread_local! {
    static FORCED_MERGE: Cell<Option<(Lit, Lit)>> = const { Cell::new(None) };
}

/// Makes every sweep of this thread merge `node` into `leader` without
/// asking the solver, until [`release_merges`].
#[cfg(test)]
pub(super) fn force_merge(node: Lit, leader: Lit) {
    FORCED_MERGE.with(|cell| cell.set(Some((node, leader))));
}

/// Ends the merges that [`force_merge`] set.
#[cfg(test)]
pub(super) fn release_merges() {
    FORCED_MERGE.with(|cell| cell.set(None));
}

/// The leader a test merges node `id` into.
#[cfg(test)]
fn forced_merge(id: usize) -> Option<Lit> {
    FORCED_MERGE
        .with(|cell| cell.get())
        .filter(|(node, _)| node.node_id() == id)
        .map(|(_, leader)| leader)
}

#[cfg(not(test))]
fn forced_merge(_: usize) -> Option<Lit> {
    None
}

/// What one [`sweep`] settled, counted in candidates.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// The nodes proved equal to an earlier node, or to its complement, and
    /// merged into it.
    pub merged: usize,
    /// The comparisons of a candidate with its leader that an assignment
    /// refuted. A node refuted against one leader may meet another.
    pub refuted: usize,
}

/// A graph after [`sweep`], with the place of every node of the original.
#[derive(Debug)]
pub struct Swept {
    /// The swept graph. Its inputs are those of the original, in their
    /// order.
    pub aig: Aig,
    /// What the solver settled on the way.
    pub stats: Stats,
    /// The literal of `aig` that each node of the original became, by node
    /// ID.
    images: Vec<Lit>,
}

impl Swept {
    /// The literal of the swept graph that computes the function of `lit`,
    /// a literal of the original.
    pub fn image(&self, lit: Lit) -> Lit {
        image(&self.images, lit)
    }
}

fn image(images: &[Lit], lit: Lit) -> Lit {
    let image = images[lit.node_id()];
    if lit.is_complemented() {
        !image
    } else {
        image
    }
}

/// Sweeps `aig` with the candidates that simulation under `seed` proposes.
pub fn sweep(aig: &Aig, seed: u64) -> Swept {
    sweep_within(aig, seed, &Budget::default()).expect("a budget without a limit lasts")
}

/// [`sweep`] on the conflicts of `budget`. `None` when it ran out: a
/// comparison left unanswered merges nothing.
pub fn sweep_within(aig: &Aig, seed: u64, budget: &Budget) -> Option<Swept> {
    let mut classes = Classes::new(aig, seed);
    let mut prover = Prover::new(aig, budget);
    let mut stats = Stats::default();
    let mut swept = Aig::new();
    let mut images = Vec::with_capacity(aig.nodes().len());
    for (id, &node) in aig.nodes().iter().enumerate() {
        let lit = match node {
            Node::Const0 => Lit::ZERO,
            Node::Input => swept.new_input(),
            Node::And(lhs, rhs) => {
                match settle(id, &mut classes, &mut prover, &mut stats, &mut |_| {})? {
                    Some(leader) => image(&images, leader),
                    None => swept.and(image(&images, lhs), image(&images, rhs)),
                }
            }
        };
        images.push(lit);
    }
    Some(Swept {
        aig: swept,
        stats,
        images,
    })
}

/// Asks the queries of [`sweep`] of a solver that holds `cnf`, the formula
/// `encoder` wrote over `aig`, without building a swept graph. `sink` sees
/// every clause the solver learns and every implication between two nodes
/// that a query proves, in the order of derivation, each in the variables of
/// `cnf`. Each follows by unit propagation from `cnf` and the clauses before
/// it, so together they open a refutation that needs no trust in the sweep.
/// The solver keeps what it learned, and `cnf` and `encoder` gain the
/// definitions of the cones the queries reached. The queries draw on
/// `budget`: `None` when it ran out, and `encoder`, `cnf` and `solver` are
/// then left empty.
pub(super) fn prove(
    aig: &Aig,
    seed: u64,
    encoder: &mut Encoder,
    cnf: &mut Cnf,
    solver: &mut Solver,
    sink: &mut impl FnMut(&[sat::Lit]),
    budget: &Budget,
) -> Option<()> {
    let mut classes = Classes::new(aig, seed);
    let mut prover = Prover {
        aig,
        variables: cnf.num_vars(),
        clauses: cnf.clauses().len(),
        encoder: std::mem::take(encoder),
        cnf: std::mem::take(cnf),
        solver: std::mem::take(solver),
        budget,
    };
    let mut stats = Stats::default();
    for (id, node) in aig.nodes().iter().enumerate() {
        if matches!(node, Node::And(..)) {
            settle(id, &mut classes, &mut prover, &mut stats, sink)?;
        }
    }
    (*encoder, *cnf, *solver) = (prover.encoder, prover.cnf, prover.solver);
    Some(())
}

// The calls of [`Incremental::sweep`] this thread has made.
#[cfg(test)]
thread_local! {
    pub(crate) static INCREMENTAL_SWEEPS: Cell<usize> = const { Cell::new(0) };
}

/// The sweep of a graph that grows, into one solver: [`prove`] for the cones
/// a caller is about to ask about, one call after another. A node is compared
/// once, with an earlier node of the cones swept so far.
#[derive(Debug, Default)]
pub(crate) struct Incremental {
    /// The nodes compared already, by node ID.
    seen: Vec<bool>,
}

impl Incremental {
    /// Sweeps the nodes in the cones of `roots` that no earlier call did.
    /// `encoder`, `cnf` and `solver` are one formula, as for [`prove`], with
    /// every clause of `cnf` in `solver`. The solver may also hold facts that
    /// `cnf` does not: what is proved then holds under them. `alias` is that
    /// of [`Aig::aliased_classes`]. `None` when the budget ran out, which
    /// leaves the formula whole.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn sweep(
        &mut self,
        aig: &Aig,
        roots: &[Lit],
        alias: &BTreeMap<usize, Lit>,
        encoder: &mut Encoder,
        cnf: &mut Cnf,
        solver: &mut Solver,
        sink: &mut impl FnMut(&[sat::Lit]),
        budget: &Budget,
    ) -> Option<()> {
        #[cfg(test)]
        INCREMENTAL_SWEEPS.with(|calls| calls.set(calls.get() + 1));
        let nodes = aig.nodes();
        self.seen.resize(nodes.len(), false);
        // Fanins precede their fanouts, so one pass down marks the cones.
        let mut fresh = vec![false; nodes.len()];
        for root in roots {
            fresh[root.node_id()] = true;
        }
        for id in (0..nodes.len()).rev() {
            fresh[id] &= !self.seen[id];
            if let (true, Node::And(lhs, rhs)) = (fresh[id], nodes[id]) {
                fresh[lhs.node_id()] = true;
                fresh[rhs.node_id()] = true;
            }
        }
        if !fresh.contains(&true) {
            return Some(());
        }
        // The constant leads the class of every node that is one.
        let include: Vec<bool> = (0..nodes.len())
            .map(|id| id == 0 || self.seen[id] || fresh[id])
            .collect();
        let mut classes = Classes::of(
            aig.aliased_classes(SWEEP_SEED, alias, &include),
            nodes.len(),
        );
        let mut prover = Prover {
            aig,
            variables: cnf.num_vars(),
            clauses: cnf.clauses().len(),
            encoder: std::mem::take(encoder),
            cnf: std::mem::take(cnf),
            solver: std::mem::take(solver),
            budget,
        };
        let mut stats = Stats::default();
        let mut finished = Some(());
        for (id, node) in nodes.iter().enumerate() {
            if !fresh[id] || !matches!(node, Node::And(..)) {
                continue;
            }
            if settle(id, &mut classes, &mut prover, &mut stats, sink).is_none() {
                finished = None;
                break;
            }
        }
        (*encoder, *cnf, *solver) = (prover.encoder, prover.cnf, prover.solver);
        for (seen, fresh) in self.seen.iter_mut().zip(fresh) {
            *seen |= fresh;
        }
        finished
    }
}

/// The simulation seed of [`Incremental`].
const SWEEP_SEED: u64 = 0;

/// Compares node `id` with the leader of its class until a comparison is
/// proved or the node leads its class. Returns the leader of a proved one.
/// The outer `None` is a budget that ran out.
fn settle(
    id: usize,
    classes: &mut Classes,
    prover: &mut Prover<'_>,
    stats: &mut Stats,
    sink: &mut impl FnMut(&[sat::Lit]),
) -> Option<Option<Lit>> {
    // A refuted comparison moves the node to another class, and so to
    // another leader or to none.
    let proved = match forced_merge(id) {
        Some(leader) => Some(leader),
        None => loop {
            let Some((node, leader)) = classes.candidate(id) else {
                break None;
            };
            let Some(values) = prover.separate(node, leader, sink)? else {
                break Some(leader);
            };
            stats.refuted += 1;
            classes.refine(&values);
        },
    };
    stats.merged += usize::from(proved.is_some());
    Some(proved)
}

/// The candidates that are still open: classes of nodes that no assignment
/// seen so far tells apart.
struct Classes {
    /// The members of each class in node order. The first leads the class
    /// and is positive. Another is complemented when it is its complement
    /// that matches the leader.
    classes: Vec<Vec<Lit>>,
    /// The class of each node that has one, by node ID.
    class_of: Vec<Option<usize>>,
}

impl Classes {
    fn new(aig: &Aig, seed: u64) -> Self {
        Self::of(aig.simulation_classes(seed), aig.nodes().len())
    }

    fn of(classes: Vec<Vec<Lit>>, nodes: usize) -> Self {
        let mut class_of = vec![None; nodes];
        for (index, class) in classes.iter().enumerate() {
            for member in class {
                class_of[member.node_id()] = Some(index);
            }
        }
        Self { classes, class_of }
    }

    /// The positive literal of node `id` and the literal of its leader that
    /// it matches. `None` for a node that leads its class or has none.
    fn candidate(&self, id: usize) -> Option<(Lit, Lit)> {
        let class = &self.classes[self.class_of[id]?];
        let position = class
            .binary_search_by_key(&id, |member| member.node_id())
            .expect("a node is a member of its class");
        let (member, leader) = (class[position], class[0]);
        (position != 0).then_some(if member.is_complemented() {
            (!member, !leader)
        } else {
            (member, leader)
        })
    }

    /// Splits each class by one assignment, given as the value of every
    /// node under it. The members that disagree with their leader form a
    /// class of their own.
    fn refine(&mut self, values: &[bool]) {
        let mut split = Vec::new();
        for class in &mut self.classes {
            let leader = class[0].eval(values);
            let (stay, mut leave): (Vec<Lit>, Vec<Lit>) = class
                .iter()
                .partition(|member| member.eval(values) == leader);
            // The first to leave leads the others, as a positive literal.
            if leave.first().is_some_and(|first| first.is_complemented()) {
                for member in &mut leave {
                    *member = !*member;
                }
            }
            if !leave.is_empty() {
                *class = stay;
                split.push(leave);
            }
        }
        for class in split {
            for member in &class {
                self.class_of[member.node_id()] = Some(self.classes.len());
            }
            self.classes.push(class);
        }
    }
}

/// One solver over the cones of one graph, encoded as they are asked about.
struct Prover<'a> {
    aig: &'a Aig,
    encoder: Encoder,
    cnf: Cnf,
    solver: Solver,
    /// How many variables and clauses of `cnf` the solver holds.
    variables: usize,
    clauses: usize,
    budget: &'a Budget,
}

impl<'a> Prover<'a> {
    fn new(aig: &'a Aig, budget: &'a Budget) -> Self {
        Self {
            aig,
            budget,
            encoder: Encoder::new(),
            cnf: Cnf::new(),
            solver: Solver::new(),
            variables: 0,
            clauses: 0,
        }
    }

    /// The solver literal equal to `lit`, with its cone defined in the
    /// solver.
    fn encode(&mut self, lit: Lit) -> sat::Lit {
        if let Some(encoded) = self.encoder.lit(lit) {
            return encoded;
        }
        let encoded = self.encoder.encode(self.aig, lit, &mut self.cnf);
        // Every variable of the formula is allocated in the solver, also
        // that of an input no clause mentions yet, so that a model gives a
        // value to each encoded node.
        while self.variables < self.cnf.num_vars() {
            self.solver.new_var();
            self.variables += 1;
        }
        for clause in &self.cnf.clauses()[self.clauses..] {
            self.solver.add_clause(clause);
        }
        self.clauses = self.cnf.clauses().len();
        encoded
    }

    /// The value of every node under an assignment that gives `lhs` and
    /// `rhs` different values. `None` when there is none, which proves the
    /// two equal. The outer `None` is a budget that ran out, which proves
    /// nothing. `sink` sees what the solver learns, and the implications
    /// that are proved.
    fn separate(
        &mut self,
        lhs: Lit,
        rhs: Lit,
        sink: &mut impl FnMut(&[sat::Lit]),
    ) -> Option<Option<Vec<bool>>> {
        let (lhs_var, rhs_var) = (self.encode(lhs), self.encode(rhs));
        for (set, clear) in [(lhs_var, rhs_var), (rhs_var, lhs_var)] {
            let assumptions = [set, !clear];
            let result = self
                .solver
                .solve_limited(&assumptions, self.budget, &mut *sink)?;
            if let SolveResult::Sat(model) = result {
                // An input outside every encoded cone is free: take 0.
                let values = self.aig.evaluate(|input| {
                    self.encoder
                        .lit(input)
                        .is_some_and(|variable| model.value(variable))
                });
                assert!(
                    lhs.eval(&values) != rhs.eval(&values),
                    "a model of a difference separates the two nodes"
                );
                return Some(Some(values));
            }
            // The formula only defines gates, so it implies the implication
            // that it cannot break.
            sink(&[!set, clear]);
            self.solver.add_clause(&[!set, clear]);
        }
        Some(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_circuits::{majority_adder, ripple_adder, word, xor_alt};

    // The conjunction of each prefix of `bits`, one gate after the other:
    // the first is `bits[0]` and the last is the conjunction of them all.
    fn prefixes(aig: &mut Aig, bits: &[Lit]) -> Vec<Lit> {
        let mut all = Lit::ONE;
        let conjoin = |&bit| {
            all = aig.and(all, bit);
            all
        };
        bits.iter().map(conjoin).collect()
    }

    /// The value of every node of a graph under every assignment to its
    /// inputs: bit `row` of a table is the value under the assignment that
    /// gives input `column` bit `column` of `row`. `inputs` lists the
    /// inputs by column.
    fn tables(aig: &Aig, inputs: &[Lit]) -> Vec<u64> {
        assert!(inputs.len() <= 6, "a table is one word");
        let mut tables = vec![0; aig.nodes().len()];
        for row in 0..1_u64 << inputs.len() {
            let column = |input| inputs.iter().position(|&lit| lit == input).unwrap();
            let values = aig.evaluate(|input| row >> column(input) & 1 != 0);
            for (table, value) in tables.iter_mut().zip(values) {
                *table |= u64::from(value) << row;
            }
        }
        tables
    }

    fn table(tables: &[u64], lit: Lit, rows: u32) -> u64 {
        let table = tables[lit.node_id()];
        let mask = u64::MAX >> (64 - rows);
        (if lit.is_complemented() { !table } else { table }) & mask
    }

    /// Checks what a sweep promises of `nodes`, literals of the original
    /// over `inputs`: an image computes the function of its literal, and
    /// literals that compute one function share an image.
    fn assert_reduced(aig: &Aig, swept: &Swept, inputs: &[Lit], nodes: &[Lit]) {
        let rows = 1 << inputs.len();
        let swept_inputs: Vec<Lit> = inputs.iter().map(|&input| swept.image(input)).collect();
        for (&input, &image) in inputs.iter().zip(&swept_inputs) {
            assert_eq!(swept.aig.nodes()[image.node_id()], Node::Input);
            assert_eq!(image.is_complemented(), input.is_complemented());
        }
        let before = tables(aig, inputs);
        let after = tables(&swept.aig, &swept_inputs);
        for &lhs in nodes {
            let function = table(&before, lhs, rows);
            assert_eq!(table(&after, swept.image(lhs), rows), function);
            for &rhs in nodes {
                let same = table(&before, rhs, rows) == function;
                assert_eq!(
                    swept.image(rhs) == swept.image(lhs),
                    same,
                    "{lhs:?} {rhs:?}"
                );
            }
        }
    }

    #[test]
    fn merges_a_node_proved_equal_to_its_representative() {
        let mut aig = Aig::new();
        let [a, b, c] = [(); 3].map(|_| aig.new_input());
        let (ab, bc) = (aig.and(a, b), aig.and(b, c));
        // One conjunction of three, associated from either end.
        let (left, right) = (aig.and(ab, c), aig.and(a, bc));
        assert_ne!(left, right);
        // Parity from two sets of gates.
        let (parity, parity_alt) = (aig.xor(a, c), xor_alt(&mut aig, a, c));
        assert_ne!(parity, parity_alt);

        for seed in [0, 1, 42, u64::MAX] {
            let classes = aig.simulation_classes(seed);
            assert!(classes.contains(&vec![left, right]));
            let swept = sweep(&aig, seed);
            assert_eq!(swept.image(right), swept.image(left));
            assert_eq!(swept.image(parity_alt), swept.image(parity));
            assert_ne!(swept.image(parity), swept.image(left));
            // The representative is the earlier node, and it is still a gate.
            let kept = swept.image(left);
            assert!(matches!(swept.aig.nodes()[kept.node_id()], Node::And(..)));
            assert_eq!(
                swept.stats,
                Stats {
                    merged: 2,
                    refuted: 0
                }
            );
            let nodes = [a, b, c, ab, bc, left, right, parity, parity_alt];
            assert_reduced(&aig, &swept, &[a, b, c], &nodes);
        }
    }

    #[test]
    fn merges_a_node_proved_equal_to_the_complement_of_its_representative() {
        let mut aig = Aig::new();
        let [a, b, c] = [(); 3].map(|_| aig.new_input());
        // At least two of three, and at most one of three written as at
        // least two of the three complements.
        let majority = {
            let (ab, ac, bc) = (aig.and(a, b), aig.and(a, c), aig.and(b, c));
            let two = aig.or(ab, ac);
            aig.or(two, bc)
        };
        let minority = {
            let (ab, ac, bc) = (aig.and(!a, !b), aig.and(!a, !c), aig.and(!b, !c));
            let two = aig.or(ab, ac);
            aig.or(two, bc)
        };
        assert_ne!(majority.node_id(), minority.node_id());
        // !(a & b) & !(a & !b) is the complement of an input, and
        // (a & b) & !a that of the constant 1.
        let (ab, a_not_b) = (aig.and(a, b), aig.and(a, !b));
        let not_a = aig.and(!ab, !a_not_b);
        let never = aig.and(ab, !a);

        for seed in [0, 1, 42, u64::MAX] {
            // Simulation lists each of the three complemented against the
            // positive literal of its leader. Both majority literals are
            // complemented edges, so it is the leading node that is `!majority`.
            let classes = aig.simulation_classes(seed);
            for class in [[!majority, minority], [a, !not_a], [Lit::ZERO, never]] {
                assert!(classes.contains(&class.to_vec()), "{class:?} under {seed}");
            }
            let swept = sweep(&aig, seed);
            assert_eq!(swept.image(minority), !swept.image(majority));
            assert_eq!(swept.image(not_a), !swept.image(a));
            assert_eq!(swept.image(!never), Lit::ONE);
            assert_eq!(
                swept.stats,
                Stats {
                    merged: 3,
                    refuted: 0
                }
            );
            let nodes = [a, b, c, majority, minority, not_a, !not_a, never, !never];
            assert_reduced(&aig, &swept, &[a, b, c], &nodes);
        }
    }

    #[test]
    fn a_simulation_collision_is_refuted_and_both_nodes_remain() {
        let mut aig = Aig::new();
        let bits = word(&mut aig, 7);
        let chain = prefixes(&mut aig, &bits);
        let all = chain[6];

        // Only the all-ones assignment separates the conjunction of seven
        // from the constant 0. The 64 samples of seed 1 miss it, so that
        // simulation proposes this pair, and no other.
        assert_eq!(aig.simulation_classes(1), [[Lit::ZERO, all]]);

        let swept = sweep(&aig, 1);
        assert_eq!(
            swept.stats,
            Stats {
                merged: 0,
                refuted: 1
            }
        );
        // Both nodes remain: the graph comes out gate for gate as it went
        // in, and the conjunction is still set by the one assignment.
        assert_eq!(swept.aig.nodes(), aig.nodes());
        let kept = swept.image(all);
        assert!(matches!(swept.aig.nodes()[kept.node_id()], Node::And(..)));
        assert!(kept.eval(&swept.aig.evaluate(|_| true)));
        let one_low = swept.aig.evaluate(|input| input != swept.image(bits[3]));
        assert!(!kept.eval(&one_low));

        // Other seeds propose other pairs of this chain, none of them equal:
        // two gates, nothing at all, and a class of three whose last two
        // members are regrouped by the first refutation and then refuted
        // against each other.
        let expected = [
            (0, vec![vec![chain[4], chain[5]]], 1),
            (2, vec![], 0),
            (
                5,
                vec![vec![Lit::ZERO, all], vec![chain[3], chain[4], chain[5]]],
                3,
            ),
        ];
        for (seed, classes, refuted) in expected {
            assert_eq!(aig.simulation_classes(seed), classes);
            let swept = sweep(&aig, seed);
            assert_eq!(swept.stats, Stats { merged: 0, refuted });
            assert_eq!(swept.aig.nodes(), aig.nodes());
        }
    }

    #[test]
    fn a_counterexample_regroups_the_nodes_it_separates_from_their_leader() {
        let mut aig = Aig::new();
        let bits = word(&mut aig, 7);
        // One conjunction of seven from the left, and one from the right.
        let left = prefixes(&mut aig, &bits);
        let reversed: Vec<Lit> = bits.iter().rev().copied().collect();
        let right = prefixes(&mut aig, &reversed);
        assert_ne!(left[6], right[6]);

        // Under seed 1 both match the constant 0, which leads their class,
        // and two gates of the second chain match each other.
        assert_eq!(
            aig.simulation_classes(1),
            [vec![Lit::ZERO, left[6], right[6]], vec![right[3], right[4]]]
        );

        // The assignment that separates the first conjunction from the
        // constant takes the second along. That one is then proved equal to
        // the first, and is not compared with the constant: a third
        // refutation would show it. The second refutation is that of the
        // other class.
        let swept = sweep(&aig, 1);
        assert_eq!(
            swept.stats,
            Stats {
                merged: 1,
                refuted: 2
            }
        );
        assert_eq!(swept.image(right[6]), swept.image(left[6]));
        assert_ne!(swept.image(right[4]), swept.image(right[3]));
        let kept = swept.image(left[6]);
        assert!(matches!(swept.aig.nodes()[kept.node_id()], Node::And(..)));
        assert!(kept.eval(&swept.aig.evaluate(|_| true)));
        assert_eq!(swept.aig.nodes().len(), aig.nodes().len() - 1);
    }

    #[test]
    fn merges_every_output_of_two_adders_and_keeps_a_faulty_one_apart() {
        const WIDTH: usize = 3;
        let mut aig = Aig::new();
        let (a, b) = (word(&mut aig, WIDTH), word(&mut aig, WIDTH));
        let ripple = ripple_adder(&mut aig, &a, &b);
        let majority = majority_adder(&mut aig, &a, &b, None);
        let faulty = majority_adder(&mut aig, &a, &b, Some(1));
        assert!(ripple.iter().zip(&majority).skip(1).all(|(l, r)| l != r));
        let inputs: Vec<Lit> = a.iter().chain(&b).copied().collect();
        let nodes: Vec<Lit> = [&inputs, &ripple, &majority, &faulty]
            .into_iter()
            .flatten()
            .copied()
            .collect();

        for seed in 0..8 {
            let swept = sweep(&aig, seed);
            for (&l, &r) in ripple.iter().zip(&majority) {
                assert_eq!(swept.image(l), swept.image(r));
            }
            // The dropped term changes the carry out of bit 1, and with it
            // the two sum bits above.
            let differs: Vec<bool> = ripple
                .iter()
                .zip(&faulty)
                .map(|(&l, &r)| swept.image(l) != swept.image(r))
                .collect();
            assert_eq!(differs, [false, false, true, true]);
            assert!(swept.aig.nodes().len() < aig.nodes().len());
            assert_reduced(&aig, &swept, &inputs, &nodes);
        }
    }

    #[test]
    fn reduces_random_graphs_under_every_seed() {
        let mut state = 7_u32;
        let mut next = |bound: usize| {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            (state >> 8) as usize % bound
        };
        let mut merged = 0;
        for _ in 0..24 {
            let mut aig = Aig::new();
            let inputs = word(&mut aig, 4);
            let mut lits = inputs.clone();
            lits.push(Lit::ZERO);
            for _ in 0..40 {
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
            // Both edges of every node, so that complementary functions are
            // compared as well.
            let edges: Vec<Lit> = lits.iter().flat_map(|&lit| [lit, !lit]).collect();
            let first = sweep(&aig, 0);
            for seed in 0..4 {
                let swept = sweep(&aig, seed);
                assert_reduced(&aig, &swept, &inputs, &edges);
                assert_eq!(sweep(&aig, seed).stats, swept.stats);
                // The seed moves the counts between proposals. It moves no
                // node: each function keeps its earliest gate.
                assert_eq!(swept.aig.nodes(), first.aig.nodes());
                assert_eq!(swept.stats.merged, first.stats.merged);
                for &lit in &lits {
                    assert_eq!(swept.image(lit), first.image(lit));
                }
                merged += swept.stats.merged;
            }
        }
        // Forty gates over four inputs repeat functions often.
        assert!(merged > 100, "{merged} merges");
    }
}
