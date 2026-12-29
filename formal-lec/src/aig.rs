//! Structurally hashed And-Inverter Graphs (AIGs).
//!
//! Based on Mishchenko et al., *FRAIGs: A Unifying Representation for Logic
//! Synthesis and Verification* (2005). Inversion lives on edges. Each pair of
//! fanins shares one AND node, and simulation proposes further equivalences
//! for a later proof step.
//!
//! ```
//! use formal_lec::aig::{Aig, Lit};
//!
//! let mut aig = Aig::new();
//! let a = aig.new_input();
//! let b = aig.new_input();
//! let either = !aig.and(!a, !b);
//! assert_eq!(either, !aig.and(!b, !a));
//! assert_eq!(aig.and(either, !either), Lit::ZERO);
//! ```

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops;

/// An edge in one graph. The low bit complements the referenced node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(u32);

impl Lit {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    fn positive(id: usize) -> Self {
        assert!(id <= (u32::MAX >> 1) as usize, "exhausted AIG node IDs");
        Self((id as u32) << 1)
    }

    /// Packed as `(node_id << 1) | complemented_bit`.
    pub fn raw(self) -> u32 {
        self.0
    }

    /// Index into [`Aig::nodes`], independent of polarity.
    pub fn node_id(self) -> usize {
        (self.0 >> 1) as usize
    }

    pub fn is_complemented(self) -> bool {
        self.0 & 1 != 0
    }

    fn value(self, words: &[u64]) -> u64 {
        let word = words[self.node_id()];
        if self.is_complemented() {
            !word
        } else {
            word
        }
    }

    /// Read this literal from the per-node values of [`Aig::evaluate`].
    pub fn eval(self, values: &[bool]) -> bool {
        values[self.node_id()] != self.is_complemented()
    }
}

impl ops::Not for Lit {
    type Output = Self;

    fn not(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// Nodes in an AIG. Both fanins of an AND precede it in node order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Const0,
    Input,
    /// Canonical fanins in strictly increasing literal order.
    And(Lit, Lit),
}

/// An append-only graph. Use literals from the same graph for all operations.
#[derive(Clone, Debug)]
pub struct Aig {
    nodes: Vec<Node>,
    ands: HashMap<(Lit, Lit), Lit>,
    fold_complements: bool,
}

impl Default for Aig {
    fn default() -> Self {
        Self {
            nodes: vec![Node::Const0],
            ands: HashMap::new(),
            fold_complements: true,
        }
    }
}

impl Aig {
    /// Start with only node zero, which supplies both constants.
    pub fn new() -> Self {
        Self::default()
    }

    /// Build a graph for three-valued simulation. Keep `a & !a` so it can
    /// evaluate to unknown when `a` is unknown.
    pub(crate) fn for_ternary_simulation() -> Self {
        Self {
            fold_complements: false,
            ..Self::default()
        }
    }

    /// All nodes, including the constant, in topological order.
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    fn push(&mut self, node: Node) -> Lit {
        let lit = Lit::positive(self.nodes.len());
        self.nodes.push(node);
        lit
    }

    /// Allocate a fresh primary input.
    pub fn new_input(&mut self) -> Lit {
        self.push(Node::Input)
    }

    /// Fold trivial conjunctions and reuse any existing AND with these fanins.
    pub fn and(&mut self, mut lhs: Lit, mut rhs: Lit) -> Lit {
        if lhs > rhs {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        assert!(rhs.node_id() < self.nodes.len(), "unknown AIG node");
        // Both constants sort before every nonconstant literal.
        if lhs == Lit::ZERO || (self.fold_complements && lhs == !rhs) {
            return Lit::ZERO;
        }
        if lhs == Lit::ONE || lhs == rhs {
            return rhs;
        }
        if let Some(&lit) = self.ands.get(&(lhs, rhs)) {
            return lit;
        }

        let lit = self.push(Node::And(lhs, rhs));
        self.ands.insert((lhs, rhs), lit);
        lit
    }

    /// Disjunction of two literals, by De Morgan's law.
    pub fn or(&mut self, lhs: Lit, rhs: Lit) -> Lit {
        !self.and(!lhs, !rhs)
    }

    /// Exclusive disjunction: true when exactly one of the two literals is.
    pub fn xor(&mut self, lhs: Lit, rhs: Lit) -> Lit {
        let (only_lhs, only_rhs) = (self.and(lhs, !rhs), self.and(!lhs, rhs));
        self.or(only_lhs, only_rhs)
    }

    /// The root and all transitive fanins, once each, as positive literals
    /// in topological order. The explicit stack also handles deep chains.
    pub fn cone_of_influence(&self, root: Lit) -> Vec<Lit> {
        let mut cone = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(lit) = pending.pop() {
            let id = lit.node_id();
            if cone.insert(Lit::positive(id)) {
                if let Node::And(lhs, rhs) = self.nodes[id] {
                    pending.extend([lhs, rhs]);
                }
            }
        }
        cone.into_iter().collect()
    }

    // Each bit position is one input assignment shared by the entire graph.
    fn simulate_with(&self, mut input: impl FnMut(Lit) -> u64) -> Vec<u64> {
        let mut words = Vec::with_capacity(self.nodes.len());
        for (id, &node) in self.nodes.iter().enumerate() {
            let word = match node {
                Node::Const0 => 0,
                Node::Input => input(Lit::positive(id)),
                Node::And(lhs, rhs) => lhs.value(&words) & rhs.value(&words),
            };
            words.push(word);
        }
        words
    }

    fn simulate(&self, mut seed: u64) -> Vec<u64> {
        self.simulate_with(|_| next_word(&mut seed))
    }

    /// The value of every node on 64 pseudorandom input assignments for
    /// `seed`, one bit each, indexed by [`Lit::node_id`]. A node keeps its
    /// word when nodes are added to the graph.
    pub(crate) fn simulation_words(&self, seed: u64) -> Vec<u64> {
        self.simulate(seed)
    }

    /// The value of every node under one input assignment, indexed by
    /// [`Lit::node_id`]. `input` is asked for each primary input in node
    /// order, by its positive literal. Read the result with [`Lit::eval`].
    pub fn evaluate(&self, mut input: impl FnMut(Lit) -> bool) -> Vec<bool> {
        let words = self.simulate_with(|lit| u64::from(input(lit)));
        words.iter().map(|word| word & 1 != 0).collect()
    }

    /// Group literals that agree on 64 pseudorandom assignments for `seed`.
    ///
    /// Each class starts with its earliest node, positive. A later node
    /// with the opposite signature appears complemented. Classes and their
    /// members follow node order, and singletons are omitted. Matches are
    /// candidates only. They require proof before any nodes can be merged.
    pub fn simulation_classes(&self, seed: u64) -> Vec<Vec<Lit>> {
        classes_of(&self.simulate(seed), |_| true)
    }

    /// [`Aig::simulation_classes`] of the nodes `include` names, by node ID,
    /// with inputs that are known to be equal given one value: `alias` maps
    /// the ID of an input to an earlier input it equals, perhaps as its
    /// complement. It only shapes what is proposed.
    pub(crate) fn aliased_classes(
        &self,
        mut seed: u64,
        alias: &BTreeMap<usize, Lit>,
        include: &[bool],
    ) -> Vec<Vec<Lit>> {
        let mut words = Vec::with_capacity(self.nodes.len());
        for (id, &node) in self.nodes.iter().enumerate() {
            let word = match node {
                Node::Const0 => 0,
                Node::Input => {
                    let random = next_word(&mut seed);
                    alias.get(&id).map_or(random, |lit| lit.value(&words))
                }
                Node::And(lhs, rhs) => lhs.value(&words) & rhs.value(&words),
            };
            words.push(word);
        }
        classes_of(&words, |id| include[id])
    }
}

/// The classes of the nodes `include` names whose words agree, as they are or
/// complemented.
fn classes_of(words: &[u64], include: impl Fn(usize) -> bool) -> Vec<Vec<Lit>> {
    let mut leaders = HashMap::new();
    let mut classes = BTreeMap::new();
    for (id, &word) in words.iter().enumerate() {
        if !include(id) {
            continue;
        }
        let lit = Lit::positive(id);
        // A word and its inverse share a key. Allocate a class only
        // when a second node matches the first.
        let leader = *leaders.entry(word.min(!word)).or_insert(lit);
        if leader != lit {
            let member = if words[leader.node_id()] == word {
                lit
            } else {
                !lit
            };
            classes
                .entry(leader)
                .or_insert_with(|| vec![leader])
                .push(member);
        }
    }
    classes.into_values().collect()
}

// SplitMix64 (Steele, Lea and Flood, Fast Splittable Pseudorandom Number
// Generators, 2014). Fixed-width wrapping arithmetic makes seeds portable.
fn next_word(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut word = *state;
    word = (word ^ (word >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    word = (word ^ (word >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    word ^ (word >> 31)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_layout_and_inversion() {
        let mut aig = Aig::new();
        assert_eq!(aig.nodes(), &[Node::Const0]);
        assert_eq!(Lit::ZERO.raw(), 0);
        assert_eq!(Lit::ONE.raw(), 1);
        assert_eq!(!Lit::ZERO, Lit::ONE);
        let a = aig.new_input();
        let b = aig.new_input();
        assert_eq!(a.raw(), 2);
        assert_eq!((!b).raw(), 5);
        assert_eq!((!b).node_id(), b.node_id());
        assert!(a < !a && !a < b);
        assert!(!a.is_complemented());
        assert!((!a).is_complemented());
        assert_eq!(!!a, a);
    }

    #[test]
    fn folds_both_orders_and_polarities_without_allocating_nodes() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        for x in [Lit::ZERO, Lit::ONE, a, !a] {
            assert_eq!(aig.and(x, x), x);
            assert_eq!(aig.and(x, !x), Lit::ZERO);
            assert_eq!(aig.and(x, Lit::ZERO), Lit::ZERO);
            assert_eq!(aig.and(Lit::ZERO, x), Lit::ZERO);
            assert_eq!(aig.and(x, Lit::ONE), x);
            assert_eq!(aig.and(Lit::ONE, x), x);
        }
        assert_eq!(aig.nodes(), &[Node::Const0, Node::Input]);
    }

    #[test]
    fn shares_reordered_cones_but_distinguishes_edge_polarity() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let c = aig.new_input();
        let ab = aig.and(b, a);
        let root = aig.and(!ab, c);
        assert_eq!(aig.nodes()[ab.node_id()], Node::And(a, b));
        assert_eq!(aig.nodes()[root.node_id()], Node::And(c, !ab));
        let again = aig.and(a, b);
        assert_eq!(ab, again);
        assert_eq!(root, aig.and(c, !again));
        assert_eq!(aig.nodes().len(), 6);
        assert_ne!(aig.and(!a, b), ab);
        assert_eq!(aig.nodes().len(), 7);
    }

    #[test]
    fn cones_follow_shared_and_complemented_edges() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let c = aig.new_input();
        let shared = aig.and(a, b);
        let left = aig.and(!shared, c);
        let right = aig.and(shared, !c);
        let root = aig.and(!left, !right);
        assert_eq!(
            aig.cone_of_influence(!root),
            [a, b, c, shared, left, right, root]
        );
        assert_eq!(aig.cone_of_influence(!b), [b]);
        assert_eq!(aig.cone_of_influence(Lit::ONE), [Lit::ZERO]);
    }

    #[test]
    fn simulation_uses_the_seed_and_evaluates_each_bit_in_parallel() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let gate = aig.and(!a, b);
        let words = aig.simulate(0);
        assert_eq!(words, aig.simulate(0));
        assert_ne!(words, aig.simulate(1));
        assert_eq!(words[0], 0);
        let x = words[a.node_id()];
        let y = words[b.node_id()];
        assert_ne!(x, y);
        assert_eq!(words[gate.node_id()], !x & y);
        assert!(aig.simulation_classes(0).is_empty());
    }

    #[test]
    fn evaluates_one_assignment_through_complemented_edges() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let gate = aig.and(!a, b);
        let root = aig.and(!gate, a);
        for bits in 0..4 {
            let (x, y) = (bits & 1 != 0, bits & 2 != 0);
            let mut asked = Vec::new();
            let values = aig.evaluate(|input| {
                asked.push(input);
                if input == a {
                    x
                } else {
                    y
                }
            });
            assert_eq!(asked, [a, b]);
            assert_eq!(values.len(), aig.nodes().len());
            assert!(!Lit::ZERO.eval(&values) && Lit::ONE.eval(&values));
            assert_eq!((a.eval(&values), (!b).eval(&values)), (x, !y));
            assert_eq!(gate.eval(&values), !x && y);
            assert_eq!((!root).eval(&values), !x);
        }
    }

    #[test]
    fn or_and_xor_follow_their_truth_tables_and_share_nodes_in_either_order() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let (either, different) = (aig.or(a, b), aig.xor(a, b));
        for bits in 0..4 {
            let (x, y) = (bits & 1 != 0, bits & 2 != 0);
            let values = aig.evaluate(|input| if input == a { x } else { y });
            assert_eq!(
                (either.eval(&values), different.eval(&values)),
                (x || y, x != y)
            );
        }
        let (only_a, only_b) = (aig.and(a, !b), aig.and(!a, b));
        assert_eq!((aig.or(b, a), aig.xor(b, a)), (either, different));
        assert_eq!(
            aig.nodes(),
            [
                Node::Const0,
                Node::Input,
                Node::Input,
                Node::And(!a, !b),
                Node::And(a, !b),
                Node::And(!a, b),
                Node::And(!only_a, !only_b),
            ]
        );
    }

    #[test]
    fn or_and_xor_fold_trivial_inputs_without_allocating_nodes() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let (either, different) = (aig.or(a, !a), aig.xor(a, a));
        assert_eq!((either, different), (Lit::ONE, Lit::ZERO));
        assert_eq!((aig.or(a, Lit::ZERO), aig.xor(a, Lit::ZERO)), (a, a));
        assert_eq!((aig.xor(a, !a), aig.xor(!a, a)), (Lit::ONE, Lit::ONE));
        assert_eq!(aig.nodes(), &[Node::Const0, Node::Input]);
    }

    #[test]
    fn resampling_can_rule_out_a_false_candidate() {
        let mut aig = Aig::new();
        let mut all = Lit::ONE;
        for _ in 0..7 {
            let input = aig.new_input();
            all = aig.and(all, input);
        }

        // Only the all-ones assignment distinguishes this gate from zero.
        // Seed 1 misses it in 64 samples, while seed 0 includes it.
        let matches_zero = |seed| {
            aig.simulation_classes(seed)
                .iter()
                .any(|class| class[0] == Lit::ZERO && class.contains(&all))
        };
        assert!(matches_zero(1));
        assert!(!matches_zero(0));
    }

    #[test]
    fn simulation_groups_distinct_equivalent_cones_in_stable_order() {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let c = aig.new_input();
        let ab = aig.and(a, b);
        let bc = aig.and(b, c);
        let left = aig.and(ab, c);
        let right = aig.and(a, bc);
        assert_ne!(left, right);

        // !(a & b) & !(a & !b) is !a. Its complement agrees with a.
        let a_not_b = aig.and(a, !b);
        let not_a = aig.and(!ab, !a_not_b);
        let zero = aig.and(ab, !a);
        let expected = vec![vec![Lit::ZERO, zero], vec![a, !not_a], vec![left, right]];
        for seed in [0, 42, u64::MAX] {
            let classes = aig.simulation_classes(seed);
            assert_eq!(classes, expected);
            assert_eq!(aig.simulation_classes(seed), classes);
        }
    }
}
