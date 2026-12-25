//! Test circuits shared by the unit tests of several modules: a word of
//! fresh inputs, an XOR built from other gates, and an adder in two forms
//! that agree unless one carries a fault.

use crate::aig::{Aig, Lit};

// The same function from other gates: (a | b) & !(a & b).
pub(crate) fn xor_alt(aig: &mut Aig, a: Lit, b: Lit) -> Lit {
    let (any, both) = (aig.or(a, b), aig.and(a, b));
    aig.and(any, !both)
}

pub(crate) fn word(aig: &mut Aig, width: usize) -> Vec<Lit> {
    (0..width).map(|_| aig.new_input()).collect()
}

// Ripple-carry sum, low bit first, with the carry out as the last bit.
pub(crate) fn ripple_adder(aig: &mut Aig, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
    let mut carry = Lit::ZERO;
    let mut sum = Vec::new();
    for (&x, &y) in a.iter().zip(b) {
        let half = aig.xor(x, y);
        sum.push(aig.xor(half, carry));
        let (generated, propagated) = (aig.and(x, y), aig.and(half, carry));
        carry = aig.or(generated, propagated);
    }
    sum.push(carry);
    sum
}

// The same sum from majority carries and the other XOR. At the `fault`
// bit, the carry forgets the term that pairs `b` with the carry in.
pub(crate) fn majority_adder(
    aig: &mut Aig,
    a: &[Lit],
    b: &[Lit],
    fault: Option<usize>,
) -> Vec<Lit> {
    let mut carry = Lit::ZERO;
    let mut sum = Vec::new();
    for (bit, (&x, &y)) in a.iter().zip(b).enumerate() {
        let inner = xor_alt(aig, y, carry);
        sum.push(xor_alt(aig, x, inner));
        let (xy, xc, yc) = (aig.and(x, y), aig.and(x, carry), aig.and(y, carry));
        let two = aig.or(xy, xc);
        carry = if fault == Some(bit) {
            two
        } else {
            aig.or(two, yc)
        };
    }
    sum.push(carry);
    sum
}
