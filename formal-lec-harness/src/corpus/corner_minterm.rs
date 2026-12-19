//! `corner_minterm`: a 2-bit equality comparator built from XNOR gates
//! against a decoder-style minterm sum that is missing the `11 == 11` corner
//! minterm. Not equivalent.

use super::{bit, outputs};
use crate::design::{Design, Direction, Expectation, FourStateVector, Pair, Port};
use crate::logic::{Bit, SignalMap};

static PORTS: &[Port] = &[
    Port {
        name: "a",
        direction: Direction::Input,
        width: 2,
    },
    Port {
        name: "b",
        direction: Direction::Input,
        width: 2,
    },
    Port {
        name: "eq",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "corner_minterm",
    summary: "2-bit equality comparator against a minterm sum missing the all-ones corner",
    gold: Design {
        module: "eq2",
        path: "fixtures/corner_minterm/gold.v",
        source: include_str!("../../fixtures/corner_minterm/gold.v"),
        ports: PORTS,
        evaluate: xnor_tree,
    },
    gate: Design {
        module: "eq2_missing_corner",
        path: "fixtures/corner_minterm/gate.v",
        source: include_str!("../../fixtures/corner_minterm/gate.v"),
        ports: PORTS,
        evaluate: missing_corner,
    },
    expected: Expectation::NonEquivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 5] = [
    FourStateVector {
        name: "unknown_equality_bit",
        inputs: &[("a", "2'b01"), ("b", "2'bx1")],
        gold: &[("eq", "1'bx")],
        gate: &[("eq", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_input",
        inputs: &[("a", "2'bzz"), ("b", "2'b00")],
        gold: &[("eq", "1'bx")],
        gate: &[("eq", "1'bx")],
    },
    FourStateVector {
        name: "controlling_mismatch",
        inputs: &[("a", "2'b00"), ("b", "2'b1x")],
        gold: &[("eq", "1'b0")],
        gate: &[("eq", "1'b0")],
    },
    FourStateVector {
        name: "unknown_near_the_corner",
        inputs: &[("a", "2'b1x"), ("b", "2'b11")],
        gold: &[("eq", "1'bx")],
        gate: &[("eq", "1'b0")],
    },
    FourStateVector {
        name: "high_impedance_near_the_corner",
        inputs: &[("a", "2'bz1"), ("b", "2'b11")],
        gold: &[("eq", "1'bx")],
        gate: &[("eq", "1'b0")],
    },
];

fn xnor_tree(inputs: &SignalMap) -> SignalMap {
    let (a, b) = (&inputs["a"], &inputs["b"]);
    outputs([(
        "eq",
        bit(a.bit(0).xnor(b.bit(0)).and(a.bit(1).xnor(b.bit(1)))),
    )])
}

fn missing_corner(inputs: &SignalMap) -> SignalMap {
    let (a, b) = (&inputs["a"], &inputs["b"]);
    let (na0, na1, nb0, nb1) = (
        a.bit(0).not(),
        a.bit(1).not(),
        b.bit(0).not(),
        b.bit(1).not(),
    );
    outputs([(
        "eq",
        bit(Bit::any([
            Bit::all([na1, na0, nb1, nb0]),
            Bit::all([na1, a.bit(0), nb1, b.bit(0)]),
            Bit::all([a.bit(1), na0, b.bit(1), nb0]),
        ])),
    )])
}
