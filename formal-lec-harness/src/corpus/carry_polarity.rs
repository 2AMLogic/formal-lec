//! `carry_polarity`: a 1-bit full adder against the same adder with the
//! polarity of its carry output flipped. Not equivalent.

use super::{bit, outputs};
use crate::design::{Design, Direction, Expectation, FourStateVector, Pair, Port};
use crate::logic::SignalMap;

static PORTS: &[Port] = &[
    Port {
        name: "a",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "b",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "cin",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "sum",
        direction: Direction::Output,
        width: 1,
    },
    Port {
        name: "cout",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "carry_polarity",
    summary: "1-bit full adder against the same adder with its carry output inverted",
    gold: Design {
        module: "full_adder",
        path: "fixtures/carry_polarity/gold.v",
        source: include_str!("../../fixtures/carry_polarity/gold.v"),
        ports: PORTS,
        evaluate: full_adder,
    },
    gate: Design {
        module: "full_adder_carry_flipped",
        path: "fixtures/carry_polarity/gate.v",
        source: include_str!("../../fixtures/carry_polarity/gate.v"),
        ports: PORTS,
        evaluate: carry_flipped,
    },
    expected: Expectation::NonEquivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 3] = [
    FourStateVector {
        name: "unknown_carry_in",
        inputs: &[("a", "1'b1"), ("b", "1'b0"), ("cin", "1'bx")],
        gold: &[("sum", "1'bx"), ("cout", "1'bx")],
        gate: &[("sum", "1'bx"), ("cout", "1'bx")],
    },
    FourStateVector {
        name: "unknown_operands",
        inputs: &[("a", "1'bx"), ("b", "1'bx"), ("cin", "1'b0")],
        gold: &[("sum", "1'bx"), ("cout", "1'bx")],
        gate: &[("sum", "1'bx"), ("cout", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_carry_in_under_generating_inputs",
        inputs: &[("a", "1'b1"), ("b", "1'b1"), ("cin", "1'bz")],
        gold: &[("sum", "1'bx"), ("cout", "1'b1")],
        gate: &[("sum", "1'bx"), ("cout", "1'b0")],
    },
];

fn full_adder(inputs: &SignalMap) -> SignalMap {
    let (a, b, cin) = (inputs["a"].bit(0), inputs["b"].bit(0), inputs["cin"].bit(0));
    let p = a.xor(b);
    let carry = a.and(b).or(p.and(cin));
    outputs([("sum", bit(p.xor(cin))), ("cout", bit(carry))])
}

fn carry_flipped(inputs: &SignalMap) -> SignalMap {
    let (a, b, cin) = (inputs["a"].bit(0), inputs["b"].bit(0), inputs["cin"].bit(0));
    let p = a.xor(b);
    let carry = a.and(b).or(p.and(cin));
    outputs([("sum", bit(p.xor(cin))), ("cout", bit(carry.not()))])
}
