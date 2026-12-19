//! `shift_tap`: an 8:1 tap that selects `data[sel]` against one whose tap is
//! off by one and selects `data[sel + 1]`, leaving the last position
//! unconnected. Not equivalent.

use super::{bit, outputs};
use crate::design::{Design, Direction, Expectation, FourStateVector, Pair, Port};
use crate::logic::{Bit, Signal, SignalMap};

static PORTS: &[Port] = &[
    Port {
        name: "data",
        direction: Direction::Input,
        width: 8,
    },
    Port {
        name: "sel",
        direction: Direction::Input,
        width: 3,
    },
    Port {
        name: "out",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "shift_tap",
    summary: "8:1 tap selecting data[sel] against a tap selecting data[sel + 1]",
    gold: Design {
        module: "shift_tap",
        path: "fixtures/shift_tap/gold.v",
        source: include_str!("../../fixtures/shift_tap/gold.v"),
        ports: PORTS,
        evaluate: tap,
    },
    gate: Design {
        module: "shift_tap_off_by_one",
        path: "fixtures/shift_tap/gate.v",
        source: include_str!("../../fixtures/shift_tap/gate.v"),
        ports: PORTS,
        evaluate: off_by_one,
    },
    expected: Expectation::NonEquivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 4] = [
    FourStateVector {
        name: "unknown_high_select_bit",
        inputs: &[("data", "8'b00000010"), ("sel", "3'bx00")],
        gold: &[("out", "1'b0")],
        gate: &[("out", "1'bx")],
    },
    FourStateVector {
        name: "unknown_low_select_bits",
        inputs: &[("data", "8'b00010000"), ("sel", "3'b0xx")],
        gold: &[("out", "1'b0")],
        gate: &[("out", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_tap",
        inputs: &[("data", "8'b0000z100"), ("sel", "3'b010")],
        gold: &[("out", "1'b1")],
        gate: &[("out", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_beyond_the_last_tap",
        inputs: &[("data", "8'bzzzzzzzz"), ("sel", "3'b111")],
        gold: &[("out", "1'bx")],
        gate: &[("out", "1'b0")],
    },
];

fn decode(sel: &Signal) -> [Bit; 8] {
    let (s0, s1, s2) = (sel.bit(0), sel.bit(1), sel.bit(2));
    let (n0, n1, n2) = (s0.not(), s1.not(), s2.not());
    [
        n2.and(n1).and(n0),
        n2.and(n1).and(s0),
        n2.and(s1).and(n0),
        n2.and(s1).and(s0),
        s2.and(n1).and(n0),
        s2.and(n1).and(s0),
        s2.and(s1).and(n0),
        s2.and(s1).and(s0),
    ]
}

fn tap(inputs: &SignalMap) -> SignalMap {
    let (data, w) = (&inputs["data"], decode(&inputs["sel"]));
    let terms = (0..8).map(|k| w[k].and(data.bit(k)));
    outputs([("out", bit(Bit::any(terms)))])
}

fn off_by_one(inputs: &SignalMap) -> SignalMap {
    let (data, w) = (&inputs["data"], decode(&inputs["sel"]));
    let terms = (0..7).map(|k| w[k].and(data.bit(k + 1)));
    outputs([("out", bit(Bit::any(terms)))])
}
