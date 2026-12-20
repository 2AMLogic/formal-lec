//! `mux4`: a 4:1 multiplexer built as a tree of 2:1 multiplexers against a
//! decoder with an AND-OR output. Equivalent over concrete inputs; the
//! multiplexer passes an unknown select on to the data merge while the
//! decoder logic gates it into `x`.

use super::{bit, outputs};
use crate::design::{Design, Direction, Expectation, FourStateVector, Pair, Port};
use crate::logic::{Bit, SignalMap};

static PORTS: &[Port] = &[
    Port {
        name: "d",
        direction: Direction::Input,
        width: 4,
    },
    Port {
        name: "sel",
        direction: Direction::Input,
        width: 2,
    },
    Port {
        name: "y",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "mux4",
    summary:
        "4:1 multiplexer as a tree of 2:1 multiplexers against a decoder with an AND-OR output",
    gold: Design {
        module: "mux4_tree",
        path: "fixtures/mux4/gold.v",
        source: include_str!("../../fixtures/mux4/gold.v"),
        ports: PORTS,
        evaluate: tree,
    },
    gate: Design {
        module: "mux4_decoder",
        path: "fixtures/mux4/gate.v",
        source: include_str!("../../fixtures/mux4/gate.v"),
        ports: PORTS,
        evaluate: decoder,
    },
    expected: Expectation::Equivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 5] = [
    FourStateVector {
        name: "agreeing_data_under_unknown_select",
        inputs: &[("d", "4'b1010"), ("sel", "2'bx0")],
        gold: &[("y", "1'b0")],
        gate: &[("y", "1'b0")],
    },
    FourStateVector {
        name: "conflicting_data_under_unknown_select",
        inputs: &[("d", "4'b1010"), ("sel", "2'bx1")],
        gold: &[("y", "1'b1")],
        gate: &[("y", "1'bx")],
    },
    FourStateVector {
        name: "unknown_select",
        inputs: &[("d", "4'b0100"), ("sel", "2'bxx")],
        gold: &[("y", "1'bx")],
        gate: &[("y", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_data_under_known_select",
        inputs: &[("d", "4'b0z00"), ("sel", "2'b10")],
        gold: &[("y", "1'bz")],
        gate: &[("y", "1'bx")],
    },
    FourStateVector {
        name: "high_impedance_data_under_unknown_select",
        inputs: &[("d", "4'bzzzz"), ("sel", "2'b0z")],
        gold: &[("y", "1'bz")],
        gate: &[("y", "1'bx")],
    },
];

fn tree(inputs: &SignalMap) -> SignalMap {
    let (d, sel) = (&inputs["d"], &inputs["sel"]);
    let lo = Bit::select(sel.bit(0), d.bit(0), d.bit(1));
    let hi = Bit::select(sel.bit(0), d.bit(2), d.bit(3));
    outputs([("y", bit(Bit::select(sel.bit(1), lo, hi)))])
}

fn decoder(inputs: &SignalMap) -> SignalMap {
    let (d, sel) = (&inputs["d"], &inputs["sel"]);
    let (s0, s1) = (sel.bit(0), sel.bit(1));
    let (n0, n1) = (s0.not(), s1.not());
    let w = [n1.and(n0), n1.and(s0), s1.and(n0), s1.and(s0)];
    outputs([(
        "y",
        bit(Bit::any([
            w[0].and(d.bit(0)),
            w[1].and(d.bit(1)),
            w[2].and(d.bit(2)),
            w[3].and(d.bit(3)),
        ])),
    )])
}
