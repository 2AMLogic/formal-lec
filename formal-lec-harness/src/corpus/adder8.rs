//! `adder8`: an 8-bit ripple-carry adder against a two-block carry-lookahead
//! adder. Equivalent over concrete inputs.

use super::{bit, outputs};
use crate::design::{Design, Direction, Expectation, FourStateVector, Pair, Port};
use crate::logic::{Bit, Signal, SignalMap};

static PORTS: &[Port] = &[
    Port {
        name: "a",
        direction: Direction::Input,
        width: 8,
    },
    Port {
        name: "b",
        direction: Direction::Input,
        width: 8,
    },
    Port {
        name: "cin",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "sum",
        direction: Direction::Output,
        width: 8,
    },
    Port {
        name: "cout",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "adder8",
    summary: "8-bit ripple-carry adder against a two-block carry-lookahead adder",
    gold: Design {
        module: "adder8_ripple",
        path: "fixtures/adder8/gold.v",
        source: include_str!("../../fixtures/adder8/gold.v"),
        ports: PORTS,
        evaluate: ripple,
    },
    gate: Design {
        module: "adder8_cla",
        path: "fixtures/adder8/gate.v",
        source: include_str!("../../fixtures/adder8/gate.v"),
        ports: PORTS,
        evaluate: lookahead,
    },
    expected: Expectation::Equivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 4] = [
    FourStateVector {
        name: "controlling_carry",
        inputs: &[("a", "8'b00000000"), ("b", "8'bxxxxxxx1"), ("cin", "1'b0")],
        gold: &[("sum", "8'bxxxxxxx1"), ("cout", "1'b0")],
        gate: &[("sum", "8'bxxxxxxx1"), ("cout", "1'b0")],
    },
    FourStateVector {
        name: "unknown_operand_bit",
        inputs: &[("a", "8'b000000x1"), ("b", "8'b00000010"), ("cin", "1'b0")],
        gold: &[("sum", "8'b00000xx1"), ("cout", "1'b0")],
        gate: &[("sum", "8'b00000xx1"), ("cout", "1'b0")],
    },
    FourStateVector {
        name: "high_impedance_carry_in",
        inputs: &[("a", "8'b000000z1"), ("b", "8'b00000010"), ("cin", "1'bz")],
        gold: &[("sum", "8'b00000xxx"), ("cout", "1'b0")],
        gate: &[("sum", "8'b00000xxx"), ("cout", "1'b0")],
    },
    FourStateVector {
        name: "reconvergent_unknown_generate",
        inputs: &[("a", "8'b1111x111"), ("b", "8'b1111x111"), ("cin", "1'b0")],
        gold: &[("sum", "8'b111xx110"), ("cout", "1'b1")],
        gate: &[("sum", "8'b111xx110"), ("cout", "1'b1")],
    },
];

fn ripple(inputs: &SignalMap) -> SignalMap {
    let (a, b) = (&inputs["a"], &inputs["b"]);
    let mut carry = inputs["cin"].bit(0).buf();
    let mut sum = Vec::with_capacity(8);
    for k in 0..8 {
        let p = a.bit(k).xor(b.bit(k));
        let g = a.bit(k).and(b.bit(k));
        sum.push(p.xor(carry));
        carry = g.or(p.and(carry));
    }
    outputs([("sum", Signal::new(sum)), ("cout", bit(carry.buf()))])
}

fn lookahead(inputs: &SignalMap) -> SignalMap {
    let (a, b) = (&inputs["a"], &inputs["b"]);
    let cin = inputs["cin"].bit(0);
    let p: Vec<Bit> = (0..8).map(|k| a.bit(k).xor(b.bit(k))).collect();
    let g: Vec<Bit> = (0..8).map(|k| a.bit(k).and(b.bit(k))).collect();
    let c1 = Bit::any([g[0], Bit::all([p[0], cin])]);
    let c2 = Bit::any([g[1], Bit::all([p[1], g[0]]), Bit::all([p[1], p[0], cin])]);
    let c3 = Bit::any([
        g[2],
        Bit::all([p[2], g[1]]),
        Bit::all([p[2], p[1], g[0]]),
        Bit::all([p[2], p[1], p[0], cin]),
    ]);
    let blk_g0 = Bit::any([
        g[3],
        Bit::all([p[3], g[2]]),
        Bit::all([p[3], p[2], g[1]]),
        Bit::all([p[3], p[2], p[1], g[0]]),
    ]);
    let blk_p0 = Bit::all([p[3], p[2], p[1], p[0]]);
    let c4 = Bit::any([blk_g0, Bit::all([blk_p0, cin])]);
    let c5 = Bit::any([g[4], Bit::all([p[4], c4])]);
    let c6 = Bit::any([g[5], Bit::all([p[5], g[4]]), Bit::all([p[5], p[4], c4])]);
    let c7 = Bit::any([
        g[6],
        Bit::all([p[6], g[5]]),
        Bit::all([p[6], p[5], g[4]]),
        Bit::all([p[6], p[5], p[4], c4]),
    ]);
    let blk_g1 = Bit::any([
        g[7],
        Bit::all([p[7], g[6]]),
        Bit::all([p[7], p[6], g[5]]),
        Bit::all([p[7], p[6], p[5], g[4]]),
    ]);
    let blk_p1 = Bit::all([p[7], p[6], p[5], p[4]]);
    let c8 = Bit::any([
        blk_g1,
        Bit::all([blk_p1, blk_g0]),
        Bit::all([blk_p1, blk_p0, cin]),
    ]);
    let carries = [cin, c1, c2, c3, c4, c5, c6, c7];
    let sum = Signal::new((0..8).map(|k| p[k].xor(carries[k])).collect());
    outputs([("sum", sum), ("cout", bit(c8.buf()))])
}
