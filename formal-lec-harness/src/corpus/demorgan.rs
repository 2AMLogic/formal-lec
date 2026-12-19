//! `demorgan`: AND/OR/NOR forms against their De Morgan rewrites in NAND/NOR
//! gates. Equivalent over concrete inputs.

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
        name: "c",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "d",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "y0",
        direction: Direction::Output,
        width: 1,
    },
    Port {
        name: "y1",
        direction: Direction::Output,
        width: 1,
    },
    Port {
        name: "y2",
        direction: Direction::Output,
        width: 1,
    },
    Port {
        name: "y3",
        direction: Direction::Output,
        width: 1,
    },
];

pub(super) static PAIR: Pair = Pair {
    name: "demorgan",
    summary: "AND, OR and NOR forms against De Morgan rewrites in NAND and NOR gates",
    gold: Design {
        module: "demorgan_and_or",
        path: "fixtures/demorgan/gold.v",
        source: include_str!("../../fixtures/demorgan/gold.v"),
        ports: PORTS,
        evaluate: and_or,
    },
    gate: Design {
        module: "demorgan_nand_nor",
        path: "fixtures/demorgan/gate.v",
        source: include_str!("../../fixtures/demorgan/gate.v"),
        ports: PORTS,
        evaluate: nand_nor,
    },
    expected: Expectation::Equivalent,
    four_state: &FOUR_STATE,
};

static FOUR_STATE: [FourStateVector; 4] = [
    FourStateVector {
        name: "controlling_zeros",
        inputs: &[("a", "1'b0"), ("b", "1'bx"), ("c", "1'bx"), ("d", "1'b1")],
        gold: &[
            ("y0", "1'b0"),
            ("y1", "1'bx"),
            ("y2", "1'bx"),
            ("y3", "1'bx"),
        ],
        gate: &[
            ("y0", "1'b0"),
            ("y1", "1'bx"),
            ("y2", "1'bx"),
            ("y3", "1'bx"),
        ],
    },
    FourStateVector {
        name: "high_impedance_inputs",
        inputs: &[("a", "1'bz"), ("b", "1'b1"), ("c", "1'b0"), ("d", "1'bz")],
        gold: &[
            ("y0", "1'b0"),
            ("y1", "1'bx"),
            ("y2", "1'b0"),
            ("y3", "1'bx"),
        ],
        gate: &[
            ("y0", "1'b0"),
            ("y1", "1'bx"),
            ("y2", "1'b0"),
            ("y3", "1'bx"),
        ],
    },
    FourStateVector {
        name: "unknown_under_dominant_one",
        inputs: &[("a", "1'b1"), ("b", "1'bx"), ("c", "1'b1"), ("d", "1'b1")],
        gold: &[
            ("y0", "1'bx"),
            ("y1", "1'b1"),
            ("y2", "1'b0"),
            ("y3", "1'b1"),
        ],
        gate: &[
            ("y0", "1'bx"),
            ("y1", "1'b1"),
            ("y2", "1'b0"),
            ("y3", "1'b1"),
        ],
    },
    FourStateVector {
        name: "all_unknown",
        inputs: &[("a", "1'bx"), ("b", "1'bz"), ("c", "1'bz"), ("d", "1'bx")],
        gold: &[
            ("y0", "1'bx"),
            ("y1", "1'bx"),
            ("y2", "1'bx"),
            ("y3", "1'bx"),
        ],
        gate: &[
            ("y0", "1'bx"),
            ("y1", "1'bx"),
            ("y2", "1'bx"),
            ("y3", "1'bx"),
        ],
    },
];

fn and_or(inputs: &SignalMap) -> SignalMap {
    let (a, b, c, d) = (
        inputs["a"].bit(0),
        inputs["b"].bit(0),
        inputs["c"].bit(0),
        inputs["d"].bit(0),
    );
    outputs([
        ("y0", bit(a.and(b).and(c))),
        ("y1", bit(a.and(b).or(c.and(d)))),
        ("y2", bit(a.nor(b))),
        ("y3", bit(a.or(b).and(c.or(d)))),
    ])
}

fn nand_nor(inputs: &SignalMap) -> SignalMap {
    let (a, b, c, d) = (
        inputs["a"].bit(0),
        inputs["b"].bit(0),
        inputs["c"].bit(0),
        inputs["d"].bit(0),
    );
    let (na, nb, nc) = (a.not(), b.not(), c.not());
    outputs([
        ("y0", bit(na.or(nb).or(nc).not())),
        ("y1", bit(a.nand(b).nand(c.nand(d)))),
        ("y2", bit(na.and(nb))),
        ("y3", bit(a.nor(b).nor(c.nor(d)))),
    ])
}
