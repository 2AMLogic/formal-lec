//! The fixtures and helpers the two clock-gate oracle suites share,
//! `tests/clock_gate_oracle.rs` and `tests/clock_gate_induction_oracle.rs`:
//! the netlists and libraries they compare, the pairs they compare them in,
//! and the mutations of `enable_gate.v` the checker refuses. The suites
//! differ in engine, script and outcome type, which stay in each.

use std::path::PathBuf;

use formal_lec::frontend::liberty::Library;
use formal_lec_harness::oracle::{Discovery, Edge, YosysOracle};

pub const GOLD_CELLS: &str = include_str!("../../../formal-lec/fixtures/lec/gold_cells.lib");
pub const GATE_CELLS: &str = include_str!("../../../formal-lec/fixtures/lec/gate_cells.lib");
pub const CLOCK_GATE_CELLS: &str =
    include_str!("../../../formal-lec/fixtures/lec/clock_gate_cells.lib");
pub const STATETABLE_CELLS: &str =
    include_str!("../../../formal-lec/fixtures/lec/clock_gate_statetable.lib");
/// The cells of [`STATETABLE_CELLS`] as `latch` groups: what Yosys reads in
/// their place, as it reads no `statetable`.
pub const STATETABLE_MODEL: &str =
    include_str!("../../../formal-lec/fixtures/lec/clock_gate_statetable_model.lib");
pub const ENABLE_STATETABLE: &str =
    include_str!("../../../formal-lec/fixtures/lec/enable_statetable.v");
pub const ENABLE_STATETABLE_BUG: &str =
    include_str!("../../../formal-lec/fixtures/lec/enable_statetable_bug.v");
pub const ENABLE_GOLD: &str = include_str!("../../../formal-lec/fixtures/lec/enable_gold.v");
pub const ENABLE_GATE: &str = include_str!("../../../formal-lec/fixtures/lec/enable_gate.v");
pub const ENABLE_ICG: &str = include_str!("../../../formal-lec/fixtures/lec/enable_icg.v");
pub const ENABLE_BUG: &str = include_str!("../../../formal-lec/fixtures/lec/enable_bug.v");
pub const ENABLE_FALL_GOLD: &str =
    include_str!("../../../formal-lec/fixtures/lec/enable_fall_gold.v");
pub const ENABLE_FALL_GATE: &str =
    include_str!("../../../formal-lec/fixtures/lec/enable_fall_gate.v");
pub const ENABLE_FALL_ICG: &str =
    include_str!("../../../formal-lec/fixtures/lec/enable_fall_icg.v");

/// The four libraries of the fixtures as Yosys reads them, on each side: the
/// clock-gated netlists use cells from all of them.
pub const LIBRARIES: [&str; 4] = [
    "gold_cells.lib",
    "gate_cells.lib",
    "clock_gate_cells.lib",
    "clock_gate_statetable_model.lib",
];

/// A fixture pair: its name, each netlist, and the edge of `clk` that its
/// flip-flops take.
pub struct Pair {
    pub name: &'static str,
    pub gold: &'static str,
    pub gate: &'static str,
    pub edge: Edge,
}

pub const PAIRS: [Pair; 7] = [
    Pair {
        name: "enable_gold / enable_gate",
        gold: ENABLE_GOLD,
        gate: ENABLE_GATE,
        edge: Edge::Rising,
    },
    Pair {
        name: "enable_gold / enable_icg",
        gold: ENABLE_GOLD,
        gate: ENABLE_ICG,
        edge: Edge::Rising,
    },
    Pair {
        name: "enable_gold / enable_bug",
        gold: ENABLE_GOLD,
        gate: ENABLE_BUG,
        edge: Edge::Rising,
    },
    Pair {
        name: "enable_fall_gold / enable_fall_gate",
        gold: ENABLE_FALL_GOLD,
        gate: ENABLE_FALL_GATE,
        edge: Edge::Falling,
    },
    Pair {
        name: "enable_fall_gold / enable_fall_icg",
        gold: ENABLE_FALL_GOLD,
        gate: ENABLE_FALL_ICG,
        edge: Edge::Falling,
    },
    Pair {
        name: "enable_gold / enable_statetable",
        gold: ENABLE_GOLD,
        gate: ENABLE_STATETABLE,
        edge: Edge::Rising,
    },
    Pair {
        name: "enable_gold / enable_statetable_bug",
        gold: ENABLE_GOLD,
        gate: ENABLE_STATETABLE_BUG,
        edge: Edge::Rising,
    },
];

/// The four libraries as one group, for each side of a clock-gated pair: the
/// checker reads one library on a side, and reads the `statetable` cells
/// themselves.
pub fn merged_cells() -> Library {
    let body = |text: &str| {
        text.split_once('{')
            .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
            .expect("a library group")
            .to_owned()
    };
    Library::parse(&format!(
        "library ( all ) {{{}\n{}\n{}\n{}}}",
        body(GOLD_CELLS),
        body(GATE_CELLS),
        body(CLOCK_GATE_CELLS),
        body(STATETABLE_CELLS)
    ))
    .expect("the merged library parses")
}

/// `enable_gate.v` with each latch enabled by the clock itself, so that it
/// is transparent while the clock is high: the wrong phase for a gate that
/// ANDs the clock with the latch output.
pub fn wrong_phase() -> String {
    let gate = ENABLE_GATE.replace(".E(nclk)", ".E(clk)");
    assert_eq!(gate.matches(".E(clk)").count(), 2);
    gate
}

/// `enable_gate.v` with each latch replaced by a wire: the enable reaches
/// the gate, and nothing holds it while the clock is active.
pub fn no_latch() -> String {
    let gate = ENABLE_GATE
        .replace(
            "latq u_en (.D(en), .E(nclk), .Q(en_q));",
            "assign en_q = en;",
        )
        .replace(
            "latq u_hold (.D(load), .E(nclk), .Q(load_q));",
            "assign load_q = load;",
        );
    assert!(!gate.contains("latq"));
    gate
}

/// The files of a Yosys run: the two netlists and the four libraries.
pub fn files<'a>(gold: &'a str, gate: &'a str) -> [(&'static str, &'a str); 6] {
    [
        ("gold.v", gold),
        ("gate.v", gate),
        ("gold_cells.lib", GOLD_CELLS),
        ("gate_cells.lib", GATE_CELLS),
        ("clock_gate_cells.lib", CLOCK_GATE_CELLS),
        ("clock_gate_statetable_model.lib", STATETABLE_MODEL),
    ]
}

/// The Yosys executable, or `None` when there is none, with a message.
pub fn program() -> Option<PathBuf> {
    match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}
