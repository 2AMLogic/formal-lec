//! Netlist pairs and simulator stimulus for the sequential and induction tests.

use crate::simulator::{sized, Simulator, Values};
use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{Held, Netlist};

pub(super) const GOLD_CELLS: &str = include_str!("../../fixtures/lec/gold_cells.lib");
pub(super) const GATE_CELLS: &str = include_str!("../../fixtures/lec/gate_cells.lib");
pub(super) const ADDER8_GOLD: &str = include_str!("../../fixtures/lec/adder8_gold.v");
pub(super) const ADDER8_GATE: &str = include_str!("../../fixtures/lec/adder8_gate.v");
pub(super) const COUNTER_GOLD: &str = include_str!("../../fixtures/lec/counter_gold.v");
pub(super) const COUNTER_GATE: &str = include_str!("../../fixtures/lec/counter_gate.v");
pub(super) const COUNTER_BUG: &str = include_str!("../../fixtures/lec/counter_bug.v");
pub(super) const COUNTER_LATE: &str = include_str!("../../fixtures/lec/counter_late.v");
pub(super) const FSM_BINARY: &str = include_str!("../../fixtures/lec/fsm_binary.v");
pub(super) const FSM_ONEHOT: &str = include_str!("../../fixtures/lec/fsm_onehot.v");
pub(super) const REGBANK_GOLD: &str = include_str!("../../fixtures/lec/regbank_gold.v");
pub(super) const REGBANK_SCAN: &str = include_str!("../../fixtures/lec/regbank_scan.v");
pub(super) const REGBANK_SCAN_BUG: &str = include_str!("../../fixtures/lec/regbank_scan_bug.v");
const CLOCK_GATE_CELLS: &str = include_str!("../../fixtures/lec/clock_gate_cells.lib");
pub(super) const ENABLE_GOLD: &str = include_str!("../../fixtures/lec/enable_gold.v");
pub(super) const ENABLE_GATE: &str = include_str!("../../fixtures/lec/enable_gate.v");
pub(super) const ENABLE_ICG: &str = include_str!("../../fixtures/lec/enable_icg.v");
pub(super) const ENABLE_BUG: &str = include_str!("../../fixtures/lec/enable_bug.v");
pub(super) const ENABLE_FALL_GOLD: &str = include_str!("../../fixtures/lec/enable_fall_gold.v");
pub(super) const ENABLE_FALL_GATE: &str = include_str!("../../fixtures/lec/enable_fall_gate.v");
pub(super) const ENABLE_FALL_ICG: &str = include_str!("../../fixtures/lec/enable_fall_icg.v");

/// Reference, equivalent implementation, faulty implementation and first
/// sampled cycle at which the fault can change q after one cycle of reset.
pub(super) const LATCH_PAIRS: [(&str, &str, &str, usize); 2] = [
    (
        include_str!("../../fixtures/lec/lockup_gold.v"),
        include_str!("../../fixtures/lec/lockup_gate.v"),
        include_str!("../../fixtures/lec/lockup_bug.v"),
        2,
    ),
    (
        include_str!("../../fixtures/lec/master_slave_gold.v"),
        include_str!("../../fixtures/lec/master_slave_gate.v"),
        include_str!("../../fixtures/lec/master_slave_bug.v"),
        1,
    ),
];

/// A reference netlist and a netlist under test, each with its library.
pub(super) struct Case {
    pub(super) gold: Design,
    pub(super) gold_cells: Library,
    pub(super) gate: Design,
    pub(super) gate_cells: Library,
    /// Whether the flip-flops are clocked on the falling edge of `clk`, for
    /// the simulator to step them; `None` when they are not.
    pub(super) falling: Option<bool>,
}

/// The simulator of one side, stepping its registers on the edges of `clk`
/// when `falling` names the active one.
pub(super) fn on_clock<'s>(simulator: Simulator<'s>, falling: Option<bool>) -> Simulator<'s> {
    match falling {
        Some(falling) => simulator.on_clock("clk", falling),
        None => simulator,
    }
}

impl Case {
    pub(super) fn new(gold: &str, gold_cells: &str, gate: &str, gate_cells: &str) -> Self {
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: Library::parse(gold_cells).expect("the gold library parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gate_cells: Library::parse(gate_cells).expect("the gate library parses"),
            falling: None,
        }
    }

    /// Both netlists in cells of the gold library.
    pub(super) fn gold_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, GOLD_CELLS, gate, GOLD_CELLS)
    }

    /// Both netlists in the gold and gate libraries with the clock-gate
    /// cells of [`CLOCK_GATE_CELLS`], for a gate side clock-gated on the
    /// edge of `clk` that `falling` names.
    pub(super) fn clock_gated(gold: &str, gate: &str, falling: bool) -> Self {
        Self::with_cells(gold, gate, falling, "")
    }

    pub(super) fn with_cells(gold: &str, gate: &str, falling: bool, cells: &str) -> Self {
        let body = |text: &str| {
            text.split_once('{')
                .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
                .expect("a library group")
                .to_owned()
        };
        let library = Library::parse(&format!(
            "library ( all ) {{{}\n{}\n{}\n{}}}",
            body(GOLD_CELLS),
            body(GATE_CELLS),
            body(CLOCK_GATE_CELLS),
            cells
        ))
        .expect("the merged library parses");
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gold_cells: library.clone(),
            gate_cells: library,
            falling: Some(falling),
        }
    }

    pub(super) fn netlists(&self) -> (Netlist<'_>, Netlist<'_>) {
        (
            Netlist {
                design: &self.gold,
                library: &self.gold_cells,
                top: None,
            },
            Netlist {
                design: &self.gate,
                library: &self.gate_cells,
                top: None,
            },
        )
    }

    /// Runs `traces` pseudorandom traces of `depth + 1` cycles on both
    /// netlists from one cycle of reset, and confirms that every output
    /// agrees in every cycle.
    pub(super) fn agrees_on_traces(&self, depth: usize, traces: usize) {
        let mut seed = 0x5eed_u64;
        let mut draw = || {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            seed >> 40 & 1 == 1
        };
        let ports: Vec<(String, usize)> = self.gold.modules()[0]
            .inputs()
            .filter(|net| net.name() != "clk")
            .map(|net| (net.name().to_owned(), net.width()))
            .collect();
        for _ in 0..traces {
            let reset = Some(("rst_n", false));
            let mut both = [
                on_clock(
                    Simulator::new(&self.gold.modules()[0], &self.gold_cells),
                    self.falling,
                )
                .started(&Values::new(), reset),
                on_clock(
                    Simulator::new(&self.gate.modules()[0], &self.gate_cells),
                    self.falling,
                )
                .started(&Values::new(), reset),
            ];
            for n in 0..=depth {
                let inputs: Values = ports
                    .iter()
                    .map(|(name, width)| {
                        let bits: Vec<bool> = (0..*width)
                            .map(|_| n != 0 || name != "rst_n")
                            .map(|free| free && draw())
                            .collect();
                        (name.clone(), sized(&bits))
                    })
                    .collect();
                let values: Vec<Values> = both
                    .iter_mut()
                    .map(|simulator| simulator.step(&inputs))
                    .collect();
                assert_eq!(values[0], values[1], "cycle {n} under {inputs:?}");
            }
        }
    }
}

/// The scan pins of the scan-inserted bank held off, and its scan output
/// left out: what a functional comparison of the bank asks for.
pub(super) fn scan_off() -> (Vec<Held<&'static str>>, Vec<&'static str>) {
    (
        vec![
            Held {
                input: "scan_en",
                bit: None,
                value: "1'b0",
            },
            Held {
                input: "scan_in",
                bit: None,
                value: "1'b0",
            },
        ],
        vec!["scan_out"],
    )
}

/// The register bank and its scan-inserted form, clocked on the rising edge
/// of `clk`.
pub(super) fn scan_bank(gate: &str) -> Case {
    Case {
        falling: Some(false),
        ..Case::new(REGBANK_GOLD, GOLD_CELLS, gate, GATE_CELLS)
    }
}

/// The memory clocked by the other clock, or by the complement of the
/// clock the register takes.
pub(super) fn memory_clocked(clock: &str) -> String {
    let (wires, cells, pin) = match clock {
        "clk" => ("wire q, r;", String::new(), "clk"),
        "clk2" => ("wire q, r;", String::new(), "clk2"),
        _ => (
            "wire q, r, nclk;",
            "INV i (.A(clk), .Y(nclk));".to_owned(),
            "nclk",
        ),
    };
    format!(
        "module m (input clk, input clk2, input rst_n, input d, output y);
            {wires}
            DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
            {cells}
            RAM u (.CLK({pin}), .A(q), .Q(r));
            assign y = r;
        endmodule"
    )
}
