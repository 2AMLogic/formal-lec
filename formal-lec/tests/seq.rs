//! The sequential checker against original netlist pairs.
//!
//! Every witness is replayed on the cycle simulator of `common/simulator.rs`,
//! which shares nothing with the checker. A pair reported bounded equivalent
//! is also sampled on it over whole traces from reset.

#[path = "common/simulator.rs"]
mod simulator;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{
    check as check_combinational, DiagnosticKind, Limits as CombinationalLimits, Netlist,
    Report as CombinationalReport, Side,
};
use formal_lec::seq::{check, Limits, Options, Polarity, Report, Reset};
use simulator::{sized, Simulator, Values};

const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const ADDER8_GOLD: &str = include_str!("../fixtures/lec/adder8_gold.v");
const ADDER8_GATE: &str = include_str!("../fixtures/lec/adder8_gate.v");
const COUNTER_GOLD: &str = include_str!("../fixtures/lec/counter_gold.v");
const COUNTER_GATE: &str = include_str!("../fixtures/lec/counter_gate.v");
const COUNTER_BUG: &str = include_str!("../fixtures/lec/counter_bug.v");
const COUNTER_LATE: &str = include_str!("../fixtures/lec/counter_late.v");
const FSM_BINARY: &str = include_str!("../fixtures/lec/fsm_binary.v");
const FSM_ONEHOT: &str = include_str!("../fixtures/lec/fsm_onehot.v");
const CLOCK_GATE_CELLS: &str = include_str!("../fixtures/lec/clock_gate_cells.lib");
const ENABLE_GOLD: &str = include_str!("../fixtures/lec/enable_gold.v");
const ENABLE_GATE: &str = include_str!("../fixtures/lec/enable_gate.v");
const ENABLE_ICG: &str = include_str!("../fixtures/lec/enable_icg.v");
const ENABLE_BUG: &str = include_str!("../fixtures/lec/enable_bug.v");
const ENABLE_FALL_GOLD: &str = include_str!("../fixtures/lec/enable_fall_gold.v");
const ENABLE_FALL_GATE: &str = include_str!("../fixtures/lec/enable_fall_gate.v");
const ENABLE_FALL_ICG: &str = include_str!("../fixtures/lec/enable_fall_icg.v");
/// A two-bit enabled shift register kept as a hierarchy of three modules.
const SHIFT_HIER: &str = include_str!("../fixtures/lec/shift_hier.v");
/// `SHIFT_HIER` as Yosys writes it after `flatten`, unedited.
const SHIFT_FLAT: &str = include_str!("../fixtures/lec/shift_flat.v");
/// `SHIFT_HIER` with a fault in the register, two levels down.
const SHIFT_HIER_BUG: &str = include_str!("../fixtures/lec/shift_hier_bug.v");
/// `SHIFT_HIER_BUG` flattened the same way.
const SHIFT_FLAT_BUG: &str = include_str!("../fixtures/lec/shift_flat_bug.v");

/// A library beside the gold one: a flip-flop that sets, one that clears
/// from a pin, one with both controls, one whose clear reads its own state,
/// and a latch.
const MORE_CELLS: &str = r#"library ( more_cells ) {
  cell ( DFFS ) {
    ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; preset : "!SN"; }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( SN ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
  cell ( DFFC ) {
    ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "CLR"; }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( CLR ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
  cell ( DFFRS ) {
    ff ( IQ, IQN ) {
      next_state : "D";
      clocked_on : "CK";
      clear : "!RN";
      preset : "!SN";
    }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( RN ) { direction : input; }
    pin ( SN ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
  cell ( DFFX ) {
    ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN | IQN"; }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( RN ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
  cell ( LAT ) {
    latch ( IQ, IQN ) { data_in : "D"; enable : "G"; }
    pin ( D ) { direction : input; }
    pin ( G ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
}"#;

/// One recorded diagnostic: its kind, side and name.
type Recorded = (DiagnosticKind, Option<Side>, String);

/// One recorded diagnostic with its detail.
type RecordedDiagnostic = (DiagnosticKind, Option<Side>, String, String);

/// A reference netlist and a netlist under test, each with its library.
struct Case {
    gold: Design,
    gold_cells: Library,
    gate: Design,
    gate_cells: Library,
    /// Whether the flip-flops are clocked on the falling edge of `clk`, for
    /// the simulator to step them; `None` when they are not.
    falling: Option<bool>,
}

/// The simulator of one side, stepping its registers on the edges of `clk`
/// when `falling` names the active one.
fn on_clock<'s>(simulator: Simulator<'s>, falling: Option<bool>) -> Simulator<'s> {
    match falling {
        Some(falling) => simulator.on_clock("clk", falling),
        None => simulator,
    }
}

impl Case {
    fn new(gold: &str, gold_cells: &str, gate: &str, gate_cells: &str) -> Self {
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: Library::parse(gold_cells).expect("the gold library parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gate_cells: Library::parse(gate_cells).expect("the gate library parses"),
            falling: None,
        }
    }

    /// Both netlists in cells of the gold library.
    fn gold_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, GOLD_CELLS, gate, GOLD_CELLS)
    }

    /// Both netlists in the gold and gate libraries with the clock-gate
    /// cells of [`CLOCK_GATE_CELLS`] and the further `cells`, for a gate
    /// side clock-gated on the edge of `clk` that `falling` names.
    fn clock_gated(gold: &str, gate: &str, falling: bool) -> Self {
        Self::with_cells(gold, gate, falling, "")
    }

    /// The gold netlist in the gold library and the gate netlist in `cells`,
    /// on the rising edge of `clk`.
    fn cells(gold: &str, gate: &str, cells: &Library) -> Self {
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gold_cells: Library::parse(GOLD_CELLS).expect("the gold library parses"),
            gate_cells: cells.clone(),
            falling: Some(false),
        }
    }

    fn with_cells(gold: &str, gate: &str, falling: bool, cells: &str) -> Self {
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

    /// The diagnostics of a check from the reset to depth 4 that gives no
    /// verdict: kind, side, name and detail of each.
    fn refusals(&self) -> Vec<(DiagnosticKind, Option<Side>, String, String)> {
        let Report::Unknown {
            total,
            truncated,
            diagnostics,
        } = self.check("rst_n", false, 1, 4)
        else {
            panic!("the pair gives a verdict");
        };
        assert_eq!((total, truncated), (diagnostics.len(), false));
        diagnostics
            .iter()
            .map(|diagnostic| {
                (
                    diagnostic.kind,
                    diagnostic.side,
                    diagnostic.name.clone(),
                    diagnostic.detail.clone(),
                )
            })
            .collect()
    }

    /// Both netlists in the library of [`MORE_CELLS`], with the gold cells.
    fn more_cells(gold: &str, gate: &str) -> Self {
        let body = |text: &str| {
            text.split_once('{')
                .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
                .expect("a library group")
                .to_owned()
        };
        let library = format!(
            "library ( both ) {{{}\n{}}}",
            body(GOLD_CELLS),
            body(MORE_CELLS)
        );
        let library = Library::parse(&library).expect("the merged library parses");
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gold_cells: library.clone(),
            gate_cells: library,
            falling: None,
        }
    }

    fn netlists(&self) -> (Netlist<'_>, Netlist<'_>) {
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

    /// The sequential report for a reset on `input`, active high or low,
    /// held for `cycles` cycles, compared to `depth` and listing at most
    /// `listed` cycles of a witness.
    fn check_with(
        &self,
        input: &str,
        active_high: bool,
        cycles: usize,
        depth: usize,
        listed: usize,
    ) -> Report {
        let (gold, gate) = self.netlists();
        check(
            &gold,
            &gate,
            &Options {
                depth,
                limits: Limits {
                    cycles: listed,
                    ..Limits::default()
                },
                reset: Some(Reset {
                    input,
                    polarity: if active_high {
                        Polarity::ActiveHigh
                    } else {
                        Polarity::ActiveLow
                    },
                    cycles,
                }),
            },
        )
    }

    fn check(&self, input: &str, active_high: bool, cycles: usize, depth: usize) -> Report {
        self.check_with(input, active_high, cycles, depth, usize::MAX)
    }

    /// The fixtures reset: `rst_n` low for one cycle.
    fn after_reset(&self, depth: usize) -> Report {
        self.check("rst_n", false, 1, depth)
    }

    /// The report without a reset.
    fn without_reset(&self, depth: usize) -> Report {
        let (gold, gate) = self.netlists();
        check(
            &gold,
            &gate,
            &Options {
                depth,
                ..Options::default()
            },
        )
    }

    /// The combinational report.
    fn combinational(&self) -> CombinationalReport {
        let (gold, gate) = self.netlists();
        check_combinational(&gold, &gate, &CombinationalLimits::default())
    }

    /// The diagnostics of a report that must give no verdict.
    fn unknown(&self, input: &str, active_high: bool, cycles: usize) -> Vec<Recorded> {
        let Report::Unknown {
            total,
            truncated,
            diagnostics,
        } = self.check(input, active_high, cycles, 4)
        else {
            panic!("the pair gives a verdict");
        };
        assert_eq!((total, truncated), (diagnostics.len(), false));
        diagnostics
            .iter()
            .map(|diagnostic| (diagnostic.kind, diagnostic.side, diagnostic.name.clone()))
            .collect()
    }

    /// The witness of a pair that parts first at `cycle` after `cycles`
    /// cycles of reset, found at `depth` and replayed.
    fn differing(&self, cycles: usize, depth: usize, cycle: usize) -> Report {
        let report = self.check("rst_n", false, cycles, depth);
        let Report::NonEquivalent {
            cycle: found,
            truncated,
            cycles: listed,
            ..
        } = &report
        else {
            panic!("{report:?} is not a witness");
        };
        assert_eq!(*found, cycle, "{report:?}");
        assert!(!truncated, "{report:?}");
        assert_eq!(listed.len(), cycle + 1, "{report:?}");
        self.replay(&report, cycles);
        report
    }

    /// Replays the witness of `report` on both netlists after `reset_cycles`
    /// cycles of reset: the outputs agree in every cycle before the one the
    /// witness names, and in that cycle its output has the two values
    /// reported.
    fn replay(&self, report: &Report, reset_cycles: usize) {
        let Report::NonEquivalent {
            cycle,
            output,
            gold,
            gate,
            initial_gold,
            initial_gate,
            cycles,
            truncated,
        } = report
        else {
            panic!("{report:?} carries no witness");
        };
        assert!(!truncated && cycles.len() == cycle + 1);
        let reset = Some(("rst_n", false));
        let mut both = [
            on_clock(
                Simulator::new(&self.gold.modules()[0], &self.gold_cells),
                self.falling,
            )
            .started(initial_gold, reset),
            on_clock(
                Simulator::new(&self.gate.modules()[0], &self.gate_cells),
                self.falling,
            )
            .started(initial_gate, reset),
        ];
        for (n, inputs) in cycles.iter().enumerate() {
            if n < reset_cycles {
                assert_eq!(inputs["rst_n"], "1'b0", "reset is held in cycle {n}");
            }
            let values: Vec<Values> = both
                .iter_mut()
                .map(|simulator| simulator.step(inputs))
                .collect();
            if n == *cycle {
                assert_eq!(values[0][output], *gold);
                assert_eq!(values[1][output], *gate);
                assert_ne!(gold, gate);
            } else {
                assert_eq!(values[0], values[1], "cycle {n} under {inputs:?}");
            }
        }
    }

    /// Runs `traces` pseudorandom traces of `depth + 1` cycles on both
    /// netlists from one cycle of reset, and confirms that every output
    /// agrees in every cycle.
    fn agrees_on_traces(&self, depth: usize, traces: usize) {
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

#[test]
fn holds_the_counter_equivalent_to_depth_20() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    assert_eq!(
        case.after_reset(20),
        Report::BoundedEquivalent { depth: 20 }
    );
    assert_eq!(
        case.after_reset(20).to_json(),
        r#"{"verdict":"bounded_equivalent","depth":20}"#
    );
    case.agrees_on_traces(20, 8);
}

#[test]
fn finds_and_replays_the_counter_fault() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    // The count is 0 in the reset cycle and in the next, 1 in the cycle
    // after that, and the two counters part in the one after that again.
    let report = case.differing(1, 20, 3);
    let Report::NonEquivalent {
        output, gold, gate, ..
    } = &report
    else {
        unreachable!()
    };
    assert_eq!(
        (output.as_str(), gold.as_str(), gate.as_str()),
        ("count", "4'b0010", "4'b0110")
    );
    // The reset sets every register, so no register starts free, and the
    // clock is no input of the trace.
    assert!(report
        .to_json()
        .contains(r#""initial_gold":{},"initial_gate":{}"#));
    assert!(!report.to_json().contains("\"clk\""));
    case.agrees_on_traces(2, 4);
}

#[test]
fn cycle_numbers_count_the_reset_cycles() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    // Held one cycle longer, the reset delays the parting by one cycle.
    case.differing(2, 20, 4);
    assert_eq!(
        case.check("rst_n", false, 2, 3),
        Report::BoundedEquivalent { depth: 3 }
    );
    assert_eq!(case.after_reset(2), Report::BoundedEquivalent { depth: 2 });
    case.differing(1, 3, 3);
}

#[test]
fn reports_every_depth_below_the_first_difference_as_bounded_equivalent() {
    let case = Case::gold_cells(COUNTER_GOLD, COUNTER_LATE);
    // The fault shows in the step that leaves the count 3, the fifth cycle
    // from reset.
    for depth in 0..5 {
        assert_eq!(case.after_reset(depth), Report::BoundedEquivalent { depth });
    }
    case.agrees_on_traces(4, 4);
    for depth in [5, 6, 9] {
        case.differing(1, depth, 5);
    }
}

#[test]
fn compares_a_pair_whose_registers_differ() {
    let case = Case::gold_cells(FSM_BINARY, FSM_ONEHOT);
    // The combinational checker matches registers by name and gives up.
    assert!(matches!(
        case.combinational(),
        CombinationalReport::Unknown { .. }
    ));
    assert_eq!(
        case.after_reset(12),
        Report::BoundedEquivalent { depth: 12 }
    );
    case.agrees_on_traces(12, 12);
}

#[test]
fn compares_a_pair_without_registers_at_every_depth() {
    let case = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS);
    let (gold, gate) = case.netlists();
    assert_eq!(
        check(&gold, &gate, &Options::default()),
        Report::BoundedEquivalent { depth: 0 }
    );
    assert_eq!(
        check(
            &gold,
            &gate,
            &Options {
                depth: 5,
                ..Options::default()
            }
        ),
        Report::BoundedEquivalent { depth: 5 }
    );
}

#[test]
fn a_register_and_its_complement_are_equivalent_from_reset() {
    let gold = "module m (input clk, input rst_n, input d, output q);
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    endmodule";
    let gate = "module m (input clk, input rst_n, input d, output q);
        wire n, qn;
        INV i0 (.A(d), .Y(n));
        DFFS r (.D(n), .CK(clk), .SN(rst_n), .Q(qn));
        INV i1 (.A(qn), .Y(q));
    endmodule";
    let case = Case::more_cells(gold, gate);
    assert_eq!(
        case.after_reset(10),
        Report::BoundedEquivalent { depth: 10 }
    );
    // Without a reset both registers start free, and the part at once.
    let Report::NonEquivalent {
        cycle,
        initial_gate,
        ..
    } = case.check("rst_n", false, 0, 4)
    else {
        panic!("the free registers differ");
    };
    let names: Vec<&str> = initial_gate.keys().map(String::as_str).collect();
    assert_eq!((cycle, names), (0, vec!["r"]));
}

#[test]
fn a_pair_that_needs_reset_differs_without_it() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let report = case.check("rst_n", false, 0, 4);
    let Report::NonEquivalent {
        cycle,
        initial_gold,
        initial_gate,
        ..
    } = &report
    else {
        panic!("{report:?}");
    };
    assert_eq!(*cycle, 0);
    assert_eq!((initial_gold.len(), initial_gate.len()), (4, 4));
    assert_ne!(initial_gold, initial_gate);
    case.replay(&report, 0);

    // So does a copy of the counter against itself: that is what a free
    // initial value means.
    let identical = Case::gold_cells(COUNTER_GOLD, COUNTER_GOLD);
    assert!(matches!(
        identical.check("rst_n", false, 0, 4),
        Report::NonEquivalent { cycle: 0, .. }
    ));
}

#[test]
fn lists_only_the_registers_the_reset_does_not_set() {
    let source = "module m (input clk, input rst_n, input d, output [1:0] q);
        DFFR a (.D(d), .CK(clk), .RN(rst_n), .Q(q[0]));
        DFF  b (.D(d), .CK(clk), .Q(q[1]));
    endmodule";
    let case = Case::gold_cells(source, source);
    let Report::NonEquivalent {
        initial_gold,
        initial_gate,
        ..
    } = case.after_reset(4)
    else {
        panic!("the register the reset leaves free makes the copies differ");
    };
    assert_eq!(initial_gold.keys().collect::<Vec<_>>(), ["b"]);
    assert_eq!(initial_gate.keys().collect::<Vec<_>>(), ["b"]);
    assert_ne!(initial_gold["b"], initial_gate["b"]);
}

#[test]
fn reports_a_latch_a_gated_clock_and_two_clocks() {
    let latch = "module m (input g, input d, output q);
        LAT u (.D(d), .G(g), .Q(q));
    endmodule";
    let case = Case::more_cells(latch, latch);
    assert_eq!(
        case.unknown("d", true, 0),
        [
            (DiagnosticKind::Latch, Some(Side::Gold), "u".to_owned()),
            (DiagnosticKind::Latch, Some(Side::Gate), "u".to_owned())
        ]
    );

    let gated = "module m (input clk, input rst_n, input en, output q);
        wire gclk;
        AND2 u_gate (.A(clk), .B(en), .Y(gclk));
        DFFR r (.D(en), .CK(gclk), .RN(rst_n), .Q(q));
    endmodule";
    let case = Case::more_cells(gated, gated);
    assert_eq!(
        case.unknown("rst_n", false, 1),
        [
            (DiagnosticKind::GatedClock, Some(Side::Gold), "r".to_owned()),
            (DiagnosticKind::GatedClock, Some(Side::Gate), "r".to_owned())
        ]
    );

    let two_clocks = "module m (input clk, input clk2, input rst_n, input d, output q, output r);
        DFFR a (.D(d), .CK(clk), .RN(rst_n), .Q(q));
        DFFR b (.D(d), .CK(clk2), .RN(rst_n), .Q(r));
    endmodule";
    let case = Case::more_cells(two_clocks, two_clocks);
    assert_eq!(
        case.unknown("rst_n", false, 1),
        [
            (
                DiagnosticKind::MultipleClocks,
                Some(Side::Gold),
                "b".to_owned()
            ),
            (
                DiagnosticKind::MultipleClocks,
                Some(Side::Gate),
                "b".to_owned()
            )
        ]
    );

    // The same port on opposite edges, one on each side, is two clocks too.
    let rising = "module m (input clk, input rst_n, input d, output q);
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    endmodule";
    let falling = "module m (input clk, input rst_n, input d, output q);
        wire nclk;
        INV i (.A(clk), .Y(nclk));
        DFFR r (.D(d), .CK(nclk), .RN(rst_n), .Q(q));
    endmodule";
    let case = Case::more_cells(rising, falling);
    assert_eq!(
        case.unknown("rst_n", false, 1),
        [(
            DiagnosticKind::MultipleClocks,
            Some(Side::Gate),
            "r".to_owned()
        )]
    );

    let bus = rising.replace("input clk", "input [1:0] clk");
    let gold = bus.replace(".CK(clk)", ".CK(clk[0])");
    let gate = bus.replace(".CK(clk)", ".CK(clk[1])");
    let case = Case::more_cells(&gold, &gate);
    assert_eq!(
        case.unknown("rst_n", false, 1),
        [(
            DiagnosticKind::MultipleClocks,
            Some(Side::Gate),
            "r".to_owned()
        )]
    );
}

#[test]
fn reports_a_clock_port_read_as_data() {
    let source = "module m (input clk, input rst_n, input d, output q, output y);
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
        assign y = clk & d;
    endmodule";
    let bus = source
        .replace("input clk", "input [2:0] clk")
        .replace(".CK(clk)", ".CK(clk[0])");
    for source in [
        source.to_owned(),
        bus.replace("y = clk", "y = clk[0]"),
        bus.replace("y = clk", "y = clk[1]"),
    ] {
        let case = Case::more_cells(&source, &source);
        assert_eq!(
            case.unknown("rst_n", false, 1),
            [
                (
                    DiagnosticKind::ClockAsData,
                    Some(Side::Gold),
                    "y".to_owned()
                ),
                (
                    DiagnosticKind::ClockAsData,
                    Some(Side::Gate),
                    "y".to_owned()
                )
            ]
        );
    }
}

#[test]
fn reports_flip_flops_whose_clear_and_preset_can_both_be_active() {
    let source = "module m (input clk, input rst_n, input d, output q);
        DFFRS r (.D(d), .CK(clk), .RN(rst_n), .SN(rst_n), .Q(q));
    endmodule";
    let case = Case::more_cells(source, source);
    assert_eq!(
        case.unknown("rst_n", false, 1),
        [
            (
                DiagnosticKind::ClearAndPreset,
                Some(Side::Gold),
                "r".to_owned()
            ),
            (
                DiagnosticKind::ClearAndPreset,
                Some(Side::Gate),
                "r".to_owned()
            )
        ]
    );

    // With the preset tied inactive the two can never be active together.
    let tied = source.replace(".SN(rst_n)", ".SN(1'b1)");
    let case = Case::more_cells(&tied, &tied);
    assert_eq!(case.after_reset(6), Report::BoundedEquivalent { depth: 6 });
}

#[test]
fn a_control_may_read_another_register_but_not_a_circle() {
    // A reset that reaches a register through another one. The reference
    // clears `r` with the complement of a register the reset clears, and
    // reads the value that register shows in each cycle, not the one it
    // held at its start. The netlist under test clears `r` with the same
    // expression, as the active-low clear of a cell with an idle preset.
    let chain = "module m (input clk, input rst_n, input d, output q);
        wire a, na;
        DFFR s (.D(1'b1), .CK(clk), .RN(rst_n), .Q(a));
        INV i (.A(a), .Y(na));
        DFFC r (.D(d), .CK(clk), .CLR(na), .Q(q));
    endmodule";
    let same = "module m (input clk, input rst_n, input d, output q);
        wire a;
        DFFR s (.D(1'b1), .CK(clk), .RN(rst_n), .Q(a));
        DFFRS r (.D(d), .CK(clk), .RN(a), .SN(1'b1), .Q(q));
    endmodule";
    let case = Case::more_cells(chain, same);
    assert_eq!(
        case.after_reset(12),
        Report::BoundedEquivalent { depth: 12 }
    );
    case.agrees_on_traces(12, 12);

    // Clearing `r` with the port instead is not the same: the register in
    // between takes the edge at the end of the reset cycle to rise, so the
    // reference keeps `r` cleared for one cycle longer.
    let direct = "module m (input clk, input rst_n, input d, output q);
        wire a;
        DFFR s (.D(1'b1), .CK(clk), .RN(rst_n), .Q(a));
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    endmodule";
    let case = Case::more_cells(chain, direct);
    case.differing(1, 12, 2);

    let circle = "module m (input clk, input d, output q);
        wire a, b;
        DFFC r (.D(d), .CK(clk), .CLR(b), .Q(a));
        DFFC s (.D(d), .CK(clk), .CLR(a), .Q(b));
        assign q = a;
    endmodule";
    let case = Case::more_cells(circle, circle);
    // The walk settles `r` first and finds the circle when it reaches `s`.
    assert_eq!(
        case.unknown("d", true, 0),
        [
            (
                DiagnosticKind::CombinationalLoop,
                Some(Side::Gold),
                "s".to_owned()
            ),
            (
                DiagnosticKind::CombinationalLoop,
                Some(Side::Gate),
                "s".to_owned()
            )
        ]
    );

    let own = "module m (input clk, input rst_n, input d, output q);
        DFFX r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    endmodule";
    let case = Case::more_cells(own, own);
    let diagnostics = case.unknown("rst_n", false, 1);
    assert_eq!(
        diagnostics,
        [
            (
                DiagnosticKind::UnsupportedCell,
                Some(Side::Gold),
                "r".to_owned()
            ),
            (
                DiagnosticKind::UnsupportedCell,
                Some(Side::Gate),
                "r".to_owned()
            )
        ]
    );
}

#[test]
fn reports_a_reset_port_that_is_missing_or_not_one_bit() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    assert_eq!(
        case.unknown("nonesuch", false, 1),
        [(DiagnosticKind::ResetPort, None, "nonesuch".to_owned())]
    );
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    assert_eq!(
        case.unknown("count", false, 1),
        [(DiagnosticKind::ResetPort, None, "count".to_owned())]
    );
    let wide = "module m (input clk, input [1:0] rst, input d, output q);
        DFFR r (.D(d), .CK(clk), .RN(rst[0]), .Q(q));
    endmodule";
    let case = Case::gold_cells(wide, wide);
    assert_eq!(
        case.unknown("rst", false, 1),
        [(DiagnosticKind::ResetPort, None, "rst".to_owned())]
    );
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    assert_eq!(
        case.unknown("clk", false, 1),
        [(DiagnosticKind::ResetPort, None, "clk".to_owned())]
    );
}

#[test]
fn cuts_a_long_witness_at_the_limit() {
    let case = Case::gold_cells(COUNTER_GOLD, COUNTER_LATE);
    let report = case.check_with("rst_n", false, 1, 5, 2);
    let Report::NonEquivalent {
        cycles, truncated, ..
    } = &report
    else {
        panic!("{report:?}");
    };
    assert!(*truncated && cycles.len() == 2);
    // The cut keeps the first cycles, the ones from reset.
    assert_eq!(cycles[0]["rst_n"], "1'b0");
    assert_eq!(cycles[1]["rst_n"], "1'b1");
    assert!(!report.to_json().contains("\"truncated\":false"));
}

#[test]
fn without_a_reset_every_register_starts_free() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let (gold, gate) = case.netlists();
    let report = check(
        &gold,
        &gate,
        &Options {
            depth: 3,
            reset: None,
            ..Options::default()
        },
    );
    let Report::NonEquivalent {
        cycle,
        initial_gold,
        initial_gate,
        ..
    } = &report
    else {
        panic!("{report:?}");
    };
    assert_eq!(*cycle, 0);
    assert_eq!((initial_gold.len(), initial_gate.len()), (4, 4));
}

#[test]
fn gives_the_same_report_every_time() {
    let equivalent = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let different = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let unknown = Case::gold_cells(COUNTER_GOLD, FSM_ONEHOT);
    let once = different.after_reset(20).to_json();
    let diagnostics = unknown.unknown("rst_n", false, 1);
    for _ in 0..3 {
        assert_eq!(
            equivalent.after_reset(20).to_json(),
            r#"{"verdict":"bounded_equivalent","depth":20}"#
        );
        assert_eq!(different.after_reset(20).to_json(), once);
        assert_eq!(unknown.unknown("rst_n", false, 1), diagnostics);
    }
    assert!(once.starts_with(r#"{"verdict":"non_equivalent","cycle":3,"output":"count","gold":"4'b0010","gate":"4'b0110","initial_gold":{},"initial_gate":{},"cycles":["#));
}

#[test]
fn compares_outputs_by_name_whatever_order_the_ports_are_declared_in() {
    let gold = "module m (input a, input b, output x, output [1:0] w);
        assign x = a;
        assign w[1] = a;
        assign w[0] = b;
    endmodule";
    let same = "module m (input b, input a, output [1:0] w, output x);
        assign x = a;
        assign w[1] = a;
        assign w[0] = b;
    endmodule";
    let case = Case::gold_cells(gold, same);
    assert_eq!(
        case.without_reset(2),
        Report::BoundedEquivalent { depth: 2 }
    );

    // Only `x` differs, and it is declared last on the gate side.
    let other = "module m (input b, input a, output [1:0] w, output x);
        assign x = b;
        assign w[1] = a;
        assign w[0] = b;
    endmodule";
    let case = Case::gold_cells(gold, other);
    let report = case.without_reset(2);
    let Report::NonEquivalent {
        cycle: 0,
        ref output,
        ref gold,
        ref gate,
        ref cycles,
        ..
    } = report
    else {
        panic!("{report:?} is not a witness");
    };
    assert_eq!(output, "x", "{report:?}");
    assert_eq!(*gold, cycles[0]["a"], "{report:?}");
    assert_eq!(*gate, cycles[0]["b"], "{report:?}");
    assert_ne!(gold, gate);

    // The outputs are exchanged behind the same names in the opposite order.
    let gold = "module m (input a, input b, output x, output y);
        assign x = a;
        assign y = b;
    endmodule";
    let exchanged = "module m (input a, input b, output y, output x);
        assign y = a;
        assign x = b;
    endmodule";
    let case = Case::gold_cells(gold, exchanged);
    let report = case.without_reset(2);
    assert!(
        matches!(&report, Report::NonEquivalent { cycle: 0, output, .. } if output == "x"),
        "{report:?}"
    );
}

#[test]
fn holds_a_clock_gated_netlist_equivalent_to_its_enable_multiplexers() {
    // The enable multiplexers of `enable_gold.v` against the clock-gated
    // netlist, its gates made of separate cells and of one cell each. The
    // enables change from cycle to cycle, and the one of `held` depends on
    // a register value.
    for gate in [ENABLE_GATE, ENABLE_ICG] {
        let case = Case::clock_gated(ENABLE_GOLD, gate, false);
        assert_eq!(
            case.after_reset(20),
            Report::BoundedEquivalent { depth: 20 }
        );
        assert_eq!(
            case.after_reset(20).to_json(),
            r#"{"verdict":"bounded_equivalent","depth":20}"#
        );
        // Either netlist may be the one under test.
        let swapped = Case::clock_gated(gate, ENABLE_GOLD, false);
        assert_eq!(
            swapped.after_reset(20),
            Report::BoundedEquivalent { depth: 20 }
        );
        case.agrees_on_traces(20, 8);
    }
    // The mirror for the falling edge.
    for gate in [ENABLE_FALL_GATE, ENABLE_FALL_ICG] {
        let case = Case::clock_gated(ENABLE_FALL_GOLD, gate, true);
        assert_eq!(
            case.after_reset(20),
            Report::BoundedEquivalent { depth: 20 }
        );
        case.agrees_on_traces(20, 8);
    }
    // The cells are read by their functions: the gates of `enable_gate.v`
    // are a latch named like any other and an AND.

    // Without the reset the registers start free, as in any netlist, and the
    // latch of a gate is no register: only the six flip-flops start free.
    let case = Case::clock_gated(ENABLE_GATE, ENABLE_GATE, false);
    let Report::NonEquivalent { initial_gold, .. } = case.check("rst_n", false, 0, 4) else {
        panic!("the free registers differ");
    };
    assert_eq!(
        initial_gold.keys().collect::<Vec<_>>(),
        ["h0", "h1", "r0", "r1", "r2", "r3"]
    );
}

#[test]
fn finds_and_replays_a_wrong_enable_term_behind_a_clock_gate() {
    let case = Case::clock_gated(ENABLE_GOLD, ENABLE_BUG, false);
    // With the enable high in the cycle after the reset and the counter at
    // zero, the reference holds `held` and the gate loads it: the two part
    // in the next cycle.
    let report = case.differing(1, 20, 2);
    let Report::NonEquivalent {
        output,
        gold,
        gate,
        cycles,
        ..
    } = &report
    else {
        unreachable!()
    };
    assert_eq!((output.as_str(), gold.as_str()), ("held", "2'b00"));
    assert_ne!(gold, gate);
    assert_eq!(cycles[1]["en"], "1'b1");
    assert!(report
        .to_json()
        .contains(r#""initial_gold":{},"initial_gate":{}"#));
    assert!(!report.to_json().contains("\"clk\""));
    assert_eq!(case.after_reset(1), Report::BoundedEquivalent { depth: 1 });
}

/// A module over `clk`, a second clock `ck2`, the reset, the enable and the
/// data, with `body` for its logic and two outputs, `q` and `y`.
fn gated(body: &str) -> String {
    format!(
        "module m (input clk, input ck2, input rst_n, input en, input d, output q, output y);\n{body}\nendmodule"
    )
}

/// A register `r` clocked by `gclk`, cleared by the reset, and `y` at 0.
const GATED_REGISTER: &str = "DFFR r (.D(d), .CK(gclk), .RN(rst_n), .Q(q)); assign y = 1'b0;";

/// A clock gate of separate cells: the latch `gl` transparent while `clk`
/// is low, through the inverter `i`, holds `en`, and `gclk` is `clk` and
/// the latch output `lq`.
const RISING_GATE: &str = "wire nclk, lq, gclk;
    INV i (.A(clk), .Y(nclk));
    latq gl (.D(en), .E(nclk), .Q(lq));
    AND2 g (.A(clk), .B(lq), .Y(gclk));";

/// A latch with a clear, beside the other cells.
const LATCH_WITH_CLEAR: &str = r#"  cell ( latc ) {
    latch ( q_lat, q_lat_n ) { data_in : "D"; enable : "E"; clear : "CDN'"; }
    pin ( D ) { direction : input; }
    pin ( E ) { direction : input; }
    pin ( CDN ) { direction : input; }
    pin ( Q ) { direction : output; function : "q_lat"; }
  }
"#;

/// The gate cells with the integrated gate named as in the fixtures but
/// uniting the clock with the latch output where it should AND them.
const WRONG_ICG: &str = r#"library ( wrong ) {
  cell ( icg ) {
    latch ( g_lat, g_lat_n ) {
      data_in : "E";
      enable : "CLK'";
    }
    pin ( E ) { direction : input; }
    pin ( CLK ) { direction : input; }
    pin ( GCK ) { direction : output; function : "CLK | g_lat"; }
  }
}"#;

#[test]
fn refuses_every_clock_gate_but_the_one_pattern() {
    let refused = |source: &str| Case::clock_gated(source, source, false).refusals();
    let names = |diagnostics: &[RecordedDiagnostic]| -> Vec<Recorded> {
        diagnostics
            .iter()
            .map(|(kind, side, name, _)| (*kind, *side, name.clone()))
            .collect()
    };
    let detail = |diagnostics: &[RecordedDiagnostic]| -> String {
        let (_, side, _, detail) = &diagnostics[0];
        assert_eq!(*side, Some(Side::Gold));
        let (_, side, _, other) = &diagnostics[1];
        assert_eq!(*side, Some(Side::Gate));
        assert_eq!(detail, other, "both sides give the same detail");
        detail.clone()
    };

    // An enable that is not latched, by an AND and by a NAND.
    for (gate, reads) in [
        (
            "wire gclk; AND2 g (.A(clk), .B(en), .Y(gclk));",
            "`clk` & `en`",
        ),
        (
            "wire gclk; NAND2 g (.A(clk), .B(en), .Y(gclk));",
            "!`clk` | !`en`",
        ),
    ] {
        let found = refused(&gated(&format!("{gate}\n{GATED_REGISTER}")));
        assert_eq!(
            names(&found),
            [
                (DiagnosticKind::GatedClock, Some(Side::Gold), "r".to_owned()),
                (DiagnosticKind::GatedClock, Some(Side::Gate), "r".to_owned())
            ],
            "{gate}"
        );
        assert_eq!(
            detail(&found),
            format!(
                "the clock pin `CK` of cell `DFFR` reads `gclk`, {reads}: a gated clock needs a \
                 latch that holds the enable while the clock is active, and no latch holds this \
                 enable"
            ),
            "{gate}"
        );
    }

    // A latch of the wrong polarity: transparent while the clock is high,
    // behind an AND.
    let found = refused(&gated(&format!(
        "wire lq, gclk;
        latq gl (.D(en), .E(clk), .Q(lq));
        AND2 g (.A(clk), .B(lq), .Y(gclk));
        {GATED_REGISTER}"
    )));
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::ClockGate, Some(Side::Gold), "gl".to_owned()),
            (DiagnosticKind::ClockGate, Some(Side::Gate), "gl".to_owned())
        ]
    );
    assert_eq!(
        detail(&found),
        "it is transparent while the clock is high, and the gate `clk` & `gl` that clocks `r` \
         needs it transparent while the clock is low"
    );

    // A recognised look-alike with the wrong function: the clock united
    // with the latch output.
    let found = refused(&gated(
        &format!(
            "{RISING_GATE}
        OR2 o (.A(clk), .B(lq), .Y(gclk2));
        {GATED_REGISTER}"
        )
        .replace("AND2 g (.A(clk), .B(lq), .Y(gclk));", "")
        .replace("wire nclk, lq, gclk;", "wire nclk, lq, gclk2;")
        .replace(".CK(gclk)", ".CK(gclk2)"),
    ));
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::GatedClock, Some(Side::Gold), "r".to_owned()),
            (DiagnosticKind::GatedClock, Some(Side::Gate), "r".to_owned())
        ]
    );
    assert_eq!(
        detail(&found),
        "the clock pin `CK` of cell `DFFR` reads `gclk2`, `clk` | `gl`: a flip-flop is clocked by \
         the rising edge of its clock, and the gate this latch suits is `clk` & `gl`, which rises \
         on the rising edge of `clk`"
    );

    // The latch output complemented in the gate.
    let found = refused(&gated(
        &format!(
            "{RISING_GATE}
        INV j (.A(lq), .Y(nlq));
        AND2 h (.A(clk), .B(nlq), .Y(gclk2));
        {GATED_REGISTER}"
        )
        .replace("AND2 g (.A(clk), .B(lq), .Y(gclk));", "")
        .replace("wire nclk, lq, gclk;", "wire nclk, lq, nlq, gclk2;")
        .replace(".CK(gclk)", ".CK(gclk2)"),
    ));
    assert_eq!(
        detail(&found),
        "the clock pin `CK` of cell `DFFR` reads `gclk2`, `clk` & !`gl` with the latch output \
         complemented: the gate is `clk` & `gl`"
    );

    // A flip-flop clocked on the other edge of the gate.
    let found = refused(&gated(&format!(
        "{RISING_GATE}
        dfqn r (.D(d), .CP(gclk), .CDN(rst_n), .Q(q)); assign y = 1'b0;"
    )));
    assert_eq!(
        detail(&found),
        "the clock pin `CP` of cell `dfqn` reads `gclk`, !`clk` | !`gl`: a flip-flop is clocked by \
         the rising edge of its clock, and the gate this latch suits is `clk` & `gl`, which rises \
         on the rising edge of `clk`"
    );

    // A latch transparent on another input than the clock it is ANDed with.
    let found = refused(&gated(&format!(
        "wire nck2, lq, gclk;
        INV i (.A(ck2), .Y(nck2));
        latq gl (.D(en), .E(nck2), .Q(lq));
        AND2 g (.A(clk), .B(lq), .Y(gclk));
        {GATED_REGISTER}"
    )));
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::ClockGate, Some(Side::Gold), "gl".to_owned()),
            (DiagnosticKind::ClockGate, Some(Side::Gate), "gl".to_owned())
        ]
    );
    assert_eq!(
        detail(&found),
        "it is transparent while `ck2` is low, and the gate `clk` & `gl` that clocks `r` needs a \
         latch transparent while the clock `clk` is low"
    );

    // A latch with a clear.
    let with_clear = gated(&format!(
        "wire nclk, lq, gclk;
        INV i (.A(clk), .Y(nclk));
        latc gl (.D(en), .E(nclk), .CDN(rst_n), .Q(lq));
        AND2 g (.A(clk), .B(lq), .Y(gclk));
        {GATED_REGISTER}"
    ));
    let found = Case::with_cells(&with_clear, &with_clear, false, LATCH_WITH_CLEAR).refusals();
    // The latch is reported for its `clear`, and the register for a clock
    // that is then the clock and an enable no latch holds.
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::GatedClock, Some(Side::Gold), "r".to_owned()),
            (DiagnosticKind::GatedClock, Some(Side::Gate), "r".to_owned()),
            (DiagnosticKind::ClockGate, Some(Side::Gold), "gl".to_owned()),
            (DiagnosticKind::ClockGate, Some(Side::Gate), "gl".to_owned())
        ]
    );
    assert_eq!(
        detail(&[found[2].clone(), found[3].clone()]),
        "cell `latc` gives latch `gl` a `clear`, and the latch of a clock gate has neither a \
         `clear` nor a `preset`"
    );

    // The latch output read as data, by an output and by a register.
    for (reader, reads) in [
        (
            "DFFR r (.D(d), .CK(gclk), .RN(rst_n), .Q(q)); assign y = lq;",
            "is read by `y`",
        ),
        (
            "DFFR r (.D(lq), .CK(gclk), .RN(rst_n), .Q(q)); assign y = 1'b0;",
            "is read by `r`",
        ),
    ] {
        let found = refused(&gated(&format!("{RISING_GATE}\n{reader}")));
        assert_eq!(
            names(&found),
            [
                (DiagnosticKind::ClockGate, Some(Side::Gold), "gl".to_owned()),
                (DiagnosticKind::ClockGate, Some(Side::Gate), "gl".to_owned())
            ],
            "{reader}"
        );
        assert_eq!(
            detail(&found),
            format!(
                "the value of latch `gl` of cell `latq` {reads}, and the latch of a clock gate is \
                 read by its gate alone"
            ),
            "{reader}"
        );
    }

    // The gated clock driving an output: it reads the clock port as data.
    let found = refused(&gated(&format!(
        "{RISING_GATE}
        DFFR r (.D(d), .CK(gclk), .RN(rst_n), .Q(q)); assign y = gclk;"
    )));
    assert_eq!(
        names(&found),
        [
            (
                DiagnosticKind::ClockAsData,
                Some(Side::Gold),
                "y".to_owned()
            ),
            (
                DiagnosticKind::ClockAsData,
                Some(Side::Gate),
                "y".to_owned()
            )
        ]
    );
    assert_eq!(
        detail(&found),
        "its function reads the clock port `clk`, and the clock is not an input of a trace"
    );

    // The enable reading the clock port as data.
    let found = refused(&gated(&format!(
        "wire nclk, lq, gclk, en_clk;
        INV i (.A(clk), .Y(nclk));
        AND2 e (.A(en), .B(clk), .Y(en_clk));
        latq gl (.D(en_clk), .E(nclk), .Q(lq));
        AND2 g (.A(clk), .B(lq), .Y(gclk));
        {GATED_REGISTER}"
    )));
    assert_eq!(
        names(&found),
        [
            (
                DiagnosticKind::ClockAsData,
                Some(Side::Gold),
                "r".to_owned()
            ),
            (
                DiagnosticKind::ClockAsData,
                Some(Side::Gate),
                "r".to_owned()
            )
        ]
    );

    // A latch on the clock that no flip-flop is clocked through, and one on
    // an input no flip-flop is clocked by: the first could only be a gate.
    let dangling = gated(
        "wire nclk, lq;
        INV i (.A(clk), .Y(nclk));
        latq gl (.D(en), .E(nclk), .Q(lq));
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q)); assign y = 1'b0;",
    );
    let found = refused(&dangling);
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::ClockGate, Some(Side::Gold), "gl".to_owned()),
            (DiagnosticKind::ClockGate, Some(Side::Gate), "gl".to_owned())
        ]
    );
    assert_eq!(
        detail(&found),
        "latch `gl` of cell `latq` is enabled by the clock `clk`, but no flip-flop is clocked \
         through a clock gate made of it, and no other latch is modelled"
    );
    let found = refused(&dangling.replace(".E(nclk)", ".E(ck2)"));
    assert_eq!(
        names(&found),
        [
            (DiagnosticKind::Latch, Some(Side::Gold), "gl".to_owned()),
            (DiagnosticKind::Latch, Some(Side::Gate), "gl".to_owned())
        ]
    );
    assert_eq!(
        detail(&found),
        "cell `latq` holds a latch enabled by the input port `ck2`, which no flip-flop is clocked \
         by, and only the latch of a clock gate is modelled"
    );

    // Cell names play no part: the integrated gate of the fixtures, named
    // as there, is refused for uniting the clock with the latch output.
    let body = |text: &str| {
        text.split_once('{')
            .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
            .expect("a library group")
            .to_owned()
    };
    let cells = Library::parse(&format!(
        "library ( wrong ) {{{}\n{}\n{}}}",
        body(WRONG_ICG),
        body(GATE_CELLS),
        body(GOLD_CELLS)
    ))
    .expect("the library parses");
    let case = Case::cells(ENABLE_GOLD, ENABLE_ICG, &cells);
    let found = case.refusals();
    assert_eq!(
        names(&found),
        [
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "h0".to_owned()
            ),
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "h1".to_owned()
            ),
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "r0".to_owned()
            ),
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "r1".to_owned()
            ),
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "r2".to_owned()
            ),
            (
                DiagnosticKind::GatedClock,
                Some(Side::Gate),
                "r3".to_owned()
            ),
        ]
    );
    assert_eq!(
        found[2].3,
        "the clock pin `CP` of cell `dfqr` reads `count_clk`, `clk` | `u_count_gate`: a \
         flip-flop is clocked by the rising edge of its clock, and the gate this latch suits is \
         `clk` & `u_count_gate`, which rises on the rising edge of `clk`"
    );
}

#[test]
fn refuses_a_latch_one_consumer_misuses_whatever_the_instance_order() {
    // The gate of `a` is the pattern, and that of `b` ANDs the same latch
    // with another clock.
    let a = "DFFR a (.D(d), .CK(gclk), .RN(rst_n), .Q(q));";
    let b = "DFFR b (.D(d), .CK(gclk2), .RN(rst_n), .Q(y));";
    for (first, second) in [(a, b), (b, a)] {
        let source = gated(&format!(
            "{RISING_GATE}
            wire gclk2;
            AND2 h (.A(ck2), .B(lq), .Y(gclk2));
            {first}
            {second}"
        ));
        let found = Case::clock_gated(&source, &source, false).refusals();
        assert!(
            found
                .iter()
                .map(|(kind, _, name, _)| (*kind, name.as_str()))
                .eq([(DiagnosticKind::ClockGate, "gl"); 2]),
            "{found:?}"
        );
    }
}

#[test]
fn refuses_a_latch_read_that_the_enable_would_cancel() {
    // With `en` in place of the latch this is the constant 0, but the latch
    // holds the enable of the cycle before while the clock is high.
    let source = ENABLE_GATE.replace(
        "assign odd = count[3] ^ held[1];",
        "wire diff; XOR2 x (.A(en_q), .B(en), .Y(diff)); AND2 m (.A(clk), .B(diff), .Y(odd));",
    );
    let found = Case::clock_gated(&source, &source, false).refusals();
    assert!(
        found
            .iter()
            .map(|(kind, _, name, _)| (*kind, name.as_str()))
            .eq([(DiagnosticKind::ClockAsData, "odd"); 2]),
        "{found:?}"
    );
}

#[test]
fn reports_every_fault_of_the_outputs_of_a_design_without_a_clock_gate() {
    let source = "module m (input clk, input rst_n, input d, output q, output u, output c);
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
        assign c = clk;
    endmodule";
    let found = Case::clock_gated(source, source, false).refusals();
    let kinds = |kind| found.iter().filter(|(found, ..)| *found == kind).count();
    assert_eq!(
        (
            found.len(),
            kinds(DiagnosticKind::UndrivenNet),
            kinds(DiagnosticKind::ClockAsData)
        ),
        (4, 2, 2),
        "{found:?}"
    );
}

fn in_cells<'a>(design: &'a Design, cells: &'a Library) -> Netlist<'a> {
    Netlist {
        design,
        library: cells,
        top: None,
    }
}

#[test]
fn unrolls_a_hierarchy_whose_clock_and_reset_pass_through_two_levels_of_ports() {
    let cells = Library::parse(GOLD_CELLS).unwrap();
    let side = |design| in_cells(design, &cells);
    let (hier, flat, bug) = (
        Design::parse(SHIFT_HIER).unwrap(),
        Design::parse(SHIFT_FLAT).unwrap(),
        Design::parse(SHIFT_HIER_BUG).unwrap(),
    );
    // The clock and the reset reach each flip-flop through the ports of
    // `stage` and `bit_cell`: every flip-flop is clocked by `clk` itself,
    // and `rst_n` clears them. No `GatedClock`, `MultipleClocks` or
    // `ResetPort` diagnostic stands in the way.
    let reset = Options {
        depth: 8,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        ..Options::default()
    };
    assert_eq!(
        check(&side(&hier), &side(&flat), &reset),
        Report::BoundedEquivalent { depth: 8 }
    );
    assert_eq!(
        check(&side(&flat), &side(&hier), &reset),
        Report::BoundedEquivalent { depth: 8 }
    );
    // Without a reset every register starts free, on each side apart, and
    // the witness names each one by its path: the two sides part at once
    // on the free values, as any pair with a free register does.
    let free = Options {
        depth: 8,
        ..Options::default()
    };
    let report = check(&side(&hier), &side(&flat), &free);
    let Report::NonEquivalent {
        cycle: 0,
        initial_gold,
        initial_gate,
        ..
    } = &report
    else {
        panic!("{report:?}");
    };
    let registers = ["u0.c.r", "u1.c.r"];
    assert_eq!(initial_gold.keys().collect::<Vec<_>>(), registers);
    assert_eq!(initial_gate.keys().collect::<Vec<_>>(), registers);
    assert_ne!(
        initial_gold, initial_gate,
        "the free values are the solver's, apart"
    );

    // The faulty register loads without the enable. The reset releases
    // into a cycle with the enable low and data at the input, and the
    // outputs part in the next cycle.
    let report = check(&side(&bug), &side(&flat), &reset);
    let Report::NonEquivalent {
        cycle,
        output,
        cycles,
        truncated,
        initial_gold,
        initial_gate,
        ..
    } = &report
    else {
        panic!("{report:?} carries no witness");
    };
    assert_eq!((output.as_str(), *truncated), ("q", false));
    assert_eq!(cycles.len(), cycle + 1);
    assert!(
        initial_gold.is_empty() && initial_gate.is_empty(),
        "the reset sets every register"
    );
    // The witness replays on the flattened forms in the simulator, which
    // reads no hierarchy: the one Yosys flattened from the faulty design
    // for gold, and the reference for gate.
    let (flat_bug, flat_good) = (
        Design::parse(SHIFT_FLAT_BUG).unwrap(),
        Design::parse(SHIFT_FLAT).unwrap(),
    );
    let mut both = [
        Simulator::new(&flat_bug.modules()[0], &cells)
            .on_clock("clk", false)
            .started(initial_gold, Some(("rst_n", false))),
        Simulator::new(&flat_good.modules()[0], &cells)
            .on_clock("clk", false)
            .started(initial_gate, Some(("rst_n", false))),
    ];
    assert_eq!(
        both[0].registers(),
        ["u0.c.r", "u1.c.r"],
        "the registers are named by their path"
    );
    for (n, inputs) in cycles.iter().enumerate() {
        let values: Vec<Values> = both.iter_mut().map(|s| s.step(inputs)).collect();
        if n == *cycle {
            assert_ne!(values[0][output], values[1][output]);
        } else {
            assert_eq!(values[0], values[1], "cycle {n} under {inputs:?}");
        }
    }
}
