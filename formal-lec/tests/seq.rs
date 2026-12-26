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

/// A reference netlist and a netlist under test, each with its library.
struct Case {
    gold: Design,
    gold_cells: Library,
    gate: Design,
    gate_cells: Library,
}

impl Case {
    fn new(gold: &str, gold_cells: &str, gate: &str, gate_cells: &str) -> Self {
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: Library::parse(gold_cells).expect("the gold library parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gate_cells: Library::parse(gate_cells).expect("the gate library parses"),
        }
    }

    /// Both netlists in cells of the gold library.
    fn gold_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, GOLD_CELLS, gate, GOLD_CELLS)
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
            Simulator::new(&self.gold.modules()[0], &self.gold_cells).started(initial_gold, reset),
            Simulator::new(&self.gate.modules()[0], &self.gate_cells).started(initial_gate, reset),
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
                Simulator::new(&self.gold.modules()[0], &self.gold_cells)
                    .started(&Values::new(), reset),
                Simulator::new(&self.gate.modules()[0], &self.gate_cells)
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
