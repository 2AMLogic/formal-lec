//! The VCD trace of a sequential witness.
//!
//! Every file is read by the VCD reader of `common/vcd.rs`, written from the
//! standard, and every value in it is compared with the cycle simulator of
//! `common/simulator.rs`, which shares no code with the replay: at the time a
//! cycle starts, where the clock is at its active level, and at the time the
//! clock returns to its idle level.

#[path = "common/simulator.rs"]
mod simulator;
#[path = "common/vcd.rs"]
mod vcd;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{Held, Netlist};
use formal_lec::seq::trace::{self, Error, Replay, CYCLE};
use formal_lec::seq::{self, Limits, Options, Polarity, Report, Reset};
use simulator::{side_inputs, Simulator, Values};
use vcd::Vcd;

const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const COUNTER_GOLD: &str = include_str!("../fixtures/lec/counter_gold.v");
const COUNTER_GATE: &str = include_str!("../fixtures/lec/counter_gate.v");
const COUNTER_BUG: &str = include_str!("../fixtures/lec/counter_bug.v");
const COUNTER_LATE: &str = include_str!("../fixtures/lec/counter_late.v");
const REGBANK_GOLD: &str = include_str!("../fixtures/lec/regbank_gold.v");
const REGBANK_SCAN_BUG: &str = include_str!("../fixtures/lec/regbank_scan_bug.v");

/// A flip-flop with two state groups, beside the gold cells. Its registers
/// are `u.IQ` and `u.IQ2` for an instance `u`.
const TWO_GROUPS: &str = r#"library ( more_cells ) {
  cell ( DFF2 ) {
    ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
    ff ( IQ2, IQN2 ) { next_state : "E"; clocked_on : "CK"; clear : "!RN"; }
    pin ( D ) { direction : input; }
    pin ( E ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( RN ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
    pin ( Q2 ) { direction : output; function : "IQ2"; }
  }
}"#;

/// A counter clocked on the falling edge of `clk`, through an inverter.
const FALLING_GOLD: &str = "module m (input clk, input rst_n, input d, output q);
    wire nclk;
    INV i (.A(clk), .Y(nclk));
    DFFR r (.D(d), .CK(nclk), .RN(rst_n), .Q(q));
endmodule";
/// The same, with a register that is set in the first cycle after the
/// reset and complements `d` from then on. The two part in the third cycle
/// after the reset.
const FALLING_GATE: &str = "module m (input clk, input rst_n, input d, output q);
    wire nclk, nd, hold, qn;
    INV i (.A(clk), .Y(nclk));
    DFFR h (.D(1'b1), .CK(nclk), .RN(rst_n), .Q(hold));
    XOR2 x (.A(d), .B(hold), .Y(nd));
    DFFR r (.D(nd), .CK(nclk), .RN(rst_n), .Q(qn));
    assign q = qn;
endmodule";
/// A register the reset clears and one it leaves free, against itself: the
/// free register starts at two values, and the copies part in cycle 0.
const FREE: &str = "module m (input clk, input rst_n, input d, output [1:0] q);
    DFFR a (.D(d), .CK(clk), .RN(rst_n), .Q(q[0]));
    DFF b (.D(d), .CK(clk), .Q(q[1]));
endmodule";
/// A register bank over a bus declared `[3:0]`.
const BUS_GOLD: &str = "module m (input clk, input rst_n, input [3:0] d, output [3:0] q);
    wire [3:0] n;
    assign n = d;
    DFFR r0 (.D(n[0]), .CK(clk), .RN(rst_n), .Q(q[0]));
    DFFR r1 (.D(n[1]), .CK(clk), .RN(rst_n), .Q(q[1]));
    DFFR r2 (.D(n[2]), .CK(clk), .RN(rst_n), .Q(q[2]));
    DFFR r3 (.D(n[3]), .CK(clk), .RN(rst_n), .Q(q[3]));
endmodule";
/// The same bank with its bus declared `[0:3]`, and its second bit from the
/// most significant end complemented. The two part in the second cycle after
/// the reset.
const BUS_GATE: &str = "module m (input clk, input rst_n, input [3:0] d, output [0:3] q);
    wire [0:3] n;
    wire nd;
    INV i (.A(d[1]), .Y(nd));
    assign n[0] = d[3];
    assign n[1] = d[2];
    assign n[2] = nd;
    assign n[3] = d[0];
    DFFR r0 (.D(n[0]), .CK(clk), .RN(rst_n), .Q(q[0]));
    DFFR r1 (.D(n[1]), .CK(clk), .RN(rst_n), .Q(q[1]));
    DFFR r2 (.D(n[2]), .CK(clk), .RN(rst_n), .Q(q[2]));
    DFFR r3 (.D(n[3]), .CK(clk), .RN(rst_n), .Q(q[3]));
endmodule";
/// A netlist with `$` in its net names and a cell of two state groups.
const NAMES_GOLD: &str = r#"module m (input clk, input rst_n, input data$in, output q, output q2);
    wire d$late;
    DFF2 u (.D(data$in), .E(d$late), .CK(clk), .RN(rst_n), .Q(q), .Q2(q2));
    assign d$late = q;
endmodule"#;
/// The same, the second register set to 1. The two part in the second cycle
/// after the reset.
const NAMES_GATE: &str = r#"module m (input clk, input rst_n, input data$in, output q, output q2);
    DFF2 u (.D(data$in), .E(1'b1), .CK(clk), .RN(rst_n), .Q(q), .Q2(q2));
endmodule"#;
const CLOCK_GATE_CELLS: &str = include_str!("../fixtures/lec/clock_gate_cells.lib");
const ENABLE_GOLD: &str = include_str!("../fixtures/lec/enable_gold.v");
const ENABLE_BUG: &str = include_str!("../fixtures/lec/enable_bug.v");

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

    /// The gold netlist in the gold library and the clock-gated gate netlist
    /// in the three libraries of the fixtures.
    fn clock_gated(gold: &str, gate: &str) -> Self {
        let body = |text: &str| {
            text.split_once('{')
                .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
                .expect("a library group")
                .to_owned()
        };
        let cells = Library::parse(&format!(
            "library ( all ) {{{}\n{}\n{}}}",
            body(GOLD_CELLS),
            body(GATE_CELLS),
            body(CLOCK_GATE_CELLS)
        ))
        .expect("the merged library parses");
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: Library::parse(GOLD_CELLS).expect("the gold library parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gate_cells: cells,
        }
    }

    /// Both netlists in cells of the gold library.
    fn gold_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, GOLD_CELLS, gate, GOLD_CELLS)
    }

    /// Both netlists in the gold library and [`TWO_GROUPS`].
    fn two_groups(gold: &str, gate: &str) -> Self {
        let body = |text: &str| {
            text.split_once('{')
                .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
                .expect("a library group")
                .to_owned()
        };
        let library = Library::parse(&format!(
            "library ( both ) {{{}\n{}}}",
            body(GOLD_CELLS),
            body(TWO_GROUPS)
        ))
        .expect("the merged library parses");
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: library.clone(),
            gate: Design::parse(gate).expect("the gate netlist parses"),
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

    /// The options of a check with `rst_n` low for `held` cycles.
    fn options(held: usize) -> Options<'static> {
        Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: held,
            }),
            ..Options::default()
        }
    }

    /// The witness of the pair after `held` cycles of reset, found to
    /// `depth`, with the options it was found under.
    fn witness(&self, held: usize, depth: usize) -> (Options<'static>, Report) {
        let options = Self::options(held);
        let (gold, gate) = self.netlists();
        let report = seq::check(&gold, &gate, &Options { depth, ..options });
        assert!(matches!(report, Report::NonEquivalent { .. }), "{report:?}");
        (options, report)
    }

    /// The trace of `report` as a parsed file.
    fn trace(&self, options: &Options<'_>, report: &Report) -> Vcd {
        let (gold, gate) = self.netlists();
        Vcd::parse(&trace::vcd(&gold, &gate, options, report).expect("the witness traces"))
    }
}

/// The witness of a `NonEquivalent` report.
struct Witness<'a> {
    cycle: usize,
    output: &'a str,
    gold: &'a str,
    gate: &'a str,
    initial_gold: &'a Values,
    initial_gate: &'a Values,
    cycles: &'a [Values],
}

fn witness_of(report: &Report) -> Witness<'_> {
    let Report::NonEquivalent {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        truncated,
        ..
    } = report
    else {
        panic!("{report:?} carries no witness")
    };
    assert!(!truncated);
    Witness {
        cycle: *cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
    }
}

/// The digit a bit of the simulator gives: `x` when it does not settle.
fn digit(bit: Option<bool>) -> char {
    match bit {
        Some(true) => '1',
        Some(false) => '0',
        None => 'x',
    }
}

/// Replays the witness of `report` on the cycle simulator and checks every
/// net and register of both scopes of `file` against it, in every cycle, at
/// the time the cycle starts and at the time the clock returns to its idle
/// level. `clock` gives the port name, bit position from the left bound, and
/// whether the active edge is falling.
fn agrees_with_simulator(
    case: &Case,
    options: &Options<'_>,
    report: &Report,
    file: &Vcd,
    clock: Option<(&str, usize, bool)>,
) {
    agrees_with_clocked_simulator(case, options, report, file, clock, &[]);
}

/// [`agrees_with_simulator`] with the nets of the gate scope that are `x`
/// when the first cycle starts, `unknown_at_start`, which no witness gives a
/// value before the first cycle.
fn agrees_with_clocked_simulator(
    case: &Case,
    options: &Options<'_>,
    report: &Report,
    file: &Vcd,
    clock: Option<(&str, usize, bool)>,
    unknown_at_start: &[&str],
) {
    let witness = witness_of(report);
    let reset = options
        .reset
        .map(|reset| (reset.input, reset.polarity == Polarity::ActiveHigh));
    let (gold, gate) = (&case.gold.modules()[0], &case.gate.modules()[0]);
    let on_clock = |module, cells, initial| {
        let simulator = Simulator::new(module, cells);
        match clock {
            Some((name, _, falling)) => simulator.on_clock(name, falling),
            None => simulator,
        }
        .started(initial, reset)
    };
    let mut sides = [
        (
            "gold",
            gold,
            on_clock(gold, &case.gold_cells, witness.initial_gold),
        ),
        (
            "gate",
            gate,
            on_clock(gate, &case.gate_cells, witness.initial_gate),
        ),
    ];
    let idle = CYCLE / 2;
    for (cycle, inputs) in witness.cycles.iter().enumerate() {
        for (side, (scope, module, simulator)) in sides.iter().enumerate() {
            let start = CYCLE * cycle as u64;
            // The active level, and the idle one half a cycle later when
            // there is a clock: the clock itself is an input of the
            // simulator, at one level at a time.
            let times = match clock {
                Some((_, _, falling)) => vec![(!falling, start), (falling, start + idle)],
                None => vec![(false, start)],
            };
            for (level, time) in times {
                let mut given = side_inputs(inputs, side);
                if let Some((name, position, _)) = clock {
                    let width = module.net(name).unwrap().width();
                    let mut word = vec!['x'; width];
                    word[position] = digit(Some(level));
                    given.insert(
                        name.to_owned(),
                        format!("{width}'b{}", word.iter().collect::<String>()),
                    );
                }
                for net in module.nets() {
                    let variable = file.find(&format!("{scope}.{}", net.name()));
                    let value = file.value(variable, time);
                    assert_eq!(value.len(), net.width(), "{scope}.{} at {time}", net.name());
                    if *scope == "gate"
                        && cycle == 0
                        && time == start
                        && unknown_at_start.contains(&net.name())
                    {
                        assert_eq!(
                            value,
                            "x".repeat(net.width()),
                            "{scope}.{} at {time}",
                            net.name()
                        );
                        continue;
                    }
                    let digits: String = net
                        .bits()
                        .map(|bit| module.location(bit).expect("the bit is in the module").1)
                        .map(|index| digit(simulator.net_value(&given, net.name(), index)))
                        .collect();
                    assert_eq!(
                        value,
                        digits,
                        "{scope}.{} in cycle {cycle} at time {time}",
                        net.name()
                    );
                }
                let shown = simulator.shows(&given);
                for (name, value) in simulator.registers().iter().zip(&shown) {
                    let variable = file.find(&format!("{scope}.{name}"));
                    assert_eq!(
                        file.value(variable, time),
                        digit(Some(*value)).to_string(),
                        "{scope}.{name} in cycle {cycle} at time {time}"
                    );
                }
            }
        }
        for (side, (_, _, simulator)) in sides.iter_mut().enumerate() {
            let inputs = side_inputs(inputs, side);
            simulator.step(&inputs);
        }
    }
}

#[test]
fn the_counter_difference_is_at_its_cycle_in_the_file() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (options, report) = case.witness(1, 20);
    let witness = witness_of(&report);
    // The count is 0 in the reset cycle and in the next, 1 in the cycle
    // after that, and the two counters part in the one after that again.
    assert_eq!(
        (witness.cycle, witness.output, witness.gold, witness.gate),
        (3, "count", "4'b0010", "4'b0110")
    );
    let file = case.trace(&options, &report);

    // One scope per side, each the nets of the module in declaration order
    // and then its registers, the clock first among the inputs.
    let paths: Vec<String> = file
        .variables()
        .iter()
        .map(|variable| format!("{}.{}", variable.scope, variable.name))
        .collect();
    assert_eq!(
        paths,
        [
            "gold.clk",
            "gold.rst_n",
            "gold.en",
            "gold.count",
            "gold.wrap",
            "gold.t",
            "gold.nxt",
            "gold.count_reg_0",
            "gold.count_reg_1",
            "gold.count_reg_2",
            "gold.count_reg_3",
            "gate.clk",
            "gate.rst_n",
            "gate.en",
            "gate.count",
            "gate.wrap",
            "gate.c1n",
            "gate.t2",
            "gate.c3n",
            "gate.qn",
            "gate.nxt",
            "gate.count_reg_0",
            "gate.count_reg_1",
            "gate.count_reg_2",
            "gate.count_reg_3",
        ]
    );
    let kinds: Vec<(&str, Option<(i32, i32)>)> = file
        .variables()
        .iter()
        .filter(|variable| variable.scope == "gold")
        .map(|variable| (variable.kind.as_str(), variable.range))
        .collect();
    assert_eq!(
        kinds,
        [
            ("wire", None),
            ("wire", None),
            ("wire", None),
            ("wire", Some((3, 0))),
            ("wire", None),
            ("wire", Some((3, 1))),
            ("wire", Some((3, 0))),
            ("reg", None),
            ("reg", None),
            ("reg", None),
            ("reg", None),
        ]
    );

    // Cycle `n` starts at time `10 * n`, and the clock returns to its idle
    // level half a cycle later: the file holds the four cycles of the
    // witness and no more.
    assert_eq!(file.times(), [0, 5, 10, 15, 20, 25, 30, 35]);

    // The reported output is equal in every cycle before the reported one,
    // and differs in it, with the reported values.
    let (gold, gate) = (file.find("gold.count"), file.find("gate.count"));
    let digits = |value: &str| value.split_once("'b").unwrap().1.to_owned();
    for cycle in 0..witness.cycle {
        for time in [CYCLE * cycle as u64, CYCLE * cycle as u64 + CYCLE / 2] {
            assert_eq!(
                file.value(gold, time),
                file.value(gate, time),
                "cycle {cycle}"
            );
        }
    }
    let time = CYCLE * witness.cycle as u64;
    assert_eq!(file.value(gold, time), digits(witness.gold));
    assert_eq!(file.value(gate, time), digits(witness.gate));
    for time in [time, time + CYCLE / 2] {
        assert_ne!(file.value(gold, time), file.value(gate, time));
    }

    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));
}

#[test]
fn replay_toggles_the_connected_bit_of_a_clock_bus() {
    let clock_bus = |source: &str, range: &str, select: &str| {
        source
            .replace("wire       clk", &format!("wire {range} clk"))
            .replace(
                ");\n    wire",
                &format!(");\n    wire actual_clock;\n    assign actual_clock = clk[{select}];\n    wire"),
            )
            .replace("(clk)", "(actual_clock)")
    };
    let gold = clock_bus(COUNTER_GOLD, "[1:0]", "0");
    let gate = clock_bus(COUNTER_BUG, "[0:1]", "1");
    let case = Case::new(&gold, GOLD_CELLS, &gate, GATE_CELLS);
    let (options, report) = case.witness(1, 20);
    let witness = witness_of(&report);
    assert_eq!((witness.cycle, witness.output), (3, "count"));
    assert!(witness
        .cycles
        .iter()
        .all(|inputs| !inputs.contains_key("clk")));
    let file = case.trace(&options, &report);
    assert_eq!(file.variables()[file.find("gold.clk")].range, Some((1, 0)));
    assert_eq!(file.variables()[file.find("gate.clk")].range, Some((0, 1)));
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 1, false)));
}

#[test]
fn every_net_and_register_equals_the_simulator_at_both_clock_levels() {
    // A falling-edge design whose nets derive from the clock through an
    // inverter.
    let case = Case::gold_cells(FALLING_GOLD, FALLING_GATE);
    let (options, report) = case.witness(1, 12);
    assert_eq!(witness_of(&report).cycle, 3);
    let file = case.trace(&options, &report);
    // The clock is low when a cycle starts and high half a cycle later, and
    // the inverter's output the other way round.
    for cycle in 0..=witness_of(&report).cycle {
        let start = CYCLE * cycle as u64;
        assert_eq!(file.value(file.find("gold.clk"), start), "0");
        assert_eq!(file.value(file.find("gold.clk"), start + CYCLE / 2), "1");
        assert_eq!(file.value(file.find("gold.nclk"), start), "1");
        assert_eq!(file.value(file.find("gold.nclk"), start + CYCLE / 2), "0");
        assert_eq!(file.value(file.find("gate.nclk"), start + CYCLE / 2), "0");
    }
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, true)));

    // A register that starts free.
    let case = Case::gold_cells(FREE, FREE);
    let (options, report) = case.witness(1, 4);
    let witness = witness_of(&report);
    assert_eq!(witness.cycle, 0);
    assert_ne!(witness.initial_gold["b"], witness.initial_gate["b"]);
    let file = case.trace(&options, &report);
    let (gold, gate) = (file.find("gold.b"), file.find("gate.b"));
    assert_eq!(
        file.value(gold, 0),
        digit(Some(witness.initial_gold["b"] == "1'b1")).to_string()
    );
    assert_eq!(
        file.value(gate, 0),
        digit(Some(witness.initial_gate["b"] == "1'b1")).to_string()
    );
    // The register the reset clears shows the value of the reset, as the
    // simulator finds it without being told.
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));

    // Buses declared `[3:0]` on one side and `[0:3]` on the other.
    let case = Case::gold_cells(BUS_GOLD, BUS_GATE);
    let (options, report) = case.witness(1, 8);
    let witness = witness_of(&report);
    assert_eq!((witness.cycle, witness.output), (2, "q"));
    let file = case.trace(&options, &report);
    let ranges: Vec<Option<(i32, i32)>> = ["gold.q", "gold.n", "gate.q", "gate.n", "gate.nd"]
        .iter()
        .map(|path| file.variables()[file.find(path)].range)
        .collect();
    assert_eq!(
        ranges,
        [Some((3, 0)), Some((3, 0)), Some((0, 3)), Some((0, 3)), None]
    );
    // The second bit from the most significant end differs, and is the only
    // one to.
    let (gold, gate) = (
        file.value(file.find("gold.q"), 20),
        file.value(file.find("gate.q"), 20),
    );
    assert_eq!(gold.len(), 4);
    assert_eq!(
        gold.bytes()
            .zip(gate.bytes())
            .filter(|(a, b)| a != b)
            .count(),
        1
    );
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));
}

#[test]
fn a_bit_that_nothing_drives_is_x_and_does_not_stop_the_trace() {
    // Nets that no compared function reads: one nothing drives, a bus of
    // which nothing drives the last bit, a net that reads the first and one
    // that masks it behind a constant.
    let extra = "
    wire dangling;
    wire [3:0] half;
    assign half[3:1] = count[3:1];
    wire reads, masked, clock_or, inverted_and, opposites;
    assign reads = dangling & en;
    assign masked = dangling & 1'b0;
    or (clock_or, dangling, clk);
    NAND2 i (.A(en), .B(dangling), .Y(inverted_and));
    assign opposites = dangling & ~dangling;
";
    let gold = COUNTER_GOLD.replace("endmodule", &format!("{extra}endmodule"));
    let case = Case::new(&gold, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (options, mut report) = case.witness(1, 20);
    // Reset masks en in cycle 0, so we can exercise both values without
    // depending on how the solver assigns an unconstrained input.
    let Report::NonEquivalent { cycles, .. } = &mut report else {
        unreachable!()
    };
    cycles[0].insert("en".to_owned(), "1'b0".to_owned());
    assert_eq!(cycles[1]["en"], "1'b1");
    assert_eq!(witness_of(&report).cycle, 3);
    let file = case.trace(&options, &report);

    for time in file.times() {
        let enabled = file.value(file.find("gold.en"), *time) == "1";
        let clock_high = *time % CYCLE == 0;
        for (net, expected) in [
            ("dangling", "x"),
            ("masked", "0"),
            ("opposites", "x"),
            ("reads", if enabled { "x" } else { "0" }),
            ("inverted_and", if enabled { "x" } else { "1" }),
            ("clock_or", if clock_high { "1" } else { "x" }),
        ] {
            assert_eq!(
                file.value(file.find(&format!("gold.{net}")), *time),
                expected,
                "{net} at {time}"
            );
        }
        let count = file.value(file.find("gold.count"), *time);
        assert_eq!(
            file.value(file.find("gold.half"), *time),
            format!("{}x", &count[..3])
        );
    }
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));

    // A loop that no compared function cuts is a diagnostic of the checker,
    // which the report did not hold as its compared cones do not read it.
    let looped = COUNTER_GOLD.replace(
        "endmodule",
        "    wire la, lb;\n    assign la = ~lb;\n    assign lb = ~la;\nendmodule",
    );
    let case = Case::new(&looped, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (options, report) = case.witness(1, 20);
    let (gold, gate) = case.netlists();
    let error = trace::vcd(&gold, &gate, &options, &report).unwrap_err();
    assert_eq!(
        error,
        Error::Unknown {
            total: 1,
            truncated: false,
            diagnostics: vec![formal_lec::lec::Diagnostic {
                kind: formal_lec::lec::DiagnosticKind::CombinationalLoop,
                side: Some(formal_lec::lec::Side::Gold),
                name: "la".to_owned(),
                detail: "the bit depends on itself through no state element".to_owned(),
            }],
        }
    );
}

#[test]
fn names_with_a_dollar_and_a_dotted_register_name_are_written_as_they_are() {
    let case = Case::two_groups(NAMES_GOLD, NAMES_GATE);
    let (options, report) = case.witness(1, 8);
    assert_eq!(witness_of(&report).cycle, 2);
    let file = case.trace(&options, &report);
    let paths: Vec<&str> = file
        .variables()
        .iter()
        .filter(|variable| variable.scope == "gold")
        .map(|variable| variable.name.as_str())
        .collect();
    assert_eq!(
        paths,
        ["clk", "rst_n", "data$in", "q", "q2", "d$late", "u.IQ", "u.IQ2"]
    );
    assert_eq!(file.variables()[file.find("gate.u.IQ2")].kind, "reg");
    // The file spells them as the reports do.
    let text = trace::vcd(&case.netlists().0, &case.netlists().1, &options, &report).unwrap();
    assert!(text.contains("$var wire 1 % data$in $end\n"));
    assert!(text.contains("$var reg 1 ) u.IQ $end\n"));
    assert!(text.contains("$var reg 1 * u.IQ2 $end\n"));
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));
}

#[test]
fn more_variables_than_one_identifier_character_can_number_get_their_own_codes() {
    // A hundred internal nets between the input and the outputs.
    let mut source = String::from("module m (input a, input b, output y, output z);\n");
    for index in 0..100 {
        source.push_str(&format!(
            "wire n{index};\nassign n{index} = a ^ b ^ 1'b{};\n",
            index % 2
        ));
    }
    source.push_str("assign y = n0 & n99;\nassign z = n0 | n99;\nendmodule\n");
    let gate = source.replace("assign z = n0 | n99;", "assign z = n0 & n99;");
    let case = Case::gold_cells(&source, &gate);
    let options = Options::default();
    let (gold_netlist, gate_netlist) = case.netlists();
    let report = seq::check(&gold_netlist, &gate_netlist, &options);
    assert_eq!(
        (witness_of(&report).cycle, witness_of(&report).output),
        (0, "z")
    );
    let file = case.trace(&options, &report);
    // 104 variables per scope, 208 in all, under as many distinct codes,
    // which the reader refuses to see shared.
    assert_eq!(file.variables().len(), 208);
    let codes: std::collections::BTreeSet<&str> = file
        .variables()
        .iter()
        .map(|variable| variable.code.as_str())
        .collect();
    assert_eq!(codes.len(), 208);
    // The first 92 codes are one character, the rest two.
    assert_eq!(file.variables()[91].code, "~");
    assert_eq!(file.variables()[92].code, "\"!");
    assert!(codes.iter().all(|code| code.len() <= 2));
    // The nets are read back under their own codes: `n57` is the complement
    // of `n0`.
    assert_ne!(
        file.value(file.find("gate.n57"), 0),
        file.value(file.find("gate.n0"), 0)
    );
    assert_eq!(file.times(), [0]);
}

#[test]
fn a_witness_that_does_not_replay_to_the_reported_difference_is_refused() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (gold, gate) = case.netlists();
    let (options, report) = case.witness(1, 20);
    let agrees = Err(Error::Replay(Replay::Agrees));
    let traced = |report: &Report| trace::vcd(&gold, &gate, &options, report);

    // An input bit changed so that the counters do not reach the parting:
    // with the enable low in cycle 1 the count is 1 on both sides in cycle 3.
    let mut changed = report.clone();
    let Report::NonEquivalent { cycles, .. } = &mut changed else {
        unreachable!()
    };
    cycles[1].insert("en".to_owned(), "1'b0".to_owned());
    assert_eq!(traced(&changed), agrees);

    // Changed so that the parting moves to a cycle the witness does not
    // hold: the enable low in cycle 2 holds the count at 1 on both sides.
    let mut moved = report.clone();
    let Report::NonEquivalent { cycles, .. } = &mut moved else {
        unreachable!()
    };
    cycles[2].insert("en".to_owned(), "1'b0".to_owned());
    assert_eq!(traced(&moved), agrees);

    // A cycle that is not the first one of the difference: the witness cut
    // to its cycles does not differ there.
    let mut cycle = report.clone();
    if let Report::NonEquivalent {
        cycle: at, cycles, ..
    } = &mut cycle
    {
        *at = 2;
        cycles.truncate(3);
    }
    assert_eq!(traced(&cycle), agrees);

    // A report shaped as no report of `check` is: a cycle the witness does
    // not reach, or more cycles than the cycle needs.
    let mut cycle = report.clone();
    if let Report::NonEquivalent { cycle: at, .. } = &mut cycle {
        *at = 4;
    }
    assert_eq!(
        traced(&cycle),
        Err(Error::Cycles {
            listed: 4,
            cycle: 4
        })
    );
    let mut cycle = report.clone();
    if let Report::NonEquivalent { cycle: at, .. } = &mut cycle {
        *at = 2;
    }
    assert_eq!(
        traced(&cycle),
        Err(Error::Cycles {
            listed: 4,
            cycle: 2
        })
    );
    let mut cycle = report.clone();
    if let Report::NonEquivalent { cycle: at, .. } = &mut cycle {
        *at = usize::MAX;
    }
    assert_eq!(
        traced(&cycle),
        Err(Error::Cycles {
            listed: 4,
            cycle: usize::MAX
        })
    );
    let max = usize::MAX;
    assert_eq!(
        traced(&cycle).unwrap_err().to_string(),
        format!(
            "the witness lists 4 cycles from the first, and a difference in cycle {max} needs {}",
            max as u128 + 1
        )
    );

    // Other values for the output, the sides swapped, or another output of
    // the cycle.
    let mut values = report.clone();
    if let Report::NonEquivalent { gold, .. } = &mut values {
        *gold = "4'b0011".to_owned();
    }
    assert_eq!(
        traced(&values),
        Err(Error::Replay(Replay::Values {
            gold: "4'b0010".to_owned(),
            gate: "4'b0110".to_owned()
        }))
    );
    let mut swapped = report.clone();
    if let Report::NonEquivalent { gold, gate, .. } = &mut swapped {
        std::mem::swap(gold, gate);
    }
    assert_eq!(traced(&swapped), traced(&values));
    let mut output = report.clone();
    if let Report::NonEquivalent {
        output, gold, gate, ..
    } = &mut output
    {
        *output = "wrap".to_owned();
        *gold = "1'b0".to_owned();
        *gate = "1'b1".to_owned();
    }
    assert_eq!(
        traced(&output),
        Err(Error::Replay(Replay::Differs {
            cycle: 3,
            output: "count".to_owned(),
            gold: "4'b0010".to_owned(),
            gate: "4'b0110".to_owned()
        }))
    );

    // The witness of another pair, which parts in a later cycle: the
    // counters differ in cycle 3, before the cycle it names.
    let late = Case::gold_cells(COUNTER_GOLD, COUNTER_LATE);
    let (_, later) = late.witness(1, 20);
    assert_eq!(witness_of(&later).cycle, 5);
    assert_eq!(traced(&later), traced(&output));
    // An initial value for a register that does not start free changes
    // nothing: only the free registers read theirs.
    let mut initial = report.clone();
    if let Report::NonEquivalent { initial_gate, .. } = &mut initial {
        initial_gate.insert("nonesuch".to_owned(), "1'b1".to_owned());
    }
    assert_eq!(
        traced(&initial),
        Ok(trace::vcd(&gold, &gate, &options, &report).unwrap())
    );

    // A name the netlists do not hold.
    let mut output = report.clone();
    if let Report::NonEquivalent { output, .. } = &mut output {
        output.push('x');
    }
    assert_eq!(
        traced(&output),
        Err(Error::Output {
            name: "countx".to_owned()
        })
    );
    // A value that is not a sized binary constant of the width of its port.
    let mut value = report.clone();
    if let Report::NonEquivalent { cycles, .. } = &mut value {
        cycles[3].insert("en".to_owned(), "1".to_owned());
    }
    assert_eq!(
        traced(&value),
        Err(Error::Value {
            name: "en".to_owned(),
            value: "1".to_owned(),
            width: 1
        })
    );
    let mut value = report.clone();
    if let Report::NonEquivalent { gold, .. } = &mut value {
        *gold = "4'b00x0".to_owned();
    }
    assert_eq!(
        traced(&value),
        Err(Error::Value {
            name: "count".to_owned(),
            value: "4'b00x0".to_owned(),
            width: 4
        })
    );

    // A reset that is not held where the options hold it, a value missing,
    // and a register that starts free without one.
    let mut reset = report.clone();
    if let Report::NonEquivalent { cycles, .. } = &mut reset {
        cycles[0].insert("rst_n".to_owned(), "1'b1".to_owned());
    }
    assert_eq!(
        traced(&reset),
        Err(Error::Reset {
            cycle: 0,
            name: "rst_n".to_owned()
        })
    );
    let mut missing = report.clone();
    if let Report::NonEquivalent { cycles, .. } = &mut missing {
        cycles[2].remove("en");
    }
    assert_eq!(
        traced(&missing),
        Err(Error::Missing {
            cycle: Some(2),
            name: "en".to_owned()
        })
    );
    let free = Case::gold_cells(FREE, FREE);
    let (free_options, free_report) = free.witness(1, 4);
    let (free_gold, free_gate) = free.netlists();
    let mut no_initial = free_report.clone();
    if let Report::NonEquivalent { initial_gate, .. } = &mut no_initial {
        initial_gate.remove("b");
    }
    assert_eq!(
        trace::vcd(&free_gold, &free_gate, &free_options, &no_initial),
        Err(Error::Missing {
            cycle: None,
            name: "b".to_owned()
        })
    );
    let mut bad_initial = free_report.clone();
    if let Report::NonEquivalent { initial_gate, .. } = &mut bad_initial {
        initial_gate.insert("b".to_owned(), "1".to_owned());
    }
    assert_eq!(
        trace::vcd(&free_gold, &free_gate, &free_options, &bad_initial),
        Err(Error::Value {
            name: "b".to_owned(),
            value: "1".to_owned(),
            width: 1
        })
    );
}

#[test]
fn a_witness_cut_before_its_cycle_is_refused_and_names_the_limit() {
    let case = Case::gold_cells(COUNTER_GOLD, COUNTER_LATE);
    let (gold, gate) = case.netlists();
    for listed in [0, 2, 5] {
        let options = Options {
            depth: 20,
            limits: Limits {
                cycles: listed,
                ..Limits::default()
            },
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        };
        let report = seq::check(&gold, &gate, &options);
        let Report::NonEquivalent {
            cycle,
            truncated,
            cycles,
            ..
        } = &report
        else {
            panic!("{report:?}")
        };
        assert_eq!((*cycle, *truncated, cycles.len()), (5, true, listed));
        assert_eq!(
            trace::vcd(&gold, &gate, &options, &report),
            Err(Error::Truncated {
                limit: listed,
                listed,
                needed: 6
            })
        );
        assert!(format!(
            "{}",
            trace::vcd(&gold, &gate, &options, &report).unwrap_err()
        )
        .contains(&format!(
            "cut at {listed}, the limit of `Limits::cycles`, which has to be 6 or more"
        )));
    }
    // A limit that reaches the cycle leaves nothing to refuse.
    let options = Options {
        depth: 20,
        limits: Limits {
            cycles: 6,
            ..Limits::default()
        },
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        ..Options::default()
    };
    let report = seq::check(&gold, &gate, &options);
    assert_eq!(
        Vcd::parse(&trace::vcd(&gold, &gate, &options, &report).unwrap()).times(),
        [0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55]
    );
}

#[test]
fn a_report_without_a_witness_or_a_pair_that_does_not_unroll_is_refused() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let (gold, gate) = case.netlists();
    let options = Case::options(1);
    let equivalent = seq::check(
        &gold,
        &gate,
        &Options {
            depth: 4,
            ..options
        },
    );
    assert_eq!(
        trace::vcd(&gold, &gate, &options, &equivalent),
        Err(Error::NoWitness)
    );

    let gated = "module m (input clk, input rst_n, input d, output q);
        wire gclk;
        AND2 u (.A(clk), .B(d), .Y(gclk));
        DFFR r (.D(d), .CK(gclk), .RN(rst_n), .Q(q));
    endmodule";
    let case = Case::gold_cells(gated, gated);
    let (gold, gate) = case.netlists();
    let report = seq::check(&gold, &gate, &options);
    let Report::Unknown { .. } = report else {
        panic!("{report:?}")
    };
    // The witness of the counter pair, replayed on a pair that does not
    // unroll: the error carries the diagnostics.
    let counter = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (counter_gold, counter_gate) = counter.netlists();
    let counter_report = seq::check(
        &counter_gold,
        &counter_gate,
        &Options {
            depth: 20,
            ..options
        },
    );
    let error = trace::vcd(&gold, &gate, &options, &counter_report).unwrap_err();
    let Error::Unknown {
        total,
        truncated,
        diagnostics,
    } = &error
    else {
        panic!("{error}")
    };
    assert_eq!((*total, *truncated, diagnostics.len()), (2, false, 2));
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostic| diagnostic.kind)
            .collect::<Vec<_>>(),
        [formal_lec::lec::DiagnosticKind::GatedClock; 2]
    );
    assert!(diagnostics.iter().all(|diagnostic| diagnostic.name == "r"));
    assert_eq!(
        error.to_string(),
        "the two netlists cannot be unrolled under the options, which leaves 2 diagnostics; the \
         first is about `r`: the clock pin `CK` of cell `DFFR` reads `gclk`, `clk` & `d`: a gated \
         clock needs a latch that holds the enable while the clock is active, and no latch holds \
         this enable"
    );
}

#[test]
fn two_runs_give_the_same_bytes_with_no_date_and_no_host() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (options, report) = case.witness(1, 20);
    let (gold, gate) = case.netlists();
    let once = trace::vcd(&gold, &gate, &options, &report).unwrap();
    for _ in 0..3 {
        assert_eq!(trace::vcd(&gold, &gate, &options, &report).unwrap(), once);
    }
    // The header names the library and its version and the time scale, and
    // nothing else that could differ from one run to the next.
    assert_eq!(
        once.lines().take(2).collect::<Vec<_>>(),
        [
            format!("$version formal-lec {} $end", env!("CARGO_PKG_VERSION")),
            "$timescale 1 ns $end".to_owned()
        ]
    );
    let file = Vcd::parse(&once);
    assert_eq!(file.date(), None);
    let declarations: Vec<&str> = file
        .declarations()
        .iter()
        .filter(|it| !matches!(it.as_str(), "$scope" | "$upscope" | "$var"))
        .map(String::as_str)
        .collect();
    assert_eq!(declarations, ["$version", "$timescale", "$enddefinitions"]);
    assert!(once.is_ascii());
}

#[test]
fn the_witness_of_a_pair_without_a_clock_has_one_time_in_its_cycle() {
    let gold = "module m (input [3:0] a, output [3:0] y);
        assign y = ~a;
    endmodule";
    let gate = "module m (input [3:0] a, output [3:0] y);
        assign y = a;
    endmodule";
    let case = Case::gold_cells(gold, gate);
    let options = Options::default();
    let report = seq::check(&case.netlists().0, &case.netlists().1, &options);
    assert_eq!(witness_of(&report).cycle, 0);
    let file = case.trace(&options, &report);
    assert_eq!(file.times(), [0]);
    agrees_with_simulator(&case, &options, &report, &file, None);
}

#[test]
fn a_trace_of_a_clock_gated_difference_shows_the_latch_and_the_gated_clock() {
    let case = Case::clock_gated(ENABLE_GOLD, ENABLE_BUG);
    let (options, report) = case.witness(1, 20);
    let witness = witness_of(&report);
    assert_eq!((witness.cycle, witness.output), (2, "held"));
    let file = case.trace(&options, &report);
    // The latches of the two gates are no registers: the gate scope lists
    // the six flip-flops alone, and the nets of the gates like any other.
    let registers: Vec<&str> = file
        .variables()
        .iter()
        .filter(|variable| variable.scope == "gate" && variable.kind == "reg")
        .map(|variable| variable.name.as_str())
        .collect();
    assert_eq!(registers, ["r0", "r1", "r2", "r3", "h0", "h1"]);
    assert_eq!(file.times(), [0, 5, 10, 15, 20, 25]);
    // A latch holds the enable of the cycle before when the clock is active,
    // and the enable of the cycle while the clock is idle; the gated clock
    // is the clock and the latch output. Before the first cycle no witness
    // says what a latch held, so it and its gated clock are `x` at time 0.
    let bit = |inputs: &Values, name: &str| inputs[name].ends_with('1');
    let (en_q, count_clk) = (file.find("gate.en_q"), file.find("gate.count_clk"));
    let (load_q, held_clk) = (file.find("gate.load_q"), file.find("gate.held_clk"));
    assert_eq!(file.value(en_q, 0), "x");
    assert_eq!(file.value(count_clk, 0), "x");
    assert_eq!(file.value(load_q, 0), "x");
    assert_eq!(file.value(held_clk, 0), "x");
    for cycle in 1..=witness.cycle {
        let start = CYCLE * cycle as u64;
        let before = bit(&witness.cycles[cycle - 1], "en");
        let now = bit(&witness.cycles[cycle], "en");
        assert_eq!(
            file.value(en_q, start),
            if before { "1" } else { "0" },
            "cycle {cycle}"
        );
        assert_eq!(
            file.value(count_clk, start),
            if before { "1" } else { "0" },
            "cycle {cycle}"
        );
        assert_eq!(
            file.value(en_q, start + CYCLE / 2),
            if now { "1" } else { "0" },
            "cycle {cycle}"
        );
        // The gated clock is low while the clock is idle.
        assert_eq!(
            file.value(count_clk, start + CYCLE / 2),
            "0",
            "cycle {cycle}"
        );
    }
    // The enable of `held` is `en` in the buggy netlist, and the register
    // loads when it is high: the parting is in the cycle the report names.
    let (gold, gate) = (file.find("gold.held"), file.find("gate.held"));
    assert_eq!(file.value(gold, 10), file.value(gate, 10));
    assert_eq!(file.value(gold, 20), "00");
    assert_ne!(file.value(gold, 20), file.value(gate, 20));
    // Every other net and register is what the simulator gives at both
    // clock levels.
    agrees_with_clocked_simulator(
        &case,
        &options,
        &report,
        &file,
        Some(("clk", 0, false)),
        &["en_q", "count_clk", "load_q", "held_clk"],
    );
}

#[test]
fn a_register_name_the_format_cannot_hold_is_spelled_after_a_backslash() {
    let source = "module m (input d, input clk, input rst_n, output y);
        stage \\$stage  (.d(d), .clk(clk), .y(y));
    endmodule
    module stage (input d, input clk, output y); DFF r (.D(d), .CK(clk), .Q(y)); endmodule";
    let case = Case::gold_cells(source, source);
    let (options, report) = case.witness(0, 1);
    let file = case.trace(&options, &report);
    assert_eq!(file.variables()[file.find("gold.\\$stage.r")].kind, "reg");
}

#[test]
fn two_state_elements_with_one_name_stop_the_sequential_check() {
    // The second state group of `u` is `u.IQ2`, the name of the other cell.
    let source = "module m (input d, input clk, input rst_n, output q, output q2, output y);
        DFF2 u (.D(d), .E(d), .CK(clk), .RN(rst_n), .Q(q), .Q2(q2));
        DFFR \\u.IQ2  (.D(d), .CK(clk), .RN(rst_n), .Q(y));
    endmodule";
    let case = Case::two_groups(source, source);
    let (gold, gate) = case.netlists();
    let report = seq::check(&gold, &gate, &Case::options(1));
    assert!(
        format!("{report:?}").contains("AmbiguousName"),
        "{report:?}"
    );
}

#[test]
fn a_net_with_the_name_of_a_state_element_stops_both_checkers() {
    // The second state group of `u` in `s` is `s.u.IQ2`, the name of the
    // wire: a waveform could not declare the two apart.
    let source = "module m (input d, input clk, input rst_n, output q, output q2, output y);
        wire \\s.u.IQ2 ;
        stage s (.d(d), .clk(clk), .rst_n(rst_n), .q(q), .q2(q2));
        assign \\s.u.IQ2  = ~q2;
        assign y = \\s.u.IQ2 ;
    endmodule
    module stage (input d, input clk, input rst_n, output q, output q2);
        DFF2 u (.D(d), .E(d), .CK(clk), .RN(rst_n), .Q(q), .Q2(q2));
    endmodule";
    let case = Case::two_groups(source, source);
    let (gold, gate) = case.netlists();
    let report = format!("{:?}", seq::check(&gold, &gate, &Case::options(1)));
    assert!(report.contains("AmbiguousName"), "{report}");
    let items = formal_lec::sva::parse("assert property (@(posedge clk) y == 1'b0);").unwrap();
    let options = formal_lec::sva::bounded::Options::default();
    let report = format!(
        "{:?}",
        formal_lec::sva::bounded::check(&gold, &items, &options)
    );
    assert!(report.contains("AmbiguousName"), "{report}");
}

#[test]
fn a_trace_under_constraints_shows_the_held_inputs_at_their_constants() {
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN_BUG, GATE_CELLS);
    let options = Options {
        depth: 8,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        held: &[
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
        ignored: &["scan_out"],
        ..Options::default()
    };
    let (gold, gate) = case.netlists();
    let report = seq::check(&gold, &gate, &options);
    let witness = witness_of(&report);
    assert_eq!((witness.cycle, witness.output), (2, "q"));
    let file = case.trace(&options, &report);

    // The scan pins are nets of the gate scope, at their constants at
    // every time of the trace, and the scan output is traced like any net.
    for (name, value) in [("gate.scan_en", "0"), ("gate.scan_in", "0")] {
        let variable = file.find(name);
        for time in file.times() {
            assert_eq!(file.value(variable, *time), value, "{name} at {time}");
        }
    }
    let paths: Vec<String> = file
        .variables()
        .iter()
        .filter(|variable| variable.scope == "gate")
        .map(|variable| variable.name.clone())
        .collect();
    assert!(paths.contains(&"scan_out".to_owned()), "{paths:?}");
    // Every net of each side is what that side computes under the witness,
    // each reading the ports it has under their own names.
    agrees_with_simulator(&case, &options, &report, &file, Some(("clk", 0, false)));
}
