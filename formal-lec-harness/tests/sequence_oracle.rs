//! The bounded sequential checker against Yosys as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), every pair
//! of the checker's fixtures is compared at each depth with `miter -equiv`,
//! `async2sync` and `sat -seq`: the oracle finds no difference within
//! `depth + 1` cycles exactly when the checker reports the pair bounded
//! equivalent to that depth, and finds one from the cycle the checker names.
//! A pair that needs its reset must differ at once for both without it.
//! Without Yosys these tests skip, with a message. Every witness from reset
//! is also replayed on a cycle simulator that shares nothing with the
//! checker, with or without Yosys.

use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::{check, Options, Polarity, Report, Reset};
use formal_lec_harness::oracle::{
    parse_sequence_outcome, parse_version, sequence_script, Discovery, SequenceOutcome, YosysOracle,
};
use simulator::{side_inputs, Simulator};

#[path = "support/run_dir.rs"]
mod run_dir;
#[allow(dead_code)]
#[path = "../../formal-lec/tests/common/simulator.rs"]
mod simulator;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");

/// A fixture pair: its name, and each netlist with its library.
struct Pair {
    name: &'static str,
    gold: &'static str,
    gold_cells: &'static str,
    gate: &'static str,
    gate_cells: &'static str,
    /// The reset every fixture but the adder starts from: `rst_n` low for
    /// one cycle.
    reset: bool,
}

/// Two registers whose next state is written with conditionals,
/// concatenations and replications.
const EXPRESSIONS_GOLD: &str = "module expressions_gold (input clk, input rst_n,\n  \
    input s, input a, output q0, output q1);\n  wire d0, d1;\n  \
    assign {d1, d0} = s ? {a, q1} : {2{q0 ~^ a}};\n  \
    DFFR r0 (.D(d0), .CK(clk), .RN(rst_n), .Q(q0));\n  DFFR r1 (.D(d1), .CK(clk), .RN(rst_n), .Q(q1));\n\
    endmodule\n";
/// The same next state, one bitwise operator at a time.
const EXPRESSIONS_GATE: &str = "module expressions_gate (input clk, input rst_n,\n  \
    input s, input a, output q0, output q1);\n  wire d0, d1;\n  \
    assign d0 = s & q1 | ~s & ~(q0 ^ a);\n  \
    assign d1 = s & a | ~s & ~(q0 ^ a);\n  \
    DFFR r0 (.D(d0), .CK(clk), .RN(rst_n), .Q(q0));\n  DFFR r1 (.D(d1), .CK(clk), .RN(rst_n), .Q(q1));\n\
    endmodule\n";
/// [`EXPRESSIONS_GATE`] with one bit of the next state of `r1` changed.
const EXPRESSIONS_BUG: &str = "module expressions_bug (input clk, input rst_n,\n  \
    input s, input a, output q0, output q1);\n  wire d0, d1;\n  \
    assign d0 = s & q1 | ~s & ~(q0 ^ a);\n  \
    assign d1 = s & a | ~s & (q0 ^ a);\n  \
    DFFR r0 (.D(d0), .CK(clk), .RN(rst_n), .Q(q0));\n  DFFR r1 (.D(d1), .CK(clk), .RN(rst_n), .Q(q1));\n\
    endmodule\n";

const PAIRS: [Pair; 7] = [
    Pair {
        name: "expressions_gold / expressions_gate",
        gold: EXPRESSIONS_GOLD,
        gold_cells: GOLD_CELLS,
        gate: EXPRESSIONS_GATE,
        gate_cells: GOLD_CELLS,
        reset: true,
    },
    Pair {
        name: "expressions_gold / expressions_bug",
        gold: EXPRESSIONS_GOLD,
        gold_cells: GOLD_CELLS,
        gate: EXPRESSIONS_BUG,
        gate_cells: GOLD_CELLS,
        reset: true,
    },
    Pair {
        name: "counter_gold / counter_gate",
        gold: include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/counter_gate.v"),
        gate_cells: GATE_CELLS,
        reset: true,
    },
    Pair {
        name: "counter_gold / counter_bug",
        gold: include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/counter_bug.v"),
        gate_cells: GATE_CELLS,
        reset: true,
    },
    Pair {
        name: "counter_gold / counter_late",
        gold: include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/counter_late.v"),
        gate_cells: GOLD_CELLS,
        reset: true,
    },
    Pair {
        name: "fsm_binary / fsm_onehot",
        gold: include_str!("../../formal-lec/fixtures/lec/fsm_binary.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/fsm_onehot.v"),
        gate_cells: GOLD_CELLS,
        reset: true,
    },
    Pair {
        name: "adder8_gold / adder8_gate",
        gold: include_str!("../../formal-lec/fixtures/lec/adder8_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/adder8_gate.v"),
        gate_cells: GATE_CELLS,
        reset: false,
    },
];

/// The most one pair is compared to.
const DEPTH: usize = 20;

/// The bounded report of the pair to `depth`, from `reset` when it is held.
fn checker(pair: &Pair, depth: usize, reset: bool) -> Report {
    let (gold, gate) = (
        Design::parse(pair.gold).expect("the fixture parses"),
        Design::parse(pair.gate).expect("the fixture parses"),
    );
    let (gold_cells, gate_cells) = (
        Library::parse(pair.gold_cells).expect("the fixture library parses"),
        Library::parse(pair.gate_cells).expect("the fixture library parses"),
    );
    check(
        &side(&gold, &gold_cells),
        &side(&gate, &gate_cells),
        &Options {
            depth,
            reset: reset.then_some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        },
    )
}

/// One netlist with the library of its cells.
fn side<'a>(design: &'a Design, library: &'a Library) -> Netlist<'a> {
    Netlist {
        design,
        library,
        top: None,
    }
}

/// Replays a witness of the pair from reset on both netlists: the outputs
/// agree in every cycle before `cycle`, and in that cycle `output` has the
/// two values reported.
fn replay(pair: &Pair, report: &Report) {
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
        panic!("{}: {report:?} carries no witness", pair.name);
    };
    assert!(!truncated, "{}", pair.name);
    assert_eq!(cycles.len(), cycle + 1, "{}", pair.name);
    let designs =
        [pair.gold, pair.gate].map(|source| Design::parse(source).expect("the fixture parses"));
    let libraries = [pair.gold_cells, pair.gate_cells]
        .map(|source| Library::parse(source).expect("the fixture library parses"));
    let mut both = [(0, initial_gold), (1, initial_gate)].map(|(side, initial)| {
        Simulator::new(&designs[side].modules()[0], &libraries[side])
            .started(initial, Some(("rst_n", false)))
    });
    for (n, inputs) in cycles.iter().enumerate() {
        if n == 0 {
            assert_eq!(inputs["rst_n"], "1'b0", "{}: reset is held", pair.name);
        }
        let [left, right] = [0, 1].map(|side| both[side].step(&side_inputs(inputs, side)));
        if n == *cycle {
            assert_eq!(&left[output], gold, "{}", pair.name);
            assert_eq!(&right[output], gate, "{}", pair.name);
            assert_ne!(gold, gate, "{}", pair.name);
        } else {
            assert_eq!(left, right, "{} in cycle {n} under {inputs:?}", pair.name);
        }
    }
}

#[test]
fn every_witness_from_reset_replays_on_both_netlists() {
    let mut replayed = Vec::new();
    for pair in PAIRS.iter().filter(|pair| pair.reset) {
        let report = checker(pair, DEPTH, true);
        if matches!(report, Report::NonEquivalent { .. }) {
            replay(pair, &report);
            replayed.push(pair.name);
        }
    }
    assert!(
        replayed.contains(&"expressions_gold / expressions_bug"),
        "{replayed:?}"
    );
}

/// The oracle's answer for the pair over `steps` cycles, with the version
/// line of its log: `steps` is the depth of a [`checker`] report plus one,
/// and `reset` holds `rst_n` low in the first cycle.
fn yosys(
    program: &Path,
    pair: &Pair,
    steps: usize,
    reset: bool,
) -> (SequenceOutcome, Option<String>) {
    let design = |source: &str| {
        Design::parse(source).expect("the fixture parses").modules()[0]
            .name()
            .to_owned()
    };
    let reset = reset.then_some(("rst_n", false, 1));
    let script = sequence_script(&design(pair.gold), &design(pair.gate), steps, reset)
        .expect("the fixture modules are plain identifiers");
    let (_, log) = yosys_run::run(
        program,
        run_dir::RunDir::default().dir(),
        &[
            ("gold.lib", pair.gold_cells),
            ("gold.v", pair.gold),
            ("gate.lib", pair.gate_cells),
            ("gate.v", pair.gate),
        ],
        &script,
        format_args!("{} over {steps} cycles", pair.name),
    );
    let outcome = parse_sequence_outcome(&log).unwrap_or_else(|| {
        panic!(
            "{} over {steps} cycles: no sat result in the log:\n{log}",
            pair.name
        )
    });
    (outcome, parse_version(&log))
}

/// The oracle's answer, without the version.
fn oracle(program: &Path, pair: &Pair, steps: usize, reset: bool) -> SequenceOutcome {
    yosys(program, pair, steps, reset).0
}

#[test]
fn with_yosys_present_bounded_verdicts_agree_on_every_pair() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let mut version = None;
    for pair in &PAIRS {
        match checker(pair, DEPTH, pair.reset) {
            Report::BoundedEquivalent { depth, .. } => {
                assert_eq!(depth, DEPTH, "{}", pair.name);
                assert_eq!(
                    oracle(&program, pair, DEPTH + 1, pair.reset),
                    SequenceOutcome::NoDifference,
                    "{} over {} cycles",
                    pair.name,
                    DEPTH + 1
                );
            }
            Report::NonEquivalent { cycle, .. } => {
                assert!(cycle <= DEPTH, "{}", pair.name);
                // The checker's depth `cycle - 1` is the oracle's `cycle`
                // cycles: one cycle fewer shows no difference, and the cycle
                // the checker names is the first in which the oracle does.
                assert_eq!(
                    oracle(&program, pair, cycle, pair.reset),
                    SequenceOutcome::NoDifference,
                    "{} over {cycle} cycles",
                    pair.name
                );
                let (found, seen) = yosys(&program, pair, cycle + 1, pair.reset);
                assert_eq!(found, SequenceOutcome::Difference, "{}", pair.name);
                version = seen.or(version);
            }
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", pair.name),
        }
    }
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn with_yosys_present_a_pair_that_needs_reset_differs_at_once_without_it() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    for pair in PAIRS.iter().filter(|pair| pair.reset) {
        let Report::NonEquivalent { cycle, .. } = checker(pair, DEPTH, false) else {
            panic!("{} differs without its reset", pair.name);
        };
        assert_eq!(cycle, 0, "{}", pair.name);
        assert_eq!(
            oracle(&program, pair, 1, false),
            SequenceOutcome::Difference,
            "{}",
            pair.name
        );
    }
}

#[test]
fn the_checker_alone_parts_two_pairs_at_known_cycles() {
    // The oracle suites above have this fixed target: the second, fourth and
    // fifth pairs part at cycles 2, 3 and 5, and the others hold to the depth.
    let expected: Vec<Option<usize>> = PAIRS
        .iter()
        .map(|pair| match checker(pair, DEPTH, pair.reset) {
            Report::NonEquivalent { cycle, .. } => Some(cycle),
            Report::BoundedEquivalent { .. } => None,
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", pair.name),
        })
        .collect();
    assert_eq!(
        expected,
        [None, Some(2), None, Some(3), Some(5), None, None]
    );
}
