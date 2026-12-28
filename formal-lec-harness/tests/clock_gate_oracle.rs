//! The bounded sequential checker on the clock-gated fixtures against Yosys
//! as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), the pairs of
//! `formal-lec/fixtures/lec/` whose flip-flops are clocked through a clock
//! gate are compared at each depth from 0 to [`SHALLOW`] and at [`DEPTH`].
//! Each side is read with the three libraries of the fixtures and passed
//! through `clk2fflogic`, which makes the clock an ordinary input, and the
//! script fixes the clock at every step: idle at each odd step, at its edge
//! at each even one. Two steps are one cycle of the checker, so a check to
//! depth `d` is `2d + 1` steps. On these pairs the oracle finds no
//! difference over `2d + 1` steps when the checker reports the pair bounded
//! equivalent to depth `d`, and one over `2N + 1` steps but not over
//! `2N - 1` when the checker reports a difference at cycle `N`. That is not
//! so for every pair, as inputs may change between the two steps of a cycle
//! (see [`clocked_sequence_script`]). For `enable_bug.v`, whose
//! difference is in a register, the oracle first shows it at the even step
//! `2N`. Two gates the checker refuses, one with its latch on the wrong
//! phase and one with no latch, are refuted by the oracle alone: with every
//! input free at every step, the enable a latch should hold is read at
//! another step than the data. Without Yosys the tests skip, with a message.

use std::path::{Path, PathBuf};

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{Constraints, DiagnosticKind, Netlist, Side};
use formal_lec::seq::{check, Options, Polarity, Report, Reset};
use formal_lec_harness::oracle::{
    clocked_sequence_script, parse_sequence_outcome, parse_version, Discovery, Edge,
    SequenceOutcome, YosysOracle,
};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const CLOCK_GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/clock_gate_cells.lib");
const ENABLE_GOLD: &str = include_str!("../../formal-lec/fixtures/lec/enable_gold.v");
const ENABLE_GATE: &str = include_str!("../../formal-lec/fixtures/lec/enable_gate.v");
const ENABLE_ICG: &str = include_str!("../../formal-lec/fixtures/lec/enable_icg.v");
const ENABLE_BUG: &str = include_str!("../../formal-lec/fixtures/lec/enable_bug.v");
const ENABLE_FALL_GOLD: &str = include_str!("../../formal-lec/fixtures/lec/enable_fall_gold.v");
const ENABLE_FALL_GATE: &str = include_str!("../../formal-lec/fixtures/lec/enable_fall_gate.v");
const ENABLE_FALL_ICG: &str = include_str!("../../formal-lec/fixtures/lec/enable_fall_icg.v");

/// The three libraries of the fixtures, read on each side: the clock-gated
/// netlists use cells from all of them.
const LIBRARIES: [&str; 3] = ["gold_cells.lib", "gate_cells.lib", "clock_gate_cells.lib"];

/// The most one pair is compared to, the depth the checker's own tests
/// run it to.
const DEPTH: usize = 20;

/// The depths every pair is compared at: each from 0 to [`SHALLOW`], and
/// [`DEPTH`]. In between the oracle's answers nest, no difference over more
/// steps being none over fewer, so those depths are not run.
const SHALLOW: usize = 8;

/// Each depth from 0 to [`SHALLOW`], then [`DEPTH`].
fn depths() -> impl Iterator<Item = usize> {
    (0..=SHALLOW).chain(std::iter::once(DEPTH))
}

/// The steps the oracle takes for the checker's `depth`: two a cycle, and
/// the step before the first edge.
fn steps(depth: usize) -> usize {
    2 * depth + 1
}

/// A fixture pair: its name, each netlist, and the edge of `clk` that its
/// flip-flops take.
struct Pair {
    name: &'static str,
    gold: &'static str,
    gate: &'static str,
    edge: Edge,
}

const PAIRS: [Pair; 5] = [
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
];

/// The three libraries as one group, for each side of a clock-gated pair:
/// the checker reads one library on a side.
fn merged_cells() -> Library {
    let body = |text: &str| {
        text.split_once('{')
            .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
            .expect("a library group")
            .to_owned()
    };
    Library::parse(&format!(
        "library ( all ) {{{}\n{}\n{}}}",
        body(GOLD_CELLS),
        body(GATE_CELLS),
        body(CLOCK_GATE_CELLS)
    ))
    .expect("the merged library parses")
}

/// The bounded report of the netlists to `depth`, from one cycle of reset:
/// each with the three libraries, as the falling-edge flip-flops of the
/// reference `enable_fall_gold.v` are cells of `clock_gate_cells.lib`.
fn checker(gold: &str, gate: &str, depth: usize) -> Report {
    let (gold, gate) = (
        Design::parse(gold).expect("the fixture parses"),
        Design::parse(gate).expect("the fixture parses"),
    );
    let cells = merged_cells();
    check(
        &Netlist {
            design: &gold,
            library: &cells,
            top: None,
        },
        &Netlist {
            design: &gate,
            library: &cells,
            top: None,
        },
        &Options {
            depth,
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        },
    )
}

/// `enable_gate.v` with each latch enabled by the clock itself, so that it
/// is transparent while the clock is high: the wrong phase for a gate that
/// ANDs the clock with the latch output.
fn wrong_phase() -> String {
    let gate = ENABLE_GATE.replace(".E(nclk)", ".E(clk)");
    assert_eq!(gate.matches(".E(clk)").count(), 2);
    gate
}

/// `enable_gate.v` with each latch replaced by a wire: the enable reaches
/// the gate, and nothing holds it while the clock is active.
fn no_latch() -> String {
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

/// The files of a run: the two netlists and the three libraries.
fn files<'a>(gold: &'a str, gate: &'a str) -> [(&'static str, &'a str); 5] {
    [
        ("gold.v", gold),
        ("gate.v", gate),
        ("gold_cells.lib", GOLD_CELLS),
        ("gate_cells.lib", GATE_CELLS),
        ("clock_gate_cells.lib", CLOCK_GATE_CELLS),
    ]
}

/// The oracle's answer for the netlists over `steps` steps, with the version
/// line of its log. The clock is `clk`, on the edge `edge`, and the reset
/// is held for one cycle.
fn yosys(
    program: &Path,
    gold: &str,
    gate: &str,
    edge: Edge,
    steps: usize,
    name: &str,
) -> (SequenceOutcome, Option<String>) {
    let design = |source: &str| {
        Design::parse(source).expect("the fixture parses").modules()[0]
            .name()
            .to_owned()
    };
    let script = clocked_sequence_script(
        &design(gold),
        &design(gate),
        &LIBRARIES,
        &LIBRARIES,
        steps,
        ("clk", edge),
        Some(("rst_n", false, 1)),
    )
    .expect("the fixture modules are plain identifiers");
    let (status, log) = yosys_run::run(
        program,
        run_dir::RunDir::default().dir(),
        &files(gold, gate),
        &script,
        format_args!("{name} over {steps} steps"),
    );
    assert!(
        status.success(),
        "{name} over {steps} steps: Yosys exited with {status}\n{script}{log}"
    );
    let outcome = parse_sequence_outcome(&log)
        .unwrap_or_else(|| panic!("{name} over {steps} steps: no sat result in the log:\n{log}"));
    (outcome, parse_version(&log))
}

/// The oracle's answer, without the version.
fn oracle(
    program: &Path,
    gold: &str,
    gate: &str,
    edge: Edge,
    steps: usize,
    name: &str,
) -> SequenceOutcome {
    yosys(program, gold, gate, edge, steps, name).0
}

/// The Yosys executable, or `None` when there is none, with a message.
fn program() -> Option<PathBuf> {
    match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}

#[test]
fn the_checker_alone_holds_four_pairs_and_parts_the_fifth_at_cycle_2() {
    // The oracle tests have these fixed targets: the first, second, fourth
    // and fifth pairs hold to the depth, and the third parts at cycle 2.
    let expected: Vec<Option<usize>> = PAIRS
        .iter()
        .map(|pair| match checker(pair.gold, pair.gate, DEPTH) {
            Report::NonEquivalent { cycle, .. } => Some(cycle),
            Report::BoundedEquivalent { .. } => None,
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", pair.name),
        })
        .collect();
    assert_eq!(expected, [None, None, Some(2), None, None]);
    // Below the cycle of the difference the pair holds.
    assert_eq!(
        checker(ENABLE_GOLD, ENABLE_BUG, 1),
        Report::BoundedEquivalent {
            depth: 1,
            constraints: Constraints::default(),
        }
    );
}

#[test]
fn with_yosys_present_clock_gated_verdicts_agree_from_reset_to_the_depth() {
    let Some(program) = program() else {
        return;
    };
    let mut version = None;
    for pair in &PAIRS {
        for depth in depths() {
            match checker(pair.gold, pair.gate, depth) {
                Report::BoundedEquivalent { depth: found, .. } => {
                    assert_eq!(found, depth, "{}", pair.name);
                    assert_eq!(
                        oracle(
                            &program,
                            pair.gold,
                            pair.gate,
                            pair.edge,
                            steps(depth),
                            pair.name
                        ),
                        SequenceOutcome::NoDifference,
                        "{} at depth {depth}",
                        pair.name
                    );
                }
                Report::NonEquivalent { cycle, .. } => {
                    assert!(cycle <= depth, "{}", pair.name);
                    // The checker's depth `cycle - 1` is the oracle's
                    // `2 * cycle - 1` steps, which show no difference, and
                    // its depth `cycle` is `steps(cycle)`, which show one, as
                    // then do the steps of every depth from there on.
                    assert_eq!(
                        oracle(
                            &program,
                            pair.gold,
                            pair.gate,
                            pair.edge,
                            2 * cycle - 1,
                            pair.name
                        ),
                        SequenceOutcome::NoDifference,
                        "{} over {} steps",
                        pair.name,
                        2 * cycle - 1
                    );
                    let (found, seen) = yosys(
                        &program,
                        pair.gold,
                        pair.gate,
                        pair.edge,
                        steps(cycle),
                        pair.name,
                    );
                    assert_eq!(
                        found,
                        SequenceOutcome::Difference,
                        "{} at depth {depth}, cycle {cycle}",
                        pair.name
                    );
                    version = seen.or(version);
                }
                report @ Report::Unknown { .. } => {
                    panic!("{} at depth {depth}: {report:?}", pair.name)
                }
            }
        }
    }
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn with_yosys_present_the_first_differing_cycle_is_at_twice_its_step() {
    let Some(program) = program() else {
        return;
    };
    // `enable_bug.v` parts from the reference at cycle 2, in the register
    // `held`: with the enable high in the cycle after the reset and the
    // counter at zero, the reference holds the register and the gate loads it.
    let Report::NonEquivalent { cycle, output, .. } = checker(ENABLE_GOLD, ENABLE_BUG, DEPTH)
    else {
        panic!("the bug parts from the reference");
    };
    assert_eq!((cycle, output.as_str()), (2, "held"));
    // The registers of cycle `N` are shown from the even step `2N`, with the
    // state of that cycle and the inputs of that step. So the oracle finds
    // no model over `2N - 1` steps and one over `2N`; a difference that
    // needed the inputs of the cycle would wait for the odd step `2N + 1`.
    let found: Vec<SequenceOutcome> = [2 * cycle - 1, 2 * cycle, 2 * cycle + 1]
        .into_iter()
        .map(|steps| {
            oracle(
                &program,
                ENABLE_GOLD,
                ENABLE_BUG,
                Edge::Rising,
                steps,
                "enable_gold / enable_bug",
            )
        })
        .collect();
    assert_eq!(
        found,
        [
            SequenceOutcome::NoDifference,
            SequenceOutcome::Difference,
            SequenceOutcome::Difference
        ]
    );
}

#[test]
fn with_yosys_present_a_gate_the_checker_refuses_is_refuted() {
    let Some(program) = program() else {
        return;
    };
    // The checker gives no verdict for either gate, so the oracle alone
    // compares them with the reference. Each holds like `enable_gate.v`
    // through the reset cycle and parts in the cycle after it, at the first
    // edge whose enable is read at another step than the data.
    let registers = ["h0", "h1", "r0", "r1", "r2", "r3"];
    for (name, gate, kind, refused) in [
        (
            "latch on the wrong phase",
            wrong_phase(),
            DiagnosticKind::ClockGate,
            &["u_en", "u_hold"][..],
        ),
        (
            "no latch",
            no_latch(),
            DiagnosticKind::GatedClock,
            &registers[..],
        ),
    ] {
        let Report::Unknown { diagnostics, .. } = checker(ENABLE_GOLD, &gate, DEPTH) else {
            panic!("{name}: the checker compares the gate");
        };
        let on_gate: Vec<(DiagnosticKind, &str)> = diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.side == Some(Side::Gate))
            .map(|diagnostic| (diagnostic.kind, diagnostic.name.as_str()))
            .collect();
        assert_eq!(
            on_gate,
            refused.iter().map(|&name| (kind, name)).collect::<Vec<_>>(),
            "{name}"
        );
        assert_eq!(
            oracle(&program, ENABLE_GOLD, &gate, Edge::Rising, steps(1), name),
            SequenceOutcome::NoDifference,
            "{name} at depth 1"
        );
        assert_eq!(
            oracle(&program, ENABLE_GOLD, &gate, Edge::Rising, steps(2), name),
            SequenceOutcome::Difference,
            "{name} at depth 2"
        );
    }
}
