//! The induction checker on the clock-gated fixtures against Yosys as a
//! black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), the pairs of
//! `formal-lec/fixtures/lec/` whose flip-flops are clocked through a clock
//! gate are compared by an unbounded method. Each side is read with the
//! three libraries of the fixtures and passed through `clk2fflogic`, which
//! makes the clock an ordinary input, and `sat -tempinduct -seq 1 -maxsteps
//! 40` proves the miter by induction or fails its base case. Yosys proves
//! the four pairs the checker proves, and fails the base case on
//! `enable_bug.v`, which the checker reports `NonEquivalent`. Two gates the
//! checker refuses, one with its latch on the wrong phase and one with no
//! latch, fail the base case as well: the test asserts the checker's
//! refusal and the refutation as such, not as two equal verdicts. A limit
//! reached or a log without a result is undecided and fails the test.
//! Without Yosys the live tests skip, with a message.
//!
//! # What the claim covers
//!
//! [`clocked_induction_script`] runs the model of the bounded clock-gate
//! oracle (`tests/clock_gate_oracle.rs`), with every register starting at 0
//! and the reset held for both steps of its cycle. A `-set-at` option
//! reaches only the base case of `sat -tempinduct`, and the base case of a
//! length `k` runs the steps `1` to `k + 1`, so the script fixes the clock
//! at each of the steps `1` to `41` and the base case and the step differ:
//!
//! - **Base case.** The clock makes the pattern of the bounded oracle, at
//!   the level before the edge at each odd step and at the other at each
//!   even one. The base case is the bounded oracle's run, as long as the
//!   induction needs, so it covers the cycle model of the checker, with the
//!   same caveat as the bounded oracle: an input may change between the two
//!   steps of a cycle, a run the checker does not have, so a pair the
//!   checker proves could in principle differ here.
//! - **Step.** The state at the first step and every input at every step
//!   are free, the clock included, so a proven step holds for every clock
//!   behaviour: a clock that stays at a level for several steps, glitches or
//!   never ticks, besides the pattern.
//!
//! A proof therefore covers every run from reset under the clock pattern,
//! and a base-case failure is a difference in such a run. The induction
//! length Yosys reports is its own: it is not compared with the `k` of the
//! checker. The results on Yosys 0.67+post and the reproducing command are
//! in `formal-lec-harness/fixtures/README.md`.

use std::path::{Path, PathBuf};

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{DiagnosticKind, Netlist, Side};
use formal_lec::seq::induction::{self, Options, Report};
use formal_lec::seq::{Polarity, Reset};
use formal_lec_harness::oracle::{
    clocked_induction_script, parse_induction_outcome, parse_version, Discovery, Edge,
    InductionOutcome, YosysOracle,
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

/// The longest induction Yosys tries, as for the other induction oracle.
const MAX_STEPS: usize = 40;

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

/// The induction report of the netlists from one cycle of reset: each with
/// the three libraries, as the falling-edge flip-flops of the reference
/// `enable_fall_gold.v` are cells of `clock_gate_cells.lib`.
fn checker(gold: &str, gate: &str) -> Report {
    let (gold, gate) = (
        Design::parse(gold).expect("the fixture parses"),
        Design::parse(gate).expect("the fixture parses"),
    );
    let cells = merged_cells();
    induction::check(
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

/// The oracle's answer for the netlists by induction, with the version line
/// of its log. The clock is `clk`, on the edge `edge`, and the reset is held
/// for one cycle.
fn yosys(
    program: &Path,
    gold: &str,
    gate: &str,
    edge: Edge,
    name: &str,
) -> (InductionOutcome, Option<String>) {
    let design = |source: &str| {
        Design::parse(source).expect("the fixture parses").modules()[0]
            .name()
            .to_owned()
    };
    let script = clocked_induction_script(
        &design(gold),
        &design(gate),
        &LIBRARIES,
        &LIBRARIES,
        MAX_STEPS,
        ("clk", edge),
        Some(("rst_n", false, 1)),
    )
    .expect("the fixture modules are plain identifiers");
    let (status, log) = yosys_run::run(
        program,
        run_dir::RunDir::default().dir(),
        &files(gold, gate),
        &script,
        format_args!("{name} by induction"),
    );
    assert!(
        status.success(),
        "{name} by induction: Yosys exited with {status}\n{script}{log}"
    );
    let outcome = parse_induction_outcome(&log)
        .unwrap_or_else(|| panic!("{name} by induction: no induction result in the log:\n{log}"));
    (outcome, parse_version(&log))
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
fn the_checker_alone_proves_four_pairs_and_parts_the_fifth_at_cycle_2() {
    // The oracle tests have these fixed targets: the first, second, fourth
    // and fifth pairs are proved at `k = 1`, and the third parts at cycle 2.
    let found: Vec<&str> = PAIRS
        .iter()
        .map(|pair| match checker(pair.gold, pair.gate) {
            Report::Equivalent { k, .. } => {
                assert_eq!(k, 1, "{}", pair.name);
                "proved"
            }
            Report::NonEquivalent(witness) => {
                assert_eq!(
                    (witness.cycle, witness.output.as_str()),
                    (2, "held"),
                    "{}",
                    pair.name
                );
                "parts"
            }
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", pair.name),
        })
        .collect();
    assert_eq!(found, ["proved", "proved", "parts", "proved", "proved"]);
}

#[test]
fn with_yosys_present_induction_verdicts_agree_on_the_clock_gated_pairs() {
    let Some(program) = program() else {
        return;
    };
    let mut version = None;
    for pair in &PAIRS {
        let ours = checker(pair.gold, pair.gate);
        let (oracle, seen) = yosys(&program, pair.gold, pair.gate, pair.edge, pair.name);
        version = seen.or(version);
        match (&ours, oracle) {
            (Report::Equivalent { .. }, InductionOutcome::Proved)
            | (Report::NonEquivalent(_), InductionOutcome::BaseCaseFailed) => {}
            (Report::Unknown { .. }, _) => {
                panic!(
                    "{}: the checker refuses the pair: {}",
                    pair.name,
                    ours.to_json()
                )
            }
            (_, InductionOutcome::Unfinished) => panic!(
                "{}: the oracle is undecided at {MAX_STEPS} steps: {}",
                pair.name,
                ours.to_json()
            ),
            _ => panic!(
                "{}: the checker says {} and Yosys {oracle:?}",
                pair.name,
                ours.to_json()
            ),
        }
        eprintln!("{}: {} / {oracle:?}", pair.name, ours.to_json());
    }
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn with_yosys_present_a_gate_the_checker_refuses_is_refuted_by_induction() {
    let Some(program) = program() else {
        return;
    };
    // The checker gives no verdict for either gate, so the two results are
    // not two equal verdicts: the checker refuses the gate, with a
    // diagnostic on what fails, and the oracle alone refutes it, with a
    // difference from reset under the clock pattern of the bounded oracle.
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
        let Report::Unknown { diagnostics, .. } = checker(ENABLE_GOLD, &gate) else {
            panic!("{name}: the checker compares the gate")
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
        let (oracle, _) = yosys(&program, ENABLE_GOLD, &gate, Edge::Rising, name);
        assert_eq!(
            oracle,
            InductionOutcome::BaseCaseFailed,
            "{name}: the oracle does not refute the gate"
        );
        eprintln!("{name}: refused by the checker, {oracle:?}");
    }
}
