//! The bounded sequential checker against Yosys as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), every pair
//! of the checker's fixtures is compared at each depth with `miter -equiv`,
//! `async2sync` and `sat -seq`: the oracle finds no difference within
//! `depth + 1` cycles exactly when the checker reports the pair bounded
//! equivalent to that depth, and finds one from the cycle the checker names.
//! A pair that needs its reset must differ at once for both without it.
//! Without Yosys the test skips, with a message, unless
//! `FORMAL_LEC_REQUIRE_ORACLES` makes the missing tool a failure.

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::{check, Options, Polarity, Report, Reset};
use formal_lec_harness::oracle::{
    parse_sequence_outcome, parse_version, sequence_script, Discovery, SequenceOutcome, YosysOracle,
};

#[path = "support/live.rs"]
mod live;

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

const PAIRS: [Pair; 5] = [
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
const TIMEOUT: Duration = Duration::from_secs(120);

static SEQUENCE: AtomicU64 = AtomicU64::new(0);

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

/// A private directory for one run of the oracle, removed with everything
/// in it when dropped.
struct RunDir(PathBuf);

impl RunDir {
    fn new(steps: usize) -> RunDir {
        let path = std::env::temp_dir().join(format!(
            "formal-lec-harness-sequence-{}-{}-{steps}",
            std::process::id(),
            SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).expect("run directory");
        RunDir(path)
    }

    fn write(&self, name: &str, contents: &str) {
        fs::write(self.0.join(name), contents).expect("run file");
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.0.join(name)).unwrap_or_default()
    }
}

impl Drop for RunDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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
    let dir = RunDir::new(steps);
    dir.write("gold.lib", pair.gold_cells);
    dir.write("gold.v", pair.gold);
    dir.write("gate.lib", pair.gate_cells);
    dir.write("gate.v", pair.gate);
    dir.write("run.ys", &script);
    let log = File::create(dir.0.join("run.log")).expect("log file");
    let errors = File::create(dir.0.join("run.err")).expect("log file");
    let mut command = Command::new(program);
    command
        .arg("-s")
        .arg("run.ys")
        .current_dir(&dir.0)
        .stdin(Stdio::null())
        .stdout(Stdio::from(log))
        .stderr(Stdio::from(errors));
    let mut child = command.spawn().expect("yosys starts");
    let started = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if started.elapsed() < TIMEOUT => {
                std::thread::sleep(Duration::from_millis(10))
            }
            status => panic!("{} over {steps} cycles: {status:?}", pair.name),
        }
    }
    let log = format!("{}{}", dir.read("run.log"), dir.read("run.err"));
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
            live::missing("Yosys", &reason);
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let mut version = None;
    for pair in &PAIRS {
        match checker(pair, DEPTH, pair.reset) {
            Report::BoundedEquivalent { depth } => {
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
            live::missing("Yosys", &reason);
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
    // The oracle suites above have this fixed target: the first, fourth and
    // fifth pairs hold to the depth, and the others part at cycles 3 and 5.
    let expected: Vec<Option<usize>> = PAIRS
        .iter()
        .map(|pair| match checker(pair, DEPTH, pair.reset) {
            Report::NonEquivalent { cycle, .. } => Some(cycle),
            Report::BoundedEquivalent { .. } => None,
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", pair.name),
        })
        .collect();
    assert_eq!(expected, [None, Some(3), Some(5), None, None]);
}
