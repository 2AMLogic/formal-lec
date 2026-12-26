//! The bounded safety check of one netlist against Yosys as a black-box
//! program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), every case is
//! checked at one depth and confirmed with `async2sync` and `sat -seq`, the
//! assumptions given as `-set` and the required conditions as `-prove`:
//!
//! - a bounded pass: no model of the assumptions over `depth + 1` cycles
//!   violates a condition, and some model of them exists;
//! - a violation at cycle `n`: there is none over `n` cycles and one over
//!   `n + 1`;
//! - contradictory assumptions at cycle `n`: they have a model over `n`
//!   cycles with no violation in it, and none over `n + 1`.
//!
//! No case assumes two values of one net: `sat` takes such a pair of `-set`
//! options without reporting a conflict.
//!
//! Without Yosys the test skips, with a message.

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::safety::{check, Condition, Options, Report};
use formal_lec::seq::{Polarity, Reset};
use formal_lec_harness::oracle::{parse_sequence_outcome, Discovery, SequenceOutcome, YosysOracle};

#[path = "support/run_dir.rs"]
mod run_dir;
use run_dir::RunDir;

const CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const COUNTER: &str = include_str!("../../formal-lec/fixtures/lec/counter_gate.v");
const PIPE: &str = include_str!("../../formal-lec/fixtures/lec/safety_pipe.v");
const PAIR: &str = include_str!("../../formal-lec/fixtures/lec/safety_pair.v");

/// The depth of every case.
const DEPTH: usize = 20;

/// A net, its bit and its value.
type Bit = (&'static str, Option<i32>, bool);

struct Case {
    source: &'static str,
    /// Whether `rst_n` is low in the first cycle.
    reset: bool,
    require: &'static [Bit],
    assume: &'static [Bit],
}

const fn case(
    source: &'static str,
    reset: bool,
    require: &'static [Bit],
    assume: &'static [Bit],
) -> Case {
    Case {
        source,
        reset,
        require,
        assume,
    }
}

const EN_LOW: Bit = ("en", None, false);
const EN_HIGH: Bit = ("en", None, true);
const LATE: &[Bit] = &[
    ("d", None, true),
    ("rst_n", None, true),
    ("r1", None, false),
];

const CASES: &[Case] = &[
    case(COUNTER, true, &[("count", Some(2), false)], &[]),
    case(COUNTER, true, &[("count", Some(3), false)], &[]),
    case(COUNTER, true, &[("wrap", None, false)], &[]),
    case(COUNTER, true, &[("wrap", None, false)], &[EN_LOW]),
    case(COUNTER, true, &[("c1n", None, true)], &[]),
    case(COUNTER, true, &[("c1n", None, true)], &[EN_LOW]),
    case(COUNTER, true, &[("t2", None, false)], &[EN_HIGH]),
    // `c1n` can be 0 only while `en` is 1.
    case(
        COUNTER,
        true,
        &[("wrap", None, false)],
        &[EN_LOW, ("c1n", None, false)],
    ),
    case(COUNTER, false, &[("wrap", None, false)], &[]),
    case(PIPE, true, &[("r0", None, false)], &[]),
    case(PIPE, true, &[("r1", None, false)], &[]),
    case(PIPE, true, &[("both", None, false)], &[]),
    case(PIPE, true, &[("both", None, false)], &[("d", None, false)]),
    case(PIPE, false, &[], LATE),
    case(PIPE, false, &[("r0", None, true)], LATE),
    case(PAIR, false, &[("full", None, false)], &[]),
    case(
        PAIR,
        false,
        &[("step", None, false)],
        &[("keep", None, false)],
    ),
    case(PAIR, false, &[("count", Some(1), false)], &[EN_LOW]),
    case(
        PAIR,
        false,
        &[("c1", None, false)],
        &[("count", Some(0), false)],
    ),
];

fn conditions(bits: &[Bit]) -> Vec<Condition<'_>> {
    bits.iter()
        .map(|&(net, bit, value)| Condition { net, bit, value })
        .collect()
}

fn checker(case: &Case) -> Report {
    let design = Design::parse(case.source).expect("the fixture parses");
    let library = Library::parse(CELLS).expect("the fixture library parses");
    check(
        &Netlist {
            design: &design,
            library: &library,
            top: None,
        },
        &Options {
            depth: DEPTH,
            reset: case.reset.then_some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            require: &conditions(case.require),
            assume: &conditions(case.assume),
            ..Options::default()
        },
    )
}

/// The `sat` option arguments that name a bit and its value.
fn argument(&(net, bit, value): &Bit) -> String {
    let index = bit.map_or(String::new(), |bit| format!("[{bit}]"));
    format!("{net}{index} {}", u8::from(value))
}

/// The log of `sat` over `steps` cycles of the case, with its required
/// conditions to prove when `prove`, and otherwise only asked whether the
/// assumptions have a model.
fn yosys(program: &Path, run: &RunDir, case: &Case, steps: usize, prove: bool) -> String {
    let top = Design::parse(case.source)
        .expect("the fixture parses")
        .modules()[0]
        .name()
        .to_owned();
    let mut script = format!(
        "read_liberty cells.lib\n\
         read_verilog net.v\n\
         hierarchy -top {top}\n\
         flatten\n\
         async2sync\n\
         sat -seq {steps}"
    );
    if case.reset {
        script.push_str(" -set-at 1 rst_n 0");
    }
    for assumed in case.assume {
        script.push_str(&format!(" -set {}", argument(assumed)));
    }
    if prove {
        for required in case.require {
            script.push_str(&format!(" -prove {}", argument(required)));
        }
    }
    script.push_str(&format!(" {top}\n"));
    let dir = run.dir();
    fs::write(dir.join("cells.lib"), CELLS).expect("run file");
    fs::write(dir.join("net.v"), case.source).expect("run file");
    fs::write(dir.join("run.ys"), &script).expect("run file");
    let output = Command::new(program)
        .args(["-s", "run.ys"])
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("yosys runs");
    format!(
        "{script}{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Whether a required condition can be false within `steps` cycles.
fn violable(program: &Path, dir: &RunDir, case: &Case, steps: usize) -> bool {
    if steps == 0 || case.require.is_empty() {
        return false;
    }
    let log = yosys(program, dir, case, steps, true);
    let outcome = parse_sequence_outcome(&log).unwrap_or_else(|| panic!("no result:\n{log}"));
    outcome == SequenceOutcome::Difference
}

/// Whether the assumptions have a trace of `steps` cycles.
fn satisfiable(program: &Path, dir: &RunDir, case: &Case, steps: usize) -> bool {
    if steps == 0 {
        return true;
    }
    let log = yosys(program, dir, case, steps, false);
    if log.contains("SAT solving finished - no model found") {
        false
    } else {
        assert!(
            log.contains("SAT solving finished - model found"),
            "no result:\n{log}"
        );
        true
    }
}

#[test]
fn simultaneous_runs_clean_up_their_own_files() {
    let first = RunDir::default();
    let second = RunDir::default();
    let first_path = first.dir().to_owned();
    let second_path = second.dir().to_owned();
    assert_ne!(first_path, second_path);
    fs::write(first_path.join("run.ys"), "first").unwrap();
    fs::write(second_path.join("run.ys"), "second").unwrap();

    drop(first);
    assert!(!first_path.exists());
    assert_eq!(
        fs::read_to_string(second_path.join("run.ys")).unwrap(),
        "second"
    );
    drop(second);
    assert!(!second_path.exists());
}

#[test]
fn with_yosys_present_safety_verdicts_agree_on_every_case() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = RunDir::default();
    // The counter with a net that is 1 in every cycle, as the unit tests of
    // the checker build it.
    let probe = "    wire ok;\n    xr2 u_ok (.A1(count[0]), .A2(qn[0]), .Z(ok));\nendmodule";
    let probed = case(
        Box::leak(COUNTER.replace("endmodule", probe).into_boxed_str()),
        true,
        &[("ok", None, true)],
        &[],
    );
    assert_eq!(checker(&probed), Report::BoundedPass { depth: DEPTH });
    for (number, case) in CASES.iter().chain([&probed]).enumerate() {
        let report = checker(case);
        let context = format!("case {number}: {report:?}");
        match report {
            Report::BoundedPass { depth } => {
                assert!(satisfiable(&program, &dir, case, depth + 1), "{context}");
                assert!(!violable(&program, &dir, case, depth + 1), "{context}");
            }
            Report::Violated { cycle, .. } => {
                assert!(!violable(&program, &dir, case, cycle), "{context}");
                assert!(violable(&program, &dir, case, cycle + 1), "{context}");
            }
            Report::ContradictoryAssumptions { cycle } => {
                assert!(satisfiable(&program, &dir, case, cycle), "{context}");
                assert!(!violable(&program, &dir, case, cycle), "{context}");
                assert!(!satisfiable(&program, &dir, case, cycle + 1), "{context}");
            }
            Report::Unknown { .. } => panic!("{context}"),
        }
    }
}

#[test]
fn the_cases_reach_every_verdict() {
    // The oracle test above has this fixed target.
    let verdicts: Vec<Option<usize>> = CASES
        .iter()
        .map(|case| match checker(case) {
            Report::Violated { cycle, .. } => Some(cycle),
            _ => None,
        })
        .collect();
    assert_eq!(verdicts[..3], [Some(5), Some(9), Some(16)]);
    assert!(matches!(checker(&CASES[3]), Report::BoundedPass { .. }));
    assert_eq!(
        checker(&CASES[7]),
        Report::ContradictoryAssumptions { cycle: 0 }
    );
    assert_eq!(
        checker(&CASES[13]),
        Report::ContradictoryAssumptions { cycle: 2 }
    );
}
