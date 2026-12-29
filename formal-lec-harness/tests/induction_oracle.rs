//! The induction checker against Yosys as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), every pair
//! of the checker's fixtures is compared with `miter -equiv`, `async2sync`
//! and `sat -tempinduct -seq 1 -maxsteps 40`: Yosys proves the pair exactly
//! when the checker proves it, fails the base case exactly when the checker
//! reports a difference, and gives up at its limit exactly when the checker
//! reports `Unknown`. The pairs where only one tool finishes are listed by
//! the test. On the toggle pair run as plain induction with the checker's
//! limit of 10, Yosys proves at length 16 and the checker reports `Unknown`
//! at its limit. On the backward-retimed pair, `retime_bwd_gold.v` against
//! `retime_bwd_gate.v`, the checker proves at `k = 1` by the equality of a
//! register with a net, and Yosys gives up at 40 steps: its induction
//! assumes nothing of the state, and the free-running counter keeps the
//! states of a failing step apart. The forward-retimed pair Yosys proves at
//! length 33, one past the counter's period, where the checker needs `k = 1`
//! (Yosys 0.67+post, git b8e7da6f). The two tools then agree on the verdict
//! of every pair. Without Yosys the test skips, with a message.

use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::induction::{check, Options, Report};
use formal_lec::seq::{Polarity, Reset};
use formal_lec_harness::oracle::{
    induction_script, parse_induction_outcome, parse_version, Discovery, InductionOutcome,
    YosysOracle,
};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");

/// The gold library with a flip-flop the reset sets, for the toggle pair.
const SET_CELLS: &str = "library ( set_cells ) {
  cell ( INV ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : \"!A\"; }
  }
  cell ( AND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : \"A & B\"; }
  }
  cell ( NAND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : \"!(A & B)\"; }
  }
  cell ( XOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : \"A ^ B\"; }
  }
  cell ( OR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : \"A | B\"; }
  }
  cell ( BUF ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : \"A\"; }
  }
  cell ( DFFR ) {
    ff ( IQ, IQN ) {
      next_state : \"D\";
      clocked_on : \"CK\";
      clear : \"!RN\";
    }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( RN ) { direction : input; }
    pin ( Q ) { direction : output; function : \"IQ\"; }
  }
  cell ( DFFS ) {
    ff ( IQ, IQN ) {
      next_state : \"D\";
      clocked_on : \"CK\";
      preset : \"!SN\";
    }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( SN ) { direction : input; }
    pin ( Q ) { direction : output; function : \"IQ\"; }
  }
}";

/// A fixture pair: its name, each netlist with its library, the reset every
/// pair but the adder starts from, the limit of `k`, and whether the step is
/// strengthened.
struct Pair {
    name: &'static str,
    gold: &'static str,
    gold_cells: &'static str,
    gate: &'static str,
    gate_cells: &'static str,
    /// `rst_n` low for one cycle.
    reset: bool,
    max_k: usize,
    strengthen: bool,
    /// Which tools finish.
    finish: Finish,
}

/// Which tools reach a verdict on a pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Finish {
    /// Both: a proof or a base-case failure, and the same verdict.
    Both,
    /// Yosys proves the pair at an induction length beyond the checker's
    /// limit, and the checker reports `Unknown` there.
    YosysAlone,
    /// The checker proves the pair, and Yosys gives up at its limit of
    /// steps without a verdict.
    CheckerAlone,
}

const COUNTER: Pair = Pair {
    name: "counter_gold / counter_gate",
    gold: include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
    gold_cells: GOLD_CELLS,
    gate: include_str!("../../formal-lec/fixtures/lec/counter_gate.v"),
    gate_cells: GATE_CELLS,
    reset: true,
    max_k: 16,
    strengthen: true,
    finish: Finish::Both,
};

const TOGGLE: Pair = Pair {
    name: "toggle_gold / toggle_gate, strengthened",
    gold: include_str!("../../formal-lec/fixtures/lec/toggle_gold.v"),
    gold_cells: SET_CELLS,
    gate: include_str!("../../formal-lec/fixtures/lec/toggle_gate.v"),
    gate_cells: SET_CELLS,
    reset: true,
    // The limit the fixture states: plain induction fails at every `k` up
    // to it.
    max_k: 10,
    strengthen: true,
    finish: Finish::Both,
};

/// A retimed pair in cells of the gold library: `retime_<direction>_gold.v`
/// against the netlist named by the fixture.
const RETIMED: Pair = Pair {
    name: "retime_fwd_gold / retime_fwd_gate",
    gold: include_str!("../../formal-lec/fixtures/lec/retime_fwd_gold.v"),
    gold_cells: GOLD_CELLS,
    gate: include_str!("../../formal-lec/fixtures/lec/retime_fwd_gate.v"),
    gate_cells: GOLD_CELLS,
    reset: true,
    max_k: 16,
    strengthen: true,
    finish: Finish::Both,
};

const PAIRS: [Pair; 12] = [
    COUNTER,
    Pair {
        name: "counter_gold / counter_bug",
        gate: include_str!("../../formal-lec/fixtures/lec/counter_bug.v"),
        ..COUNTER
    },
    Pair {
        name: "counter_gold / counter_late",
        gate: include_str!("../../formal-lec/fixtures/lec/counter_late.v"),
        gate_cells: GOLD_CELLS,
        ..COUNTER
    },
    Pair {
        name: "fsm_binary / fsm_onehot",
        gold: include_str!("../../formal-lec/fixtures/lec/fsm_binary.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/fsm_onehot.v"),
        gate_cells: GOLD_CELLS,
        reset: true,
        max_k: 16,
        strengthen: true,
        finish: Finish::Both,
    },
    Pair {
        name: "adder8_gold / adder8_gate",
        gold: include_str!("../../formal-lec/fixtures/lec/adder8_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/adder8_gate.v"),
        gate_cells: GATE_CELLS,
        reset: false,
        max_k: 16,
        strengthen: true,
        finish: Finish::Both,
    },
    TOGGLE,
    Pair {
        name: "toggle_gold / toggle_gate, plain",
        max_k: 10,
        strengthen: false,
        finish: Finish::YosysAlone,
        ..TOGGLE
    },
    Pair {
        name: "mark_gold / mark_gate",
        gold: include_str!("../../formal-lec/fixtures/lec/mark_gold.v"),
        gold_cells: GOLD_CELLS,
        gate: include_str!("../../formal-lec/fixtures/lec/mark_gate.v"),
        gate_cells: GOLD_CELLS,
        reset: true,
        max_k: 16,
        strengthen: true,
        finish: Finish::Both,
    },
    // The retimed pairs, each proved at `k = 1` by an equality of a
    // register with a net, and the copy of each with the enable a retiming
    // can lose, whose base case fails.
    RETIMED,
    Pair {
        name: "retime_fwd_gold / retime_fwd_bug",
        gate: include_str!("../../formal-lec/fixtures/lec/retime_fwd_bug.v"),
        ..RETIMED
    },
    Pair {
        name: "retime_bwd_gold / retime_bwd_gate",
        gold: include_str!("../../formal-lec/fixtures/lec/retime_bwd_gold.v"),
        gate: include_str!("../../formal-lec/fixtures/lec/retime_bwd_gate.v"),
        finish: Finish::CheckerAlone,
        ..RETIMED
    },
    Pair {
        name: "retime_bwd_gold / retime_bwd_bug",
        gold: include_str!("../../formal-lec/fixtures/lec/retime_bwd_gold.v"),
        gate: include_str!("../../formal-lec/fixtures/lec/retime_bwd_bug.v"),
        ..RETIMED
    },
];

/// The induction report of the pair under its options.
fn checker(pair: &Pair) -> Report {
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
            reset: pair.reset.then_some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            max_k: pair.max_k,
            strengthen: pair.strengthen,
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

/// The oracle's answer for the pair over induction lengths up to
/// `max_steps`, with the version line of its log; `reset` holds `rst_n` low
/// in the first cycle.
fn yosys(program: &Path, pair: &Pair, max_steps: usize) -> (InductionOutcome, Option<String>) {
    let design = |source: &str| {
        Design::parse(source).expect("the fixture parses").modules()[0]
            .name()
            .to_owned()
    };
    let reset = pair.reset.then_some(("rst_n", false, 1));
    let script = induction_script(&design(pair.gold), &design(pair.gate), max_steps, reset)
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
        pair.name,
    );
    let outcome = parse_induction_outcome(&log)
        .unwrap_or_else(|| panic!("{}: no induction result in the log:\n{log}", pair.name));
    (outcome, parse_version(&log))
}

#[test]
fn with_yosys_present_induction_verdicts_agree_on_every_pair() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let mut version = None;
    let (mut yosys_alone, mut checker_alone) = (Vec::new(), Vec::new());
    for pair in &PAIRS {
        let ours = checker(pair);
        let (oracle, seen) = yosys(&program, pair, 40);
        version = seen.or(version);
        let finish = match (&ours, oracle) {
            (Report::Equivalent { .. }, InductionOutcome::Proved)
            | (Report::NonEquivalent(_), InductionOutcome::BaseCaseFailed) => Finish::Both,
            (Report::Unknown { diagnostics, .. }, InductionOutcome::Unfinished) => {
                assert!(diagnostics.is_empty(), "{}: {ours:?}", pair.name);
                Finish::Both
            }
            (Report::Unknown { k, .. }, InductionOutcome::Proved) => {
                yosys_alone.push((pair.name, *k));
                Finish::YosysAlone
            }
            (Report::Equivalent { k, .. }, InductionOutcome::Unfinished) => {
                checker_alone.push((pair.name, *k));
                Finish::CheckerAlone
            }
            _ => panic!(
                "{}: the checker says {ours:?} and Yosys {oracle:?}",
                pair.name
            ),
        };
        assert_eq!(
            finish, pair.finish,
            "{}: the checker says {ours:?} and Yosys {oracle:?}",
            pair.name
        );
        eprintln!("{}: {ours:?} / {oracle:?}", pair.name);
    }
    // The cases where only one tool finishes, listed.
    assert_eq!(yosys_alone, [("toggle_gold / toggle_gate, plain", 10)]);
    assert_eq!(checker_alone, [("retime_bwd_gold / retime_bwd_gate", 1)]);
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}
