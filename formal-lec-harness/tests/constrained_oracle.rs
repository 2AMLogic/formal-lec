//! Held inputs and ignored ports against Yosys as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), the register
//! bank and its scan-inserted form are compared with the scan enable and
//! the scan input held off and the scan output left out, exactly as the
//! checker holds them, and Yosys gives the same verdict at each of its
//! three checks: the combinational `equiv_*` flow, the bounded `sat -seq`
//! and the proof by `sat -tempinduct`. With the scan enable free, both find
//! the chain shifting the registers apart; with the polarity of the scan
//! multiplexers wrong, both find the difference under the hold.
//!
//! `miter -equiv` and `equiv_make` insist that every port of one design has
//! a counterpart in the other, so the miter is written as Verilog here: one
//! module that instantiates both designs, with an `err` output that is high
//! when their `q` disagree. The scan output is left unconnected, which is
//! what an ignored port is. The bounded check holds the scan pins with
//! `-set-at` at every step, as the checker holds them in every cycle. The
//! proof by induction and the combinational flow tie the scan pins in a
//! wrapper of the netlist under test: `sat -tempinduct` constrains its base
//! case alone and `equiv_simple` takes no input constraint, while the
//! checker holds the input in the induction step and in every cycle of the
//! simulation that proposes equalities. Without Yosys the test skips, with
//! a message.

use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Held, Netlist};
use formal_lec::seq::induction;
use formal_lec::seq::{self, Options, Polarity, Report, Reset};
use formal_lec_harness::oracle::{
    parse_induction_outcome, parse_proof_status, parse_sequence_outcome, parse_version, Discovery,
    InductionOutcome, ProofStatus, SequenceOutcome, YosysOracle,
};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const REGBANK_GOLD: &str = include_str!("../../formal-lec/fixtures/lec/regbank_gold.v");
const REGBANK_SCAN: &str = include_str!("../../formal-lec/fixtures/lec/regbank_scan.v");
const REGBANK_SCAN_BUG: &str = include_str!("../../formal-lec/fixtures/lec/regbank_scan_bug.v");

/// The miter of the two designs over the scan pins as inputs: `err` is high
/// when `q` differs. The scan output of the netlist under test hangs.
const MITER: &str = "module miter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [3:0] d,
    input  wire       scan_en,
    input  wire       scan_in,
    output wire       err
);
    wire [3:0] qg;
    wire [3:0] qt;
    gold g (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .q(qg));
    gate t (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .scan_en(scan_en), .scan_in(scan_in),
             .q(qt), .scan_out());
    assign err = qg != qt;
endmodule
";

/// The miter with the scan pins of the netlist under test tied off, for the
/// proof by induction, which constrains its base case alone.
const HELD_MITER: &str = "module miter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [3:0] d,
    output wire       err
);
    wire [3:0] qg;
    wire [3:0] qt;
    gold g (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .q(qg));
    gate t (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .scan_en(1'b0), .scan_in(1'b0),
             .q(qt), .scan_out());
    assign err = qg != qt;
endmodule
";

/// The netlist under test with its scan pins tied off, under the ports of
/// the reference: for `equiv_make`, which matches ports by name.
const TIED: &str = "module tied (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [3:0] d,
    output wire [3:0] q
);
    gate t (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .scan_en(1'b0), .scan_in(1'b0),
             .q(q), .scan_out());
endmodule
";

/// The depth the bounded checks go to.
const DEPTH: usize = 8;

/// The scan pins held off and the scan output left out, as the checker
/// takes them.
const HELD: [Held<&str>; 2] = [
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
];
const IGNORED: [&str; 1] = ["scan_out"];

fn sides(gate: &str) -> (Library, Library, Design, Design) {
    (
        Library::parse(GOLD_CELLS).unwrap(),
        Library::parse(GATE_CELLS).unwrap(),
        Design::parse(REGBANK_GOLD).unwrap(),
        Design::parse(gate).unwrap(),
    )
}

/// The files of the pair with its libraries and the miter wrappers, the
/// netlist under test as `gate.v`.
fn inputs(source: &'static str) -> Vec<(&'static str, &'static str)> {
    vec![
        ("gold.lib", GOLD_CELLS),
        ("gate.lib", GATE_CELLS),
        ("regbank_gold.v", REGBANK_GOLD),
        ("gate.v", source),
        ("miter.v", MITER),
        ("held.v", HELD_MITER),
        ("tied.v", TIED),
    ]
}

/// The lines that read each design with its library, flatten it and pass it
/// through `async2sync`, each stashed apart: the reference as `gold`, and
/// the netlist under test as `gate`.
fn designs() -> String {
    "read_liberty gold.lib\n\
     read_verilog regbank_gold.v\n\
     rename regbank gold\n\
     hierarchy -top gold\n\
     flatten\n\
     async2sync\n\
     design -stash gold_side\n\
     read_liberty gate.lib\n\
     read_verilog gate.v\n\
     rename regbank gate\n\
     hierarchy -top gate\n\
     flatten\n\
     async2sync\n\
     design -stash gate_side\n"
        .to_owned()
}

/// The lines that bring the netlist under test back as the module `tied`,
/// its scan pins held off under the ports of the reference.
fn tied() -> String {
    format!(
        "{}\
         design -copy-from gate_side -as gate gate\n\
         read_verilog tied.v\n\
         hierarchy -top tied\n\
         flatten\n\
         async2sync\n\
         design -stash tied_side\n",
        designs()
    )
}

/// The lines that bring both designs back and read the miter `wrapper`,
/// flattened.
fn miter(wrapper: &str) -> String {
    format!(
        "{}\
         design -copy-from gold_side -as gold gold\n\
         design -copy-from gate_side -as gate gate\n\
         read_verilog {wrapper}\n\
         hierarchy -top miter\n\
         flatten\n\
         async2sync\n",
        designs()
    )
}

/// Runs `script` on the pair, with its files, and returns the log.
fn yosys(program: &Path, source: &'static str, gate: &'static str, script: &str) -> String {
    let (_, log) = yosys_run::run(
        program,
        run_dir::RunDir::default().dir(),
        &inputs(source),
        script,
        format_args!("the scan bank {gate} under its hold"),
    );
    log
}

/// The combinational verdict of Yosys: how many `$equiv` cells of the
/// reference and the tied netlist it proves.
fn combinational(program: &Path, source: &'static str, gate: &'static str) -> Option<ProofStatus> {
    let script = format!(
        "{}\
         design -copy-from gold_side -as gold gold\n\
         design -copy-from tied_side -as tied tied\n\
         equiv_make gold tied equiv\n\
         hierarchy -top equiv\n\
         equiv_simple\n\
         equiv_induct\n\
         equiv_status\n",
        tied()
    );
    parse_proof_status(&yosys(program, source, gate, &script))
}

/// The bounded verdict of Yosys over `steps` cycles, the reset in the
/// first, with the scan pins held at every step when `held`.
fn bounded(
    program: &Path,
    source: &'static str,
    gate: &'static str,
    steps: usize,
    held: bool,
) -> SequenceOutcome {
    let mut script = format!("{}sat -seq {steps} -set-at 1 rst_n 0", miter("miter.v"));
    if held {
        for step in 1..=steps {
            script.push_str(&format!(
                " -set-at {step} scan_en 0 -set-at {step} scan_in 0"
            ));
        }
    }
    script.push_str(" -prove err 0\n");
    let log = yosys(program, source, gate, &script);
    parse_sequence_outcome(&log).unwrap_or_else(|| panic!("no sat result in the log:\n{log}"))
}

/// The verdict of Yosys by temporal induction on the miter with the scan
/// pins tied off, the reset in the first cycle.
fn inducted(program: &Path, source: &'static str, gate: &'static str) -> InductionOutcome {
    let script = format!(
        "{}sat -tempinduct -seq 1 -maxsteps 10 -set-at 1 rst_n 0 -prove err 0\n",
        miter("held.v")
    );
    let log = yosys(program, source, gate, &script);
    parse_induction_outcome(&log)
        .unwrap_or_else(|| panic!("no induction result in the log:\n{log}"))
}

/// The checker's bounded report of the pair under the constraints.
fn checker_bounded(gate: &str, held: &[Held<&str>], ignored: &[&str]) -> Report {
    let (gold_cells, gate_cells, gold, gate) = sides(gate);
    let side = |design, library| Netlist {
        design,
        library,
        top: None,
    };
    seq::check(
        &side(&gold, &gold_cells),
        &side(&gate, &gate_cells),
        &Options {
            depth: DEPTH,
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            held,
            ignored,
            ..Options::default()
        },
    )
}

fn checker_inducted(gate: &str) -> induction::Report {
    let (gold_cells, gate_cells, gold, gate) = sides(gate);
    let side = |design, library| Netlist {
        design,
        library,
        top: None,
    };
    induction::check(
        &side(&gold, &gold_cells),
        &side(&gate, &gate_cells),
        &induction::Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            held: &HELD,
            ignored: &IGNORED,
            ..induction::Options::default()
        },
    )
}

fn program() -> Option<std::path::PathBuf> {
    match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}

#[test]
fn with_yosys_present_the_scan_bank_agrees_under_its_hold_at_every_check() {
    let Some(program) = program() else {
        return;
    };
    let mut version = None;
    for (name, source) in [
        ("regbank_scan.v", REGBANK_SCAN),
        ("regbank_scan_bug.v", REGBANK_SCAN_BUG),
    ] {
        let (gold_cells, gate_cells, gold, gate) = sides(source);
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        let (gold, gate) = (side(&gold, &gold_cells), side(&gate, &gate_cells));
        // The combinational check: the checker's verdict under the hold,
        // and the `$equiv` cells Yosys proves on the pair with the pins
        // tied off.
        let report = lec::check_with(
            &gold,
            &gate,
            &lec::Options {
                held: &HELD,
                ignored: &IGNORED,
                ..lec::Options::default()
            },
        );
        let status = combinational(&program, source, name).expect("an equiv_status in the log");
        // One `$equiv` cell per bit of `q`, which the scan output is not in.
        assert_eq!(status.total, 4, "{name}: {status:?}");
        match (&report, status.proven == status.total) {
            (lec::Report::Equivalent { .. }, true) => {}
            (lec::Report::NonEquivalent { .. }, false) => {}
            _ => panic!("{name}: the checker says {report:?} and Yosys {status:?}"),
        }
        // The bounded check: the checker's depth `DEPTH` is the oracle's
        // `DEPTH + 1` steps.
        match checker_bounded(source, &HELD, &IGNORED) {
            Report::BoundedEquivalent { depth, .. } => {
                assert_eq!(depth, DEPTH, "{name}");
                assert_eq!(
                    bounded(&program, source, name, DEPTH + 1, true),
                    SequenceOutcome::NoDifference,
                    "{name} held off over {} cycles",
                    DEPTH + 1
                );
            }
            Report::NonEquivalent { cycle, .. } => {
                assert_eq!(
                    bounded(&program, source, name, cycle, true),
                    SequenceOutcome::NoDifference,
                    "{name} over {cycle} cycles"
                );
                assert_eq!(
                    bounded(&program, source, name, cycle + 1, true),
                    SequenceOutcome::Difference,
                    "{name}"
                );
            }
            report @ Report::Unknown { .. } => panic!("{name}: {report:?}"),
        }
        // The proof by induction, with the pins tied in the oracle.
        match checker_inducted(source) {
            induction::Report::Equivalent { .. } => assert_eq!(
                inducted(&program, source, name),
                InductionOutcome::Proved,
                "{name}"
            ),
            induction::Report::NonEquivalent(_) => assert_eq!(
                inducted(&program, source, name),
                InductionOutcome::BaseCaseFailed,
                "{name}"
            ),
            report => panic!("{name}: {report:?}"),
        }
        version = parse_version(&yosys(&program, source, name, &designs())).or(version);
    }
    // With the scan enable free, both find the chain shifting the registers
    // apart: the checker with the pin ignored, Yosys without the `-set-at`.
    let free = checker_bounded(REGBANK_SCAN, &HELD[1..], &["scan_out", "scan_en"]);
    let Report::NonEquivalent { cycle, .. } = free else {
        panic!("a free scan enable shifts the chain: {free:?}");
    };
    assert_eq!(
        bounded(&program, REGBANK_SCAN, "regbank_scan.v", cycle, false),
        SequenceOutcome::NoDifference
    );
    assert_eq!(
        bounded(&program, REGBANK_SCAN, "regbank_scan.v", cycle + 1, false),
        SequenceOutcome::Difference
    );
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn the_checker_alone_parts_the_faulty_bank_under_its_hold() {
    let Report::NonEquivalent { cycle, .. } = checker_bounded(REGBANK_SCAN_BUG, &HELD, &IGNORED)
    else {
        panic!("the wrong polarity shows with the scan enable off");
    };
    assert_eq!(cycle, 2);
    assert!(matches!(
        checker_bounded(REGBANK_SCAN, &HELD, &IGNORED),
        Report::BoundedEquivalent { depth: DEPTH, .. }
    ));
}
