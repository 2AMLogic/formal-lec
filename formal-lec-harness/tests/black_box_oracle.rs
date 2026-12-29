//! Black-box cut-points against Yosys as a black-box program.
//!
//! With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), a memory
//! read port taken as a black box is compared at each depth with a miter
//! that says the same thing without a black box: the memory's output is an
//! input of the miter that both designs read, and its input pins are
//! outputs of each design that the miter compares with its own. Yosys
//! checks that miter with `async2sync` and `sat -seq`, and by `sat
//! -tempinduct`: it finds no difference within `depth + 1` cycles exactly
//! when the checker reports the pair bounded equivalent to that depth, it
//! finds one from the cycle the checker names, and it proves the miter
//! exactly when the checker's `k`-induction does. A pair whose memory
//! inputs agree in the cycles of reset and part afterwards is found by
//! both at that cycle and proved by neither; a memory clocked by another
//! clock, or by the complement of the clock, is found by both at once.
//! Without Yosys the test skips, with a message.

use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::induction::{self, Report as InductionReport};
use formal_lec::seq::{check, Options, Polarity, Report, Reset};
use formal_lec_harness::oracle::{
    parse_induction_outcome, parse_sequence_outcome, parse_version, Discovery, InductionOutcome,
    SequenceOutcome, YosysOracle,
};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");

/// A memory read port with no function, to append to the gold library for
/// the checker. The miter of the oracle instantiates no such cell, and its
/// library is the gold one alone.
const MEMORY_CELL: &str = r#"  cell ( RAM ) {
    pin ( CLK ) { direction : input; }
    pin ( A ) { direction : input; }
    pin ( Q ) { direction : output; }
  }
"#;

/// The memory as the checker sees it, behind a register the reset clears.
/// Every netlist declares a second clock, which only one pair reads.
const GOLD: &str = "module m (input clk, input clk2, input rst_n, input d, output y);
    wire q, r;
    DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    RAM u (.CLK(clk), .A(q), .Q(r));
    assign y = r;
endmodule";

/// What each netlist under test puts on the memory's pins: the body of
/// the module above the instance, the clock pin and the address pin.
struct Gate {
    name: &'static str,
    wires: &'static str,
    body: &'static str,
    clock: &'static str,
    address: &'static str,
    /// The first cycle in which the memory's inputs part, from the reset.
    parts_at: Option<usize>,
}

const GATES: [Gate; 5] = [
    Gate {
        name: "memory / memory",
        wires: "wire q, r;",
        body: "",
        clock: "clk",
        address: "q",
        parts_at: None,
    },
    Gate {
        name: "memory / address inverted by the data",
        wires: "wire q, r, n;",
        body: "XOR2 x (.A(q), .B(d), .Y(n));",
        clock: "clk",
        address: "n",
        parts_at: Some(0),
    },
    Gate {
        name: "memory / address delayed by a cycle",
        wires: "wire q, q1, r;",
        body: "DFFR r1 (.D(q), .CK(clk), .RN(rst_n), .Q(q1));",
        clock: "clk",
        address: "q1",
        parts_at: Some(2),
    },
    Gate {
        name: "memory / memory on the other clock",
        wires: "wire q, r;",
        body: "",
        clock: "clk2",
        address: "q",
        parts_at: Some(0),
    },
    Gate {
        name: "memory / memory on the complement of the clock",
        wires: "wire q, r, nclk;",
        body: "INV i (.A(clk), .Y(nclk));",
        clock: "nclk",
        address: "q",
        parts_at: Some(0),
    },
];

/// The netlist under test of `gate`, as the checker reads it.
fn netlist(gate: &Gate) -> String {
    format!(
        "module m (input clk, input clk2, input rst_n, input d, output y);
            {wires}
            DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
            {body}
            RAM u (.CLK({clock}), .A({address}), .Q(r));
            assign y = r;
        endmodule",
        wires = gate.wires,
        body = gate.body,
        clock = gate.clock,
        address = gate.address
    )
}

/// The same two netlists for Yosys, with the memory's output an input of
/// the miter and its input pins outputs of each design, in a miter whose
/// `err` is high when any of the three differs. The designs are named
/// `gold` and `gate`.
fn miter(gate: &Gate) -> String {
    let design = |name: &str, wires: &str, body: &str, clock: &str, address: &str| {
        format!(
            "module {name} (input clk, input clk2, input rst_n, input d, input u_Q, output y, output u_A, output u_CLK);\n    {wires}\n    DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));\n    {body}\n    assign r = u_Q; assign y = r; assign u_A = {address}; assign u_CLK = {clock};\nendmodule\n"
        )
    };
    let gold = design("gold", "wire q, r;", "", "clk", "q");
    let other = design("gate", gate.wires, gate.body, gate.clock, gate.address);
    format!(
        "{gold}{other}module miter (input clk, input clk2, input rst_n, input d, input u_Q, output err);
    wire [2:0] g, t;
    gold gg (.clk(clk), .clk2(clk2), .rst_n(rst_n), .d(d), .u_Q(u_Q), .y(g[2]), .u_A(g[1]), .u_CLK(g[0]));
    gate tt (.clk(clk), .clk2(clk2), .rst_n(rst_n), .d(d), .u_Q(u_Q), .y(t[2]), .u_A(t[1]), .u_CLK(t[0]));
    assign err = g != t;
endmodule
"
    )
}

/// The most one pair is compared to.
const DEPTH: usize = 4;

fn cells() -> Library {
    let body = |text: &str| {
        text.split_once('{')
            .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
            .expect("a library group")
            .to_owned()
    };
    Library::parse(&format!(
        "library ( with_memory ) {{\n{MEMORY_CELL}{}\n}}",
        body(GOLD_CELLS)
    ))
    .expect("the library parses")
}

/// The bounded report of the reference against `gate`, from the reset.
fn checker(gate: &Gate, depth: usize) -> Report {
    let (gold, other) = (
        Design::parse(GOLD).unwrap(),
        Design::parse(&netlist(gate)).unwrap(),
    );
    let cells = cells();
    let side = |design| Netlist {
        design,
        library: &cells,
        top: None,
    };
    check(
        &side(&gold),
        &side(&other),
        &Options {
            depth,
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            black_boxes: &["RAM"],
            ..Options::default()
        },
    )
}

/// The proof of the reference against `gate`, from the reset.
fn prover(gate: &Gate) -> InductionReport {
    let (gold, other) = (
        Design::parse(GOLD).unwrap(),
        Design::parse(&netlist(gate)).unwrap(),
    );
    let cells = cells();
    let side = |design| Netlist {
        design,
        library: &cells,
        top: None,
    };
    induction::check(
        &side(&gold),
        &side(&other),
        &induction::Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            black_boxes: &["RAM"],
            ..induction::Options::default()
        },
    )
}

/// Run Yosys on the miter of `gate` with `pass`, and read the version line.
fn yosys(program: &Path, gate: &Gate, pass: &str) -> (String, Option<String>) {
    let script = format!(
        "read_liberty cells.lib\nread_verilog miter.v\nhierarchy -top miter\nflatten\nasync2sync\n{pass}\n"
    );
    let (_, log) = yosys_run::run(
        program,
        run_dir::RunDir::default().dir(),
        &[("cells.lib", GOLD_CELLS), ("miter.v", &miter(gate))],
        &script,
        format_args!("{}", gate.name),
    );
    let version = parse_version(&log);
    (log, version)
}

fn discover() -> Option<std::path::PathBuf> {
    match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}

#[test]
fn with_yosys_present_bounded_verdicts_agree_on_every_black_box_pair() {
    let Some(program) = discover() else {
        return;
    };
    let mut version = None;
    for gate in &GATES {
        match checker(gate, DEPTH) {
            Report::BoundedEquivalent { .. } => {
                assert_eq!(gate.parts_at, None, "{}", gate.name);
                let (log, seen) = yosys(
                    &program,
                    gate,
                    &format!("sat -seq {} -set-at 1 rst_n 0 -prove err 0", DEPTH + 1),
                );
                assert_eq!(
                    parse_sequence_outcome(&log),
                    Some(SequenceOutcome::NoDifference),
                    "{}:\n{log}",
                    gate.name
                );
                version = seen.or(version);
            }
            Report::NonEquivalent { cycle, .. } => {
                assert_eq!(Some(cycle), gate.parts_at, "{}", gate.name);
                // The checker's depth `cycle - 1` is the oracle's `cycle`
                // cycles: one fewer shows no difference, and the cycle the
                // checker names is the first in which the oracle does.
                if cycle > 0 {
                    let (log, _) = yosys(
                        &program,
                        gate,
                        &format!("sat -seq {cycle} -set-at 1 rst_n 0 -prove err 0"),
                    );
                    assert_eq!(
                        parse_sequence_outcome(&log),
                        Some(SequenceOutcome::NoDifference),
                        "{} over {cycle} cycles:\n{log}",
                        gate.name
                    );
                }
                let (log, seen) = yosys(
                    &program,
                    gate,
                    &format!("sat -seq {} -set-at 1 rst_n 0 -prove err 0", cycle + 1),
                );
                assert_eq!(
                    parse_sequence_outcome(&log),
                    Some(SequenceOutcome::Difference),
                    "{} over {} cycles:\n{log}",
                    gate.name,
                    cycle + 1
                );
                version = seen.or(version);
            }
            report @ Report::Unknown { .. } => panic!("{}: {report:?}", gate.name),
        }
    }
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn with_yosys_present_proofs_agree_on_every_black_box_pair() {
    let Some(program) = discover() else {
        return;
    };
    for gate in &GATES {
        let (log, _) = yosys(
            &program,
            gate,
            "sat -tempinduct -seq 1 -maxsteps 8 -set-at 1 rst_n 0 -prove err 0",
        );
        let found = parse_induction_outcome(&log)
            .unwrap_or_else(|| panic!("{}: no induction outcome in the log:\n{log}", gate.name));
        let report = prover(gate);
        match (gate.parts_at, found, &report) {
            (None, InductionOutcome::Proved, InductionReport::Equivalent { .. }) => {}
            (Some(_), InductionOutcome::BaseCaseFailed, InductionReport::NonEquivalent(_)) => {}
            _ => panic!(
                "{}: the oracle says {found:?} and the checker {report:?}",
                gate.name
            ),
        }
    }
}
