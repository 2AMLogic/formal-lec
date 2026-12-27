//! The `formal-lec` program on the fixtures of the repository: one run for
//! each exit code, the JSON each one prints, and the files it is asked to
//! write, checked with the library, its proof checker and the VCD reader of
//! the tests.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Netlist};
use formal_lec::rup;
use formal_lec::sat::{Cnf, Proof};
use formal_lec::seq::{self, trace, Options, Polarity, Reset};
use serde_json::Value;

#[path = "common/vcd.rs"]
mod vcd;

/// The program, as cargo built it for this test.
const PROGRAM: &str = env!("CARGO_BIN_EXE_formal-lec");

/// The path of a fixture of `fixtures/lec`.
fn fixture(name: &str) -> String {
    format!("{}/fixtures/lec/{name}", env!("CARGO_MANIFEST_DIR"))
}

/// A directory of the test's own, under the one cargo gives it.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cli")
        .join(name);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// The options that compare `gold` with `gate` by `command`.
fn comparison(command: &str, gold: &str, gate: &str, gate_library: &str) -> Vec<String> {
    [
        command,
        "--gold",
        &fixture(gold),
        "--gate",
        &fixture(gate),
        "--gold-lib",
        &fixture("gold_cells.lib"),
        "--gate-lib",
        &fixture(gate_library),
    ]
    .map(str::to_owned)
    .to_vec()
}

/// One run of the program on `arguments` and then `more`.
fn launch(arguments: &[String], more: &[&str]) -> Run {
    let output = Command::new(PROGRAM)
        .args(arguments)
        .args(more)
        .output()
        .expect("the program runs");
    Run {
        code: output.status.code().expect("the program exits with a code"),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

/// `arguments` followed by `more`.
fn joined(arguments: &[String], more: &[&str]) -> Vec<String> {
    arguments
        .iter()
        .cloned()
        .chain(more.iter().map(|word| (*word).to_owned()))
        .collect()
}

/// What one run printed and how it exited.
struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Run {
    /// The one JSON object the program printed.
    fn json(&self) -> Value {
        serde_json::from_str(&self.stdout)
            .unwrap_or_else(|error| panic!("not JSON ({error}): {}", self.stdout))
    }
}

/// The JSON of a run without the keys the program adds around the report of
/// the library.
fn report_of(json: &Value) -> Value {
    let mut report = json.clone();
    for key in ["compared", "certificate", "files"] {
        report.as_object_mut().unwrap().remove(key);
    }
    report
}

/// A reference netlist and a netlist under test, each with its library, as
/// the program reads them.
struct Case {
    gold: Design,
    gate: Design,
    gold_library: Library,
    gate_library: Library,
}

impl Case {
    fn read(gold: &str, gate: &str, gate_library: &str) -> Self {
        let text = |name: &str| fs::read_to_string(fixture(name)).unwrap();
        Self {
            gold: Design::parse(&text(gold)).unwrap(),
            gate: Design::parse(&text(gate)).unwrap(),
            gold_library: Library::parse(&text("gold_cells.lib")).unwrap(),
            gate_library: Library::parse(&text(gate_library)).unwrap(),
        }
    }

    fn netlists(&self) -> (Netlist<'_>, Netlist<'_>) {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        (
            side(&self.gold, &self.gold_library),
            side(&self.gate, &self.gate_library),
        )
    }
}

/// The options of a sequential check to `depth` with `rst_n` low for `held`
/// cycles.
fn from_reset(depth: usize, held: usize) -> Options<'static> {
    Options {
        depth,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: held,
        }),
        ..Options::default()
    }
}

#[test]
fn an_equivalent_pair_exits_with_0_and_prints_its_certificate() {
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib"),
        &[],
    );
    assert_eq!(run.code, 0);
    assert!(run.stderr.is_empty());
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["endpoints"], 2);
    assert_eq!(
        json["compared"],
        serde_json::json!({
            "gold": fixture("adder8_gold.v"),
            "gate": fixture("adder8_gate.v"),
            "gold_library": fixture("gold_cells.lib"),
            "gate_library": fixture("gate_cells.lib"),
            "top": null,
        })
    );
    // The proof behind the verdict: the solver refuted the miter, and the
    // JSON gives the sizes of the library's certificate.
    let case = Case::read("adder8_gold.v", "adder8_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let proof = lec::certify(&gold, &gate, &lec::Options::default()).unwrap();
    assert_eq!(
        json["certificate"],
        serde_json::json!({
            "basis": proof.basis(),
            "variables": proof.cnf().num_vars(),
            "clauses": proof.cnf().clauses().len(),
            "steps": proof.proof().steps().len(),
        })
    );
    assert_eq!(json["certificate"]["basis"], "solver");
    // No file was asked for, and none is reported.
    assert!(json.get("files").is_none());

    // A netlist compared with itself needs no solver: structural hashing
    // settles every endpoint.
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_gold.v", "gold_cells.lib"),
        &[],
    );
    assert_eq!(run.code, 0);
    assert_eq!(
        run.json()["certificate"],
        serde_json::json!({"basis": "structural_hashing", "variables": 1, "clauses": 2, "steps": 2})
    );
}

#[test]
fn a_different_pair_exits_with_1_and_prints_bounded_witnesses() {
    let arguments = comparison("comb", "adder8_gold.v", "adder8_bug.v", "gate_cells.lib");
    let run = launch(&arguments, &[]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["endpoints"], 2);
    assert_eq!(json["differing"], 2);
    assert_eq!(json["truncated"], false);
    let witnesses = json["witnesses"].as_array().unwrap();
    assert_eq!(witnesses.len(), 2);
    assert_eq!(witnesses[0]["endpoint"]["name"], "sum");
    assert_eq!(witnesses[0]["endpoint"]["kind"], "output");
    // One value per primary input, in both netlists, under which they differ.
    assert_eq!(
        witnesses[0]["inputs"],
        serde_json::json!({"a": "8'b00000000", "b": "8'b00101111", "cin": "1'b1"})
    );
    assert_ne!(witnesses[0]["gold"], witnesses[0]["gate"]);
    // The report is the one the library gives.
    let case = Case::read("adder8_gold.v", "adder8_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let library = serde_json::from_str::<Value>(
        &lec::check_with(&gold, &gate, &lec::Options::default()).to_json(),
    )
    .unwrap();
    assert_eq!(report_of(&json), library);
    // No certificate for a difference.
    assert!(json.get("certificate").is_none());

    // The witnesses are cut at the limit, and the report says so.
    let run = launch(&arguments, &["--max-witnesses", "1"]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["differing"], 2);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["witnesses"].as_array().unwrap().len(), 1);
}

#[test]
fn an_unknown_pair_exits_with_2_and_says_why() {
    let arguments = comparison("comb", "adder8_gold.v", "counter_gold.v", "gold_cells.lib");
    let run = launch(&arguments, &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["total"], 14);
    assert_eq!(json["truncated"], false);
    let diagnostics = json["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 14);
    let kinds: Vec<&str> = diagnostics
        .iter()
        .map(|diagnostic| diagnostic["kind"].as_str().unwrap())
        .collect();
    assert!(kinds.contains(&"unmatched_input"));
    assert!(kinds.contains(&"unmatched_output"));
    assert!(kinds.contains(&"unmatched_state"));
    assert!(json.get("certificate").is_none());

    // The diagnostics are cut at the limit: `total` counts every one, and
    // `truncated` says the list leaves some out.
    let run = launch(&arguments, &["--max-diagnostics", "3"]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["total"], 14);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["diagnostics"].as_array().unwrap().len(), 3);
}

#[test]
fn a_missing_or_malformed_file_exits_with_3() {
    let mut arguments = comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib");
    arguments[2] = fixture("no_such_netlist.v");
    let run = launch(&arguments, &[]);
    assert_eq!(run.code, 3);
    assert!(run.stderr.is_empty());
    let json = run.json();
    assert_eq!(json["error"], "read");
    let message = json["message"].as_str().unwrap();
    assert!(
        message.starts_with(&format!("cannot read `{}`:", fixture("no_such_netlist.v"))),
        "{message}"
    );
    assert!(json.get("verdict").is_none());

    // A file that is not what its option asks for is a read error too, at
    // the line the reader stops at.
    let run = launch(
        &comparison("comb", "gold_cells.lib", "adder8_gate.v", "gate_cells.lib"),
        &[],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("Verilog line 4"));
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_gate.v", "adder8_gold.v"),
        &[],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("Liberty line 2"));
}

#[test]
fn a_usage_error_exits_with_3_and_prints_the_usage() {
    let seq = comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let comb = comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib");
    let words = |list: &[&str]| list.iter().map(|word| (*word).to_owned()).collect();
    let cases: Vec<(Vec<String>, &str)> = vec![
        (words(&[]), "a command is required"),
        (comb[..3].to_vec(), "`comb` needs `--gate <file>`"),
        (words(&["lec"]), "unknown command `lec`"),
        (
            words(&["comb", "--gld", "x"]),
            "unknown option `--gld` for `comb`",
        ),
        (words(&["seq", "--depth"]), "`--depth` needs a value"),
        (
            joined(&seq, &["--depth", "ten"]),
            "`--depth` needs a whole number, not `ten`",
        ),
        (
            joined(&seq, &["--depth", "3", "--reset-cycles", "2"]),
            "`--reset-cycles` describes a reset",
        ),
        (
            joined(
                &seq,
                &["--depth", "3", "--reset", "rst", "--reset-polarity", "low"],
            ),
            "`--reset-polarity` is `active-high` or `active-low`, not `low`",
        ),
        (
            joined(&comb, &["--top", "a", "--top", "b"]),
            "`--top` is given twice",
        ),
        (
            words(&["comb", "adder8.v"]),
            "unexpected argument `adder8.v`",
        ),
        // The command line is checked before any file is read.
        (
            vec![
                "seq".to_owned(),
                "--gold".to_owned(),
                "no_such_netlist.v".to_owned(),
                "--reset-cycles".to_owned(),
                "2".to_owned(),
            ],
            "`seq` needs `--gate <file>`",
        ),
    ];
    for (arguments, expected) in cases {
        let run = launch(&arguments, &[]);
        assert_eq!(run.code, 3, "{arguments:?}");
        let json = run.json();
        assert_eq!(json["error"], "usage", "{arguments:?}");
        assert!(
            json["message"].as_str().unwrap().contains(expected),
            "{arguments:?}"
        );
        assert!(run.stderr.contains("Usage:"), "{arguments:?}");
        assert!(run.stderr.contains("--vcd <file>"), "{arguments:?}");
        assert!(run.stderr.contains("Exit codes:"), "{arguments:?}");
    }

    // Help is not an error, and prints the same usage.
    for flag in ["--help", "-h", "help"] {
        let run = launch(&[flag.to_owned()], &[]);
        assert_eq!(run.code, 0, "{flag}");
        assert!(run.stdout.contains("Usage:"), "{flag}");
        assert!(run.stderr.is_empty(), "{flag}");
    }
}

#[test]
fn a_requested_certificate_and_its_formula_are_written_and_check() {
    let dir = scratch("certificate");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("miter.cnf"));
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib"),
        &[
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(
        json["files"],
        serde_json::json!({
            "drat": {"path": drat.to_str().unwrap(), "written": true},
            "dimacs": {"path": dimacs.to_str().unwrap(), "written": true},
        })
    );
    let proof = fs::read_to_string(&drat).unwrap();
    let formula = fs::read_to_string(&dimacs).unwrap();
    assert!(formula.starts_with("p cnf 163 439\n"));
    // The refutation ends with the empty clause, and it refutes the formula.
    assert!(proof.ends_with("0\n"));
    let cnf = Cnf::parse_dimacs(&formula).unwrap();
    let proof = Proof::parse_drat(&proof).unwrap();
    assert_eq!(rup::check(&cnf, &proof), Ok(()));
    // Both files are what the library certifies the pair with.
    let case = Case::read("adder8_gold.v", "adder8_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let certificate = lec::certify(&gold, &gate, &lec::Options::default()).unwrap();
    assert_eq!(fs::read_to_string(&drat).unwrap(), certificate.drat());
    assert_eq!(fs::read_to_string(&dimacs).unwrap(), certificate.dimacs());
    assert_eq!(json["certificate"]["variables"], cnf.num_vars());
    assert_eq!(json["certificate"]["clauses"], cnf.clauses().len());
    assert_eq!(json["certificate"]["steps"], proof.steps().len());
}

#[test]
fn a_requested_certificate_that_the_verdict_does_not_give_is_not_written() {
    let dir = scratch("no-certificate");
    let drat = dir.join("proof.drat");
    // The file of an earlier run is left as it was.
    fs::write(&drat, "an older proof").unwrap();
    let dimacs = dir.join("miter.cnf");
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_bug.v", "gate_cells.lib"),
        &[
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    // The verdict stands, and the exit code is its own.
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    let reason = "only an `equivalent` verdict has a certificate";
    assert_eq!(
        json["files"],
        serde_json::json!({
            "drat": {"path": drat.to_str().unwrap(), "written": false, "reason": reason},
            "dimacs": {"path": dimacs.to_str().unwrap(), "written": false, "reason": reason},
        })
    );
    assert_eq!(fs::read_to_string(&drat).unwrap(), "an older proof");
    assert!(!dimacs.exists());

    // An unknown verdict gives no certificate either.
    let run = launch(
        &comparison("comb", "adder8_gold.v", "counter_gold.v", "gold_cells.lib"),
        &["--drat", drat.to_str().unwrap()],
    );
    assert_eq!(run.code, 2);
    assert_eq!(run.json()["files"]["drat"]["written"], false);
    assert_eq!(fs::read_to_string(&drat).unwrap(), "an older proof");
}

#[test]
fn an_output_file_that_cannot_be_written_is_an_error() {
    let dir = scratch("unwritable");
    let drat = dir.join("no-such-directory").join("proof.drat");
    let run = launch(
        &comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib"),
        &["--drat", drat.to_str().unwrap()],
    );
    // The verdict is printed, with why the file was not written, and the
    // run exits as an error.
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["files"]["drat"]["written"], false);
    let reason = json["files"]["drat"]["reason"].as_str().unwrap();
    assert!(
        reason.starts_with(&format!("cannot write `{}`:", drat.to_str().unwrap())),
        "{reason}"
    );
    assert!(!drat.exists());
}

#[test]
fn a_bounded_pass_prints_bounded_equivalent_with_its_depth_and_exits_with_0() {
    let arguments = comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let run = launch(
        &arguments,
        &[
            "--depth",
            "3",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    // A pass names its depth. It is never `equivalent`, and has no `k` or
    // equalities to look like a proof.
    assert_eq!(json["verdict"], "bounded_equivalent");
    assert_eq!(json["depth"], 3);
    assert!(json.get("k").is_none());
    assert!(json.get("equalities").is_none());
    assert!(json.get("files").is_none());
    let case = Case::read("counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&seq::check(&gold, &gate, &from_reset(3, 1)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);

    // Not even a netlist compared with itself is a proof.
    let run = launch(
        &comparison("seq", "counter_gold.v", "counter_gold.v", "gold_cells.lib"),
        &[
            "--depth",
            "10",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ],
    );
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["verdict"], "bounded_equivalent");
    assert_eq!(run.json()["depth"], 10);

    // Without a depth there is no check to run.
    let run = launch(&arguments, &["--reset", "rst_n"]);
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("`seq` needs `--depth <n>`"));
}

#[test]
fn the_reset_is_read_from_its_three_options() {
    let arguments = comparison("seq", "counter_gold.v", "counter_bug.v", "gate_cells.lib");
    // `rst_n` is active low. Held low for one cycle, the counters part in
    // cycle 3; the default level, active high, holds nothing, and every
    // register starts free: they part at once.
    let run = launch(
        &arguments,
        &[
            "--depth",
            "20",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ],
    );
    assert_eq!(run.code, 1);
    assert_eq!(run.json()["cycle"], 3);
    let run = launch(&arguments, &["--depth", "20", "--reset", "rst_n"]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 0);
    assert_eq!(json["initial_gold"].as_object().unwrap().len(), 4);
    assert_eq!(json["initial_gate"].as_object().unwrap().len(), 4);
    assert_ne!(json["initial_gold"], json["initial_gate"]);
    // Held one cycle longer, the reset delays the difference by one cycle.
    let run = launch(
        &arguments,
        &[
            "--depth",
            "20",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--reset-cycles",
            "2",
        ],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 4);
    assert_eq!(json["cycles"].as_array().unwrap().len(), 5);
    assert_eq!(json["cycles"][1]["rst_n"], "1'b0");
    assert_eq!(json["cycles"][2]["rst_n"], "1'b1");
    // The report is the one the library gives under the same reset.
    let case = Case::read("counter_gold.v", "counter_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&seq::check(&gold, &gate, &from_reset(20, 2)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);
    // A reset port that is not one is a diagnostic, not a guess.
    let run = launch(
        &arguments,
        &[
            "--depth",
            "20",
            "--reset",
            "clk",
            "--reset-polarity",
            "active-low",
        ],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["total"], 1);
    assert_eq!(json["diagnostics"][0]["kind"], "reset_port");
}

#[test]
fn a_sequential_difference_writes_the_trace_of_its_witness() {
    let dir = scratch("trace");
    let vcd = dir.join("counter.vcd");
    let run = launch(
        &comparison("seq", "counter_gold.v", "counter_bug.v", "gate_cells.lib"),
        &[
            "--depth",
            "20",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--vcd",
            vcd.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["cycle"], 3);
    assert_eq!(json["truncated"], false);
    assert_eq!(
        json["files"],
        serde_json::json!({"vcd": {"path": vcd.to_str().unwrap(), "written": true}})
    );
    // The trace runs from the first cycle to the one that differs, and shows
    // the difference in it.
    let text = fs::read_to_string(&vcd).unwrap();
    let trace = vcd::Vcd::parse(&text);
    assert_eq!(trace.times(), [0, 5, 10, 15, 20, 25, 30, 35]);
    // One scope per side, with the registers as `reg`, and no date in the
    // file: the next run gives the same bytes.
    assert!(trace
        .variables()
        .iter()
        .all(|variable| matches!(variable.scope.as_str(), "gold" | "gate")));
    assert_eq!(
        trace.variables()[trace.find("gold.count_reg_0")].kind,
        "reg"
    );
    assert_eq!(trace.variables()[trace.find("gate.count")].width, 4);
    assert_eq!(trace.date(), None);
    let declarations: Vec<&str> = trace
        .declarations()
        .iter()
        .filter(|it| !matches!(it.as_str(), "$scope" | "$upscope" | "$var"))
        .map(String::as_str)
        .collect();
    assert_eq!(declarations, ["$version", "$timescale", "$enddefinitions"]);
    let (gold, gate) = (trace.find("gold.count"), trace.find("gate.count"));
    assert_eq!(trace.value(gold, 20), "0001");
    assert_eq!(trace.value(gate, 20), "0001");
    assert_eq!(trace.value(gold, 30), "0010");
    assert_eq!(trace.value(gate, 30), "0110");
    // It is what the library writes for the same report.
    let case = Case::read("counter_gold.v", "counter_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let options = from_reset(20, 1);
    let report = seq::check(&gold, &gate, &options);
    assert_eq!(text, trace::vcd(&gold, &gate, &options, &report).unwrap());
}

#[test]
fn a_trace_reaches_a_difference_beyond_the_printed_cycles() {
    let dir = scratch("late-trace");
    let vcd = dir.join("late.vcd");
    let arguments = comparison("seq", "counter_gold.v", "counter_late.v", "gold_cells.lib");
    let options = [
        "--depth",
        "20",
        "--reset",
        "rst_n",
        "--reset-polarity",
        "active-low",
        "--reset-cycles",
        "12",
    ];
    // Held for twelve cycles, the reset delays the fault to cycle 16. The
    // printed witness lists the default sixteen cycles and says it was cut.
    let plain = launch(&arguments, &options);
    assert_eq!(plain.code, 1);
    let printed = plain.json();
    assert_eq!(printed["cycle"], 16);
    assert_eq!(printed["truncated"], true);
    assert_eq!(printed["cycles"].as_array().unwrap().len(), 16);
    let case = Case::read("counter_gold.v", "counter_late.v", "gold_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&seq::check(&gold, &gate, &from_reset(20, 12)).to_json())
            .unwrap();
    assert_eq!(report_of(&printed), library);
    // The library refuses to trace the cut witness.
    let report = seq::check(&gold, &gate, &from_reset(20, 12));
    assert!(matches!(
        trace::vcd(&gold, &gate, &from_reset(20, 12), &report),
        Err(trace::Error::Truncated {
            limit: 16,
            needed: 17,
            ..
        })
    ));

    // Asked for a trace, the program prints the same witness and writes a
    // trace that reaches the difference.
    let run = launch(
        &arguments,
        &[options.as_slice(), &["--vcd", vcd.to_str().unwrap()]].concat(),
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycles"], printed["cycles"]);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["files"]["vcd"]["written"], true);
    let text = fs::read_to_string(&vcd).unwrap();
    let trace = vcd::Vcd::parse(&text);
    assert_eq!(trace.times().last(), Some(&165));
    let (gold, gate) = (trace.find("gold.count"), trace.find("gate.count"));
    assert_eq!(trace.value(gold, 150), trace.value(gate, 150));
    assert_eq!(trace.value(gold, 160), "0100");
    assert_eq!(trace.value(gate, 160), "0000");

    // A longer printed witness needs no second run: it reaches the cycle,
    // and is not cut.
    let run = launch(
        &arguments,
        &[options.as_slice(), &["--max-cycles", "20"]].concat(),
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 16);
    assert_eq!(json["truncated"], false);
    assert_eq!(json["cycles"].as_array().unwrap().len(), 17);
    assert_eq!(
        json["cycles"].as_array().unwrap()[..16],
        printed["cycles"].as_array().unwrap()[..]
    );
}

#[test]
fn a_requested_trace_that_the_verdict_does_not_give_is_not_written() {
    let dir = scratch("no-trace");
    let vcd = dir.join("counter.vcd");
    let run = launch(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        &[
            "--depth",
            "3",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--vcd",
            vcd.to_str().unwrap(),
        ],
    );
    // A bounded pass is no difference, so there is no trace; the verdict
    // and its exit code stand, and the JSON says why nothing was written.
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "bounded_equivalent");
    assert_eq!(
        json["files"],
        serde_json::json!({
            "vcd": {
                "path": vcd.to_str().unwrap(),
                "written": false,
                "reason": "only a `non_equivalent` verdict has a trace",
            }
        })
    );
    assert!(!vcd.exists());
}

#[test]
fn the_top_module_is_named_on_both_sides() {
    let arguments = comparison("comb", "adder8_gold.v", "adder8_gate.v", "gate_cells.lib");
    let run = launch(&arguments, &["--top", "adder8"]);
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["compared"]["top"], "adder8");
    assert_eq!(run.json()["verdict"], "equivalent");
    // A module that neither design holds is a diagnostic, not a read error.
    let run = launch(&arguments, &["--top", "nope"]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["diagnostics"].as_array().unwrap().len(), 2);
    assert_eq!(json["diagnostics"][0]["kind"], "top_module");
    assert_eq!(json["diagnostics"][0]["name"], "nope");
}

#[test]
fn two_runs_give_the_same_bytes() {
    let mut outputs = Vec::new();
    for round in ["first", "second"] {
        let dir = scratch(&format!("determinism-{round}"));
        let (drat, dimacs, vcd) = (
            dir.join("proof.drat"),
            dir.join("miter.cnf"),
            dir.join("counter.vcd"),
        );
        let combinational = launch(
            &comparison("comb", "counter_gold.v", "counter_gold.v", "gold_cells.lib"),
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        );
        let sequential = launch(
            &comparison("seq", "counter_gold.v", "counter_late.v", "gold_cells.lib"),
            &[
                "--depth",
                "20",
                "--reset",
                "rst_n",
                "--reset-polarity",
                "active-low",
                "--reset-cycles",
                "12",
                "--vcd",
                vcd.to_str().unwrap(),
            ],
        );
        // The paths name the directory of the round; with it replaced,
        // nothing else differs.
        outputs.push((
            combinational.stdout.replace(dir.to_str().unwrap(), "<dir>"),
            sequential.stdout.replace(dir.to_str().unwrap(), "<dir>"),
            fs::read_to_string(&drat).unwrap(),
            fs::read_to_string(&dimacs).unwrap(),
            fs::read_to_string(&vcd).unwrap(),
        ));
    }
    assert_eq!(outputs[0], outputs[1]);
}
