//! The `formal-lec` program on the fixtures of the repository: one run for
//! each exit code, the JSON each one prints, and the files it is asked to
//! write, checked with the library, its proof checker, the VCD reader of the
//! tests and, for a trace of a violated assertion, the trace evaluator.
//! The certificates of `seq --induction` go to the external DRAT checker
//! too when `DRAT_CHECKER_BIN` names one.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Held, Netlist};
use formal_lec::rup;
use formal_lec::sat::{Cnf, Proof};
use formal_lec::seq::induction::{self, Refutation};
use formal_lec::seq::{self, trace, Options, Polarity, Reset};
use formal_lec::sva::{self, bounded};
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

/// A scratch directory of the test's own, emptied first: a test that
/// counts what a run wrote finds only that.
fn fresh(name: &str) -> PathBuf {
    let dir = scratch(name);
    match fs::remove_dir_all(&dir) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => panic!("cannot empty {}: {error}", dir.display()),
    }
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
    let mut command = Command::new(PROGRAM);
    command.args(arguments).args(more);
    run(&mut command)
}

/// One run of the program with `--induction <max_k>` on `arguments`, the
/// reset options of [proving], and then `more`.
fn proving_run(arguments: &[String], max_k: usize, held: usize, more: &[&str]) -> Run {
    let mut options = vec![
        "--induction".to_owned(),
        max_k.to_string(),
        "--reset".to_owned(),
        "rst_n".to_owned(),
        "--reset-polarity".to_owned(),
        "active-low".to_owned(),
    ];
    if held != 1 {
        options.extend(["--reset-cycles".to_owned(), held.to_string()]);
    }
    options.extend(more.iter().map(|word| (*word).to_owned()));
    let mut command = Command::new(PROGRAM);
    command.args(arguments).args(&options);
    run(&mut command)
}

fn run(command: &mut Command) -> Run {
    let output = command.output().expect("the program runs");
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

/// The JSON of an `sva` run without the keys the program adds around the
/// report of the library.
fn checked_report_of(json: &Value) -> Value {
    let mut report = json.clone();
    for key in [
        "checked",
        "files",
        "depth",
        "assumptions",
        "assumptions_total",
        "assumptions_truncated",
        "never_triggered",
        "never_triggered_total",
        "never_triggered_truncated",
        "trace",
    ] {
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

/// The options of a proof by induction with `k` up to `max_k`, `rst_n` low
/// for `held` cycles.
fn proving(max_k: usize, held: usize) -> induction::Options<'static> {
    induction::Options {
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: held,
        }),
        max_k,
        ..induction::Options::default()
    }
}

/// The refutations of `certificate` in the order of its parts: the base
/// and the step of the outputs, then those of every equality.
fn refutations(certificate: &induction::Certificate) -> Vec<&Refutation> {
    let mut parts = vec![certificate.base(), certificate.step()];
    for proved in certificate.equalities() {
        parts.push(&proved.base);
        parts.push(&proved.step);
    }
    parts
}

/// A netlist of `count` registers that the reset clears, each loading its
/// own bit of `d` into its own bit of `q`.
fn registers(count: usize) -> String {
    let cells: Vec<String> = (0..count)
        .map(|bit| format!("    DFFR r{bit} (.D(d[{bit}]), .CK(clk), .RN(rst_n), .Q(q[{bit}]));"))
        .collect();
    format!(
        "module m (input clk, input rst_n, input [{top}:0] d, output [{top}:0] q);\n{}\nendmodule\n",
        cells.join("\n"),
        top = count - 1
    )
}

/// Writes a netlist of `registers(count)` into `dir` under `name`.
fn wide_netlist(dir: &Path, name: &str, count: usize) -> String {
    let path = dir.join(name);
    fs::write(&path, registers(count)).unwrap();
    path.to_str().unwrap().to_owned()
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
        (
            words(&["seq", "--properties", "p.sva"]),
            "unknown option `--properties` for `seq`",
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
        // The proof and the bounded check do not mix, and a certificate
        // belongs to a proof. Both are checked before any file is read.
        (
            words(&["seq", "--depth", "3", "--induction", "2"]),
            "`--depth <n>` bounds a check and `--induction <k>` proves the pair",
        ),
        (
            words(&["seq", "--depth", "3", "--drat", "proof.drat"]),
            "`--drat` writes the certificate of a proof, and needs `--induction <k>`",
        ),
        (
            words(&["seq", "--depth", "3", "--dimacs", "miter.cnf"]),
            "`--dimacs` writes the certificate of a proof, and needs `--induction <k>`",
        ),
        (
            words(&["seq", "--induction"]),
            "`--induction` needs a value",
        ),
        (
            joined(&seq, &["--induction", "two"]),
            "`--induction` needs a whole number, not `two`",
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
        assert!(run.stderr.contains("--induction <k>"), "{arguments:?}");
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
fn a_latch_fault_changes_the_vcd_only_in_the_sampled_phase() {
    let path = scratch("latches").join("fault.vcd");
    let run = launch(
        &comparison(
            "seq",
            "master_slave_gold.v",
            "master_slave_bug.v",
            "gold_cells.lib",
        ),
        &[
            "--depth",
            "4",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--vcd",
            path.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 1, "{}", run.stderr);
    let report = run.json();
    assert_eq!(report["cycle"], 1);
    assert_eq!(report["output"], "q");
    assert_eq!(report["initial_gate"], serde_json::json!({}));
    let trace = vcd::Vcd::parse(&fs::read_to_string(path).unwrap());
    assert_eq!(trace.times(), [0, 5, 10, 15]);
    for name in ["gate.master", "gate.slave", "gate.m", "gate.q"] {
        let id = trace.find(name);
        assert_eq!(trace.value(id, 10), "0", "{name} held high-clock");
        assert_eq!(trace.value(id, 15), "1", "{name} transparent low-clock");
    }
    assert_eq!(trace.value(trace.find("gold.q"), 15), "0");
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
    assert!(json.get("black_boxes").is_none());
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
    // The library can replay the same report read back from JSON.
    let case = Case::read("counter_gold.v", "counter_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let options = from_reset(20, 1);
    let report = serde_json::from_value(report_of(&json)).unwrap();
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
fn a_proof_by_induction_prints_equivalent_with_its_certificate() {
    let arguments = comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let run = proving_run(&arguments, 4, 1, &[]);
    assert_eq!(run.code, 0);
    assert!(run.stderr.is_empty());
    let json = run.json();
    // A proof names its depth and its equalities. It is the report of the
    // library, and `certificate` gives the sizes of every formula and
    // refutation behind it.
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["k"], 1);
    assert_eq!(json["truncated"], false);
    assert_eq!(json["equalities"].as_array().unwrap().len(), 4);
    assert!(json.get("base_cycles").is_none());
    let case = Case::read("counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let report = induction::check(&gold, &gate, &proving(4, 1));
    let library = serde_json::from_str::<Value>(&report.to_json()).unwrap();
    assert_eq!(report_of(&json), library);
    let induction::Report::Equivalent { certificate, .. } = &report else {
        panic!("{report:?} is no proof")
    };
    let count = |refutation: &Refutation| {
        serde_json::json!({
            "variables": refutation.cnf().num_vars(),
            "clauses": refutation.cnf().clauses().len(),
            "steps": refutation.proof().steps().len(),
        })
    };
    assert_eq!(
        json["certificate"]["base_cycles"],
        certificate.base_cycles()
    );
    assert_eq!(json["certificate"]["base"], count(certificate.base()));
    assert_eq!(json["certificate"]["step"], count(certificate.step()));
    let equalities = json["certificate"]["equalities"].as_array().unwrap();
    assert_eq!(equalities.len(), certificate.equalities().len());
    for (entry, proved) in equalities.iter().zip(certificate.equalities()) {
        assert_eq!(entry["equality"]["gold"], proved.equality.gold);
        assert_eq!(entry["equality"]["gate"], proved.equality.gate);
        assert_eq!(entry["base"], count(&proved.base));
        assert_eq!(entry["step"], count(&proved.step));
    }
    // The reset options are the bounded check's: without a reset the
    // registers start free, and the pair parts at once.
    let run = launch(&arguments, &["--induction", "4"]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["cycle"], 0);
    assert_eq!(json["initial_gold"].as_object().unwrap().len(), 4);
    assert!(json.get("certificate").is_none());
    // The report is the library's, and `k` is the limit asked for: a pair
    // it cannot compare has no proof either.
    let run = launch(
        &comparison("seq", "counter_gold.v", "adder8_gate.v", "gate_cells.lib"),
        &["--induction", "3", "--max-diagnostics", "2"],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["k"], 0);
    assert_eq!(json["base_cycles"], 0);
    assert_eq!(json["unproved"].as_array().unwrap().len(), 0);
    assert_eq!(json["total"], 10);
    assert_eq!(json["truncated"], true);
    let case = Case::read("counter_gold.v", "adder8_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let mut options = proving(3, 1);
    options.reset = None;
    options.limits.diagnostics = 2;
    let library =
        serde_json::from_str::<Value>(&induction::check(&gold, &gate, &options).to_json()).unwrap();
    assert_eq!(report_of(&json), library);
}

#[test]
fn induction_reports_unknown_below_the_depth_a_proof_needs() {
    let arguments = comparison("seq", "fsm_binary.v", "fsm_onehot.v", "gold_cells.lib");
    // One transition does not do: the `unknown` names the limit, the cycles
    // the base case covered, and every register, since no equality is
    // proved at that depth.
    let run = proving_run(&arguments, 1, 1, &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["k"], 1);
    assert_eq!(json["base_cycles"], 2);
    assert_eq!(json["unproved_truncated"], false);
    assert_eq!(
        json["unproved"],
        serde_json::json!([
            {"side": "gold", "name": "state_reg_0"},
            {"side": "gold", "name": "state_reg_1"},
            {"side": "gate", "name": "state_reg_0"},
            {"side": "gate", "name": "state_reg_1"},
            {"side": "gate", "name": "state_reg_2"},
        ])
    );
    assert_eq!(json["total"], 0);
    assert!(json.get("certificate").is_none());
    let case = Case::read("fsm_binary.v", "fsm_onehot.v", "gold_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&induction::check(&gold, &gate, &proving(1, 1)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);

    // Two transitions prove it, with the two matched registers as
    // equalities, and the net `run` of the binary encoding against the
    // one-hot register `state_reg_0`, which it equals on every trace.
    let run = proving_run(&arguments, 2, 1, &[]);
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["k"], 2);
    let equalities: Vec<&str> = json["equalities"]
        .as_array()
        .unwrap()
        .iter()
        .map(|equality| equality["gold"].as_str().unwrap())
        .collect();
    assert_eq!(equalities, ["state_reg_0", "state_reg_1", "run"]);
    assert_eq!(
        json["equalities"][2],
        serde_json::json!({
            "gold": "run", "gate": "state_reg_0", "complemented": false,
            "gold_kind": "net", "gate_kind": "register",
        })
    );
    assert_eq!(json["candidates_cut"], false);
    assert_eq!(json["certificate"]["base_cycles"], 3);
    let library =
        serde_json::from_str::<Value>(&induction::check(&gold, &gate, &proving(2, 1)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);
    // A larger limit stops at the first depth that proves it.
    let run = proving_run(&arguments, 6, 1, &[]);
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["k"], 2);
}

#[test]
fn induction_never_proves_a_pair_with_a_difference() {
    // The fault shows at cycle 5. Below the depth whose base case reaches
    // it the step fails: `unknown`, with the base case holding up to cycle
    // 4 and the registers the fault reaches unproved. Once it reaches it the
    // difference is reported, whatever the limit.
    let arguments = comparison("seq", "counter_gold.v", "counter_late.v", "gold_cells.lib");
    let run = proving_run(&arguments, 4, 1, &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["k"], 4);
    assert_eq!(json["base_cycles"], 5);
    assert_eq!(
        json["unproved"],
        serde_json::json!([
            {"side": "gold", "name": "count_reg_2"},
            {"side": "gold", "name": "count_reg_3"},
            {"side": "gate", "name": "count_reg_2"},
            {"side": "gate", "name": "count_reg_3"},
        ])
    );
    for max_k in [5, 6, 12] {
        let run = proving_run(&arguments, max_k, 1, &[]);
        assert_eq!(run.code, 1, "{max_k}");
        let json = run.json();
        assert_eq!(json["verdict"], "non_equivalent", "{max_k}");
        assert_eq!(
            (json["cycle"].as_u64(), json["truncated"].as_bool()),
            (Some(5), Some(false)),
            "{max_k}"
        );
        assert_eq!(json["cycles"].as_array().unwrap().len(), 5 + 1);
        assert!(json.get("certificate").is_none());
    }
    let case = Case::read("counter_gold.v", "counter_late.v", "gold_cells.lib");
    let (gold, gate) = case.netlists();
    for max_k in [4, 5] {
        let run = proving_run(&arguments, max_k, 1, &[]);
        let library = serde_json::from_str::<Value>(
            &induction::check(&gold, &gate, &proving(max_k, 1)).to_json(),
        )
        .unwrap();
        assert_eq!(report_of(&run.json()), library);
    }
    // A reset held for twelve cycles delays the fault to cycle 16: the base
    // case and the proof follow the reset options of `seq`.
    let run = proving_run(&arguments, 16, 12, &[]);
    assert_eq!(run.code, 1);
    assert_eq!(run.json()["cycle"], 16);
}

#[test]
fn induction_zero_tries_no_depth() {
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        0,
        1,
        &[],
    );
    // No `k` is tried: no cycle is covered and no register is proved, so
    // there is no verdict.
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["k"], 0);
    assert_eq!(json["base_cycles"], 0);
    assert_eq!(json["unproved_truncated"], false);
    let registers = ["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"];
    let expected: Vec<serde_json::Value> = ["gold", "gate"]
        .into_iter()
        .flat_map(|side| {
            registers
                .iter()
                .map(move |name| serde_json::json!({"side": side, "name": name}))
        })
        .collect();
    assert_eq!(json["unproved"].as_array().unwrap(), &expected);
    let case = Case::read("counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&induction::check(&gold, &gate, &proving(0, 1)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);
}

#[test]
fn an_induction_certificate_is_written_as_one_file_per_formula_and_checks() {
    let dir = fresh("induction-certificate");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("miter.cnf"));
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        2,
        1,
        &[
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    // The family of each option: one file per refutation, named for its
    // part after the path asked for.
    let parts = [
        "base",
        "step",
        "equality-0.base",
        "equality-0.step",
        "equality-1.base",
        "equality-1.step",
        "equality-2.base",
        "equality-2.step",
        "equality-3.base",
        "equality-3.step",
    ];
    let expected = |path: &Path, stem: &str, extension: &str| {
        serde_json::json!({
            "path": path.to_str().unwrap(),
            "written": true,
            "total": parts.len(),
            "parts": parts
                .iter()
                .map(|part| serde_json::json!({
                    "part": part,
                    "path": dir.join(format!("{stem}.{part}.{extension}")).to_str().unwrap(),
                    "written": true,
                }))
                .collect::<Vec<_>>(),
        })
    };
    assert_eq!(json["files"]["drat"], expected(&drat, "proof", "drat"));
    assert_eq!(json["files"]["dimacs"], expected(&dimacs, "miter", "cnf"));
    assert!(json["files"]["drat"].get("truncated").is_none());
    // Every file is written, and every formula and refutation pair passes
    // the proof checker. The set is the certificate of the library, part
    // for part.
    let case = Case::read("counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let induction::Report::Equivalent { certificate, .. } =
        induction::check(&gold, &gate, &proving(2, 1))
    else {
        panic!("no proof")
    };
    let refutations = refutations(&certificate);
    let listed = |key: &str| json["files"][key]["parts"].as_array().unwrap().clone();
    let (drats, dimacs_) = (listed("drat"), listed("dimacs"));
    assert_eq!(
        (drats.len(), dimacs_.len()),
        (refutations.len(), refutations.len())
    );
    for ((drat, dimacs), refutation) in drats.iter().zip(&dimacs_).zip(&refutations) {
        assert_eq!(drat["part"], dimacs["part"]);
        let proof = fs::read_to_string(drat["path"].as_str().unwrap()).unwrap();
        let formula = fs::read_to_string(dimacs["path"].as_str().unwrap()).unwrap();
        assert_eq!(proof, refutation.drat());
        assert_eq!(formula, refutation.dimacs());
        assert!(proof.ends_with("0\n"));
        assert_eq!(
            rup::check(
                &Cnf::parse_dimacs(&formula).unwrap(),
                &Proof::parse_drat(&proof).unwrap()
            ),
            Ok(()),
            "{}",
            drat["part"]
        );
    }
    // Nothing but the family is written.
    let mut written: Vec<String> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    written.sort();
    let mut every: Vec<String> = parts
        .iter()
        .flat_map(|part| [format!("proof.{part}.drat"), format!("miter.{part}.cnf")])
        .collect();
    every.sort();
    assert_eq!(written, every);
}

#[test]
fn a_retimed_pair_prints_its_net_equality_and_a_certificate_that_checks() {
    // The pair is proved at `k = 1` by the equality of a net of the
    // reference with a register of the netlist under test, named with its
    // kind on each side, and every refutation of the certificate is written
    // and checks.
    let dir = fresh("induction-retimed");
    let (drat, dimacs, vcd) = (
        dir.join("proof.drat"),
        dir.join("miter.cnf"),
        dir.join("retime.vcd"),
    );
    let arguments = comparison(
        "seq",
        "retime_fwd_gold.v",
        "retime_fwd_gate.v",
        "gold_cells.lib",
    );
    let run = proving_run(
        &arguments,
        16,
        1,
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
        (
            json["k"].as_u64(),
            json["dropped"].as_u64(),
            json["candidates_cut"].as_bool(),
            json["truncated"].as_bool(),
        ),
        (Some(1), Some(2), Some(false), Some(false))
    );
    assert_eq!(json["equalities"].as_array().unwrap().len(), 7);
    assert_eq!(
        json["equalities"][6],
        serde_json::json!({
            "gold": "both", "gate": "rp_reg", "complemented": false,
            "gold_kind": "net", "gate_kind": "register",
        })
    );
    assert_eq!(json["equalities"][0]["gold_kind"], "register");
    let case = Case::read("retime_fwd_gold.v", "retime_fwd_gate.v", "gold_cells.lib");
    let (gold, gate) = case.netlists();
    let library =
        serde_json::from_str::<Value>(&induction::check(&gold, &gate, &proving(16, 1)).to_json())
            .unwrap();
    assert_eq!(report_of(&json), library);
    let induction::Report::Equivalent { certificate, .. } =
        induction::check(&gold, &gate, &proving(16, 1))
    else {
        panic!("no proof")
    };
    assert_eq!(certificate.equalities().len(), 7);
    let parts = json["files"]["drat"]["parts"].as_array().unwrap();
    let formulas = json["files"]["dimacs"]["parts"].as_array().unwrap();
    assert_eq!((parts.len(), formulas.len()), (2 + 2 * 7, 2 + 2 * 7));
    assert_eq!(parts.last().unwrap()["part"], "equality-6.step");
    for (part, formula) in parts.iter().zip(formulas) {
        assert_eq!(part["part"], formula["part"]);
        assert_eq!(
            rup::check(
                &Cnf::parse_dimacs(&fs::read_to_string(formula["path"].as_str().unwrap()).unwrap())
                    .unwrap(),
                &Proof::parse_drat(&fs::read_to_string(part["path"].as_str().unwrap()).unwrap())
                    .unwrap()
            ),
            Ok(()),
            "{}",
            part["part"]
        );
    }
    // The copy that lost an enable parts in the fourth cycle, with a trace.
    let run = proving_run(
        &comparison(
            "seq",
            "retime_fwd_gold.v",
            "retime_fwd_bug.v",
            "gold_cells.lib",
        ),
        16,
        1,
        &["--vcd", vcd.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    assert_eq!(run.json()["cycle"].as_u64(), Some(3));
    assert_eq!(run.json()["output"].as_str(), Some("o"));
    assert_eq!(
        run.json()["files"]["vcd"]["written"],
        serde_json::json!(true)
    );
    assert!(run.json().get("certificate").is_none());
    assert!(run.json().get("candidates_cut").is_none());
}

#[test]
fn the_file_list_of_a_certificate_is_cut_but_every_file_is_written() {
    // Seventy registers that each load their own bit: seventy equalities,
    // more than the report lists.
    let dir = fresh("induction-wide");
    let gold = wide_netlist(&dir, "wide.v", 70);
    let cells = fixture("gold_cells.lib");
    let arguments = [
        "seq",
        "--gold",
        &gold,
        "--gate",
        &gold,
        "--gold-lib",
        &cells,
        "--gate-lib",
        &cells,
    ]
    .map(str::to_owned)
    .to_vec();
    let run = proving_run(
        &arguments,
        2,
        1,
        &["--drat", dir.join("proof.drat").to_str().unwrap()],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["equalities"].as_array().unwrap().len(), 64);
    assert_eq!(json["truncated"], true);
    assert_eq!(
        json["certificate"]["equalities"].as_array().unwrap().len(),
        64
    );
    // The list of files is cut the same way, and says so.
    assert_eq!(json["files"]["drat"]["written"], true);
    assert_eq!(json["files"]["drat"]["truncated"], true);
    // The count of every file, listed or not.
    assert_eq!(json["files"]["drat"]["total"], 2 + 2 * 70);
    let parts = json["files"]["drat"]["parts"].as_array().unwrap();
    assert_eq!(parts.len(), 2 + 2 * 64);
    assert_eq!(parts[2]["part"], "equality-0.base");
    assert_eq!(parts.last().unwrap()["part"], "equality-63.step");
    // Every file is still written: one per refutation of the certificate,
    // beside the netlist in the directory.
    let design = Design::parse(&registers(70)).unwrap();
    let library = Library::parse(&fs::read_to_string(&cells).unwrap()).unwrap();
    let side = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let induction::Report::Equivalent { certificate, .. } =
        induction::check(&side, &side, &proving(2, 1))
    else {
        panic!("no proof")
    };
    assert_eq!(certificate.equalities().len(), 70);
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 2 + 2 * 70 + 1);
    let beyond = dir.join("proof.equality-69.step.drat");
    assert!(beyond.is_file());
    let proof = fs::read_to_string(&beyond).unwrap();
    assert_eq!(proof, certificate.equalities()[69].step.drat());
}

#[test]
fn a_requested_induction_certificate_that_the_verdict_does_not_give_is_not_written() {
    let dir = scratch("no-induction-certificate");
    let drat = dir.join("proof.drat");
    fs::write(&drat, "an older proof").unwrap();
    let dimacs = dir.join("miter.cnf");
    let files = [
        "--drat",
        drat.to_str().unwrap(),
        "--dimacs",
        dimacs.to_str().unwrap(),
    ];
    // A difference is no proof, and neither is a step that failed: the
    // verdict and its exit code stand, and nothing is written.
    let reason = "only an `equivalent` verdict has a certificate";
    for (gate, library, max_k, code, verdict) in [
        ("counter_bug.v", "gate_cells.lib", 6, 1, "non_equivalent"),
        ("fsm_onehot.v", "gold_cells.lib", 1, 2, "unknown"),
    ] {
        let run = proving_run(
            &comparison("seq", "counter_gold.v", gate, library),
            max_k,
            1,
            &files,
        );
        assert_eq!(run.code, code, "{verdict}");
        let json = run.json();
        assert_eq!(json["verdict"], verdict);
        assert_eq!(
            json["files"],
            serde_json::json!({
                "drat": {"path": drat.to_str().unwrap(), "written": false, "reason": reason},
                "dimacs": {"path": dimacs.to_str().unwrap(), "written": false, "reason": reason},
            })
        );
        assert_eq!(fs::read_to_string(&drat).unwrap(), "an older proof");
        assert!(!dimacs.exists());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
    }
}

#[test]
fn induction_certificate_names_that_share_a_file_write_nothing() {
    let dir = fresh("induction-clash");
    let arguments = comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib");
    let drat = dir.join("proof.txt");
    // The same name, the same name by another spelling, and a name that is
    // one of the parts of the other.
    for dimacs in [
        drat.clone(),
        dir.join(".").join("proof.txt"),
        dir.join("proof.equality-0.txt"),
    ] {
        let run = proving_run(
            &arguments,
            2,
            1,
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        );
        assert_eq!(run.code, 3, "{}", dimacs.display());
        let json = run.json();
        assert_eq!(json["verdict"], "equivalent");
        for key in ["drat", "dimacs"] {
            assert_eq!(json["files"][key]["written"], false);
            let reason = json["files"][key]["reason"].as_str().unwrap();
            assert!(reason.contains("would be written twice"), "{reason}");
        }
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    }
}

#[test]
fn a_regular_file_as_parent_fails_only_its_certificate_family() {
    let dir = fresh("induction-file-parent");
    let file = dir.join("ordinary-file");
    fs::write(&file, "keep").unwrap();
    let drat = file.join("proof.drat");
    let dimacs = dir.join("good.cnf");
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        2,
        1,
        &[
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["files"]["drat"]["written"], false);
    assert_eq!(fs::read_to_string(file).unwrap(), "keep");
    let good = &json["files"]["dimacs"];
    assert_eq!(good["written"], true);
    let parts = good["parts"].as_array().unwrap();
    assert_eq!(parts.len(), 10);
    for part in parts {
        assert_eq!(part["written"], true);
        assert!(fs::metadata(part["path"].as_str().unwrap()).unwrap().len() > 0);
    }
}

#[test]
fn an_induction_certificate_file_that_cannot_be_written_is_an_error() {
    let dir = scratch("induction-unwritable");
    let drat = dir.join("no-such-directory").join("proof.drat");
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        2,
        1,
        &["--drat", drat.to_str().unwrap()],
    );
    // The proof stands and is printed, with why its files were not written,
    // and the run exits as an error.
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["files"]["drat"]["written"], false);
    let reason = json["files"]["drat"]["reason"].as_str().unwrap();
    assert!(
        reason.starts_with(&format!(
            "cannot write `{}`:",
            dir.join("no-such-directory")
                .join("proof.base.drat")
                .display()
        )),
        "{reason}"
    );
    let parts = json["files"]["drat"]["parts"].as_array().unwrap();
    assert_eq!(parts.len(), 10);
    assert!(parts.iter().all(|part| part["written"] == false));
    assert!(!dir.join("no-such-directory").exists());
}

#[test]
fn an_induction_difference_writes_the_trace_of_its_witness() {
    let dir = scratch("induction-trace");
    let vcd = dir.join("counter.vcd");
    let arguments = comparison("seq", "counter_gold.v", "counter_bug.v", "gate_cells.lib");
    let run = proving_run(&arguments, 6, 1, &["--vcd", vcd.to_str().unwrap()]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(
        (json["cycle"].as_u64(), json["truncated"].as_bool()),
        (Some(3), Some(false))
    );
    assert!(json.get("black_boxes").is_none());
    assert_eq!(
        json["files"],
        serde_json::json!({"vcd": {"path": vcd.to_str().unwrap(), "written": true}})
    );
    // It is the trace of the bounded check's witness of the same
    // difference.
    let text = fs::read_to_string(&vcd).unwrap();
    let case = Case::read("counter_gold.v", "counter_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let options = from_reset(3, 1);
    let report = seq::check(&gold, &gate, &options);
    assert_eq!(text, trace::vcd(&gold, &gate, &options, &report).unwrap());

    // A witness cut at `--max-cycles` before the cycle that differs is
    // printed cut, and its trace still reaches the cycle.
    let cut = dir.join("cut.vcd");
    let run = proving_run(
        &arguments,
        6,
        1,
        &["--vcd", cut.to_str().unwrap(), "--max-cycles", "2"],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 3);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["cycles"].as_array().unwrap().len(), 2);
    assert_eq!(json["files"]["vcd"]["written"], true);
    assert_eq!(fs::read_to_string(&cut).unwrap(), text);

    // A difference beyond the default limit, as in the bounded check.
    let late = dir.join("late.vcd");
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_late.v", "gold_cells.lib"),
        20,
        12,
        &["--vcd", late.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 16);
    assert_eq!(json["truncated"], true);
    let trace = vcd::Vcd::parse(&fs::read_to_string(&late).unwrap());
    assert_eq!(trace.times().last(), Some(&165));

    // A proof has no trace, and says so.
    let none = dir.join("none.vcd");
    let run = proving_run(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        2,
        1,
        &["--vcd", none.to_str().unwrap()],
    );
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["verdict"], "equivalent");
    assert_eq!(
        run.json()["files"],
        serde_json::json!({"vcd": {
            "path": none.to_str().unwrap(),
            "written": false,
            "reason": "only a `non_equivalent` verdict has a trace",
        }})
    );
    assert!(!none.exists());
}

/// The external `drat-trim`-compatible checker that `DRAT_CHECKER_BIN`
/// names, when the variable names one. `None` when it is unset, which the
/// test says.
fn drat_checker() -> Option<PathBuf> {
    let Some(program) = env::var_os("DRAT_CHECKER_BIN") else {
        eprintln!("skipping: DRAT_CHECKER_BIN is unset");
        return None;
    };
    let program = PathBuf::from(program);
    assert!(
        program.is_file(),
        "DRAT_CHECKER_BIN is not an executable file: {}",
        program.display()
    );
    Some(program)
}

/// Runs the `drat-trim`-compatible `checker` on `cnf` and `drat`, and
/// reads its one `s VERIFIED` or `s NOT VERIFIED` line with its exit
/// status. Anything else is a failure of the checker, never a rejection.
fn verified(checker: &Path, cnf: &Path, drat: &Path) -> bool {
    let output = Command::new(checker)
        .arg(cnf)
        .arg(drat)
        .output()
        .expect("the checker runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut results = Vec::new();
    for line in stdout.lines() {
        match line.split_ascii_whitespace().collect::<Vec<_>>().as_slice() {
            ["VERIFIED"] | ["s", "VERIFIED"] => results.push(true),
            ["NOT", "VERIFIED"] | ["s", "NOT", "VERIFIED"] => results.push(false),
            ["s", ..] => panic!("{}: an unrecognized `s` line: {line}", drat.display()),
            _ => {}
        }
    }
    match (results.as_slice(), output.status.code()) {
        ([true], Some(0)) => true,
        ([false], Some(code)) if code != 0 => false,
        (results, code) => panic!(
            "{}: the checker printed {results:?} and exited with {code:?}:\n{stdout}",
            drat.display()
        ),
    }
}

#[test]
fn an_external_drat_checker_accepts_the_written_certificates() {
    let Some(checker) = drat_checker() else {
        return;
    };
    // The counter, proved at `k = 1` with four equalities, and the state
    // machines, proved at `k = 2` with two.
    let dir = scratch("induction-oracle");
    let mut jsons = Vec::new();
    for (index, (gold, gate, library, max_k, equalities)) in [
        ("counter_gold.v", "counter_gate.v", "gate_cells.lib", 2, 4),
        ("fsm_binary.v", "fsm_onehot.v", "gold_cells.lib", 2, 2),
    ]
    .into_iter()
    .enumerate()
    {
        let (drat, dimacs) = (
            dir.join(format!("proof{index}.drat")),
            dir.join(format!("miter{index}.cnf")),
        );
        let run = proving_run(
            &comparison("seq", gold, gate, library),
            max_k,
            1,
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        );
        assert_eq!(run.code, 0);
        let json = run.json();
        let parts = json["files"]["drat"]["parts"].as_array().unwrap();
        let formulas = json["files"]["dimacs"]["parts"].as_array().unwrap();
        assert_eq!(parts.len(), 2 + 2 * equalities);
        for (part, formula) in parts.iter().zip(formulas) {
            assert_eq!(part["part"], formula["part"]);
            assert!(
                verified(
                    &checker,
                    Path::new(formula["path"].as_str().unwrap()),
                    Path::new(part["path"].as_str().unwrap()),
                ),
                "{}: the checker rejects {}",
                part["part"],
                part["path"].as_str().unwrap()
            );
        }
        jsons.push(json);
    }
    // A refutation refutes the formula it was built for, not that formula
    // without the claim it ends with: on the step formula minus its last
    // clause, which has a model, the checker does not verify the proof.
    let formulas = jsons[0]["files"]["dimacs"]["parts"].as_array().unwrap();
    let parts = jsons[0]["files"]["drat"]["parts"].as_array().unwrap();
    let formula = fs::read_to_string(formulas[1]["path"].as_str().unwrap()).unwrap();
    let lines: Vec<&str> = formula.lines().collect();
    let header: Vec<&str> = lines[0].split_whitespace().collect();
    assert_eq!(header[..2], ["p", "cnf"]);
    let clauses: usize = header[3].parse().unwrap();
    let without_claim = dir.join("miter.without-claim.cnf");
    fs::write(
        &without_claim,
        format!(
            "p cnf {} {}\n{}\n",
            header[2],
            clauses - 1,
            lines[1..lines.len() - 1].join("\n")
        ),
    )
    .unwrap();
    assert!(!verified(
        &checker,
        &without_claim,
        Path::new(parts[1]["path"].as_str().unwrap())
    ));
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
        let proof = proving_run(
            &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
            2,
            1,
            &[
                "--drat",
                dir.join("k.drat").to_str().unwrap(),
                "--dimacs",
                dir.join("k.cnf").to_str().unwrap(),
            ],
        );
        assert_eq!(proof.code, 0);
        let json = proof.json();
        let family = |key: &str| -> Vec<(String, String)> {
            json["files"][key]["parts"]
                .as_array()
                .unwrap()
                .iter()
                .map(|part| {
                    let path = part["path"].as_str().unwrap();
                    (
                        part["part"].as_str().unwrap().to_owned(),
                        fs::read_to_string(path).unwrap(),
                    )
                })
                .collect()
        };
        outputs.push((
            combinational.stdout.replace(dir.to_str().unwrap(), "<dir>"),
            sequential.stdout.replace(dir.to_str().unwrap(), "<dir>"),
            proof.stdout.replace(dir.to_str().unwrap(), "<dir>"),
            fs::read_to_string(&drat).unwrap(),
            fs::read_to_string(&dimacs).unwrap(),
            fs::read_to_string(&vcd).unwrap(),
            family("drat"),
            family("dimacs"),
        ));
    }
    assert_eq!(outputs[0], outputs[1]);
}

/// The options that check `netlist` with the cells of `library` by `sva`,
/// on the properties at `properties`.
fn checking(netlist: &str, library: &str, properties: &str) -> Vec<String> {
    [
        "sva",
        "--netlist",
        &fixture(netlist),
        "--lib",
        &fixture(library),
        "--properties",
        properties,
    ]
    .map(str::to_owned)
    .to_vec()
}

/// A property file of the test's own, under the scratch directory `name`.
fn properties(name: &str, source: &str) -> String {
    let path = scratch(&format!("sva-{name}")).join("properties.sva");
    fs::write(&path, source).unwrap();
    path.to_str().unwrap().to_owned()
}

/// The netlist `netlist` with the cells of `library`, as the program reads
/// them.
fn read_side(netlist: &str, library: &str) -> (Design, Library) {
    let text = |name| fs::read_to_string(fixture(name)).unwrap();
    (
        Design::parse(&text(netlist)).unwrap(),
        Library::parse(&text(library)).unwrap(),
    )
}

/// The options of a property check to `depth`, with `rst_n` low for `held`
/// cycles.
fn from_property_reset(depth: usize, held: usize) -> bounded::Options<'static> {
    bounded::Options {
        depth,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: held,
        }),
        ..bounded::Options::default()
    }
}

/// The arguments of a check of `source` on the gate counter, to `depth`,
/// with `rst_n` low for `held` cycles, and `more` after them.
fn counter(name: &str, source: &str, depth: &str, held: &str, more: &[&str]) -> Vec<String> {
    let arguments = checking(
        "counter_gate.v",
        "gate_cells.lib",
        &properties(name, source),
    );
    joined(
        &arguments,
        &[
            "--depth",
            depth,
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--reset-cycles",
            held,
        ],
    )
    .iter()
    .cloned()
    .chain(more.iter().map(|word| (*word).to_owned()))
    .collect()
}

/// The reset and the depth of the checks of the gate counter above, with
/// the result limit of the program.
fn counter_options(depth: usize, held: usize, max_results: usize) -> bounded::Options<'static> {
    bounded::Options {
        max_results,
        ..from_property_reset(depth, held)
    }
}

/// Whether the trace in `text` replays, in the trace evaluator, to the
/// assertion `traced` names: the nets of the scope of the module, read at
/// the idle sample of each cycle, make the attempt that starts at `start` of that
/// assertion fail in cycle `cycle`, and no attempt of it earlier.
fn replays(text: &str, netlist: &Design, source: &str, traced: &Value) {
    let trace = vcd::Vcd::parse(text);
    let items = sva::parse(source).unwrap();
    let module = &netlist.modules()[0];
    let (property, cycle, start) = (
        traced["property"].as_u64().unwrap() as usize,
        traced["cycle"].as_u64().unwrap() as usize,
        traced["start"].as_u64().unwrap() as usize,
    );
    assert_eq!(
        traced["label"],
        serde_json::to_value(&items[property].label).unwrap()
    );
    // The file runs from the first cycle to the failing one, with its
    // second time in each cycle where the clock is idle.
    assert_eq!(
        trace.times().last(),
        Some(&(10 * cycle as u64 + 5)),
        "{text}"
    );
    let mut evaluated = sva::Trace::new(cycle + 1);
    for net in module.nets() {
        let variable = trace.find(&format!("{}.{}", module.name(), net.name()));
        let column: Vec<Vec<bool>> = (0..=cycle)
            .map(|at| {
                let value = trace.value(variable, 10 * at as u64 + 5);
                assert!(!value.contains('x'), "{net:?} in cycle {at}");
                value.bytes().map(|byte| byte == b'1').collect()
            })
            .collect();
        match net.range() {
            Some(range) => evaluated
                .add_bus_with_signed_bounds(net.name(), (range.msb(), range.lsb()), column)
                .unwrap(),
            None => evaluated
                .add_bit(
                    net.name(),
                    &column.iter().map(|value| value[0]).collect::<Vec<_>>(),
                )
                .unwrap(),
        }
    }
    let verdicts = items[property].property.evaluate(&evaluated).unwrap();
    for (attempt, verdict) in verdicts.iter().enumerate() {
        if let sva::Verdict::Fails { tick } = verdict {
            assert!(attempt == start || *tick >= cycle, "{verdicts:?}");
        }
    }
    assert_eq!(
        verdicts[start],
        sva::Verdict::Fails { tick: cycle },
        "{verdicts:?}"
    );
}

#[test]
fn an_assertion_that_holds_exits_with_0_and_prints_bounded_pass_with_its_depth() {
    let source = "h: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n\
                  plain: assert property (@(posedge clk) count != 4'b1111);\n";
    let arguments = counter("holds", source, "3", "1", &[]);
    let run = launch(&arguments, &[]);
    assert_eq!(run.code, 0);
    assert!(run.stderr.is_empty());
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["total"], 2);
    assert_eq!(json["violated"], 0);
    assert_eq!(json["unknown"], 0);
    assert_eq!(json["truncated"], false);
    // A pass names its depth and whether its antecedent can match. It is
    // never called a proof, in the verdict or anywhere else in the JSON.
    assert_eq!(
        json["results"],
        serde_json::json!([
            {"verdict": "bounded_pass", "property": 0, "label": "h", "depth": 3, "antecedent": "matches"},
            {"verdict": "bounded_pass", "property": 1, "label": "plain", "depth": 3, "antecedent": "none"},
        ])
    );
    assert!(!run.stdout.to_lowercase().contains("proof"));
    // The command adds the depth, the assumptions, the assertions that
    // never triggered and what was checked, after the report.
    assert_eq!(json["depth"], 3);
    assert_eq!(json["assumptions"], serde_json::json!([]));
    assert_eq!(json["never_triggered"], serde_json::json!([]));
    assert_eq!(
        json["checked"],
        serde_json::json!({
            "netlist": fixture("counter_gate.v"),
            "library": fixture("gate_cells.lib"),
            "properties": properties("holds", source),
            "top": null,
        })
    );
    assert!(json.get("trace").is_none());
    assert!(json.get("files").is_none());
    // The report is the one the library gives.
    let (design, library) = read_side("counter_gate.v", "gate_cells.lib");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let report = bounded::check(&netlist, &items, &counter_options(3, 1, 100));
    assert_eq!(
        checked_report_of(&json),
        serde_json::from_str::<Value>(&report.to_json()).unwrap()
    );

    // Without a depth there is no check to run, and a file without a
    // property is not one to check.
    let run = launch(
        &checking(
            "counter_gate.v",
            "gate_cells.lib",
            &properties("holds", source),
        ),
        &["--reset", "rst_n"],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("`sva` needs `--depth <n>`"));
    let empty = properties("empty", "// nothing to check\n");
    let run = launch(
        &checking("counter_gate.v", "gate_cells.lib", &empty),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    assert_eq!(run.json()["error"], "read");
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("holds no property"));
}

#[test]
fn a_violated_assertion_exits_with_1_and_prints_its_witness() {
    let source = "p_hold: assert property (@(posedge clk) rst_n |-> count == 4'b0000);\n";
    let run = launch(&counter("fails", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["violated"], 1);
    assert_eq!(json["results"][0]["verdict"], "violated");
    assert_eq!(json["results"][0]["cycle"], 2);
    assert_eq!(json["results"][0]["start"], 2);
    assert_eq!(json["results"][0]["label"], "p_hold");
    // The witness: the inputs of every cycle from the first to the failing
    // one, with the reset held in the first.
    assert_eq!(
        json["results"][0]["cycles"],
        serde_json::json!([
            {"en": "1'b0", "rst_n": "1'b0"},
            {"en": "1'b1", "rst_n": "1'b1"},
            {"en": "1'b0", "rst_n": "1'b1"},
        ])
    );
    assert_eq!(json["results"][0]["truncated"], false);
    let (design, library) = read_side("counter_gate.v", "gate_cells.lib");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let report = bounded::check(&netlist, &items, &counter_options(3, 1, 100));
    assert_eq!(
        checked_report_of(&json),
        serde_json::from_str::<Value>(&report.to_json()).unwrap()
    );
}

#[test]
fn an_assertion_that_cannot_be_bound_exits_with_2() {
    // A property that names a net the module lacks, or selects outside one,
    // has an unknown result with its diagnostics. The
    // other assertions are still checked.
    let source = "u: assert property (@(posedge clk) no_such_net |-> wrap);\n\
                  w: assert property (@(posedge clk) count[4] |-> wrap);\n\
                  h: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n";
    let run = launch(&counter("unbound", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["unknown"], 2);
    assert_eq!(json["violated"], 0);
    let results = json["results"].as_array().unwrap();
    assert_eq!(results.len(), 3);
    assert_eq!(results[0]["verdict"], "unknown");
    assert_eq!(results[0]["diagnostics"][0]["kind"], "property");
    assert_eq!(results[0]["diagnostics"][0]["name"], "u");
    assert_eq!(
        results[1]["diagnostics"][0]["detail"],
        "a select of `count` is outside [3:0]"
    );
    assert_eq!(results[2]["verdict"], "bounded_pass");
    // An assumption the netlist cannot bind leaves no result at all.
    let source = "assume property (@(posedge clk) no_such_net);\n\
                  h: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n";
    let run = launch(&counter("bad-assumption", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["total"], 1);
    assert_eq!(json["diagnostics"][0]["kind"], "property");
    assert_eq!(json["depth"], 3);
    assert_eq!(json["assumptions"][0]["property"], 0);
    assert_eq!(json["never_triggered"], serde_json::json!([]));
    // A reset port that is not one is a diagnostic, not a guess.
    let arguments = checking(
        "counter_gate.v",
        "gate_cells.lib",
        &properties("bad-reset", source),
    );
    let run = launch(
        &arguments,
        &[
            "--depth",
            "3",
            "--reset",
            "clk",
            "--reset-polarity",
            "active-low",
        ],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["diagnostics"][0]["kind"], "reset_port");
    // The usage errors of `seq` are the ones of `sva`.
    let run = launch(&arguments, &["--depth", "3", "--reset-cycles", "2"]);
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("`--reset-cycles` describes a reset"));
}

#[test]
fn an_assertion_that_never_triggers_exits_with_4() {
    // The count cannot reach 5 in four cycles from the reset: the
    // antecedent never matches, and the pass is vacuous.
    let source = "q: assert property (@(posedge clk) count == 4'b0101 |-> wrap);\n";
    let run = launch(&counter("vacuous", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 4);
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["results"][0]["verdict"], "bounded_pass");
    assert_eq!(json["results"][0]["antecedent"], "never_matches");
    assert_eq!(
        json["never_triggered"],
        serde_json::json!([{"property": 0, "label": "q", "antecedent": "never_matches"}])
    );
    assert!(!run.stdout.to_lowercase().contains("proof"));
    // Deeper, the count reaches 5 and the assertion fails instead.
    let run = launch(&counter("vacuous", source, "20", "1", &[]), &[]);
    assert_eq!(run.code, 1);
    assert_eq!(run.json()["results"][0]["cycle"], 6);
    assert_eq!(run.json()["never_triggered"], serde_json::json!([]));

    // An assertion whose every attempt is disabled is vacuous too, and the
    // assumptions it is under are listed.
    let source = "assume property (@(posedge clk) en);\n\
                  // a comment between the items\n\
                  d: assert property (@(posedge clk) disable iff (en) count == 4'b0101 |-> wrap);\n";
    let run = launch(&counter("disabled", source, "20", "1", &[]), &[]);
    assert_eq!(run.code, 4);
    let json = run.json();
    assert_eq!(json["results"][0]["antecedent"], "disabled");
    assert_eq!(
        json["never_triggered"],
        serde_json::json!([{"property": 1, "label": "d", "antecedent": "disabled"}])
    );
    assert_eq!(
        json["assumptions"],
        serde_json::json!([
            {"property": 0, "line": 1, "label": null, "source": "assume property (@(posedge clk) en);"}
        ])
    );
}

#[test]
fn contradictory_assumptions_exit_with_2_unless_an_assertion_was_violated_earlier() {
    // No trace meets both assumptions from the first cycle.
    let source = "assume property (@(posedge clk) en);\n\
                  assume property (@(posedge clk) !en);\n\
                  c: assert property (@(posedge clk) wrap |-> count == 4'b1111);\n";
    let run = launch(&counter("contradiction", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "contradictory_assumptions");
    assert_eq!(json["cycle"], 0);
    assert_eq!(json["results"][0]["verdict"], "contradictory_assumptions");
    assert_eq!(json["results"][0]["cycle"], 0);
    assert_eq!(json["assumptions"].as_array().unwrap().len(), 2);
    assert_eq!(
        json["assumptions"][1]["source"],
        "assume property (@(posedge clk) !en);"
    );
    assert_eq!(json["never_triggered"], serde_json::json!([]));
    // The contradiction is from cycle 1: an assertion violated in cycle 0
    // is reported, and the violation gives the exit code.
    let source = "assume property (@(posedge clk) ##1 en);\n\
                  assume property (@(posedge clk) ##1 !en);\n\
                  c0: assert property (@(posedge clk) wrap);\n\
                  c1: assert property (@(posedge clk) wrap |-> count == 4'b1111);\n";
    let run = launch(&counter("contradiction-late", source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "contradictory_assumptions");
    assert_eq!(json["cycle"], 1);
    assert_eq!(json["violated"], 1);
    assert_eq!(json["results"][0]["verdict"], "violated");
    assert_eq!(json["results"][0]["cycle"], 0);
    assert_eq!(json["results"][1]["verdict"], "contradictory_assumptions");
    assert_eq!(json["results"][1]["cycle"], 1);
}

/// An assertion that holds, with the label `n`.
fn holding(n: usize) -> String {
    format!("h{n}: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n")
}

#[test]
fn a_mixed_file_exits_by_precedence() {
    // A violation, then what could not be decided, then a vacuous pass,
    // then a pass.
    let holds = holding(0);
    let fails = "f: assert property (@(posedge clk) rst_n |-> count == 4'b0000);\n";
    let unbound = "u: assert property (@(posedge clk) no_such_net |-> wrap);\n";
    let vacuous = "v: assert property (@(posedge clk) count == 4'b0101 |-> wrap);\n";
    for (name, source, code, never_triggered) in [
        (
            "mixed-all",
            format!("{holds}{fails}{unbound}{vacuous}"),
            1,
            1,
        ),
        (
            "mixed-undecided",
            format!("{holds}{unbound}{vacuous}"),
            2,
            1,
        ),
        ("mixed-vacuous", format!("{holds}{vacuous}"), 4, 1),
        ("mixed-clean", holds.to_owned(), 0, 0),
    ] {
        let run = launch(&counter(name, &source, "3", "1", &[]), &[]);
        assert_eq!(run.code, code, "{name}");
        let json = run.json();
        assert_eq!(
            json["never_triggered"].as_array().unwrap().len(),
            never_triggered,
            "{name}"
        );
    }
}

#[test]
fn a_vacuous_assertion_past_the_result_limit_still_exits_with_4_and_the_cut_is_stated() {
    let vacuous = "v: assert property (@(posedge clk) count == 4'b0101 |-> wrap);\n";
    let source = format!("{}{}{vacuous}", holding(0), holding(1));
    // The result limit is two: the listed results hold, the report says it
    // was cut, and the vacuous assertion past the limit still decides the
    // exit code and is listed.
    let run = launch(
        &counter("cut", &source, "3", "1", &["--max-results", "2"]),
        &[],
    );
    assert_eq!(run.code, 4);
    let json = run.json();
    assert_eq!(json["total"], 3);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["results"].as_array().unwrap().len(), 2);
    assert_eq!(json["results"][1]["verdict"], "bounded_pass");
    assert_eq!(json["results"][1]["antecedent"], "matches");
    assert_eq!(
        json["never_triggered"],
        serde_json::json!([{"property": 2, "label": "v", "antecedent": "never_matches"}])
    );
    // The listed results are the library's at the same limit.
    let (design, library) = read_side("counter_gate.v", "gate_cells.lib");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(&source).unwrap();
    let report = bounded::check(&netlist, &items, &counter_options(3, 1, 2));
    assert_eq!(
        checked_report_of(&json),
        serde_json::from_str::<Value>(&report.to_json()).unwrap()
    );

    // The default limit is a hundred. A hundred assertions hold, and the
    // vacuous one after them is not listed; it still gives the exit code.
    let source: String = (0..100)
        .map(|n| format!("h{n}: assert property (@(posedge clk) !rst_n |-> count == 4'b0000);\n"))
        .chain(std::iter::once(vacuous.to_owned()))
        .collect();
    let run = launch(&counter("hundred", &source, "3", "1", &[]), &[]);
    assert_eq!(run.code, 4);
    let json = run.json();
    assert_eq!(json["total"], 101);
    assert_eq!(json["truncated"], true);
    assert_eq!(json["results"].as_array().unwrap().len(), 100);
    assert_eq!(json["results"][99]["label"], "h99");
    assert_eq!(
        json["never_triggered"],
        serde_json::json!([{"property": 100, "label": "v", "antecedent": "never_matches"}])
    );
}

#[test]
fn a_hidden_violation_writes_the_full_trace_of_the_first_failure_in_item_order() {
    // Both failures are omitted. The later item fails in cycle 0, while the
    // first needs more than the default sixteen witness cycles.
    let source = format!(
        "{}late: assert property (@(posedge clk) ##17 1'b0);\n\
        early: assert property (@(posedge clk) 1'b0);",
        holding(0)
    );
    let dir = scratch("sva-cut-trace");
    let path = dir.join("counter.vcd");
    let run = launch(
        &counter("cut-violation", &source, "17", "1", &["--max-results", "1"]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["violated"], 2);
    assert_eq!(json["results"].as_array().unwrap().len(), 1);
    assert_eq!(json["truncated"], true);
    assert_eq!(
        json["trace"],
        serde_json::json!({"property":1,"label":"late","cycle":17,"start":0})
    );
    assert_eq!(json["files"]["vcd"]["written"], true);
    let (design, _) = read_side("counter_gate.v", "gate_cells.lib");
    replays(
        &fs::read_to_string(path).unwrap(),
        &design,
        &source,
        &json["trace"],
    );
}

#[test]
fn a_hidden_violation_keeps_its_model_when_later_assumptions_contradict() {
    let source = "p: assert property (@(posedge clk) en);\n\
                  assume property (@(posedge clk) ##2 en);\n\
                  assume property (@(posedge clk) ##2 !en);";
    let dir = scratch("sva-prefix-trace");
    let path = dir.join("prefix.vcd");
    let run = launch(
        &counter(
            "prefix-contradiction",
            source,
            "3",
            "1",
            &["--max-results", "0", "--max-cycles", "0"],
        ),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "contradictory_assumptions");
    assert_eq!(json["cycle"], 2);
    assert_eq!(json["results"], serde_json::json!([]));
    assert_eq!(json["assumptions_total"], 2);
    assert_eq!(json["trace"]["property"], 0);
    assert_eq!(json["trace"]["cycle"], 0);
    let (design, _) = read_side("counter_gate.v", "gate_cells.lib");
    replays(
        &fs::read_to_string(path).unwrap(),
        &design,
        source,
        &json["trace"],
    );
}

#[test]
fn the_supplementary_lists_have_independent_limits_and_totals() {
    let source = "assume property (@(posedge clk) 1'b1);\n\
                  v: assert property (@(posedge clk) 1'b0 |-> en);\n\
                  assume property (@(posedge clk) 1'b1);\n\
                  d: assert property (@(posedge clk) disable iff (1'b1) en);";
    for limit in [0, 1, 2] {
        let run = launch(
            &counter(
                "cut-lists",
                source,
                "0",
                "1",
                &["--max-results", &limit.to_string()],
            ),
            &[],
        );
        assert_eq!(run.code, 4);
        let json = run.json();
        for list in ["assumptions", "never_triggered"] {
            assert_eq!(json[list].as_array().unwrap().len(), limit);
            assert_eq!(json[format!("{list}_total")], 2);
            assert_eq!(json[format!("{list}_truncated")], limit < 2);
        }
        if limit > 0 {
            assert_eq!(json["assumptions"][0]["property"], 0);
            assert_eq!(json["never_triggered"][0]["property"], 1);
        }
    }
}

#[test]
fn a_property_file_outside_the_subset_exits_with_3_and_names_the_line() {
    // A goto repetition from zero is a typed error at its line.
    let source = "// the request is seen any number of times\n\
                  assert property (@(posedge clk) en[->0] |-> wrap);\n";
    let arguments = checking(
        "counter_gate.v",
        "gate_cells.lib",
        &properties("subset", source),
    );
    let run = launch(&arguments, &["--depth", "3"]);
    assert_eq!(run.code, 3);
    assert!(run.stderr.is_empty());
    let json = run.json();
    assert_eq!(json["error"], "read");
    assert_eq!(json["line"], 2);
    let message = json["message"].as_str().unwrap();
    assert!(
        message.starts_with(&format!(
            "cannot read `{}`: property line 2:",
            properties("subset", source)
        )),
        "{message}"
    );
    assert!(message.contains("with a zero lower bound"), "{message}");
    assert!(json.get("verdict").is_none());
    // A goto repetition with a zero lower bound is refused by name.
    let source = "assert property (@(posedge clk) en[->0:3] |-> wrap);\n";
    let run = launch(
        &checking(
            "counter_gate.v",
            "gate_cells.lib",
            &properties("subset-zero", source),
        ),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["line"], 1);
    assert!(
        json["message"]
            .as_str()
            .unwrap()
            .contains("zero lower bound"),
        "{json}"
    );
    // A file that is not a property file at all, a missing one, a netlist
    // that does not parse and a library that is a netlist are read errors.
    let source = "module m; endmodule\n";
    let run = launch(
        &checking(
            "counter_gate.v",
            "gate_cells.lib",
            &properties("not-sva", source),
        ),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    assert_eq!(run.json()["error"], "read");
    assert_eq!(run.json()["line"], 1);
    let run = launch(
        &checking(
            "counter_gate.v",
            "gate_cells.lib",
            &fixture("no_such_properties.sva"),
        ),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    assert!(run.json().get("line").is_none());
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .starts_with("cannot read `"));
    let run = launch(
        &checking(
            "gate_cells.lib",
            "gate_cells.lib",
            &properties("not-sva", source),
        ),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("Verilog line"));
    let run = launch(
        &checking(
            "counter_gate.v",
            "counter_gate.v",
            &properties("not-sva", source),
        ),
        &["--depth", "3"],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("Liberty line"));
}

#[test]
fn a_usage_error_of_sva_exits_with_3_and_prints_the_usage() {
    let words = |list: &[&str]| list.iter().map(|word| (*word).to_owned()).collect();
    let cases: Vec<(Vec<String>, &str)> = vec![
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--induction",
                "many",
            ]),
            "`--induction` needs a whole number, not `many`",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
                "--induction",
                "2",
            ]),
            "`--depth <n>` bounds a check and `--induction <k>` proves the properties",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
                "--drat",
                "proof.drat",
            ]),
            "`--drat` writes the certificate of a proof, and needs `--induction <k>`",
        ),
        (
            words(&["sva", "--hold", "en=1'b0"]),
            "unknown option `--hold` for `sva`",
        ),
        (
            words(&["sva", "--ignore", "count"]),
            "unknown option `--ignore` for `sva`",
        ),
        (
            words(&["sva", "--netlist", "a.v"]),
            "`sva` needs `--lib <file>`",
        ),
        (
            words(&[
                "sva",
                "--gold",
                "a.v",
                "--gate",
                "b.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
            ]),
            "unknown option `--gold` for `sva`",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
            ]),
            "`--depth` needs a value",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
                "--max-results",
                "many",
            ]),
            "`--max-results` needs a whole number, not `many`",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
                "--reset",
                "rst_n",
                "--reset-polarity",
                "low",
            ]),
            "`--reset-polarity` is `active-high` or `active-low`, not `low`",
        ),
        (
            words(&[
                "sva",
                "--netlist",
                "a.v",
                "--lib",
                "c.lib",
                "--properties",
                "p",
                "--depth",
                "3",
                "--reset-cycles",
                "2",
            ]),
            "`--reset-cycles` describes a reset",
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
        assert!(
            run.stderr.contains("formal-lec sva --netlist <file>"),
            "{arguments:?}"
        );
        assert!(run.stderr.contains("--max-results <n>"), "{arguments:?}");
        assert!(
            run.stderr.contains("4  (sva) Every assertion holds"),
            "{arguments:?}"
        );
    }
    // The command line is checked before any file is read.
    let run = launch(
        &checking(
            "counter_gate.v",
            "gate_cells.lib",
            &fixture("no_such_properties.sva"),
        ),
        &["--depth", "3", "--reset-cycles", "2"],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("`--reset-cycles` describes a reset"));
}

#[test]
fn an_assertion_reads_the_lockup_latch_in_the_idle_phase() {
    let path = scratch("sva-lockup").join("fault.vcd");
    let source = "held_low: assert property (@(posedge clk) !held);";
    let args = checking(
        "lockup_gate.v",
        "gold_cells.lib",
        &properties("lockup", source),
    );
    let run = launch(
        &args,
        &[
            "--depth",
            "4",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--vcd",
            path.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 1, "{} {}", run.stdout, run.stderr);
    assert_eq!(run.json()["trace"]["cycle"], 2);
    let trace = vcd::Vcd::parse(&fs::read_to_string(path).unwrap());
    let held = trace.find("pipeline.held");
    assert_eq!(trace.value(held, 20), "0");
    assert_eq!(trace.value(held, 25), "1");
}

#[test]
fn a_violated_assertion_writes_the_trace_of_its_witness() {
    // The second assertion fails one cycle before the first does; the
    // trace is still of the first in item order.
    let source = "p_hold: assert property (@(posedge clk) rst_n |-> count == 4'b0000);\n\
                  p_one: assert property (@(posedge clk) rst_n |-> count == 4'b0001);\n";
    let dir = scratch("sva-trace");
    let path = dir.join("counter.vcd");
    let run = launch(
        &counter("trace", source, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["violated"], 2);
    assert_eq!(json["results"][1]["cycle"], 1);
    // The trace is of the first violated assertion in item order, and the
    // JSON says which.
    assert_eq!(
        json["trace"],
        serde_json::json!({"property": 0, "label": "p_hold", "cycle": 2, "start": 2})
    );
    assert_eq!(
        json["files"],
        serde_json::json!({"vcd": {"path": path.to_str().unwrap(), "written": true}})
    );
    let text = fs::read_to_string(&path).unwrap();
    let trace = vcd::Vcd::parse(&text);
    assert_eq!(trace.times(), [0, 5, 10, 15, 20, 25]);
    assert!(trace
        .variables()
        .iter()
        .all(|variable| variable.scope == "counter"));
    assert_eq!(
        trace.variables()[trace.find("counter.count_reg_0")].kind,
        "reg"
    );
    assert_eq!(trace.variables()[trace.find("counter.count")].width, 4);
    assert_eq!(trace.date(), None);
    assert_eq!(trace.value(trace.find("counter.count"), 20), "0001");
    assert_eq!(trace.value(trace.find("counter.rst_n"), 20), "1");
    // Values from the file, judged by the evaluator, fail at the reported
    // cycle, and it is what the library writes for the same result.
    let (design, library) = read_side("counter_gate.v", "gate_cells.lib");
    replays(&text, &design, source, &json["trace"]);
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let options = counter_options(3, 1, 100);
    let report = bounded::check(&netlist, &items, &options);
    let bounded::Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    assert_eq!(
        text,
        bounded::trace::vcd(&netlist, &items, &options, &results[0]).unwrap()
    );
}

#[test]
fn a_repetition_is_checked_and_traced_from_the_command_line() {
    // `en` held for three ticks in a row: by the third, the count has taken
    // the first two of them, which is not three. `en` low for two ticks out
    // of reset: the count holds one tick later.
    let source = "p_three: assert property (@(posedge clk) en[*3] |-> count == 4'd3);\n\
                  p_two: assert property (@(posedge clk) disable iff (!rst_n) !en[*2] |=> count == $past(count));\n";
    let dir = scratch("sva-repetition");
    let path = dir.join("counter.vcd");
    let run = launch(
        &counter("repetition", source, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["violated"], 1);
    assert_eq!(json["results"][0]["verdict"], "violated");
    assert_eq!(json["results"][0]["cycle"], 2);
    assert_eq!(json["results"][0]["start"], 0);
    assert_eq!(json["results"][1]["verdict"], "bounded_pass");
    assert_eq!(json["results"][1]["antecedent"], "matches");
    assert_eq!(
        json["trace"],
        serde_json::json!({"property": 0, "label": "p_three", "cycle": 2, "start": 0})
    );
    // The witness replays in the evaluator, and the report is the one the
    // library gives.
    let text = fs::read_to_string(&path).unwrap();
    let (design, library) = read_side("counter_gate.v", "gate_cells.lib");
    replays(&text, &design, source, &json["trace"]);
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let report = bounded::check(&netlist, &items, &counter_options(3, 1, 100));
    assert_eq!(
        checked_report_of(&json),
        serde_json::from_str::<Value>(&report.to_json()).unwrap()
    );
}

#[test]
fn a_trace_reaches_a_failure_past_the_printed_cycles() {
    // Held for twelve cycles, the reset delays the count of 5 to cycle 17.
    // The printed witness lists the default sixteen cycles and says it was
    // cut. The full VCD reaches cycle 17 even with that display limit.
    let source = "q: assert property (@(posedge clk) count == 4'b0101 |-> wrap);\n";
    let plain = launch(&counter("late", source, "20", "12", &[]), &[]);
    assert_eq!(plain.code, 1);
    let printed = plain.json();
    assert_eq!(printed["results"][0]["cycle"], 17);
    assert_eq!(printed["results"][0]["truncated"], true);
    assert_eq!(
        printed["results"][0]["cycles"].as_array().unwrap().len(),
        16
    );
    let dir = scratch("sva-late-trace");
    let path = dir.join("late.vcd");
    let run = launch(
        &counter("late", source, "20", "12", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(
        json["results"][0]["cycles"],
        printed["results"][0]["cycles"]
    );
    assert_eq!(json["results"][0]["truncated"], true);
    assert_eq!(json["files"]["vcd"]["written"], true);
    let text = fs::read_to_string(&path).unwrap();
    let trace = vcd::Vcd::parse(&text);
    assert_eq!(trace.times().last(), Some(&175));
    assert_eq!(trace.value(trace.find("counter.count"), 170), "0101");
    let (design, _) = read_side("counter_gate.v", "gate_cells.lib");
    replays(&text, &design, source, &json["trace"]);
    // Raising the display limit includes every cycle and keeps the same prefix.
    let run = launch(
        &counter("late", source, "20", "12", &["--max-cycles", "20"]),
        &[],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["results"][0]["cycle"], 17);
    assert_eq!(json["results"][0]["truncated"], false);
    assert_eq!(json["results"][0]["cycles"].as_array().unwrap().len(), 18);
    assert_eq!(
        json["results"][0]["cycles"].as_array().unwrap()[..16],
        printed["results"][0]["cycles"].as_array().unwrap()[..]
    );
}

#[test]
fn a_trace_reaches_a_failure_whose_free_registers_are_cut() {
    // Three hundred registers start free: the witness lists the first 256
    // and says it was cut, and a trace needs every one of them.
    let mut source = String::from("module wide (input clk, input d, output [299:0] q);\n");
    for bit in 0..300 {
        source.push_str(&format!(
            "    dfq r{bit} (.D(d), .CP(clk), .Q(q[{bit}]));\n"
        ));
    }
    source.push_str("endmodule\n");
    let netlist = scratch("sva-wide").join("wide.v");
    fs::write(&netlist, &source).unwrap();
    let properties = properties("wide", "assert property (@(posedge clk) q[0] |-> q[1]);\n");
    let arguments = [
        "sva",
        "--netlist",
        netlist.to_str().unwrap(),
        "--lib",
        &fixture("gate_cells.lib"),
        "--properties",
        &properties,
    ]
    .map(str::to_owned)
    .to_vec();
    let plain = launch(&arguments, &["--depth", "0"]);
    assert_eq!(plain.code, 1);
    let printed = plain.json();
    assert_eq!(printed["results"][0]["cycle"], 0);
    assert_eq!(printed["results"][0]["initial_truncated"], true);
    assert_eq!(
        printed["results"][0]["initial"].as_object().unwrap().len(),
        256
    );
    let path = scratch("sva-wide").join("wide.vcd");
    let run = launch(
        &arguments,
        &["--depth", "0", "--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    // The printed witness stays cut, and the trace is written.
    assert_eq!(
        json["results"][0]["initial"],
        printed["results"][0]["initial"]
    );
    assert_eq!(json["results"][0]["initial_truncated"], true);
    assert_eq!(json["files"]["vcd"]["written"], true);
    let text = fs::read_to_string(&path).unwrap();
    let trace = vcd::Vcd::parse(&text);
    let registers: Vec<_> = trace
        .variables()
        .iter()
        .filter(|variable| variable.kind == "reg")
        .collect();
    assert_eq!(registers.len(), 300);
    assert_eq!(trace.value(trace.find("wide.r0"), 0), "1");
    assert_eq!(trace.value(trace.find("wide.r1"), 0), "0");
    // Every free register is in the file, and the evaluator fails the
    // assertion on the first cycle of its nets.
    for register in &registers {
        assert_eq!(
            trace
                .value(trace.find(&format!("wide.{}", register.name)), 0)
                .len(),
            1
        );
    }
    assert_eq!(trace.times(), [0, 5]);
    replays(
        &text,
        &Design::parse(&source).unwrap(),
        "assert property (@(posedge clk) q[0] |-> q[1]);\n",
        &json["trace"],
    );
}

#[test]
fn a_requested_trace_without_a_violated_result_is_not_written() {
    let dir = scratch("sva-no-trace");
    let path = dir.join("counter.vcd");
    fs::write(&path, "an older trace").unwrap();
    let source = "h: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n";
    let run = launch(
        &counter("no-trace", source, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    // A bounded pass has no witness; the verdict and its exit code stand,
    // and the JSON says why nothing was written.
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert!(json.get("trace").is_none());
    assert_eq!(
        json["files"],
        serde_json::json!({
            "vcd": {
                "path": path.to_str().unwrap(),
                "written": false,
                "reason": "only a `violated` result has a trace",
            }
        })
    );
    assert_eq!(fs::read_to_string(&path).unwrap(), "an older trace");
    // Neither has an unknown report.
    let source = "assume property (@(posedge clk) no_such_net);\n";
    let run = launch(
        &counter("no-trace-unknown", source, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 2);
    assert_eq!(run.json()["files"]["vcd"]["written"], false);
    // A trace that cannot be written is an error, with the verdict printed.
    let source = "f: assert property (@(posedge clk) rst_n |-> count == 4'b0000);\n";
    let path = dir.join("no-such-directory").join("counter.vcd");
    let run = launch(
        &counter("unwritable", source, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["violated"], 1);
    assert_eq!(json["files"]["vcd"]["written"], false);
    let reason = json["files"]["vcd"]["reason"].as_str().unwrap();
    assert!(
        reason.starts_with(&format!("cannot write `{}`:", path.to_str().unwrap())),
        "{reason}"
    );
    assert!(!path.exists());
}

#[test]
fn the_top_module_of_a_property_check_is_named() {
    let source = "h: assert property (@(posedge clk) count == 4'b0001 |-> !wrap);\n";
    let arguments = checking(
        "counter_gate.v",
        "gate_cells.lib",
        &properties("top", source),
    );
    let run = launch(
        &arguments,
        &[
            "--depth",
            "3",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--top",
            "counter",
        ],
    );
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["checked"]["top"], "counter");
    // A module the design does not hold is a diagnostic, not a read error.
    let run = launch(&arguments, &["--depth", "3", "--top", "nope"]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["diagnostics"][0]["kind"], "top_module");
}

#[test]
fn two_property_checks_give_the_same_bytes() {
    let source = "p_hold: assert property (@(posedge clk) rst_n |-> count == 4'b0000);\n\
                  assume property (@(posedge clk) ##1 !rst_n |-> count == 4'b0000);\n";
    let mut outputs = Vec::new();
    for round in ["first", "second"] {
        let path = scratch(&format!("sva-determinism-{round}")).join("counter.vcd");
        let run = launch(
            &counter("determinism", source, "3", "1", &[]),
            &["--vcd", path.to_str().unwrap()],
        );
        assert_eq!(run.code, 1);
        outputs.push((
            run.stdout.replace(path.to_str().unwrap(), "<vcd>"),
            fs::read_to_string(&path).unwrap(),
        ));
    }
    assert_eq!(outputs[0], outputs[1]);
}

#[test]
fn a_cover_is_reported_and_its_trace_gives_way_to_a_violation() {
    // Out of reset in cycle 1, the enabled counter shows 1 in cycle 2 and 3
    // in cycle 4. The first cover in file order is never reached, and the
    // second is reached after the third.
    let covers = "miss: cover property (@(posedge clk) !rst_n && count == 4'd1);\n\
                  late: cover property (@(posedge clk) count == 4'd3);\n\
                  cover property (@(posedge clk) count == 4'd1);\n";
    let dir = scratch("sva-cover");
    let path = dir.join("cover.vcd");
    let run = launch(
        &counter("cover", covers, "6", "1", &[]),
        &[
            "--vcd",
            path.to_str().unwrap(),
            "--max-results",
            "1",
            "--max-cycles",
            "1",
        ],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["total"], 0);
    assert_eq!(json["covers"]["total"], 3);
    assert_eq!(json["covers"]["reached"], 2);
    assert_eq!(json["covers"]["truncated"], true);
    assert_eq!(
        json["covers"]["results"],
        serde_json::json!([
            {"verdict": "not_reached", "property": 0, "label": "miss", "depth": 6}
        ])
    );
    // The selected cover is not among the printed results.
    assert_eq!(
        json["trace"],
        serde_json::json!(
            {"directive": "cover", "property": 1, "label": "late", "cycle": 4, "start": 4}
        )
    );
    let text = fs::read_to_string(&path).unwrap();
    let trace = vcd::Vcd::parse(&text);
    assert_eq!(trace.times().last(), Some(&45));
    assert_eq!(trace.value(trace.find("counter.count"), 40), "0011");

    // A violated assertion keeps the trace, wherever it stands in the file.
    let mixed = format!("{covers}p: assert property (@(posedge clk) count != 4'd2);\n");
    let run = launch(
        &counter("cover-mixed", &mixed, "6", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["covers"]["reached"], 2);
    assert_eq!(json["covers"]["results"][1]["cycle"], 4);
    assert_eq!(
        json["trace"],
        serde_json::json!({"property": 3, "label": "p", "cycle": 3, "start": 3})
    );

    // With no hit there is nothing to write, and the run is still a success.
    let missed = dir.join("missed.vcd");
    let run = launch(
        &counter("cover-miss", covers, "1", "1", &[]),
        &["--vcd", missed.to_str().unwrap()],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["covers"]["reached"], 0);
    assert_eq!(json["files"]["vcd"]["written"], false);
    assert!(!missed.exists());
}

/// The scan pins of the scan-inserted bank held off, and its scan output
/// left out, as the library takes them.
const SCAN_HELD: [Held<&str>; 2] = [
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
const SCAN_IGNORED: [&str; 1] = ["scan_out"];

/// The options of a `seq` run on the scan bank `gate`.
fn scan_bank(gate: &str) -> Vec<String> {
    comparison("seq", "regbank_gold.v", gate, "gate_cells.lib")
}

/// The options of a bounded check of the scan bank from the reset, under
/// the constraints of [`SCAN_HELD`] and [`SCAN_IGNORED`].
fn scan_reset(depth: usize) -> Options<'static> {
    Options {
        depth,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        held: &SCAN_HELD,
        ignored: &SCAN_IGNORED,
        ..Options::default()
    }
}

/// The words of `--hold` and `--ignore` that give the constraints of
/// [`SCAN_HELD`] and [`SCAN_IGNORED`] on the command line.
fn scan_off() -> Vec<&'static str> {
    vec![
        "--hold",
        "scan_en=1'b0",
        "--hold",
        "scan_in=1'b0",
        "--ignore",
        "scan_out",
    ]
}

#[test]
fn a_constrained_comb_run_prints_its_constraints_and_exits_by_its_verdict() {
    let arguments = comparison("comb", "regbank_gold.v", "regbank_scan.v", "gate_cells.lib");
    let run = launch(&arguments, &scan_off());
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(
        json["constraints"],
        serde_json::json!({"held": [{"input": "scan_en", "value": "1'b0"}, {"input": "scan_in", "value": "1'b0"}], "ignored": ["scan_out"]})
    );
    assert_eq!(json["certificate"]["basis"], "structural_hashing");
    // It is the report of the library under the same options.
    let case = Case::read("regbank_gold.v", "regbank_scan.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let certificate = lec::certify(
        &gold,
        &gate,
        &lec::Options {
            held: &SCAN_HELD,
            ignored: &SCAN_IGNORED,
            ..lec::Options::default()
        },
    )
    .unwrap();
    assert_eq!(
        report_of(&json),
        serde_json::json!({
            "verdict": "equivalent",
            "endpoints": certificate.endpoints(),
            "registers": certificate.registers(),
            "constraints": {"held": [{"input": "scan_en", "value": "1'b0"}, {"input": "scan_in", "value": "1'b0"}], "ignored": ["scan_out"]},
        })
    );
    // Without the constraints the pair cannot be compared, and the report
    // says nothing about constraints.
    let run = launch(&arguments, &[]);
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["total"], 3);
    assert!(json.get("constraints").is_none());
}

#[test]
fn a_constrained_comb_run_of_the_faulty_bank_exits_with_1_and_holds_its_witnesses() {
    let arguments = comparison(
        "comb",
        "regbank_gold.v",
        "regbank_scan_bug.v",
        "gate_cells.lib",
    );
    let run = launch(&arguments, &scan_off());
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["differing"], 4);
    for witness in json["witnesses"].as_array().unwrap() {
        assert_eq!(witness["inputs"]["gate.scan_en"], "1'b0");
        assert_eq!(witness["inputs"]["gate.scan_in"], "1'b0");
    }
    assert_eq!(
        json["constraints"]["ignored"],
        serde_json::json!(["scan_out"])
    );
}

#[test]
fn constrained_seq_runs_print_their_constraints_and_trace_under_them() {
    // Bounded: the bank holds to the depth with its scan enable off.
    let run = launch(
        &scan_bank("regbank_scan.v"),
        &[
            "--depth",
            "8",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ]
        .into_iter()
        .chain(scan_off())
        .collect::<Vec<_>>(),
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "bounded_equivalent");
    assert_eq!(json["depth"], 8);
    assert_eq!(
        json["constraints"],
        serde_json::json!({"held": [{"input": "scan_en", "value": "1'b0"}, {"input": "scan_in", "value": "1'b0"}], "ignored": ["scan_out"]})
    );
    // The trace of the faulty bank is written under the same constraints.
    let dir = scratch("scan-trace");
    let vcd = dir.join("scan.vcd");
    let run = launch(
        &scan_bank("regbank_scan_bug.v"),
        &[
            "--depth",
            "8",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--vcd",
            vcd.to_str().unwrap(),
        ]
        .into_iter()
        .chain(scan_off())
        .collect::<Vec<_>>(),
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["cycle"], 2);
    assert_eq!(
        json["constraints"],
        serde_json::json!({"held": [{"input": "scan_en", "value": "1'b0"}, {"input": "scan_in", "value": "1'b0"}], "ignored": ["scan_out"]})
    );
    for cycle in json["cycles"].as_array().unwrap() {
        assert_eq!(cycle["gate.scan_en"], "1'b0");
        assert_eq!(cycle["gate.scan_in"], "1'b0");
    }
    assert_eq!(
        json["files"],
        serde_json::json!({"vcd": {"path": vcd.to_str().unwrap(), "written": true}})
    );
    let text = fs::read_to_string(&vcd).unwrap();
    let trace = vcd::Vcd::parse(&text);
    for name in ["gate.scan_en", "gate.scan_in"] {
        let variable = trace.find(name);
        for time in trace.times() {
            assert_eq!(trace.value(variable, *time), "0", "{name} at {time}");
        }
    }
    // It is what the library writes for the same report.
    let case = Case::read("regbank_gold.v", "regbank_scan_bug.v", "gate_cells.lib");
    let (gold, gate) = case.netlists();
    let options = scan_reset(8);
    let report = seq::check(&gold, &gate, &options);
    assert_eq!(text, trace::vcd(&gold, &gate, &options, &report).unwrap());
}

#[test]
fn a_constrained_proof_prints_its_constraints_and_certificates_under_them() {
    let run = launch(
        &scan_bank("regbank_scan.v"),
        &[
            "--induction",
            "8",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ]
        .into_iter()
        .chain(scan_off())
        .collect::<Vec<_>>(),
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["verdict"], "equivalent");
    assert_eq!(json["k"], 1);
    assert_eq!(
        json["constraints"],
        serde_json::json!({"held": [{"input": "scan_en", "value": "1'b0"}, {"input": "scan_in", "value": "1'b0"}], "ignored": ["scan_out"]})
    );
    assert_eq!(
        json["equalities"]
            .as_array()
            .unwrap()
            .iter()
            .map(|equality| equality["gate"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["r0", "r1", "r2", "r3"]
    );
    // The faulty bank is refuted from reset, with the constraints on the
    // witness.
    let run = launch(
        &scan_bank("regbank_scan_bug.v"),
        &[
            "--induction",
            "8",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ]
        .into_iter()
        .chain(scan_off())
        .collect::<Vec<_>>(),
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["cycle"], 2);
    assert_eq!(json["constraints"]["held"].as_array().unwrap().len(), 2);
}

#[test]
fn a_hold_or_an_ignore_the_command_line_cannot_read_is_a_usage_error() {
    let arguments = comparison("comb", "regbank_gold.v", "regbank_scan.v", "gate_cells.lib");
    let cases: Vec<(&[&str], &str)> = vec![
        (
            &["--hold", "scan_en"],
            "`--hold` needs `<input>=<value>` or `<input>[<bit>]=<value>`",
        ),
        (&["--hold", "scan_en[0"], "`--hold` needs `<input>=<value>`"),
        (
            &["--hold", "scan_en[x]=1'b0"],
            "a bit is named by its index, an integer",
        ),
        (&["--ignore"], "`--ignore` needs a value"),
        (
            &["--holds", "scan_en=1'b0"],
            "unknown option `--holds` for `comb`",
        ),
    ];
    for (more, expected) in cases {
        let run = launch(&arguments, more);
        assert_eq!(run.code, 3, "{more:?}");
        let json = run.json();
        assert_eq!(json["error"], "usage", "{more:?}");
        assert!(
            json["message"].as_str().unwrap().contains(expected),
            "{more:?}"
        );
        assert!(run.stderr.contains("--hold <input>=<value>"), "{more:?}");
    }
    // The two flags may be repeated; a flag given once may not.
    let run = launch(&arguments, &scan_off());
    assert_eq!(run.code, 0);
    let run = launch(
        &arguments,
        &[
            "--top", "regbank", "--top", "regbank", "--ignore", "scan_out",
        ],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("`--top` is given twice"));
}

#[test]
fn a_hold_that_cannot_be_applied_exits_with_2_and_names_the_input() {
    let arguments = comparison("comb", "regbank_gold.v", "regbank_scan.v", "gate_cells.lib");
    let cases: Vec<(&[&str], &str, &str)> = vec![
        (
            &[
                "--hold",
                "scan_en=2'b00",
                "--hold",
                "scan_in=1'b0",
                "--ignore",
                "scan_out",
            ],
            "held_input",
            "`scan_en` is 1 bit wide and the value has 2",
        ),
        (
            &[
                "--hold",
                "nope=1'b0",
                "--hold",
                "scan_in=1'b0",
                "--ignore",
                "scan_out",
            ],
            "held_input",
            "no netlist has an input port of this name",
        ),
        (
            &[
                "--hold",
                "scan_en=1'b0",
                "--hold",
                "scan_in=1'b0",
                "--ignore",
                "scan_out",
                "--ignore",
                "scan_en",
            ],
            "ignored_port",
            "an ignored port cannot be held",
        ),
    ];
    for (more, kind, detail) in cases {
        let run = launch(&arguments, more);
        assert_eq!(run.code, 2, "{more:?}");
        let json = run.json();
        assert_eq!(json["verdict"], "unknown", "{more:?}");
        let diagnostics = json["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{more:?}: {diagnostics:?}");
        assert_eq!(diagnostics[0]["kind"], kind, "{more:?}");
        assert!(
            diagnostics[0]["detail"].as_str().unwrap().contains(detail),
            "{more:?}"
        );
    }
    // The clock of `seq` is neither held nor ignored.
    let run = launch(
        &scan_bank("regbank_scan.v"),
        &[
            "--depth",
            "4",
            "--hold",
            "clk=1'b0",
            "--hold",
            "scan_en=1'b0",
            "--hold",
            "scan_in=1'b0",
            "--ignore",
            "scan_out",
        ],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["diagnostics"][0]["kind"], "held_input");
    assert_eq!(json["diagnostics"][0]["name"], "clk");
}

/// A netlist of the test's own under the scratch directory `name`, written
/// from `source`, and its path.
fn netlist(name: &str, source: &str) -> String {
    let path = scratch(&format!("sva-netlist-{name}")).join("netlist.v");
    fs::write(&path, source).unwrap();
    path.to_str().unwrap().to_owned()
}

/// The gate counter with `statements` written in its module body.
fn counter_inline(statements: &str) -> String {
    fs::read_to_string(fixture("counter_gate.v"))
        .unwrap()
        .replacen("endmodule", &format!("{statements}\nendmodule"), 1)
}

/// A JSON value without the `inline` object of each result, which is the
/// one thing a check of inline items says more than a check of the same
/// items of a properties file.
#[allow(dead_code)]
fn without_inline(json: &Value) -> Value {
    match json {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| key.as_str() != "inline")
                .map(|(key, value)| (key.clone(), without_inline(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(without_inline).collect()),
        value => value.clone(),
    }
}

/// The arguments of a check of the netlist at `path`, in the gate cells,
/// with the reset options and depth of `counter`, and no properties file.
fn inline_check(path: &str, depth: &str, held: &str, more: &[&str]) -> Vec<String> {
    [
        "sva",
        "--netlist",
        path,
        "--lib",
        &fixture("gate_cells.lib"),
        "--depth",
        depth,
        "--reset",
        "rst_n",
        "--reset-polarity",
        "active-low",
        "--reset-cycles",
        held,
    ]
    .iter()
    .map(|word| (*word).to_owned())
    .chain(more.iter().map(|word| (*word).to_owned()))
    .collect()
}

const INLINE_COUNTER: &str =
    "    p_hold: assert property (@(posedge clk) rst_n |-> count == $past(count));
    assume property (@(posedge clk) ##1 !rst_n |-> count == 4'b0000);
    cover property (@(posedge clk) count == 4'd1);
    h: assert property (@(posedge clk) count == 4'd1 |-> !wrap);";

#[test]
fn the_assertions_of_the_netlist_are_checked_without_a_properties_file() {
    let inline = netlist("counter", &counter_inline(INLINE_COUNTER));
    let run = launch(&inline_check(&inline, "3", "1", &[]), &[]);
    assert_eq!(run.code, 1, "{}", run.stdout);
    let json = run.json();
    // The same bytes as the check of the properties file of the README,
    // apart from where each item was read.
    let file = counter("inline", INLINE_COUNTER, "3", "1", &[]);
    // The items of the file stand at other lines, and name no instance.
    let on_file = launch(&file, &[]).json();
    let normalize = |json: &Value| {
        let mut json = without_inline(json);
        json["checked"] = Value::Null;
        for assumption in json["assumptions"].as_array_mut().unwrap() {
            assumption.as_object_mut().unwrap().remove("instance");
            assumption["line"] = Value::from(0);
        }
        json
    };
    assert_eq!(normalize(&json), normalize(&on_file), "{json}\n{on_file}");
    assert_eq!(json["checked"]["properties"], serde_json::json!(null));
    assert_eq!(
        json["results"][0]["inline"],
        serde_json::json!({"instance": "", "line": 31})
    );
    assert_eq!(
        json["results"][1]["inline"],
        serde_json::json!({"instance": "", "line": 34})
    );
    assert_eq!(
        json["assumptions"],
        serde_json::json!([
            {
                "property": 1,
                "line": 32,
                "label": null,
                "instance": "",
                "source": "assume property (@(posedge clk) ##1 !rst_n |-> count == 4'h0);"
            }
        ])
    );
    // With `--vcd` the trace follows the first violated assertion, is
    // written, and replays in the evaluator.
    let dir = scratch("sva-inline-trace");
    let path = dir.join("inline.vcd");
    let run = launch(
        &inline_check(&inline, "3", "1", &[]),
        &["--vcd", path.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let traced = run.json();
    assert_eq!(traced["files"]["vcd"]["written"], true);
    assert_eq!(
        traced["trace"],
        serde_json::json!({"property": 0, "label": "p_hold", "cycle": 2, "start": 2})
    );
    replays(
        &fs::read_to_string(&path).unwrap(),
        &read_side("counter_gate.v", "gate_cells.lib").0,
        INLINE_COUNTER,
        &traced["trace"],
    );
    // An empty file beside inline items adds none, and hides none.
    let empty = properties("empty-beside-inline", "// nothing\n");
    let both = launch(
        &inline_check(&inline, "3", "1", &[]),
        &["--properties", &empty],
    );
    let alone = launch(&inline_check(&inline, "3", "1", &[]), &[]);
    assert_eq!(both.code, alone.code);
    assert_eq!(both.json()["results"], alone.json()["results"]);
    // With neither source holding a property the command still errors.
    let plain = netlist(
        "plain",
        &fs::read_to_string(fixture("counter_gate.v")).unwrap(),
    );
    let run = launch(&inline_check(&plain, "3", "1", &[]), &[]);
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(json["error"], "read");
    assert!(json["message"].as_str().unwrap().contains("no module of `"));
    assert!(json["message"].as_str().unwrap().contains("holds one"));
    let run = launch(
        &inline_check(&plain, "3", "1", &[]),
        &[
            "--properties",
            &properties("nothing-inline", "// nothing\n"),
        ],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("holds no property"));
    // A statement outside the subset is a read error at its line of the
    // netlist, and a label the file shares with the top module is a clear
    // error.
    let odd = netlist(
        "odd",
        &counter_inline("    assert property (@(posedge clk) en[->0] |-> wrap);"),
    );
    let run = launch(&inline_check(&odd, "3", "1", &[]), &[]);
    assert_eq!(run.code, 3);
    let json = run.json();
    assert_eq!(
        (json["error"].as_str(), json["line"].as_u64()),
        (Some("read"), Some(31))
    );
    assert!(json["message"].as_str().unwrap().contains(&format!(
        "cannot read `{odd}`: property line 31: a goto or non-consecutive repetition with a zero lower bound"
    )));
    let run = launch(
        &inline_check(&inline, "3", "1", &[]),
        &[
            "--properties",
            &properties(
                "dup-inline",
                "p_hold: assert property (@(posedge clk) en |-> wrap);\n",
            ),
        ],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("the label `p_hold` names two items, at line 31 of the netlist and at line 1 of the properties file"));
}

#[test]
fn with_both_sources_the_inline_items_come_first() {
    let inline = netlist("both", &counter_inline(INLINE_COUNTER));
    let extra = "extra: assert property (@(posedge clk) en |-> count != 4'd7);\nextra_too: assume property (@(posedge clk) en |-> count != 4'd7);";
    let run = launch(
        &inline_check(&inline, "3", "1", &[]),
        &["--properties", &properties("both", extra)],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    // Three assertions, and two assumptions that `total` leaves out.
    assert_eq!(json["total"], 3);
    assert_eq!(json["assumptions_total"], 2);
    assert_eq!(
        json["checked"]["properties"],
        serde_json::json!(properties("both", extra))
    );
    let results = json["results"].as_array().unwrap();
    let inline_of = |index: usize| results[index]["inline"].clone();
    assert_eq!(
        inline_of(0),
        serde_json::json!({"instance": "", "line": 31})
    );
    assert_eq!(
        inline_of(1),
        serde_json::json!({"instance": "", "line": 34})
    );
    assert_eq!(results[2].get("inline"), None, "{results:?}");
    // The file's assertion is property 4, after the four inline items.
    assert_eq!(results[2]["property"], 4);
    assert_eq!(results[2]["label"], "extra");
    let assumptions = json["assumptions"].as_array().unwrap();
    assert_eq!(assumptions.len(), 2);
    assert_eq!(assumptions[0]["instance"], "");
    assert_eq!(assumptions[0]["property"], 1);
    assert_eq!(assumptions[1].get("instance"), None);
    assert_eq!(assumptions[1]["property"], 5);
    // The first violated assertion in item order is the inline one, whose
    // trace a file would hold.
    assert_eq!(results[0]["verdict"], "violated");
    assert_eq!(results[2]["verdict"], "bounded_pass");
}

#[test]
fn a_child_modules_assertion_is_identified_by_its_instance_in_the_json() {
    let source = fs::read_to_string(fixture("inline_leaf.v")).unwrap();
    let run = launch(&inline_check(&fixture("inline_leaf.v"), "4", "1", &[]), &[]);
    assert_eq!(run.code, 1, "{}", run.stdout);
    let json = run.json();
    assert_eq!(
        (json["total"].as_u64(), json["violated"].as_u64()),
        (Some(14), Some(9))
    );
    let results = json["results"].as_array().unwrap();
    let identified: Vec<(u64, Value, Value)> = results
        .iter()
        .map(|result| {
            (
                result["property"].as_u64().unwrap(),
                result["label"].clone(),
                result["inline"].clone(),
            )
        })
        .collect();
    assert_eq!(
        identified,
        [
            (
                0,
                serde_json::json!("top_hold"),
                serde_json::json!({"instance": "", "line": 36})
            ),
            (
                1,
                serde_json::json!("p_xor"),
                serde_json::json!({"instance": "u0", "line": 68})
            ),
            (
                2,
                serde_json::json!(null),
                serde_json::json!({"instance": "u0", "line": 69})
            ),
            (
                3,
                serde_json::json!("p_hold"),
                serde_json::json!({"instance": "u0", "line": 70})
            ),
            (
                5,
                serde_json::json!("p_xor"),
                serde_json::json!({"instance": "u1", "line": 68})
            ),
            (
                6,
                serde_json::json!(null),
                serde_json::json!({"instance": "u1", "line": 69})
            ),
            (
                7,
                serde_json::json!("p_hold"),
                serde_json::json!({"instance": "u1", "line": 70})
            ),
            (
                9,
                serde_json::json!("p_xor"),
                serde_json::json!({"instance": "u2", "line": 68})
            ),
            (
                10,
                serde_json::json!(null),
                serde_json::json!({"instance": "u2", "line": 69})
            ),
            (
                11,
                serde_json::json!("p_hold"),
                serde_json::json!({"instance": "u2", "line": 70})
            ),
            (
                13,
                serde_json::json!(null),
                serde_json::json!({"instance": "m0", "line": 49})
            ),
            (
                14,
                serde_json::json!("p_xor"),
                serde_json::json!({"instance": "m0.inner", "line": 68})
            ),
            (
                15,
                serde_json::json!(null),
                serde_json::json!({"instance": "m0.inner", "line": 69})
            ),
            (
                16,
                serde_json::json!("p_hold"),
                serde_json::json!({"instance": "m0.inner", "line": 70})
            ),
        ]
    );
    assert_eq!(
        json["covers"]["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|cover| cover["inline"].clone())
            .collect::<Vec<_>>(),
        [
            serde_json::json!({"instance": "u0", "line": 71}),
            serde_json::json!({"instance": "u1", "line": 71}),
            serde_json::json!({"instance": "u2", "line": 71}),
            serde_json::json!({"instance": "m0.inner", "line": 71}),
        ]
    );
    // Without the assertion of the top module the trace follows the leaf's
    // in `u0`, and the file shows the nets of the flattened netlist by
    // their path.
    let source = source.replace(
        "    top_hold: assert property (@(posedge clk) rst_n |-> y0 == $past(y0));\n",
        "",
    );
    assert_ne!(
        source,
        fs::read_to_string(fixture("inline_leaf.v")).unwrap()
    );
    let path = netlist("leaf", &source);
    let vcd = scratch("sva-inline-leaf").join("leaf.vcd");
    let run = launch(
        &inline_check(&path, "4", "1", &[]),
        &["--vcd", vcd.to_str().unwrap()],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(
        json["trace"],
        serde_json::json!({"property": 1, "label": null, "cycle": 1, "start": 0})
    );
    assert_eq!(json["files"]["vcd"]["written"], true);
    let trace = vcd::Vcd::parse(&fs::read_to_string(&vcd).unwrap());
    // The request at cycle 0 and the clear register at cycle 1 that fails it.
    assert_eq!(trace.value(trace.find("top.x"), 0), "11");
    assert_eq!(trace.value(trace.find("top.b0"), 0), "1");
    // The output of the instance is the net `y0` of the top module.
    assert_eq!(trace.value(trace.find("top.y0"), 10), "0");
    assert_eq!(trace.value(trace.find("top.u0.n"), 0), "0");
    // A name the leaf lacks is unknown under the path of each instance, and
    // the diagnostic names it so: never the net of the parent.
    let bad = source.replace(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge ck) x |-> n == (a[1] ^ a[0]));",
    );
    let path = netlist("bad", &bad);
    let run = launch(&inline_check(&path, "4", "1", &[]), &[]);
    // A violated assertion comes first in the exit code.
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["unknown"], 4);
    assert_eq!(
        json["results"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|result| result["verdict"] == "unknown")
            .map(|result| result["diagnostics"][0]["name"].clone())
            .collect::<Vec<_>>(),
        ["u0.p_xor", "u1.p_xor", "u2.p_xor", "m0.inner.p_xor"]
    );
    // A statement outside the subset in a child module names the instance.
    let odd = source.replace(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge ck) n[->0] ##1 a[0]);",
    );
    let path = netlist("odd-leaf", &odd);
    let run = launch(&inline_check(&path, "4", "1", &[]), &[]);
    assert_eq!(run.code, 3);
    let json = run.json();
    // One line above the assertion of the top module is gone.
    assert_eq!(json["line"], 67);
    assert!(json["message"].as_str().unwrap().contains(
        "property line 67 of instance `u0`: a goto or non-consecutive repetition with a zero lower bound"
    ));
}

#[test]
fn comb_and_seq_give_the_same_verdict_with_and_without_inline_assertions() {
    // A delimited statement outside the subset is skipped like the others:
    // a comparison reads the netlist, and the property checker alone reads
    // the property.
    let odd =
        "    p_hold: assert property (@(posedge clk) rst_n |-> count == $past(count) /* ) ; */);
    odd: assert property (@(posedge clk) (count until en) || always (##[*] en) else count = 4'd0);
    assert property (@(posedge clk) ##1 count == 4'd3);";
    let plain = netlist(
        "plain",
        &fs::read_to_string(fixture("counter_gate.v")).unwrap(),
    );
    let inline = netlist("inline", &counter_inline(INLINE_COUNTER));
    let odd = netlist("odd", &counter_inline(odd));
    let cells = fixture("gate_cells.lib");
    let compare = |command: &str, gold: &str, gate: &str, more: &[&str]| {
        let arguments: Vec<String> = [
            command,
            "--gold",
            gold,
            "--gate",
            gate,
            "--gold-lib",
            &cells,
            "--gate-lib",
            &cells,
        ]
        .iter()
        .map(|word| (*word).to_owned())
        .collect();
        launch(&arguments, more)
    };
    let report = |command: &str, path: &str| {
        let more: Vec<&str> = if command == "seq" {
            vec![
                "--depth",
                "6",
                "--reset",
                "rst_n",
                "--reset-polarity",
                "active-low",
            ]
        } else {
            Vec::new()
        };
        let run = compare(command, path, path, &more);
        assert_eq!(run.code, 0, "{command} {path}: {}", run.stdout);
        report_of(&run.json())
    };
    for command in ["comb", "seq"] {
        let expected = report(command, &plain);
        assert_eq!(
            expected["verdict"],
            if command == "seq" {
                "bounded_equivalent"
            } else {
                "equivalent"
            }
        );
        for path in [&inline, &odd] {
            assert_eq!(report(command, path), expected, "{command} {path}");
        }
    }
    // A netlist with the assertions compares equivalent to one without.
    let run = compare("comb", &plain, &inline, &[]);
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["verdict"], "equivalent");
    // The same with the assertions in a child module, instantiated four
    // times: the comparisons read the hierarchy as they do without them.
    let leaf = fs::read_to_string(fixture("inline_leaf.v")).unwrap();
    let bare_leaf = leaf
        .lines()
        .filter(|line| !line.contains("property"))
        .collect::<Vec<_>>()
        .join("\n");
    let leaf = netlist("leaf-inline", &leaf);
    let bare_leaf = netlist("leaf-plain", &bare_leaf);
    let run = compare("comb", &bare_leaf, &leaf, &[]);
    assert_eq!(run.code, 0, "{}", run.stdout);
    assert_eq!(run.json()["verdict"], "equivalent");
    let seq = [
        "--depth",
        "6",
        "--reset",
        "rst_n",
        "--reset-polarity",
        "active-low",
    ];
    let on_bare = compare("seq", &bare_leaf, &bare_leaf, &seq);
    let on_inline = compare("seq", &leaf, &leaf, &seq);
    assert_eq!((on_bare.code, on_inline.code), (0, 0));
    assert_eq!(
        report_of(&on_bare.json()),
        report_of(&on_inline.json()),
        "{}\n{}",
        on_bare.stdout,
        on_inline.stdout
    );
    // A statement that is not delimited is a read error for every command.
    let open = netlist(
        "open",
        &counter_inline("    assert property (@(posedge clk) rst_n"),
    );
    let run = compare("comb", &plain, &open, &[]);
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("Verilog line 31: expected `)` to close the property"));
}

#[test]
fn comb_takes_the_way_to_match_registers_and_the_most_pairs_to_list() {
    let arguments = comparison("comb", "counter_gold.v", "counter_gate.v", "gate_cells.lib");
    for way in ["net", "name"] {
        let run = launch(
            &arguments,
            &["--match-registers", way, "--max-registers", "1"],
        );
        assert_eq!(run.code, 0, "{way}");
        let registers = &run.json()["registers"];
        assert_eq!(registers["total"], 4);
        assert_eq!(registers["truncated"], true);
        assert_eq!(registers["pairs"].as_array().unwrap().len(), 1);
    }
    let run = launch(&arguments, &["--match-registers", "nets"]);
    assert_eq!(run.code, 3);
    assert_eq!(run.json()["error"], "usage");
}

/// The files of a pair with a memory read port as a black box, in a
/// directory of their own: the library, the reference and the netlist under
/// test with the address inverted.
#[derive(Clone)]
struct BlackBoxFiles {
    library: String,
    gold: String,
    gate: String,
}

fn black_box_files(name: &str, gate_address: &str) -> BlackBoxFiles {
    let dir = fresh(name);
    let write = |name: &str, text: String| {
        let path = dir.join(name);
        fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_owned()
    };
    let library = write(
        "cells.lib",
        format!(
            "{}\n{}\n}}",
            fs::read_to_string(fixture("gold_cells.lib"))
                .unwrap()
                .trim_end()
                .trim_end_matches('}'),
            r#"  cell ( RAM ) {
    pin ( CLK ) { direction : input; }
    pin ( A ) { direction : input; }
    pin ( Q ) { direction : output; }
  }"#
        ),
    );
    let netlist = |cells: &str, address: &str| {
        format!(
            "module m (input clk, input rst_n, input d, output y);
                wire q, r{extra};
                DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
                {cells}
                RAM u (.CLK(clk), .A({address}), .Q(r));
                assign y = r;
            endmodule",
            extra = if cells.is_empty() { "" } else { ", n" }
        )
    };
    BlackBoxFiles {
        gold: write("gold.v", netlist("", "q")),
        gate: write(
            "gate.v",
            netlist("XOR2 x (.A(q), .B(d), .Y(n));", gate_address),
        ),
        library,
    }
}

fn black_box_comparison(command: &str, files: &BlackBoxFiles) -> Vec<String> {
    [
        command,
        "--gold",
        &files.gold,
        "--gate",
        &files.gate,
        "--gold-lib",
        &files.library,
        "--gate-lib",
        &files.library,
    ]
    .map(str::to_owned)
    .to_vec()
}

#[test]
fn a_black_box_is_named_on_comb_and_seq_and_refused_on_sva() {
    let files = black_box_files("black_box", "n");
    // Without the declaration the memory has no function.
    let run = launch(&black_box_comparison("comb", &files), &[]);
    assert_eq!(run.code, 2);
    assert_eq!(run.json()["diagnostics"][0]["kind"], "unsupported_cell");
    // Declared, the pair is compared by the memory's pins, and the fault in
    // its address cone is found.
    let run = launch(
        &black_box_comparison("comb", &files),
        &["--blackbox", "RAM"],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(
        json["constraints"]["black_boxes"],
        serde_json::json!(["RAM"])
    );
    assert_eq!(json["witnesses"][0]["endpoint"]["kind"], "black_box_input");
    assert_eq!(json["witnesses"][0]["endpoint"]["name"], "u.A");
    assert_eq!(json["witnesses"][0]["black_boxes"]["u.Q"], "1'b0");
    // The same pair with the address left alone is equivalent, with a
    // certificate that names the black box's variable.
    let same = BlackBoxFiles {
        gate: files.gold.clone(),
        ..files.clone()
    };
    let drat = fresh("black_box_drat").join("proof.drat");
    let run = launch(
        &black_box_comparison("comb", &same),
        &["--blackbox", "RAM", "--drat", drat.to_str().unwrap()],
    );
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["verdict"], "equivalent");
    assert_eq!(
        run.json()["constraints"]["black_boxes"],
        serde_json::json!(["RAM"])
    );
    assert_eq!(run.json()["files"]["drat"]["written"], true);

    // The bounded check and the proof, each under the declaration.
    for more in [
        vec![
            "--depth",
            "1",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ],
        vec![
            "--induction",
            "4",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
        ],
    ] {
        let mut options = vec!["--blackbox", "RAM"];
        options.extend(more.iter().copied());
        let run = launch(&black_box_comparison("seq", &files), &options);
        assert_eq!(run.code, 1, "{}", run.stdout);
        assert_eq!(run.json()["verdict"], "non_equivalent");
        assert_eq!(run.json()["output"], "u.A");
        assert_eq!(
            run.json()["constraints"]["black_boxes"],
            serde_json::json!(["RAM"])
        );
        assert_eq!(run.json()["black_boxes"][0]["u.Q"], "1'b0");
        let run = launch(&black_box_comparison("seq", &same), &options);
        assert_eq!(run.code, 0, "{}", run.stdout);
        assert_eq!(
            run.json()["constraints"]["black_boxes"],
            serde_json::json!(["RAM"])
        );
        assert!(matches!(
            run.json()["verdict"].as_str(),
            Some("bounded_equivalent") | Some("equivalent")
        ));
    }
    // `sva` takes no black box, and the flag may be repeated.
    let run = launch(
        &[
            "sva".to_owned(),
            "--blackbox".to_owned(),
            "RAM".to_owned(),
            "--depth".to_owned(),
            "1".to_owned(),
        ],
        &[],
    );
    assert_eq!(run.code, 3);
    assert!(run.json()["message"]
        .as_str()
        .unwrap()
        .contains("unknown option `--blackbox` for `sva`"));
    let run = launch(
        &black_box_comparison("comb", &same),
        &["--blackbox", "RAM", "--blackbox", "NOPE"],
    );
    assert_eq!(run.code, 2);
    assert_eq!(run.json()["diagnostics"][0]["kind"], "black_box");
    // The usage documents the flag for `comb` and `seq` alone.
    let help = launch(&["--help".to_owned()], &[]);
    assert!(help.stdout.contains("[--blackbox <cell_or_module>]..."));
    assert_eq!(
        help.stdout.matches("--blackbox <cell_or_module>").count(),
        2
    );
    assert!(help
        .stdout
        .contains("--blackbox <name>         (comb, seq)"));
}

#[test]
fn an_assertion_on_an_unmodeled_cell_output_is_unknown_in_both_sva_modes() {
    let files = black_box_files("sva_unmodeled_cell", "n");
    let source = properties("unmodeled_cell", "assert property (@(posedge clk) y);");
    let arguments = [
        "sva",
        "--netlist",
        &files.gold,
        "--lib",
        &files.library,
        "--properties",
        &source,
    ]
    .map(str::to_owned);
    for mode in ["--depth", "--induction"] {
        let run = launch(&arguments, &[mode, "1"]);
        assert_eq!(run.code, 2, "{mode}: {}", run.stdout);
        let report = run.json();
        assert_eq!(report["verdict"], "unknown");
        assert_eq!(report["diagnostics"][0]["kind"], "unsupported_cell");
        assert_eq!(report["diagnostics"][0]["name"], "u");
        if mode == "--induction" {
            assert_eq!(report["certificate"], serde_json::json!([]));
        }
    }
}

/// The options of a property proof by induction with `k` up to `max_k`,
/// `rst_n` low for `held` cycles.
fn proving_properties(max_k: usize, held: usize) -> sva::induction::Options<'static> {
    sva::induction::Options {
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: held,
        }),
        max_k,
        ..sva::induction::Options::default()
    }
}

/// The arguments of a proof of `source` on the netlist `netlist`, in the
/// gate cells, with `k` up to `max_k`, `rst_n` low for `held` cycles when
/// `reset`, and `more` after them.
fn proof(
    netlist: &str,
    name: &str,
    source: &str,
    max_k: &str,
    reset: bool,
    held: &str,
    more: &[&str],
) -> Vec<String> {
    let arguments = checking(netlist, "gate_cells.lib", &properties(name, source));
    let mut options = vec!["--induction", max_k];
    let reset_options;
    if reset {
        reset_options = [
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--reset-cycles",
            held,
        ];
        options.extend(reset_options);
    }
    joined(&joined(&arguments, &options), more)
}

/// The JSON of an `sva --induction` run without the keys the program adds
/// around the report of the library.
fn proved_report_of(json: &Value) -> Value {
    let mut report = json.clone();
    for key in [
        "max_k",
        "checked",
        "files",
        "certificate",
        "trace",
        "assumptions",
        "assumptions_total",
        "assumptions_truncated",
    ] {
        report.as_object_mut().unwrap().remove(key);
    }
    report
}

/// The JSON of the sizes of a refutation, as the program prints them.
fn sizes(refutation: &Refutation) -> Value {
    serde_json::json!({
        "variables": refutation.cnf().num_vars(),
        "clauses": refutation.cnf().clauses().len(),
        "steps": refutation.proof().steps().len(),
    })
}

#[test]
fn a_property_proof_prints_proved_with_its_certificate_and_writes_one_file_per_formula() {
    let source = "h: assert property (@(posedge clk) count != 2'b11);\n";
    let dir = fresh("sva-proof");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("proof.cnf"));
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-holds",
            source,
            "4",
            true,
            "1",
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        ),
        &[],
    );
    assert_eq!(run.code, 0);
    assert!(run.stderr.is_empty());
    let json = run.json();
    // Every assertion is proved: the result names `k` and the cycles of its
    // base case, and the report is the one the library gives.
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["total"], 1);
    assert_eq!(json["violated"], 0);
    assert_eq!(json["unknown"], 0);
    assert_eq!(json["truncated"], false);
    assert_eq!(
        json["results"],
        serde_json::json!([{"verdict": "proved", "property": 0, "label": "h", "k": 2, "base_cycles": 3}])
    );
    assert_eq!(json["max_k"], 4);
    assert!(json.get("depth").is_none());
    let (design, library) = read_side("hold_gate.v", "gate_cells.lib");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let summary =
        sva::induction::check_with_summary(&netlist, &items, &proving_properties(4, 1), false);
    let library = serde_json::from_str::<Value>(&summary.report.to_json()).unwrap();
    assert_eq!(proved_report_of(&json), library);
    // The command adds the assumptions, what was checked, and the sizes of
    // the two formulas and refutations of each proved assertion it lists.
    assert_eq!(json["assumptions"], serde_json::json!([]));
    assert_eq!(json["assumptions_total"], 0);
    assert_eq!(json["assumptions_truncated"], false);
    assert!(json.get("never_triggered").is_none());
    assert_eq!(
        json["checked"],
        serde_json::json!({
            "netlist": fixture("hold_gate.v"),
            "library": fixture("gate_cells.lib"),
            "properties": properties("proof-holds", source),
            "top": null,
        })
    );
    assert!(json.get("trace").is_none());
    let certificate = &summary.proofs[0].certificate;
    assert_eq!(
        json["certificate"],
        serde_json::json!([{
            "property": 0,
            "base": sizes(certificate.base()),
            "step": sizes(certificate.step()),
        }])
    );
    // The certificate is written as one file per formula, named for the
    // property and its part, and the library's checker accepts each pair.
    let family = |path: &str| {
        let stem = path.rsplit_once('.').map_or(path, |(stem, _)| stem);
        serde_json::json!({
            "path": path,
            "written": true,
            "total": 2,
            "parts": [
                {"part": "property-0.base", "path": format!("{stem}.property-0.base.drat"), "written": true},
                {"part": "property-0.step", "path": format!("{stem}.property-0.step.drat"), "written": true},
            ],
        })
    };
    let (drat, dimacs) = (drat.to_str().unwrap(), dimacs.to_str().unwrap());
    let (drat_family, mut cnf_family) = (family(drat), family(dimacs));
    for part in cnf_family["parts"].as_array_mut().unwrap() {
        part["path"] = Value::String(part["path"].as_str().unwrap().replace(".drat", ".cnf"));
    }
    assert_eq!(json["files"]["drat"], drat_family);
    assert_eq!(json["files"]["dimacs"], cnf_family);
    assert!(json.get("files").unwrap().get("vcd").is_none());
    let (cnf_stem, drat_stem) = (
        dimacs.trim_end_matches(".cnf"),
        drat.trim_end_matches(".drat"),
    );
    for part in ["property-0.base", "property-0.step"] {
        let cnf = fs::read_to_string(format!("{cnf_stem}.{part}.cnf")).unwrap();
        let proof = fs::read_to_string(format!("{drat_stem}.{part}.drat")).unwrap();
        assert_eq!(
            rup::check(
                &Cnf::parse_dimacs(&cnf).unwrap(),
                &Proof::parse_drat(&proof).unwrap()
            ),
            Ok(())
        );
    }
    // The DIMACS files end with the negation of what their DRAT file
    // refutes, and the units of the step are what it assumes.
    let step = fs::read_to_string(format!("{cnf_stem}.property-0.step.cnf")).unwrap();
    let lines: Vec<&str> = step.lines().collect();
    let header: Vec<&str> = lines[0].split_whitespace().collect();
    assert_eq!(header[..2], ["p", "cnf"]);
    assert_eq!(header[3].parse::<usize>().unwrap(), lines.len() - 1);
    // A unit clause is a literal and the clause end.
    let units = |line: &str| line.split_whitespace().count() == 2;
    assert!(lines[1..].iter().any(|line| units(line)));
    assert!(units(lines.last().unwrap()));
    // A larger limit stops at the first depth that proves it, and without
    // the reset the registers start free: the count can be 3 in cycle 0.
    let run = launch(
        &proof("hold_gate.v", "proof-holds", source, "16", true, "1", &[]),
        &[],
    );
    assert_eq!(run.code, 0);
    assert_eq!(run.json()["results"][0]["k"], 2);
    let run = launch(
        &proof("hold_gate.v", "proof-holds", source, "4", false, "1", &[]),
        &[],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    assert_eq!(json["results"][0]["verdict"], "violated");
    assert_eq!(json["results"][0]["cycle"], 0);
    assert_eq!(json["results"][0]["initial"].as_object().unwrap().len(), 2);
    assert_eq!(json["certificate"].as_array().unwrap().len(), 0);
    assert!(json.get("files").is_none());
}

#[cfg(target_os = "linux")]
#[test]
fn long_temporal_windows_only_allocate_requested_state_comparisons() {
    // An all-pairs table over 16,384 cycles would require over 500 MiB
    // even at four bytes per pair. The single-cycle step compares one pair.
    let delayed = "assert property (@(posedge clk) ##16384 1'b1);";
    for extra in ["", "assert property (@(posedge clk) 1'b1);"] {
        let args = proof(
            "request_gate.v",
            "proof-long-history",
            &format!("{delayed} {extra}"),
            "1",
            false,
            "0",
            &[],
        );
        let output = Command::new("prlimit")
            .args(["--as=268435456", "--", PROGRAM])
            .args(args)
            .output();
        let output = match output {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                eprintln!("skipping memory regression: prlimit unavailable");
                return;
            }
            result => result.unwrap(),
        };
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_settled_assertion_leaves_no_frames_to_unroll_beside_an_assumption() {
    // The first assertion fails in cycle 0, so nothing needs the million
    // cycles of its window, with or without another assertion pending.
    let failing = "assert property (@(posedge clk) 1'b0 ##1048576 1'b1);\n\
                   assume property (@(posedge clk) 1'b1);";
    for extra in ["", "assert property (@(posedge clk) 1'b1);"] {
        let args = proof(
            "request_gate.v",
            "proof-settled-window",
            &format!("{failing}\n{extra}"),
            "1",
            false,
            "1",
            &[],
        );
        let output = Command::new("prlimit")
            .args(["--as=268435456", "--", PROGRAM])
            .args(args)
            .output();
        let output = match output {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                eprintln!("skipping memory regression: prlimit unavailable");
                return;
            }
            result => result.unwrap(),
        };
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(json["results"][0]["verdict"], "violated");
        assert_eq!(json["results"][0]["cycle"], 0);
        if !extra.is_empty() {
            assert_eq!(json["results"][1]["verdict"], "proved");
            assert_eq!(json["results"][1]["base_cycles"], 1);
        }
    }
}

#[test]
fn an_unrepresentable_induction_window_cannot_certify_a_false_assertion() {
    let max = usize::MAX.to_string();
    for (max_k, held, body) in [
        ("1", max.as_str(), "1'b0"),     // base: k + reset hold
        (max.as_str(), "0", "1'b0"),     // step: k + 1
        (max.as_str(), "0", "##1 1'b0"), // step: history + k
    ] {
        let source = format!("assert property (@(posedge clk) {body});");
        let run = launch(
            &proof(
                "hold_gate.v",
                "proof-window",
                &source,
                max_k,
                true,
                held,
                &[],
            ),
            &[],
        );
        assert_eq!(run.code, 2);
        let json = run.json();
        assert_eq!(json["verdict"], "unknown");
        assert_eq!(json["diagnostics"][0]["kind"], "induction_window");
        assert_eq!(json["certificate"], serde_json::json!([]));
    }
}

#[test]
fn a_property_proof_reports_unknown_at_its_limit() {
    let source = "h: assert property (@(posedge clk) count != 2'b11);\n";
    // One transition does not do: `unknown` names the limit and the cycles
    // the base case covered, and no certificate is written.
    let dir = fresh("sva-proof-unknown");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("proof.cnf"));
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-limit",
            source,
            "1",
            true,
            "1",
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        ),
        &[],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["unknown"], 1);
    assert_eq!(
        json["results"],
        serde_json::json!([{
            "verdict": "unknown",
            "property": 0,
            "label": "h",
            "k": 1,
            "base_cycles": 2,
            "total": 0,
            "truncated": false,
            "diagnostics": [],
        }])
    );
    assert_eq!(json["certificate"], serde_json::json!([]));
    for family in ["drat", "dimacs"] {
        let file = &json["files"][family];
        assert_eq!(file["written"], false);
        assert_eq!(
            file["reason"],
            "only an `equivalent` verdict has a certificate"
        );
    }
    assert!(!drat.with_extension("property-0.base.drat").exists());
    // A limit of 0 tries no depth.
    let run = launch(
        &proof("hold_gate.v", "proof-limit", source, "0", true, "1", &[]),
        &[],
    );
    assert_eq!(run.code, 2);
    assert_eq!(run.json()["results"][0]["k"], 0);
    assert_eq!(run.json()["results"][0]["base_cycles"], 0);
    // An assertion that cannot be bound keeps its diagnostics.
    let source = "u: assert property (@(posedge clk) absent);\n";
    let run = launch(
        &proof("hold_gate.v", "proof-unbound", source, "4", true, "1", &[]),
        &[],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["unknown"], 1);
    assert_eq!(json["results"][0]["diagnostics"][0]["kind"], "property");
    // An assumption that cannot be bound gives no result at all.
    let source = "assume property (@(posedge clk) absent);\n\
                  h: assert property (@(posedge clk) count != 2'b11);\n";
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-unbound-assumption",
            source,
            "4",
            true,
            "1",
            &[],
        ),
        &[],
    );
    assert_eq!(run.code, 2);
    let json = run.json();
    assert_eq!(json["verdict"], "unknown");
    assert_eq!(json["total"], 1);
    assert_eq!(json["diagnostics"][0]["kind"], "property");
}

#[test]
fn a_property_proof_keeps_a_violation_with_its_witness_and_trace() {
    let source = "assume property (@(posedge clk) req |-> ##3 !req);\n\
                  held: assert property (@(posedge clk) req |-> ##3 !req);\n\
                  soon: assert property (@(posedge clk) req |-> ##1 !req);\n";
    let dir = fresh("sva-proof-violated");
    let path = dir.join("request.vcd");
    let run = launch(
        &proof(
            "request_gate.v",
            "proof-requests",
            source,
            "4",
            false,
            "1",
            &["--vcd", path.to_str().unwrap()],
        ),
        &[],
    );
    assert_eq!(run.code, 1);
    let json = run.json();
    // The assumption excludes the failure of the first assertion, which is
    // proved with its certificate; the second keeps its violation.
    assert_eq!(json["verdict"], "checked");
    assert_eq!(json["total"], 2);
    assert_eq!(json["violated"], 1);
    assert_eq!(json["unknown"], 0);
    assert_eq!(
        json["results"][0],
        serde_json::json!({"verdict": "proved", "property": 1, "label": "held", "k": 1, "base_cycles": 4})
    );
    assert_eq!(json["results"][1]["verdict"], "violated");
    assert_eq!(json["results"][1]["cycle"], 1);
    assert_eq!(json["results"][1]["start"], 0);
    assert_eq!(json["results"][1]["label"], "soon");
    assert_eq!(
        json["results"][1]["cycles"],
        serde_json::json!([{"req": "1'b1"}, {"req": "1'b1"}])
    );
    assert_eq!(json["results"][1]["initial"]["constant"], "1'b0");
    assert_eq!(json["certificate"].as_array().unwrap().len(), 1);
    assert_eq!(json["certificate"][0]["property"], 1);
    assert_eq!(
        json["assumptions"],
        serde_json::json!([{
            "property": 0,
            "line": 1,
            "label": null,
            "source": "assume property (@(posedge clk) req |-> ##3 !req);",
        }])
    );
    assert_eq!(
        json["trace"],
        serde_json::json!({"property": 2, "label": "soon", "cycle": 1, "start": 0})
    );
    assert_eq!(
        json["files"]["vcd"],
        serde_json::json!({"path": path.to_str().unwrap(), "written": true})
    );
    // The report is the one the library gives, and the trace replays.
    let (design, library) = read_side("request_gate.v", "gate_cells.lib");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = sva::parse(source).unwrap();
    let mut settings = proving_properties(4, 1);
    settings.reset = None;
    let summary = sva::induction::check_with_summary(&netlist, &items, &settings, true);
    let library = serde_json::from_str::<Value>(&summary.report.to_json()).unwrap();
    assert_eq!(proved_report_of(&json), library);
    replays(
        &fs::read_to_string(&path).unwrap(),
        &design,
        source,
        &json["trace"],
    );
}

#[test]
fn a_property_proof_cuts_the_file_list_but_writes_every_file_and_never_one_file_twice() {
    let source = "a: assert property (@(posedge clk) count != 2'b11);\n\
                  b: assert property (@(posedge clk) 1'b1);\n\
                  c: assert property (@(posedge clk) count != 2'b00 |-> count != 2'b11);\n";
    let dir = fresh("sva-proof-cut");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("proof.cnf"));
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-three",
            source,
            "4",
            true,
            "1",
            &[
                "--max-results",
                "1",
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        ),
        &[],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["truncated"], true);
    assert_eq!(json["results"].as_array().unwrap().len(), 1);
    assert_eq!(json["results"][0]["k"], 2);
    assert_eq!(json["certificate"].as_array().unwrap().len(), 1);
    assert_eq!(json["certificate"][0]["property"], 0);
    for family in ["drat", "dimacs"] {
        let file = &json["files"][family];
        assert_eq!(file["total"], 6);
        assert_eq!(file["truncated"], true);
        assert_eq!(file["parts"].as_array().unwrap().len(), 2);
        assert_eq!(file["parts"][0]["part"], "property-0.base");
        assert_eq!(file["parts"][1]["part"], "property-0.step");
        assert!(file["parts"]
            .as_array()
            .unwrap()
            .iter()
            .all(|part| part["written"] == true));
    }
    // Every proved assertion has its two files.
    for property in 0..3 {
        for part in ["base", "step"] {
            assert!(dir
                .join(format!("proof.property-{property}.{part}.drat"))
                .is_file());
            assert!(dir
                .join(format!("proof.property-{property}.{part}.cnf"))
                .is_file());
        }
    }
    // Two families that would name one file write nothing.
    let dir = fresh("sva-proof-clash");
    let same = dir.join("proof");
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-three",
            source,
            "4",
            true,
            "1",
            &[
                "--drat",
                same.to_str().unwrap(),
                "--dimacs",
                same.to_str().unwrap(),
            ],
        ),
        &[],
    );
    assert_eq!(run.code, 3);
    let json = run.json();
    for family in ["drat", "dimacs"] {
        assert_eq!(json["files"][family]["written"], false);
        assert!(json["files"][family]["reason"]
            .as_str()
            .unwrap()
            .contains("would be written twice"));
    }
    assert!(!dir.join("proof.property-0.base").exists());
}

/// Runs where the directory folds case: the scratch directory on the default
/// volume of macOS, or one named by `FORMAL_LEC_CASE_INSENSITIVE_DIR`.
#[test]
fn certificate_files_that_differ_only_in_case_are_one_file_where_names_fold_case() {
    let root = env::var_os("FORMAL_LEC_CASE_INSENSITIVE_DIR")
        .map_or_else(|| scratch("sva-output-case"), PathBuf::from);
    let owned = OwnedDir::create(&root, "sva-output-case");
    let dir = owned.0.clone();
    fs::write(dir.join("probe"), "").unwrap();
    if !dir.join("PROBE").exists() {
        eprintln!("skipped: {} does not fold case", dir.display());
        return;
    }
    let drat = dir.join("proof.out");
    let dimacs = dir.join("PROOF.out");
    let args = proof(
        "hold_gate.v",
        "proof-output-case",
        "assert property (@(posedge clk) 1'b1);",
        "1",
        true,
        "1",
        &[
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    let assert_clash = || {
        let entries = fs::read_dir(&dir).unwrap().count();
        let run = launch(&args, &[]);
        assert_eq!(run.code, 3);
        let json = run.json();
        for family in ["drat", "dimacs"] {
            assert_eq!(json["files"][family]["written"], false);
        }
        assert_eq!(fs::read_dir(&dir).unwrap().count(), entries);
    };
    assert_clash();
    let existing = dir.join("proof.property-0.base.out");
    fs::write(&existing, "previous certificate").unwrap();
    assert_clash();
    assert_eq!(
        fs::read_to_string(&existing).unwrap(),
        "previous certificate"
    );
}

/// A directory this invocation made, and removes with its content. The root
/// it is made in may belong to the caller, so nothing else there is touched.
struct OwnedDir(PathBuf);

impl OwnedDir {
    fn create(root: &Path, kind: &str) -> Self {
        let id = std::process::id();
        for run in 0.. {
            let dir = root.join(format!("formal-lec-{kind}-{id}-{run}"));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("cannot create {}: {error}", dir.display()),
            }
        }
        unreachable!("every run number is taken")
    }
}

impl Drop for OwnedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Run `command` under a Linux Landlock rule that denies the removal of
/// files and nothing else. `None` where the kernel has no Landlock.
#[cfg(target_os = "linux")]
fn run_without_removal(command: &mut Command) -> Option<Run> {
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::os::raw::{c_int, c_long};
    use std::os::unix::process::CommandExt;

    extern "C" {
        fn syscall(number: c_long, ...) -> c_long;
        fn prctl(option: c_int, ...) -> c_int;
    }
    // The numbers are the same on every architecture.
    const CREATE_RULESET: c_long = 444;
    const RESTRICT_SELF: c_long = 446;
    const REMOVE_FILE: u64 = 1 << 5;
    const SET_NO_NEW_PRIVS: c_int = 38;

    let handled = REMOVE_FILE;
    // SAFETY: the attribute is one `u64` that lives through the call, and
    // its size is passed with it.
    let ruleset = unsafe { syscall(CREATE_RULESET, &handled, size_of::<u64>(), 0 as c_long) };
    if ruleset < 0 {
        return None;
    }
    // SAFETY: the call returned a new descriptor that nothing else owns.
    let ruleset = unsafe { OwnedFd::from_raw_fd(c_int::try_from(ruleset).unwrap()) };
    let fd = ruleset.as_raw_fd();
    // SAFETY: between fork and exec the closure makes only system calls.
    unsafe {
        command.pre_exec(move || {
            let (one, zero): (c_long, c_long) = (1, 0);
            if prctl(SET_NO_NEW_PRIVS, one, zero, zero, zero) != 0
                || syscall(RESTRICT_SELF, c_long::from(fd), zero) != 0
            {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    Some(run(command))
}

#[cfg(target_os = "linux")]
#[test]
fn new_traces_and_certificates_are_written_without_permission_to_remove_files() {
    let dir = fresh("sva-output-no-removal");
    let (vcd, dimacs, drat) = (
        dir.join("trace.vcd"),
        dir.join("proof.cnf"),
        dir.join("proof.drat"),
    );
    let args = proof(
        "hold_gate.v",
        "proof-output-no-removal",
        "assert property (@(posedge clk) 1'b1);\nassert property (@(posedge clk) 1'b0);",
        "1",
        true,
        "1",
        &[
            "--vcd",
            vcd.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
            "--drat",
            drat.to_str().unwrap(),
        ],
    );
    let mut command = Command::new(PROGRAM);
    command.args(&args);
    let Some(run) = run_without_removal(&mut command) else {
        eprintln!("skipped: no Landlock");
        return;
    };
    assert_eq!(run.code, 1, "{}", run.stdout);
    let json = run.json();
    for family in ["vcd", "dimacs", "drat"] {
        assert_eq!(json["files"][family]["written"], true);
    }
    for path in [
        vcd,
        dir.join("proof.property-0.base.cnf"),
        dir.join("proof.property-0.step.cnf"),
    ] {
        assert!(fs::metadata(&path).unwrap().len() > 0, "{}", path.display());
    }
}

#[cfg(windows)]
#[test]
fn certificate_identity_allows_existing_files_open_only_for_writing() {
    use std::os::windows::fs::OpenOptionsExt;

    let dir = fresh("proof-write-only");
    let base = dir.join("proof.property-0.base.cnf");
    fs::write(&base, "old certificate").unwrap();
    // While this handle is live, another writer can open the file but a
    // data reader cannot. The identity check only needs metadata.
    const FILE_SHARE_WRITE: u32 = 2;
    let guard = fs::OpenOptions::new()
        .write(true)
        .share_mode(FILE_SHARE_WRITE)
        .open(&base)
        .unwrap();
    assert!(fs::File::open(&base).is_err());
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-write-only",
            "assert property (@(posedge clk) 1'b1);",
            "1",
            true,
            "1",
            &["--dimacs", dir.join("proof.cnf").to_str().unwrap()],
        ),
        &[],
    );
    drop(guard);
    assert_eq!(run.code, 0, "{}", run.stdout);
    assert_eq!(run.json()["files"]["dimacs"]["written"], true);
    assert!(fs::read_to_string(base).unwrap().starts_with("p cnf "));
}

#[test]
fn property_trace_and_certificate_aliases_are_rejected_before_any_write() {
    let dir = fresh("sva-output-aliases");
    let dimacs = dir.join("proof.cnf");
    let base = dir.join("proof.property-0.base.cnf");
    fs::write(&base, "previous certificate").unwrap();
    let drat = dir.join("proof.drat");
    let vcd = dir.join("trace.vcd");
    let args = proof(
        "hold_gate.v",
        "proof-output-aliases",
        "assert property (@(posedge clk) 1'b1);\nassert property (@(posedge clk) 1'b0);",
        "1",
        true,
        "1",
        &[
            "--max-results",
            "0",
            "--drat",
            drat.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    let assert_clash = |trace: &Path| {
        let entries = fs::read_dir(&dir).unwrap().count();
        let run = launch(&args, &["--vcd", trace.to_str().unwrap()]);
        assert_eq!(run.code, 3);
        let json = run.json();
        for key in ["vcd", "dimacs", "drat"] {
            assert_eq!(json["files"][key]["written"], false);
            assert!(json["files"][key]["reason"]
                .as_str()
                .unwrap()
                .contains("would be written twice"));
        }
        assert_eq!(fs::read_dir(&dir).unwrap().count(), entries);
        assert_eq!(fs::read_to_string(&base).unwrap(), "previous certificate");
    };
    assert_clash(&base);
    fs::hard_link(&base, dir.join("proof.property-0.base.drat")).unwrap();
    assert_clash(&vcd);

    // The same VCD name is harmless when there is no violation to trace.
    let args = proof(
        "hold_gate.v",
        "proof-unused-vcd",
        "assert property (@(posedge clk) 1'b1);",
        "1",
        true,
        "1",
        &[],
    );
    let run = launch(
        &args,
        &[
            "--dimacs",
            dimacs.to_str().unwrap(),
            "--vcd",
            base.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    assert_eq!(json["files"]["dimacs"]["written"], true);
    assert_eq!(json["files"]["vcd"]["written"], false);
    assert!(fs::read_to_string(&base).unwrap().starts_with("p cnf "));
}

#[test]
fn an_external_drat_checker_accepts_the_written_property_certificates() {
    let Some(checker) = drat_checker() else {
        return;
    };
    let dir = scratch("sva-induction-oracle");
    let (drat, dimacs) = (dir.join("proof.drat"), dir.join("proof.cnf"));
    let source = "h: assert property (@(posedge clk) count != 2'b11);\n";
    let run = launch(
        &proof(
            "hold_gate.v",
            "proof-oracle",
            source,
            "4",
            true,
            "1",
            &[
                "--drat",
                drat.to_str().unwrap(),
                "--dimacs",
                dimacs.to_str().unwrap(),
            ],
        ),
        &[],
    );
    assert_eq!(run.code, 0);
    let json = run.json();
    let parts = json["files"]["drat"]["parts"].as_array().unwrap();
    let formulas = json["files"]["dimacs"]["parts"].as_array().unwrap();
    for (part, formula) in parts.iter().zip(formulas) {
        assert_eq!(part["part"], formula["part"]);
        assert!(verified(
            &checker,
            Path::new(formula["path"].as_str().unwrap()),
            Path::new(part["path"].as_str().unwrap()),
        ));
    }
    // The step formula minus its claim has a model, so the checker does
    // not verify the proof of the claim against it.
    let formula = fs::read_to_string(formulas[1]["path"].as_str().unwrap()).unwrap();
    let lines: Vec<&str> = formula.lines().collect();
    let header: Vec<&str> = lines[0].split_whitespace().collect();
    let without_claim = dir.join("step.without-claim.cnf");
    fs::write(
        &without_claim,
        format!(
            "p cnf {} {}\n{}\n",
            header[2],
            header[3].parse::<usize>().unwrap() - 1,
            lines[1..lines.len() - 1].join("\n")
        ),
    )
    .unwrap();
    assert!(!verified(
        &checker,
        &without_claim,
        Path::new(parts[1]["path"].as_str().unwrap())
    ));
}

#[test]
fn two_property_proofs_give_the_same_bytes() {
    let source = "assume property (@(posedge clk) req |-> ##3 !req);\n\
                  held: assert property (@(posedge clk) req |-> ##3 !req);\n\
                  soon: assert property (@(posedge clk) req |-> ##1 !req);\n";
    let mut outputs = Vec::new();
    for round in ["first", "second"] {
        let dir = scratch(&format!("sva-proof-determinism-{round}"));
        let (drat, dimacs, vcd) = (
            dir.join("proof.drat"),
            dir.join("proof.cnf"),
            dir.join("request.vcd"),
        );
        let run = launch(
            &proof(
                "request_gate.v",
                "proof-determinism",
                source,
                "4",
                false,
                "1",
                &[
                    "--vcd",
                    vcd.to_str().unwrap(),
                    "--drat",
                    drat.to_str().unwrap(),
                    "--dimacs",
                    dimacs.to_str().unwrap(),
                ],
            ),
            &[],
        );
        assert_eq!(run.code, 1);
        let dir = dir.to_str().unwrap();
        outputs.push((
            run.stdout.replace(dir, "<dir>"),
            fs::read_to_string(&vcd).unwrap(),
            fs::read_to_string(dir.to_owned() + "/proof.property-1.base.drat").unwrap(),
            fs::read_to_string(dir.to_owned() + "/proof.property-1.step.cnf").unwrap(),
        ));
    }
    assert_eq!(outputs[0], outputs[1]);
}

/// Under a umask that removes the owner's write bit a new file is read-only
/// once created: only the handle that created it can fill it.
#[cfg(unix)]
#[test]
fn outputs_that_are_read_only_once_created_are_still_written() {
    use std::os::unix::fs::PermissionsExt;

    let masked = |arguments: &[String]| {
        let mut command = Command::new("sh");
        command
            .args(["-c", "umask 0222; exec \"$0\" \"$@\"", PROGRAM])
            .args(arguments);
        run(&mut command)
    };
    let check = |dir: &Path, expected: usize| {
        let entries: Vec<_> = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap())
            .collect();
        assert_eq!(entries.len(), expected, "{entries:?}");
        for entry in entries {
            let metadata = entry.metadata().unwrap();
            assert_eq!(metadata.permissions().mode() & 0o222, 0, "{entry:?}");
            assert!(metadata.len() > 0, "{entry:?}");
        }
    };

    let dir = fresh("seq-output-read-only");
    let dimacs = dir.join("seq.cnf");
    let arguments = joined(
        &comparison("seq", "counter_gold.v", "counter_gate.v", "gate_cells.lib"),
        &[
            "--induction",
            "3",
            "--reset",
            "rst_n",
            "--reset-polarity",
            "active-low",
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    let result = masked(&arguments);
    assert_eq!(result.code, 0, "{}", result.stdout);
    let json = result.json();
    assert_eq!(json["files"]["dimacs"]["written"], true);
    let total = json["files"]["dimacs"]["total"].as_u64().unwrap();
    check(&dir, usize::try_from(total).unwrap());

    let dir = fresh("sva-output-read-only");
    let (vcd, dimacs) = (dir.join("trace.vcd"), dir.join("proof.cnf"));
    let arguments = proof(
        "hold_gate.v",
        "proof-output-read-only",
        "assert property (@(posedge clk) 1'b1);\nassert property (@(posedge clk) 1'b0);",
        "1",
        true,
        "1",
        &[
            "--vcd",
            vcd.to_str().unwrap(),
            "--dimacs",
            dimacs.to_str().unwrap(),
        ],
    );
    let result = masked(&arguments);
    assert_eq!(result.code, 1, "{}", result.stdout);
    let json = result.json();
    for family in ["vcd", "dimacs"] {
        assert_eq!(json["files"][family]["written"], true);
    }
    // The trace, and the base and step of the one proved assertion.
    check(&dir, 3);
}

#[test]
fn a_property_proof_refuses_what_it_cannot_do() {
    let arguments = |source: &str, more: &[&str]| {
        proof(
            "hold_gate.v",
            "proof-refusals",
            source,
            "2",
            true,
            "1",
            more,
        )
    };
    // A run limit would be ignored, so it is a usage error.
    for flag in ["--max-conflicts", "--timeout"] {
        let run = launch(
            &arguments("assert property (@(posedge clk) 1'b1);", &[flag, "1"]),
            &[],
        );
        assert_eq!(run.code, 3, "{flag}");
        assert_eq!(run.json()["error"], "usage", "{flag}");
    }
    // Neither is a proof: a cover, and attempts with no fixed window, as an
    // assertion or as an assumption.
    for source in [
        "cover property (@(posedge clk) count == 2'd1);",
        "assert property (@(posedge clk) rst_n |-> count == 2'd1 [->1]);",
        "assume property (@(posedge clk) rst_n |-> count == 2'd1 [->1]);\n\
         assert property (@(posedge clk) 1'b1);",
    ] {
        let run = launch(&arguments(source, &[]), &[]);
        assert_eq!(run.code, 2, "{source}: {}", run.stdout);
        let json = run.json();
        assert!(
            json["certificate"].as_array().unwrap().is_empty(),
            "{source}"
        );
    }
}

#[test]
fn induction_keeps_base_witnesses_with_an_unsupported_step_or_cover() {
    let dir = fresh("proof-mixed-prefix");
    for (item, index) in [
        ("later: cover property (@(posedge clk) req);", 0),
        ("env: assume property (@(posedge clk) req or !req);", 1),
    ] {
        let fails = "now: assert property (@(posedge clk) 1'b0);";
        let source = if index == 0 {
            format!("{fails}\n{item}")
        } else {
            format!("{item}\n{fails}")
        };
        let vcd = dir.join(format!("prefix-{index}.vcd"));
        let run = launch(
            &proof(
                "request_gate.v",
                "mixed-prefix",
                &source,
                "1",
                false,
                "0",
                &["--vcd", vcd.to_str().unwrap()],
            ),
            &[],
        );
        assert_eq!(run.code, 1, "{}", run.stdout);
        let json = run.json();
        assert_eq!(json["results"][0]["verdict"], "violated");
        assert_eq!(json["results"][0]["cycle"], 0);
        assert_eq!(json["results"][0]["property"], index);
        assert_eq!(json["unsupported"]["total"], 1);
        assert_eq!(json["trace"]["property"], index);
        assert_eq!(json["files"]["vcd"]["written"], true);
        assert!(vcd.metadata().unwrap().len() > 0);
    }
}

#[test]
fn an_unsupported_cover_cannot_choose_the_induction_or_replay_clock() {
    let dir = fresh("proof-cover-clock");
    let netlist = dir.join("comb.v");
    let module = "module comb(input clk, input d, output q); assign q = d; endmodule";
    fs::write(&netlist, module).unwrap();
    let design = Design::parse(module).unwrap();
    let cover = "unused: cover property (@(negedge clk) q);";
    let assertion = "fails: assert property (@(posedge clk) q);";
    for (property, source) in [
        (1, format!("{cover}\n{assertion}")),
        (0, format!("{assertion}\n{cover}")),
    ] {
        let vcd = dir.join(format!("failure-{property}.vcd"));
        let run = launch(
            &[],
            &[
                "sva",
                "--netlist",
                netlist.to_str().unwrap(),
                "--lib",
                &fixture("gate_cells.lib"),
                "--properties",
                &properties("proof-cover-clock", &source),
                "--induction",
                "1",
                "--vcd",
                vcd.to_str().unwrap(),
            ],
        );
        assert_eq!(run.code, 1, "{}", run.stdout);
        let json = run.json();
        let failure = &json["results"][0];
        assert_eq!(failure["verdict"], "violated");
        assert_eq!(failure["property"], property);
        assert_eq!(failure["cycle"], 0);
        assert_eq!(json["unsupported"]["total"], 1);
        let diagnostic = &json["unsupported"]["diagnostics"][0];
        assert_eq!(diagnostic["name"], "unused");
        assert!(diagnostic["detail"]
            .as_str()
            .unwrap()
            .contains("cover property"));
        assert_eq!(json["trace"]["property"], property);
        assert_eq!(json["files"]["vcd"]["written"], true);
        let text = fs::read_to_string(vcd).unwrap();
        replays(&text, &design, &source, &json["trace"]);
        let trace = vcd::Vcd::parse(&text);
        assert_eq!(trace.value(trace.find("comb.clk"), 0), "1");
        assert_eq!(trace.value(trace.find("comb.clk"), 5), "0");
    }
}

#[test]
fn an_unsupported_cover_keeps_the_other_assertions_certificate() {
    let run = launch(
        &proof(
            "request_gate.v",
            "proof-with-cover",
            "seen: cover property (@(posedge clk) req);\nassert property (@(posedge clk) 1'b1);",
            "1",
            false,
            "0",
            &[],
        ),
        &[],
    );
    assert_eq!(run.code, 2, "{}", run.stdout);
    let json = run.json();
    assert_eq!(json["unsupported"]["diagnostics"][0]["name"], "seen");
    assert_eq!(json["results"][0]["verdict"], "proved");
    assert_eq!(json["certificate"][0]["property"], 1);
}

#[test]
fn a_proof_with_repetitions_or_stability_agrees_with_the_bounded_check() {
    let (mut proved, mut violated) = (0, 0);
    for body in [
        "(count == 2'd3)[*2] |=> count == 2'd3",
        "(count == 2'd3)[*1:3] |=> $stable(count)",
        "count == 2'd3 |=> !$changed(count)",
        "rst_n |=> $stable(count)",
        "rst_n [*2] |=> $changed(count)",
        "(count != 2'd3)[*2:3] |=> count != 2'd3",
        "$onehot(count) |=> $onehot0(count)",
    ] {
        let source = format!("assert property (@(posedge clk) {body});");
        let arguments = proof(
            "hold_gate.v",
            "proof-repetition",
            &source,
            "8",
            true,
            "1",
            &[],
        );
        let proof = launch(&arguments, &[]);
        let bounded: Vec<_> = arguments
            .iter()
            .map(|word| match word.as_str() {
                "--induction" => "--depth".to_owned(),
                "8" => "16".to_owned(),
                _ => word.clone(),
            })
            .collect();
        let bounded = launch(&bounded, &[]);
        // A step may be inconclusive; a settled result must agree.
        match proof.code {
            0 => {
                assert_ne!(bounded.code, 1, "{body}: {}", bounded.stdout);
                proved += 1;
            }
            1 => {
                assert_eq!(bounded.code, 1, "{body}: {}", bounded.stdout);
                violated += 1;
            }
            2 => {}
            code => panic!("{body}: exit {code}: {}", proof.stdout),
        }
    }
    assert!(proved > 0 && violated > 0, "{proved} {violated}");
}

#[test]
fn sva_induction_reads_the_inline_properties_of_each_instance() {
    let args = [
        "sva".to_owned(),
        "--netlist".to_owned(),
        fixture("inline_leaf.v"),
        "--lib".to_owned(),
        fixture("gate_cells.lib"),
        "--top".to_owned(),
        "top".to_owned(),
        "--induction".to_owned(),
        "3".to_owned(),
    ];
    let run = launch(&args, &[]);
    assert_eq!(run.code, 1, "{}", run.stdout);
    let report: serde_json::Value = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(report["checked"]["properties"], serde_json::Value::Null);
    // `b && a == 2'b11 |=> y` can never match in `u2`, whose `a[0]` is 0.
    let verdicts: Vec<_> = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|result| result["inline"]["line"] == 69)
        .map(|result| {
            (
                result["inline"]["instance"].as_str().unwrap(),
                result["verdict"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        verdicts,
        [
            ("u0", "violated"),
            ("u1", "violated"),
            ("u2", "proved"),
            ("m0.inner", "violated"),
        ]
    );
}

#[test]
fn sva_induction_models_an_ordinary_latch_through_both_phases() {
    let dir = fresh("sva-induction-latch");
    let properties = dir.join("delay.sv");
    fs::write(
        &properties,
        "assert property (@(posedge clk) disable iff (!rst_n) \
         1'b1 |-> ##2 (q == $past(d, 2)));\n",
    )
    .unwrap();
    // The lock-up latch passes the first stage on within the cycle. The
    // inverted one in the faulty netlist loses a cycle.
    for (netlist, code, verdict) in [
        ("lockup_gate.v", 0, "proved"),
        ("lockup_bug.v", 1, "violated"),
    ] {
        let args = [
            "sva".to_owned(),
            "--netlist".to_owned(),
            fixture(netlist),
            "--lib".to_owned(),
            fixture("gold_cells.lib"),
            "--properties".to_owned(),
            properties.to_str().unwrap().to_owned(),
        ];
        let run = proving_run(&args, 4, 1, &[]);
        assert_eq!(run.code, code, "{netlist}: {}", run.stdout);
        assert_eq!(run.json()["results"][0]["verdict"], verdict, "{netlist}");
    }
}

#[test]
fn a_bounded_pass_of_an_open_range_says_whether_an_attempt_is_pending() {
    let check = |name: &str, body: &str| {
        let source = format!("assert property (@(posedge clk) {body});\n");
        let arguments = checking(
            "counter_gate.v",
            "gate_cells.lib",
            &properties(name, &source),
        );
        let run = launch(&arguments, &["--depth", "3"]);
        assert_eq!(run.code, 0, "{body}");
        let json = run.json();
        let result = json["results"][0].clone();
        assert_eq!(result["verdict"], "bounded_pass", "{body}");
        assert_eq!(result["depth"], 3, "{body}");
        result
    };
    let waiting = check("open-waiting", "en |-> ##[1:$] wrap");
    assert_eq!(waiting["pending"], true);
    assert_eq!(waiting["antecedent"], "matches");
    let settled = check("open-settled", "en |-> ##[*] (en || !en)");
    assert_eq!(settled["pending"], false);
    let finite = check("open-finite", "en |-> ##[0:2] (en || !en)");
    assert!(finite.get("pending").is_none());
}

#[test]
fn a_trace_path_that_names_a_missing_directory_creates_no_file() {
    for (mode, limit) in [("--depth", "0"), ("--induction", "1")] {
        let dir = fresh(&format!("trace-directory{mode}"));
        let properties = dir.join("p.sva");
        fs::write(&properties, "assert property (@(posedge clk) 1'b0);\n").unwrap();
        for suffix in ["traces/", "traces/."] {
            let path = format!("{}/{suffix}", dir.display());
            let run = launch(
                &["sva", mode, limit, "--vcd", &path].map(str::to_owned),
                &[
                    "--netlist",
                    &fixture("request_gate.v"),
                    "--lib",
                    &fixture("gate_cells.lib"),
                    "--properties",
                    properties.to_str().unwrap(),
                ],
            );
            assert_eq!(run.code, 3, "{mode} {suffix}: {}", run.stderr);
            assert!(!dir.join("traces").exists(), "{mode} {suffix}");
        }
    }
}
