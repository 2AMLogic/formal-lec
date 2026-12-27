//! The `formal-lec` program on the fixtures of the repository: one run for
//! each exit code, the JSON each one prints, and the files it is asked to
//! write, checked with the library, its proof checker and the VCD reader of
//! the tests. The certificates of `seq --induction` go to the external DRAT
//! checker too when `DRAT_CHECKER_BIN` names one.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Netlist};
use formal_lec::rup;
use formal_lec::sat::{Cnf, Proof};
use formal_lec::seq::induction::{self, Refutation};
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
    // equalities.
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
    assert_eq!(equalities, ["state_reg_0", "state_reg_1"]);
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
