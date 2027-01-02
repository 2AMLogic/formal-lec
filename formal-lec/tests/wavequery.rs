//! The VCD counterexamples of `sva` and `seq`, read by the sibling
//! [wavequery](https://github.com/2AMLogic/wavequery) command-line tool and
//! compared with the JSON witness of the same run.
//!
//! The check is opt-in: `WQ_BIN` names the `wq` executable, and
//! `WQ_REQUIRE=1` turns a run without one from a skip into a failure. The
//! tests of the reading itself need no executable.
//! `formal-lec-harness/fixtures/README.md` has the commands and the revision
//! of wavequery the check was run with.

use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

/// The program, as cargo built it for this test.
const PROGRAM: &str = env!("CARGO_BIN_EXE_formal-lec");

/// The ticks of one clock cycle, and the tick in it at which every net has
/// settled and the clock has fallen.
const PERIOD: u64 = 10;
const SETTLED: u64 = 5;

const HINT: &str = "set WQ_BIN to the absolute path of a built `wq` executable";

/// The `wq` executable that `bin` names, or `None` when nothing is named and
/// `require` does not ask for one.
fn configured(bin: Option<OsString>, require: Option<OsString>) -> Result<Option<PathBuf>, String> {
    let required = require.is_some_and(|value| !value.is_empty() && value != "0");
    match bin.filter(|bin| !bin.is_empty()).map(PathBuf::from) {
        // `Command` would search `PATH` for a bare name.
        Some(wq) if !wq.is_absolute() => Err(format!(
            "WQ_BIN is not an absolute path: {}; {HINT}",
            wq.display()
        )),
        Some(wq) if wq.is_file() => Ok(Some(wq)),
        Some(wq) => Err(format!("WQ_BIN is not a file: {}; {HINT}", wq.display())),
        None if required => Err(format!("WQ_REQUIRE is set and WQ_BIN is not; {HINT}")),
        None => Ok(None),
    }
}

/// The executable of the environment. `None` when the test is to be skipped,
/// which it says.
fn wavequery(test: &str) -> Option<PathBuf> {
    let wq = configured(env::var_os("WQ_BIN"), env::var_os("WQ_REQUIRE"))
        .unwrap_or_else(|error| panic!("{error}"));
    if wq.is_none() {
        eprintln!("SKIPPED {test}: WQ_BIN is unset; {HINT}");
    }
    wq
}

/// The document `wq` prints for `arguments`.
fn query(wq: &Path, arguments: &[&OsStr]) -> Result<Value, String> {
    let output = Command::new(wq)
        .args(arguments)
        .output()
        .map_err(|error| format!("cannot run {}: {error}; {HINT}", wq.display()))?;
    let said = || {
        format!(
            "{} {arguments:?}\nstdout: {}\nstderr: {}",
            wq.display(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    };
    if !output.status.success() {
        return Err(format!("{}: {}", output.status, said()));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("not JSON ({error}): {}", said()))
}

/// The rows under `key` of a whole `wq` document on a VCD file.
fn rows<'a>(document: &'a Value, key: &str) -> Result<&'a [Value], String> {
    if document["format"] != "vcd" || document["truncated"] != false {
        return Err(format!("not a whole VCD document: {document}"));
    }
    document[key]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| format!("no `{key}` rows: {document}"))
}

fn text<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
    row[key]
        .as_str()
        .ok_or_else(|| format!("no text `{key}`: {row}"))
}

fn number(row: &Value, key: &str) -> Result<u64, String> {
    row[key]
        .as_u64()
        .ok_or_else(|| format!("no number `{key}`: {row}"))
}

/// Checks that a `signals` document lists each of `expected` once, at its
/// width.
fn declares(document: &Value, expected: &[(&str, usize)]) -> Result<(), String> {
    let listed = rows(document, "signals")?
        .iter()
        .map(|row| Ok((text(row, "name")?, number(row, "width")?)))
        .collect::<Result<Vec<_>, String>>()?;
    for &(name, width) in expected {
        let widths: Vec<u64> = listed
            .iter()
            .filter(|(listed, _)| *listed == name)
            .map(|(_, width)| *width)
            .collect();
        if widths != [width as u64] {
            return Err(format!(
                "`{name}` has widths {widths:?}, not {width}: {listed:?}"
            ));
        }
    }
    Ok(())
}

/// The values of each signal of a `slice` from tick 0, in order of time.
struct Wave(BTreeMap<String, Vec<(u64, String)>>);

impl Wave {
    /// Reads the `slice` document of the signals `expected` from tick 0 to
    /// tick `end`.
    fn read(document: &Value, end: u64, expected: &[(&str, usize)]) -> Result<Wave, String> {
        let window = (number(document, "start")?, number(document, "end")?);
        if window != (0, end) {
            return Err(format!("the window is {window:?}, not (0, {end})"));
        }
        let mut wave: BTreeMap<String, Vec<(u64, String)>> = BTreeMap::new();
        for row in rows(document, "initial")? {
            let value = text(row, "value")?.to_owned();
            let name = text(row, "signal")?.to_owned();
            if wave.insert(name, vec![(0, value)]).is_some() {
                return Err(format!("two initial values: {row}"));
            }
        }
        for row in rows(document, "events")? {
            let changes = wave
                .get_mut(text(row, "signal")?)
                .ok_or_else(|| format!("an event of a signal without an initial value: {row}"))?;
            let at = number(row, "at")?;
            if at > end || changes.last().is_some_and(|(last, _)| *last > at) {
                return Err(format!("an event out of order or window: {row}"));
            }
            changes.push((at, text(row, "value")?.to_owned()));
        }
        // The initial value is the one tick 0 ends with, and the events of
        // tick 0 are listed too.
        for (name, changes) in &wave {
            let settled = changes.iter().rfind(|(at, _)| *at == 0);
            if settled != changes.first() {
                return Err(format!(
                    "`{name}` starts as {:?} and tick 0 ends with {settled:?}",
                    changes.first()
                ));
            }
        }
        for (name, width) in expected {
            let changes = wave
                .get(*name)
                .ok_or_else(|| format!("no values of `{name}`: {document}"))?;
            if let Some(change) = changes.iter().find(|(_, value)| value.len() != *width) {
                return Err(format!("`{name}` is {width} wide and has {change:?}"));
            }
        }
        Ok(Wave(wave))
    }

    /// Checks that `name` has the value of the Verilog literal `expected`, as
    /// a witness prints it, at tick `at`.
    fn holds(&self, name: &str, at: u64, expected: &Value) -> Result<(), String> {
        let bits = expected
            .as_str()
            .and_then(|literal| literal.split_once("'b"))
            .map(|(_, bits)| bits)
            .ok_or_else(|| format!("not a binary literal: {expected}"))?;
        let value = self
            .0
            .get(name)
            .and_then(|changes| changes.iter().rfind(|(time, _)| *time <= at))
            .map(|(_, value)| value.as_str());
        if value != Some(bits) {
            return Err(format!("`{name}` at {at} is {value:?}, not {bits}"));
        }
        Ok(())
    }
}

/// Reads `vcd` with `wq`, up to the settled sample of cycle `last`.
fn read(wq: &Path, vcd: &Path, last: u64, expected: &[(&str, usize)]) -> Result<Wave, String> {
    declares(&query(wq, &["signals".as_ref(), vcd.as_ref()])?, expected)?;
    let names: Vec<&str> = expected.iter().map(|(name, _)| *name).collect();
    let end = PERIOD * last + SETTLED;
    let (names, until) = (names.join(","), end.to_string());
    let slice = query(
        wq,
        &[
            "slice".as_ref(),
            vcd.as_ref(),
            "--signals".as_ref(),
            names.as_ref(),
            "--start".as_ref(),
            "0".as_ref(),
            "--end".as_ref(),
            until.as_ref(),
        ],
    )?;
    Wave::read(&slice, end, expected)
}

/// Checks the clocks, and every input of the witness `cycles` under each
/// name `inputs` gives it, at tick 0 and at the settled sample of each cycle.
fn follows(
    wave: &Wave,
    cycles: &[Value],
    clocks: &[&str],
    inputs: &[(&str, &[&str])],
) -> Result<(), String> {
    let (high, low) = (Value::from("1'b1"), Value::from("1'b0"));
    for (start, cycle) in (0..).step_by(PERIOD as usize).zip(cycles) {
        // The trace rises and falls in every cycle, so one that stops early
        // is not taken for one that keeps its values.
        for clock in clocks {
            wave.holds(clock, start, &high)?;
            wave.holds(clock, start + SETTLED, &low)?;
        }
        let printed: Vec<&str> = cycle
            .as_object()
            .into_iter()
            .flat_map(|cycle| cycle.keys().map(String::as_str))
            .collect();
        if printed != inputs.iter().map(|(input, _)| *input).collect::<Vec<_>>() {
            return Err(format!("unexpected inputs of the witness: {cycle}"));
        }
        for (input, names) in inputs {
            for name in *names {
                if start == 0 {
                    wave.holds(name, 0, &cycle[*input])?;
                }
                wave.holds(name, start + SETTLED, &cycle[*input])?;
            }
        }
    }
    Ok(())
}

fn fixture(name: &str) -> String {
    format!("{}/fixtures/lec/{name}", env!("CARGO_MANIFEST_DIR"))
}

/// A new directory that no other test or process shares, removed on drop.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let parent = Path::new(env!("CARGO_TARGET_TMPDIR"));
        // Creating the directory is what claims the name.
        for number in 0.. {
            let path = parent.join(format!("wavequery-{}-{number}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == ErrorKind::AlreadyExists => {}
                Err(error) => panic!("cannot create {}: {error}", path.display()),
            }
        }
        unreachable!("every name is taken")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The JSON of a run of the program that finds a counterexample from a reset
/// of one cycle and writes it to `vcd`.
fn counterexample(arguments: &[&str], vcd: &Path) -> Value {
    let output = Command::new(PROGRAM)
        .args(arguments)
        .args(["--depth", "8", "--reset", "rst_n"])
        .args(["--reset-polarity", "active-low", "--vcd"])
        .arg(vcd)
        .output()
        .expect("the program runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    let json: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(json["files"]["vcd"]["written"], true, "{json}");
    json
}

/// The cycles of a whole witness, from cycle 0 to its failure, and the
/// number of the last.
fn witness(report: &Value) -> (&[Value], u64) {
    assert_eq!(report["truncated"], false, "{report}");
    let cycles = report["cycles"].as_array().unwrap();
    let last = report["cycle"].as_u64().unwrap();
    assert!(last > 0, "{report}");
    assert_eq!(cycles.len() as u64, last + 1, "{report}");
    (cycles, last)
}

#[test]
fn wavequery_reads_the_trace_of_a_violated_assertion() {
    let Some(wq) = wavequery("the trace of a violated assertion") else {
        return;
    };
    let scratch = Scratch::new();
    let (vcd, properties) = (scratch.0.join("sva.vcd"), scratch.0.join("sva.sva"));
    fs::write(
        &properties,
        "three: assert property (@(posedge clk) count != 4'b0011);\n",
    )
    .unwrap();
    let json = counterexample(
        &[
            "sva",
            "--netlist",
            &fixture("counter_gate.v"),
            "--lib",
            &fixture("gate_cells.lib"),
            "--properties",
            properties.to_str().unwrap(),
        ],
        &vcd,
    );
    let result = &json["results"][0];
    assert_eq!(result["verdict"], "violated");
    let (cycles, last) = witness(result);

    let signals = [
        ("counter.clk", 1),
        ("counter.rst_n", 1),
        ("counter.en", 1),
        ("counter.count[3:0]", 4),
    ];
    let wave = read(&wq, &vcd, last, &signals).unwrap();
    follows(
        &wave,
        cycles,
        &["counter.clk"],
        &[("en", &["counter.en"]), ("rst_n", &["counter.rst_n"])],
    )
    .unwrap();
    // The witness prints inputs alone. The violated assertion gives the
    // count: cleared in the reset cycle, and three when it fails.
    let count = "counter.count[3:0]";
    wave.holds(count, 0, &"4'b0000".into()).unwrap();
    wave.holds(count, PERIOD * last + SETTLED, &"4'b0011".into())
        .unwrap();
}

#[test]
fn wavequery_reads_the_trace_of_a_sequential_difference() {
    let Some(wq) = wavequery("the trace of a sequential difference") else {
        return;
    };
    let scratch = Scratch::new();
    let vcd = scratch.0.join("seq.vcd");
    let json = counterexample(
        &[
            "seq",
            "--gold",
            &fixture("regbank_gold.v"),
            "--gate",
            &fixture("regbank_scan_bug.v"),
            "--gold-lib",
            &fixture("gold_cells.lib"),
            "--gate-lib",
            &fixture("gate_cells.lib"),
            "--hold",
            "scan_en=1'b0",
            "--hold",
            "scan_in=1'b0",
            "--ignore",
            "scan_out",
        ],
        &vcd,
    );
    assert_eq!(json["verdict"], "non_equivalent");
    assert_eq!(json["output"], "q");
    assert_ne!(json["gold"], json["gate"]);
    let (cycles, last) = witness(&json);

    let signals = [
        ("gold.clk", 1),
        ("gold.rst_n", 1),
        ("gold.en", 1),
        ("gold.d[3:0]", 4),
        ("gold.q[3:0]", 4),
        ("gate.clk", 1),
        ("gate.rst_n", 1),
        ("gate.en", 1),
        ("gate.d[3:0]", 4),
        ("gate.q[3:0]", 4),
        ("gate.scan_en", 1),
        ("gate.scan_in", 1),
    ];
    let wave = read(&wq, &vcd, last, &signals).unwrap();
    follows(
        &wave,
        cycles,
        &["gold.clk", "gate.clk"],
        &[
            ("d", &["gold.d[3:0]", "gate.d[3:0]"]),
            ("en", &["gold.en", "gate.en"]),
            ("gate.scan_en", &["gate.scan_en"]),
            ("gate.scan_in", &["gate.scan_in"]),
            ("rst_n", &["gold.rst_n", "gate.rst_n"]),
        ],
    )
    .unwrap();
    for side in ["gold", "gate"] {
        let output = format!("{side}.q[3:0]");
        wave.holds(&output, 0, &"4'b0000".into()).unwrap();
        wave.holds(&output, PERIOD * last + SETTLED, &json[side])
            .unwrap();
    }
}

#[test]
fn only_an_unset_executable_that_is_not_required_is_skipped() {
    let set = |value: &str| Some(OsString::from(value));
    for require in [None, set(""), set("0")] {
        assert_eq!(configured(None, require.clone()), Ok(None));
        assert_eq!(configured(set(""), require), Ok(None));
    }
    let error = configured(None, set("1")).unwrap_err();
    assert!(error.contains("WQ_REQUIRE is set") && error.contains(HINT));
    for require in [None, set("1")] {
        let error = configured(set("/no/such/wq"), require.clone()).unwrap_err();
        assert!(error.contains("/no/such/wq") && error.contains(HINT));
        assert_eq!(
            configured(set(PROGRAM), require),
            Ok(Some(PathBuf::from(PROGRAM)))
        );
    }
    // A file of the working directory, which `Command` would not run.
    assert!(Path::new("Cargo.toml").is_file());
    for relative in ["Cargo.toml", "./Cargo.toml", "wq"] {
        let error = configured(set(relative), None).unwrap_err();
        assert!(error.contains("not an absolute path") && error.contains(HINT));
    }
}

#[test]
fn a_scratch_directory_is_not_shared_and_is_removed() {
    let (one, two) = (Scratch::new(), Scratch::new());
    assert_ne!(one.0, two.0);
    let (gone, kept) = (one.0.clone(), two.0.join("kept"));
    fs::write(&kept, "").unwrap();
    drop(one);
    assert!(!gone.exists() && kept.exists());
}

#[test]
fn a_failed_or_partial_query_is_an_error() {
    // This program stands in for a tool that refuses the query, and for one
    // whose output is no JSON document.
    let program = Path::new(PROGRAM);
    let error = query(program, &["signals".as_ref()]).unwrap_err();
    assert!(error.contains("exit status: 3"), "{error}");
    let error = query(program, &["--help".as_ref()]).unwrap_err();
    assert!(error.contains("not JSON"), "{error}");
    assert!(query(Path::new("/no/such/wq"), &[])
        .unwrap_err()
        .contains(HINT));

    let listing = serde_json::json!({
        "format": "vcd", "truncated": false, "signals": [{"name": "t.a[1:0]", "width": 2}],
    });
    assert_eq!(declares(&listing, &[("t.a[1:0]", 2)]), Ok(()));
    assert!(declares(&listing, &[("t.a[1:0]", 1)]).is_err());
    assert!(declares(&listing, &[("t.b", 1)]).is_err());

    let slice = serde_json::json!({
        "format": "vcd", "truncated": false, "start": 0, "end": 15,
        "initial": [{"signal": "t.a[1:0]", "value": "00"}],
        "events": [
            {"at": 0, "signal": "t.a[1:0]", "value": "xx"},
            {"at": 0, "signal": "t.a[1:0]", "value": "00"},
            {"at": 10, "signal": "t.a[1:0]", "value": "01"},
        ],
    });
    let expected = [("t.a[1:0]", 2)];
    let wave = Wave::read(&slice, 15, &expected).unwrap();
    assert_eq!(wave.holds("t.a[1:0]", 0, &"2'b00".into()), Ok(()));
    assert_eq!(wave.holds("t.a[1:0]", 9, &"2'b00".into()), Ok(()));
    assert_eq!(wave.holds("t.a[1:0]", 10, &"2'b01".into()), Ok(()));
    assert!(wave.holds("t.a[1:0]", 10, &"2'b10".into()).is_err());

    // Each of these leaves the slice truncated, malformed, incomplete or at
    // odds with itself.
    for (pointer, broken) in [
        ("/truncated", Value::from(true)),
        ("/truncated", Value::Null),
        ("/format", "fst".into()),
        ("/start", 1.into()),
        ("/start", Value::Null),
        ("/end", 14.into()),
        ("/end", Value::Null),
        ("/initial", Value::Null),
        ("/initial", serde_json::json!([])),
        ("/initial/0/value", Value::Null),
        ("/initial/0/value", "0".into()),
        ("/initial/0/value", "10".into()),
        ("/initial/0/signal", "t.b".into()),
        ("/events", Value::Null),
        ("/events/1/value", "10".into()),
        ("/events/2/at", "10".into()),
        ("/events/2/at", 16.into()),
        ("/events/2/value", "1".into()),
        ("/events/2/signal", "t.b".into()),
    ] {
        let mut slice = slice.clone();
        *slice.pointer_mut(pointer).unwrap() = broken.clone();
        assert!(
            Wave::read(&slice, 15, &expected).is_err(),
            "{pointer}: {broken}"
        );
    }
}
