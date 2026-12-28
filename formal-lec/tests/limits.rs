//! `--max-conflicts` and `--timeout`: a run stopped early, at any point,
//! says `unknown` and never claims what it did not finish.
//!
//! The designs are generated here: two adders of different structure, whose
//! equivalence takes the solver some conflicts in every phase.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Netlist};
use formal_lec::limit::{Budget, Limit, Phase, Snapshot};
use formal_lec::seq::{self, induction, Polarity, Reset};
use formal_lec::sva::{
    self,
    bounded::{self, Assertion, Cover},
};

const CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");

/// Which of two structures an adder is built in.
#[derive(Clone, Copy)]
enum Carry {
    Ripple,
    Majority,
}

/// Gates that add the `width` bit nets `a` and `b` into `s`, with `prefix`
/// to keep the names of one adder apart.
fn adder(prefix: &str, carry: Carry, width: usize, a: &str, b: &str, s: &str) -> String {
    let mut v = String::new();
    let p = prefix;
    let _ = writeln!(v, "  wire [{width}:0] {p}c;");
    let _ = writeln!(v, "  XOR2 {p}z (.A({a}[0]), .B({a}[0]), .Y({p}c[0]));");
    for i in 0..width {
        let (x, y) = (format!("{a}[{i}]"), format!("{b}[{i}]"));
        let (c, next) = (format!("{p}c[{i}]"), format!("{p}c[{}]", i + 1));
        let _ = writeln!(v, "  wire {p}h{i}, {p}g{i}, {p}k{i}, {p}l{i}, {p}m{i};");
        match carry {
            Carry::Ripple => {
                let _ = writeln!(v, "  XOR2 {p}x{i} (.A({x}), .B({y}), .Y({p}h{i}));");
                let _ = writeln!(v, "  XOR2 {p}s{i} (.A({p}h{i}), .B({c}), .Y({s}[{i}]));");
                let _ = writeln!(v, "  AND2 {p}a{i} (.A({x}), .B({y}), .Y({p}g{i}));");
                let _ = writeln!(v, "  AND2 {p}b{i} (.A({p}h{i}), .B({c}), .Y({p}k{i}));");
                let _ = writeln!(v, "  OR2 {p}o{i} (.A({p}g{i}), .B({p}k{i}), .Y({next}));");
            }
            Carry::Majority => {
                let _ = writeln!(v, "  XOR2 {p}x{i} (.A({y}), .B({c}), .Y({p}h{i}));");
                let _ = writeln!(v, "  XOR2 {p}s{i} (.A({x}), .B({p}h{i}), .Y({s}[{i}]));");
                let _ = writeln!(v, "  AND2 {p}a{i} (.A({x}), .B({y}), .Y({p}g{i}));");
                let _ = writeln!(v, "  AND2 {p}b{i} (.A({x}), .B({c}), .Y({p}k{i}));");
                let _ = writeln!(v, "  AND2 {p}d{i} (.A({y}), .B({c}), .Y({p}l{i}));");
                let _ = writeln!(v, "  OR2 {p}o{i} (.A({p}g{i}), .B({p}k{i}), .Y({p}m{i}));");
                let _ = writeln!(v, "  OR2 {p}q{i} (.A({p}m{i}), .B({p}l{i}), .Y({next}));");
            }
        }
    }
    v
}

/// A combinational adder.
fn combinational(carry: Carry, width: usize) -> String {
    let top = width - 1;
    format!(
        "module top (input wire [{top}:0] a, input wire [{top}:0] b, output wire [{top}:0] s);\n\
         {}endmodule\n",
        adder("u", carry, width, "a", "b", "s")
    )
}

/// An accumulator that shows the sum it is about to store, beside a sum of
/// two inputs, which takes the solver work from cycle 0 on.
fn accumulator(carry: Carry, width: usize) -> String {
    let top = width - 1;
    let mut v = format!(
        "module top (input wire clk, input wire rst_n, input wire [{top}:0] a,\n\
         input wire [{top}:0] b, output wire [{top}:0] s, output wire [{top}:0] p);\n\
         wire [{top}:0] r;\n{}{}",
        adder("u", carry, width, "a", "r", "s"),
        adder("w", carry, width, "a", "b", "p")
    );
    for i in 0..width {
        let _ = writeln!(
            v,
            "  DFFR reg_{i} (.D(s[{i}]), .CK(clk), .RN(rst_n), .Q(r[{i}]));"
        );
    }
    v.push_str("endmodule\n");
    v
}

/// A registered input added twice over: `same` says the two sums agree.
fn twice(width: usize) -> String {
    let top = width - 1;
    let mut v = format!(
        "module top (input wire clk, input wire rst_n, input wire [{top}:0] a,\n\
         input wire [{top}:0] b, output wire same, output wire low);\n\
         wire [{top}:0] r, s, t, d;\n{}{}",
        adder("u", Carry::Ripple, width, "a", "r", "s"),
        adder("w", Carry::Majority, width, "a", "r", "t")
    );
    let mut any = "d[0]".to_owned();
    for i in 0..width {
        let _ = writeln!(
            v,
            "  DFFR reg_{i} (.D(b[{i}]), .CK(clk), .RN(rst_n), .Q(r[{i}]));"
        );
        let _ = writeln!(v, "  XOR2 e{i} (.A(s[{i}]), .B(t[{i}]), .Y(d[{i}]));");
        if i > 0 {
            let _ = writeln!(
                v,
                "  wire n{i};\n  OR2 f{i} (.A({any}), .B(d[{i}]), .Y(n{i}));"
            );
            any = format!("n{i}");
        }
    }
    let _ = writeln!(
        v,
        "  INV g (.A({any}), .Y(same));\n  BUF h (.A(r[0]), .Y(low));"
    );
    v.push_str("endmodule\n");
    v
}

const PROPERTIES: &str = "\
assume property (@(posedge clk) a[0] || !a[0]);
holds: assert property (@(posedge clk) same);
fails: assert property (@(posedge clk) !low);
implied: assert property (@(posedge clk) a[0] |-> same);
differ: cover property (@(posedge clk) !same);
seen: cover property (@(posedge clk) low && same);
";

const RESET: Reset<'static> = Reset {
    input: "rst_n",
    polarity: Polarity::ActiveLow,
    cycles: 1,
};

fn design(text: &str) -> Design {
    Design::parse(text).unwrap()
}

fn netlist<'a>(design: &'a Design, library: &'a Library) -> Netlist<'a> {
    Netlist {
        design,
        library,
        top: None,
    }
}

/// The limits to stop at, of a run that needs `needed` conflicts: every
/// small one, a spread of the rest, and the last two that stop it.
fn limits(needed: u64) -> BTreeSet<u64> {
    let step = usize::try_from(needed / 120 + 1).unwrap();
    (0..needed.min(30))
        .chain((0..needed).step_by(step))
        .chain([needed.saturating_sub(2), needed.saturating_sub(1)])
        .filter(|&limit| limit < needed)
        .collect()
}

#[test]
fn a_stopped_comparison_is_unknown_in_every_phase() {
    let library = Library::parse(CELLS).unwrap();
    let gold = design(&combinational(Carry::Ripple, 6));
    let gate = design(&combinational(Carry::Majority, 6));
    let (gold, gate) = (netlist(&gold, &library), netlist(&gate, &library));
    let mut phases = Vec::new();
    for sweep in [Some(0), None] {
        let run = |max| {
            let budget = Budget::new(max);
            let options = lec::Options {
                sweep,
                budget: Some(&budget),
                ..lec::Options::default()
            };
            (lec::certify(&gold, &gate, &options), budget.conflicts())
        };
        let (full, needed) = run(None);
        let full = full.expect("the adders agree");
        assert!(needed > 10, "{needed}");
        for limit in limits(needed) {
            let report = run(Some(limit)).0.expect_err("a stopped run has no proof");
            let lec::Report::Unknown {
                total: 0,
                limit: Some(stopped),
                ..
            } = report
            else {
                panic!("at {limit} of {needed}: {report:?}");
            };
            assert_eq!(stopped.hit, Limit::Conflicts);
            assert_eq!(stopped.endpoints, 1);
            assert!(stopped.decided <= 1 && stopped.differing == 0);
            assert_eq!(run(Some(limit)).0.unwrap_err(), report);
            phases.push(stopped.phase);
        }
        assert_eq!(run(Some(needed)).0.unwrap(), full);
    }
    for phase in [Phase::Sweep, Phase::Solve, Phase::Certificate] {
        assert!(phases.contains(&phase), "nothing stopped in {phase:?}");
    }
}

#[test]
fn a_stopped_bounded_check_says_how_far_the_outputs_agree() {
    let library = Library::parse(CELLS).unwrap();
    let gold = design(&accumulator(Carry::Ripple, 4));
    let gate = design(&accumulator(Carry::Majority, 4));
    let (gold, gate) = (netlist(&gold, &library), netlist(&gate, &library));
    let run = |max| {
        let budget = Budget::new(max);
        let options = seq::Options {
            depth: 4,
            reset: Some(RESET),
            budget: Some(&budget),
            ..seq::Options::default()
        };
        (seq::check(&gold, &gate, &options), budget.conflicts())
    };
    let (full, needed) = run(None);
    assert!(matches!(full, seq::Report::BoundedEquivalent { .. }));
    let mut reached = BTreeSet::new();
    let mut last = None;
    for limit in limits(needed) {
        let report = run(Some(limit)).0;
        let seq::Report::Unknown {
            limit: Some(stopped),
            ..
        } = report
        else {
            panic!("at {limit} of {needed}: {report:?}");
        };
        assert!(
            stopped.equivalent_through >= last,
            "more work, no less shown"
        );
        assert!(stopped.equivalent_through < Some(4));
        last = stopped.equivalent_through;
        reached.insert(last);
        assert_eq!(run(Some(limit)).0, report);
    }
    assert!(reached.len() >= 3, "stopped at few depths: {reached:?}");
    assert_eq!(run(Some(needed)).0, full);
}

#[test]
fn a_stopped_induction_is_unknown_in_the_base_the_step_and_the_certificate() {
    let library = Library::parse(CELLS).unwrap();
    let gold = design(&accumulator(Carry::Ripple, 4));
    let gate = design(&accumulator(Carry::Majority, 4));
    let (gold, gate) = (netlist(&gold, &library), netlist(&gate, &library));
    let mut phases = Vec::new();
    for strengthen in [true, false] {
        let run = |max| {
            let budget = Budget::new(max);
            let options = induction::Options {
                reset: Some(RESET),
                max_k: 3,
                strengthen,
                budget: Some(&budget),
                ..induction::Options::default()
            };
            (induction::check(&gold, &gate, &options), budget.conflicts())
        };
        let (full, needed) = run(None);
        assert!(needed > 10, "{needed}");
        for limit in limits(needed) {
            let report = run(Some(limit)).0;
            let induction::Report::Unknown {
                limit: Some(stopped),
                base_cycles,
                k,
                total: 0,
                ..
            } = report
            else {
                panic!("at {limit} of {needed}: {report:?}");
            };
            assert!(k <= 3 && base_cycles <= 4);
            assert_eq!(run(Some(limit)).0, report);
            phases.push(stopped.phase);
        }
        assert_eq!(run(Some(needed)).0, full);
    }
    for phase in [Phase::Base, Phase::Step, Phase::Certificate] {
        assert!(phases.contains(&phase), "nothing stopped in {phase:?}");
    }
}

#[test]
fn a_stopped_property_check_passes_nothing_it_did_not_finish() {
    let library = Library::parse(CELLS).unwrap();
    let design = design(&twice(4));
    let netlist = netlist(&design, &library);
    let items = sva::parse(PROPERTIES).unwrap();
    let run = |max| {
        let budget = Budget::new(max);
        let options = bounded::Options {
            depth: 3,
            reset: Some(RESET),
            budget: Some(&budget),
            ..bounded::Options::default()
        };
        let summary = bounded::check_with_summary(&netlist, &items, &options, false);
        (summary, budget)
    };
    let (full, budget) = run(None);
    let needed = budget.conflicts();
    assert!(needed > 10, "{needed}");
    let bounded::Report::Checked {
        results: all,
        covers: Some(all_covers),
        limit: None,
        ..
    } = &full.report
    else {
        panic!("{:?}", full.report);
    };
    let (mut unjudged, mut kept_violation) = (false, false);
    for limit in limits(needed) {
        let (summary, budget) = run(Some(limit));
        let outcome = summary.outcome();
        let report = summary.report;
        assert_eq!(run(Some(limit)).0.report, report);
        let bounded::Report::Checked {
            violated,
            unknown,
            results,
            covers: Some(covers),
            limit: Some(stopped),
            ..
        } = &report
        else {
            // Only a stop before any item is bound has no results.
            assert!(matches!(
                report,
                bounded::Report::Unknown { limit: Some(_), .. }
            ));
            continue;
        };
        assert!(stopped.checked_through <= Some(3));
        // A result is the one of the whole run, or unknown for the limit.
        for (result, expected) in results.iter().zip(all) {
            match result {
                Assertion::Unknown { limit: Some(_), .. } => unjudged = true,
                _ => assert_eq!(result, expected, "at {limit} of {needed}"),
            }
        }
        for (result, expected) in covers.results.iter().zip(&all_covers.results) {
            match result {
                Cover::Unknown { limit: Some(_), .. } => {}
                _ => assert_eq!(result, expected, "at {limit} of {needed}"),
            }
        }
        let count = |found: fn(&Assertion) -> bool| results.iter().filter(|r| found(r)).count();
        assert_eq!(
            *violated,
            count(|r| matches!(r, Assertion::Violated { .. }))
        );
        assert_eq!(*unknown, count(|r| matches!(r, Assertion::Unknown { .. })));
        kept_violation |= *violated > 0;
        assert_eq!(
            outcome,
            if *violated > 0 {
                bounded::Outcome::Violated
            } else {
                bounded::Outcome::Undecided
            }
        );
        // What a timeout would print at the end of the run agrees.
        let Some(Snapshot::Sva(bounded::Report::Checked { results: left, .. }, _)) =
            budget.latest()
        else {
            panic!("a stopped run leaves a report");
        };
        for (left, result) in left.iter().zip(results) {
            assert!(left == result || matches!(left, Assertion::Unknown { .. }));
        }
    }
    assert!(unjudged && kept_violation);
    assert_eq!(run(Some(needed)).0.report, full.report);
}

/// A directory of the designs, removed on drop.
struct Files(PathBuf);

impl Files {
    fn new(name: &str) -> Self {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("limits-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        let files = Self(path);
        files.write("cells.lib", CELLS);
        files.write("gold.v", &accumulator(Carry::Ripple, 4));
        files.write("gate.v", &accumulator(Carry::Majority, 4));
        files.write("comb_gold.v", &combinational(Carry::Ripple, 6));
        files.write("comb_gate.v", &combinational(Carry::Majority, 6));
        files.write("twice.v", &twice(4));
        files.write("twice.sva", PROPERTIES);
        files
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    /// The exit code and standard output of the program, run here.
    fn run(&self, command: &str, extra: &[&str]) -> (i32, String) {
        let arguments = match command {
            "comb" => {
                "comb --gold comb_gold.v --gate comb_gate.v --gold-lib cells.lib \
                       --gate-lib cells.lib --drat proof.drat --dimacs proof.cnf"
            }
            "seq" => {
                "seq --gold gold.v --gate gate.v --gold-lib cells.lib --gate-lib cells.lib \
                      --depth 4 --reset rst_n --reset-polarity active-low"
            }
            "induction" => {
                "seq --gold gold.v --gate gate.v --gold-lib cells.lib \
                            --gate-lib cells.lib --induction 3 --reset rst_n \
                            --reset-polarity active-low --drat proof.drat --dimacs proof.cnf"
            }
            "sva" => {
                "sva --netlist twice.v --lib cells.lib --properties twice.sva --depth 3 \
                      --reset rst_n --reset-polarity active-low"
            }
            other => panic!("{other}"),
        };
        let output = Command::new(env!("CARGO_BIN_EXE_formal-lec"))
            .current_dir(&self.0)
            .args(arguments.split_whitespace())
            .args(extra)
            .output()
            .unwrap();
        (
            output.status.code().unwrap(),
            String::from_utf8(output.stdout).unwrap(),
        )
    }

    fn certificates(&self) -> usize {
        fs::read_dir(&self.0)
            .unwrap()
            .filter(|entry| {
                let name = entry.as_ref().unwrap().file_name();
                name.to_string_lossy().starts_with("proof")
            })
            .count()
    }
}

impl Drop for Files {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const COMMANDS: [&str; 4] = ["comb", "seq", "induction", "sva"];

#[test]
fn the_program_stops_at_a_limit_with_complete_json_and_no_certificate() {
    let files = Files::new("conflicts");
    for command in COMMANDS {
        for (flag, value, hit) in [
            ("--max-conflicts", "0", "\"hit\":\"conflicts\""),
            ("--timeout", "0", "\"hit\":\"timeout\""),
        ] {
            let (code, json) = files.run(command, &[flag, value]);
            assert_eq!(code, 2, "{command} {flag}: {json}");
            let value: serde_json::Value = serde_json::from_str(&json).unwrap();
            assert!(json.contains(hit), "{command} {flag}: {json}");
            assert!(value.get("certificate").is_none(), "{json}");
            let expected = if command == "sva" && flag == "--max-conflicts" {
                "checked"
            } else {
                "unknown"
            };
            assert_eq!(value["verdict"], expected, "{command} {flag}: {json}");
            assert_eq!(files.certificates(), 0);
            if flag == "--max-conflicts" {
                assert_eq!(files.run(command, &[flag, "0"]), (code, json));
            }
        }
    }
}

#[test]
fn limits_that_are_not_reached_change_nothing() {
    let files = Files::new("unchanged");
    for command in COMMANDS {
        let plain = files.run(command, &[]);
        assert!(!plain.1.contains("\"limit\""), "{}", plain.1);
        for extra in [
            &["--max-conflicts", "1000000"][..],
            &["--timeout", "600"],
            &["--timeout", "600.5", "--max-conflicts", "1000000"],
        ] {
            assert_eq!(files.run(command, extra), plain, "{command} {extra:?}");
        }
    }
    for bad in [
        &["--max-conflicts", "many"][..],
        &["--timeout", "soon"],
        &["--timeout", "inf"],
    ] {
        assert_eq!(files.run("comb", bad).0, 3, "{bad:?}");
    }
}

/// A file that nothing writes holds the program in its read.
#[cfg(unix)]
#[test]
fn a_timeout_stops_a_run_that_is_not_solving() {
    let files = Files::new("read");
    for name in ["comb_gold.v", "gold.v", "twice.v"] {
        fs::remove_file(files.0.join(name)).unwrap();
        let made = Command::new("mkfifo")
            .arg(files.0.join(name))
            .status()
            .unwrap();
        assert!(made.success());
    }
    for command in COMMANDS {
        let start = Instant::now();
        let (code, json) = files.run(command, &["--timeout", "0.2"]);
        assert!(start.elapsed() < Duration::from_secs(60));
        assert_eq!(code, 2, "{command}: {json}");
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        assert_eq!(value["verdict"], "unknown", "{json}");
        assert_eq!(value["limit"]["hit"], "timeout", "{json}");
    }
    assert_eq!(files.certificates(), 0);
}

/// Two multipliers that take the factors in either order: far more work
/// than the time given.
fn commuted_products(width: usize) -> String {
    let top = width - 1;
    let mut v = format!(
        "module top (input wire clk, input wire [{top}:0] a, input wire [{top}:0] b,\n\
         output wire same, output wire no);\n"
    );
    for (side, x, y) in [("p", "a", "b"), ("q", "b", "a")] {
        let _ = writeln!(
            v,
            "  wire zero{side};\n  XOR2 z{side} (.A(a[0]), .B(a[0]), .Y(zero{side}));"
        );
        let _ = writeln!(v, "  wire [{top}:0] {side}0;");
        for i in 0..width {
            let _ = writeln!(
                v,
                "  AND2 {side}i{i} (.A({x}[{i}]), .B({y}[0]), .Y({side}0[{i}]));"
            );
        }
        for row in 1..width {
            let _ = writeln!(
                v,
                "  wire [{top}:0] {side}{row}, {side}m{row}, {side}u{row};"
            );
            for i in 0..width {
                let _ = writeln!(
                    v,
                    "  AND2 {side}a{row}_{i} (.A({x}[{i}]), .B({y}[{row}]), .Y({side}m{row}[{i}]));"
                );
                // The running sum, shifted down by the bit it has settled.
                let above = if i < top {
                    format!("{side}{}[{}]", row - 1, i + 1)
                } else {
                    format!("zero{side}")
                };
                let _ = writeln!(
                    v,
                    "  BUF {side}s{row}_{i} (.A({above}), .Y({side}u{row}[{i}]));"
                );
            }
            v.push_str(&adder(
                &format!("{side}r{row}_"),
                Carry::Ripple,
                width,
                &format!("{side}u{row}"),
                &format!("{side}m{row}"),
                &format!("{side}{row}"),
            ));
        }
    }
    let mut any = "zerop".to_owned();
    for row in 0..width {
        let _ = writeln!(v, "  wire d{row}, n{row};");
        let _ = writeln!(
            v,
            "  XOR2 e{row} (.A(p{row}[0]), .B(q{row}[0]), .Y(d{row}));"
        );
        let _ = writeln!(v, "  OR2 f{row} (.A({any}), .B(d{row}), .Y(n{row}));");
        any = format!("n{row}");
    }
    let _ = writeln!(
        v,
        "  INV g (.A({any}), .Y(same));\n  BUF h (.A(zerop), .Y(no));"
    );
    v.push_str("endmodule\n");
    v
}

#[test]
fn a_violation_found_before_the_time_runs_out_stands() {
    let files = Files::new("violation");
    files.write("twice.v", &commuted_products(16));
    files.write(
        "twice.sva",
        "fails: assert property (@(posedge clk) no);\n\
         hard: assert property (@(posedge clk) same);\n",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_formal-lec"))
        .current_dir(&files.0)
        .args("sva --netlist twice.v --lib cells.lib --properties twice.sva".split(' '))
        .args(["--depth", "0", "--timeout", "5"])
        .output()
        .unwrap();
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(1), "{json}");
    let value: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(value["violated"], 1, "{json}");
    assert_eq!(value["results"][0]["verdict"], "violated", "{json}");
    assert_eq!(value["results"][1]["verdict"], "unknown", "{json}");
    assert_eq!(value["results"][1]["limit"]["hit"], "timeout", "{json}");
}
