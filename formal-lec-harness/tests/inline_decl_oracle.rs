//! `formal-lec sva` on module-inline declarations, `default clocking` and
//! `default disable iff`, against two oracles that do not read them:
//!
//! - [`formal_lec::sva`]'s trace evaluator, run over every trace of the
//!   inputs on each property written out by hand with its clock and disable
//!   condition, with the registers computed here;
//! - Yosys as a black-box program, on the netlist with the assertions taken
//!   out and a hand-written observer circuit that raises `fail` in the cycles
//!   in which an attempt fails. Without Yosys (`YOSYS_BIN`, or `yosys` on
//!   `PATH`) that test skips, with a message.

use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{check, Assertion, Options, Report};
use formal_lec::sva::{inline, parse, Trace, Verdict};
use formal_lec_harness::oracle::{Discovery, YosysOracle};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;
use run_dir::RunDir;

const CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const DEPTH: usize = 3;

/// The statements of `leaf`, in terms of what its declarations and defaults
/// make of them, and apart from those.
const ITEMS: &str = "
    sequence both(x, z); x ##0 z; endsequence
    property follows; a |=> y; endproperty
    p0: assert property (follows);
    p1: assert property (both(a, b) |=> y);
    p2: assert property (b |=> y);
    p3: assert property (disable iff (1'b0) follows);
    p4: assert property (@(posedge ck) disable iff (1'b0) a |-> b);
    default clocking @(posedge ck); endclocking
    default disable iff !rst_n;
";

/// Each statement written out, and the observer of its failures: a signal
/// over `a`, `b`, `y`, `rst_n` and the values of the cycle before, which are
/// 0 in cycle 0.
const WRITTEN: [(&str, &str); 5] = [
    (
        "disable iff (!rst_n) a |=> y",
        "past_a & !y & rst_n & past_rst",
    ),
    (
        "disable iff (!rst_n) a ##0 b |=> y",
        "past_a & past_b & !y & rst_n & past_rst",
    ),
    (
        "disable iff (!rst_n) b |=> y",
        "past_b & !y & rst_n & past_rst",
    ),
    ("a |=> y", "past_a & !y"),
    ("a |-> b", "a & !b"),
];

/// What the reset of `u1` is bound to; that of `u0` is always `r0`.
const RESETS: [&str; 2] = ["r1", "1'b0"];

/// The netlist, with `items` in `leaf`.
fn netlist(reset: &str, items: &str) -> String {
    format!(
        "module top (input clk, input r0, input r1, input a0, input a1,
            input b0, input b1, output y0, output y1);
    leaf u0 (.ck(clk), .rst_n(r0), .a(a0), .b(b0), .y(y0));
    leaf u1 (.ck(clk), .rst_n({reset}), .a(a1), .b(b1), .y(y1));
endmodule
module leaf (input ck, input rst_n, input a, input b, output y);
    dfqr r (.D(a), .CP(ck), .CDN(rst_n), .Q(y));
{items}
endmodule
"
    )
}

/// The first failing cycle of each statement of `u0` and then of `u1`.
fn checked(source: &str) -> Vec<Option<usize>> {
    let design = Design::parse(source).expect("the netlist parses");
    let library = Library::parse(CELLS).expect("the library parses");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: Some("top"),
    };
    let items = inline::read(&netlist, &[]).expect("the items read");
    let options = Options {
        depth: DEPTH,
        ..Options::default()
    };
    let report = check(&netlist, &items, &options);
    let Report::Checked { results, .. } = report else {
        panic!("not checked: {report:?}");
    };
    results
        .iter()
        .map(|result| match result {
            Assertion::Violated { cycle, .. } => Some(*cycle),
            Assertion::BoundedPass { depth: DEPTH, .. } => None,
            other => panic!("unexpected verdict: {other:?}"),
        })
        .collect()
}

/// The earliest cycle in which an attempt of `property` fails on a trace of
/// one instance: every `a`, `b` and, unless it is tied low, `rst_n` of every
/// cycle, and either value of the register before the first.
fn evaluated(property: &str, tied_low: bool) -> Option<usize> {
    let items = parse(&format!("assert property (@(posedge ck) {property});")).unwrap();
    let ticks = DEPTH + 1;
    let bits = |word: u32| (0..ticks).map(|t| word >> t & 1 == 1).collect::<Vec<_>>();
    let mut first: Option<usize> = None;
    for word in 0..1u32 << (3 * ticks + 1) {
        let a = bits(word);
        let b = bits(word >> ticks);
        let reset = if tied_low {
            vec![false; ticks]
        } else {
            bits(word >> (2 * ticks))
        };
        // An asynchronous clear holds the register at 0 while `rst_n` is low.
        let mut state = word >> (3 * ticks) & 1 == 1;
        let mut y = Vec::new();
        for t in 0..ticks {
            y.push(reset[t] && state);
            state = reset[t] && a[t];
        }
        let mut trace = Trace::new(ticks);
        for (name, values) in [("a", &a), ("b", &b), ("y", &y), ("rst_n", &reset)] {
            trace.add_bit(name, values).unwrap();
        }
        for verdict in items[0].property.evaluate(&trace).unwrap() {
            if let Verdict::Fails { tick } = verdict {
                first = Some(first.map_or(tick, |found| found.min(tick)));
            }
        }
    }
    first
}

#[test]
fn verdicts_agree_with_the_trace_evaluator_for_each_binding() {
    for reset in RESETS {
        let expected: Vec<_> = [false, reset == "1'b0"]
            .into_iter()
            .flat_map(|tied| {
                WRITTEN
                    .iter()
                    .map(move |(property, _)| evaluated(property, tied))
            })
            .collect();
        assert_eq!(checked(&netlist(reset, ITEMS)), expected, "{reset}");
    }
    // The bindings tell the instances apart, and both outcomes occur.
    let found = checked(&netlist("1'b0", ITEMS));
    assert_ne!(found[..5], found[5..]);
    assert!(found.contains(&None) && found.iter().any(Option::is_some));
}

/// Whether `fail` can be raised within `steps` cycles.
fn violable(program: &Path, dir: &Path, net: &str, observer: &str, steps: usize) -> bool {
    if steps == 0 {
        return false;
    }
    let script = format!(
        "read_liberty cells.lib\nread_verilog net.v\nread_verilog observer.v\n\
         hierarchy -top observer\nproc\nflatten\nasync2sync\n\
         sat -seq {steps} -prove fail 0 observer\n"
    );
    let (status, log) = yosys_run::run(
        program,
        dir,
        &[
            ("cells.lib", CELLS),
            ("net.v", net),
            ("observer.v", observer),
        ],
        &script,
        format_args!("over {steps} cycles"),
    );
    assert!(
        status.success(),
        "Yosys exited with {status}\n{script}{log}"
    );
    if log.contains("SAT proof finished - model found: FAIL!") {
        true
    } else if log.contains("SAT proof finished - no model found: SUCCESS!") {
        false
    } else {
        panic!("no result:\n{script}{log}")
    }
}

#[test]
fn with_yosys_present_verdicts_agree_with_observer_circuits() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = RunDir::default();
    for reset in RESETS {
        let found = checked(&netlist(reset, ITEMS));
        let plain = netlist(reset, "");
        for (index, &first) in found.iter().enumerate() {
            let instance = index / WRITTEN.len();
            let rst = match (instance, reset) {
                (0, _) => "r0",
                (_, tied) => tied,
            };
            let fail = WRITTEN[index % WRITTEN.len()].1;
            let observer = format!(
                "module observer (input clk, input r0, input r1, input a0, input a1,
        input b0, input b1, output fail);
    wire y0, y1;
    top dut (.clk(clk), .r0(r0), .r1(r1), .a0(a0), .a1(a1), .b0(b0), .b1(b1),
        .y0(y0), .y1(y1));
    wire a = a{instance}, b = b{instance}, y = y{instance}, rst_n = {rst};
    reg past_a = 1'b0, past_b = 1'b0, past_rst = 1'b0;
    always @(posedge clk) begin
        past_a <= a;
        past_b <= b;
        past_rst <= rst_n;
    end
    assign fail = {fail};
endmodule
"
            );
            let can = |steps| violable(&program, dir.dir(), &plain, &observer, steps);
            match first {
                None => assert!(!can(DEPTH + 1), "{reset}, result {index}"),
                Some(cycle) => {
                    assert!(!can(cycle), "{reset}, result {index}");
                    assert!(can(cycle + 1), "{reset}, result {index}");
                }
            }
        }
    }
}
