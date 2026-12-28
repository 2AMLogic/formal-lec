//! The bounded check of properties against Yosys as a black-box program,
//! through hand-written observer circuits.
//!
//! Each case names a netlist, a property and an observer module written for
//! it: a module that instantiates the netlist and raises `fail` in exactly
//! the cycles in which an attempt of the property fails, built from plain
//! registers with the first-cycle rule of the trace evaluator. With a Yosys
//! executable (`YOSYS_BIN`, or `yosys` on `PATH`), the observer is checked
//! with `async2sync` and `sat -seq`:
//!
//! - a bounded pass: no trace of `depth + 1` cycles raises `fail`;
//! - a violation at cycle `n`: no trace of `n` cycles does, and one of
//!   `n + 1` does.
//!
//! The reset port is held at its level in the first cycle. A register the
//! reset does not set is left free, as the checker leaves it.
//!
//! The proof by `k`-induction, `formal_lec::sva::induction`, is compared
//! the same way with `sat -tempinduct -seq 1 -maxsteps 40`: a proof of the
//! checker is a proof of Yosys, a violation is a failed base case whose
//! first cycle `sat -seq` confirms, and a case where only one tool finishes
//! is listed. An assumption is an observer output of its own that turns
//! `fail` off from its first failure on, for the trace is excluded from
//! that cycle on.
//!
//! Without Yosys the test skips, with a message.

use std::fs;
use std::path::Path;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::{Polarity, Reset};
use formal_lec::sva::bounded::{check, Assertion, Options, Report};
use formal_lec::sva::induction;
use formal_lec::sva::parse;
use formal_lec_harness::oracle::{
    parse_induction_outcome, parse_version, Discovery, InductionOutcome, YosysOracle,
};

mod support;
#[path = "support/yosys_run.rs"]
mod yosys_run;
use support::StubDir;

const CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const COUNTER: &str = include_str!("../../formal-lec/fixtures/lec/counter_gate.v");
const PIPE: &str = include_str!("../../formal-lec/fixtures/lec/safety_pipe.v");
const PAIR: &str = include_str!("../../formal-lec/fixtures/lec/safety_pair.v");
const HOLD: &str = include_str!("../../formal-lec/fixtures/lec/hold_gate.v");
const REQUEST: &str = include_str!("../../formal-lec/fixtures/lec/request_gate.v");
const ISLAND: &str = include_str!("../../formal-lec/fixtures/lec/island_gate.v");

/// One case: a netlist, a property, and an observer that raises `fail`
/// where an attempt of the property fails.
struct Case {
    /// The netlist under test, with every net the property reads a port.
    netlist: String,
    /// The module `observer`.
    observer: &'static str,
    /// The property, as the checker reads it.
    property: &'static str,
    /// Whether `rst_n` is low in the first cycle.
    reset: bool,
    /// The depth the checker is run to.
    depth: usize,
}

/// The pipe with its first register as a port, so that an observer can
/// read it.
fn pipe_with_r0() -> String {
    PIPE.replace(
        "    output wire q\n",
        "    output wire q,\n    output wire r0\n",
    )
    .replace("    wire r0;\n", "")
}

fn cases() -> Vec<Case> {
    let case =
        |netlist: String, observer: &'static str, property: &'static str, reset, depth| Case {
            netlist,
            observer,
            property,
            reset,
            depth,
        };
    let pipe = pipe_with_r0();
    vec![
        // en |-> !wrap
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = en & wrap;
endmodule",
            "en |-> !wrap",
            true,
            20,
        ),
        // en & count == 4'd15 |=> count == 4'd0
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg a = 1'b0;
    always @(posedge clk) a <= en & count == 4'd15;
    assign fail = a & count != 4'd0;
endmodule",
            "en & count == 4'd15 |=> count == 4'd0",
            true,
            20,
        ),
        // count == 4'd15 |=> count == 4'd0
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg a = 1'b0;
    always @(posedge clk) a <= count == 4'd15;
    assign fail = a & count != 4'd0;
endmodule",
            "count == 4'd15 |=> count == 4'd0",
            true,
            20,
        ),
        // count == 4'd3 |-> ##2 count == 4'd5
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg seen = 1'b0;
    reg two_ago = 1'b0;
    always @(posedge clk) begin
        seen <= count == 4'd3;
        two_ago <= seen;
    end
    assign fail = two_ago & count != 4'd5;
endmodule",
            "count == 4'd3 |-> ##2 count == 4'd5",
            true,
            10,
        ),
        // $rose(en) |-> 1'b0: unknown to 1 in the first cycle is a rise.
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg past = 1'b0;
    reg first = 1'b1;
    always @(posedge clk) begin
        past <= en;
        first <= 1'b0;
    end
    wire rose = (en & !past) | (first & en);
    assign fail = rose;
endmodule",
            "$rose(en) |-> 1'b0",
            true,
            4,
        ),
        // $fell(en) |=> 1'b0: unknown to 0 in the first cycle is a fall.
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg past = 1'b0;
    reg first = 1'b1;
    reg due = 1'b0;
    always @(posedge clk) begin
        past <= en;
        first <= 1'b0;
    end
    wire fell = (!en & past) | (first & !en);
    always @(posedge clk) due <= fell;
    assign fail = due;
endmodule",
            "$fell(en) |=> 1'b0",
            true,
            4,
        ),
        // r0 |=> q
        case(
            pipe.clone(),
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg a = 1'b0;
    always @(posedge clk) a <= r0;
    assign fail = a & !q;
endmodule",
            "r0 |=> q",
            true,
            8,
        ),
        // r0 |-> q
        case(
            pipe.clone(),
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    assign fail = r0 & !q;
endmodule",
            "r0 |-> q",
            true,
            8,
        ),
        // $past(d) |-> r0: unknown in the first cycle, so vacuous there.
        case(
            pipe.clone(),
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg a = 1'b0;
    always @(posedge clk) a <= d;
    assign fail = a & !r0;
endmodule",
            "$past(d) |-> r0",
            true,
            8,
        ),
        // d ##1 d |=> r0
        case(
            pipe,
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg a = 1'b0, b = 1'b0;
    always @(posedge clk) begin
        a <= d;
        b <= a;
    end
    assign fail = a & b & !r0;
endmodule",
            "d ##1 d |=> r0",
            true,
            8,
        ),
        // !en |=> count == $past(count)
        case(
            PAIR.to_owned(),
            "module observer (input clk, input en, input keep, output fail);
    wire [1:0] count;
    pair dut (.clk(clk), .en(en), .keep(keep), .count(count));
    reg a = 1'b0;
    reg [1:0] c = 2'b00;
    always @(posedge clk) begin
        a <= !en;
        c <= count;
    end
    assign fail = a & count != c;
endmodule",
            "!en |=> count == $past(count)",
            false,
            6,
        ),
        // en |=> count == $past(count)
        case(
            PAIR.to_owned(),
            "module observer (input clk, input en, input keep, output fail);
    wire [1:0] count;
    pair dut (.clk(clk), .en(en), .keep(keep), .count(count));
    reg a = 1'b0;
    reg [1:0] c = 2'b00;
    always @(posedge clk) begin
        a <= en;
        c <= count;
    end
    assign fail = a & count != c;
endmodule",
            "en |=> count == $past(count)",
            false,
            6,
        ),
        // count == 2'b11 ##1 count == 2'b00 |-> 1'b0
        case(
            PAIR.to_owned(),
            "module observer (input clk, input en, input keep, output fail);
    wire [1:0] count;
    pair dut (.clk(clk), .en(en), .keep(keep), .count(count));
    reg a = 1'b0;
    always @(posedge clk) a <= count == 2'b11;
    assign fail = a & count == 2'b00;
endmodule",
            "count == 2'b11 ##1 count == 2'b00 |-> 1'b0",
            false,
            6,
        ),
    ]
}

fn checker(case: &Case) -> Assertion {
    let design = Design::parse(&case.netlist).expect("the netlist parses");
    let library = Library::parse(CELLS).expect("the library parses");
    let items = parse(&format!(
        "assert property (@(posedge clk) {});",
        case.property
    ))
    .expect("the property parses");
    let report = check(
        &Netlist {
            design: &design,
            library: &library,
            top: None,
        },
        &items,
        &Options {
            depth: case.depth,
            reset: case.reset.then_some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        },
    );
    let Report::Checked {
        mut results,
        total: 1,
        ..
    } = report
    else {
        panic!(
            "expected one checked assertion for `{}`: {report:?}",
            case.property
        )
    };
    results.pop().unwrap()
}

/// Each observer case expects either a failure cycle or a pass through its depth.
fn first_failure(case: &Case, result: &Assertion) -> Option<usize> {
    match result {
        Assertion::Violated { cycle, .. } => Some(*cycle),
        Assertion::BoundedPass { depth, .. } => {
            assert_eq!(*depth, case.depth, "{}", case.property);
            None
        }
        Assertion::ContradictoryAssumptions { .. } | Assertion::Unknown { .. } => {
            panic!("unexpected verdict for `{}`: {result:?}", case.property);
        }
    }
}

/// Whether an attempt of the property can fail within `steps` cycles, as
/// the observer says it.
fn violable(program: &Path, dir: &Path, case: &Case, steps: usize) -> bool {
    violable_observer(
        program,
        dir,
        &case.netlist,
        case.observer,
        case.reset,
        steps,
        case.property,
    )
}

/// Whether `fail` can be 1 within `steps` cycles of the observer of a
/// property, with the reset port held in the first cycle when `reset`.
fn violable_observer(
    program: &Path,
    dir: &Path,
    netlist: &str,
    observer: &str,
    reset: bool,
    steps: usize,
    property: &str,
) -> bool {
    // No cycle, no failure.
    if steps == 0 {
        return false;
    }
    let mut script = format!(
        "read_liberty cells.lib\n\
         read_verilog net.v\n\
         read_verilog observer.v\n\
         hierarchy -top observer\n\
         proc\n\
         flatten\n\
         async2sync\n\
         sat -seq {steps}"
    );
    if reset {
        script.push_str(" -set-at 1 rst_n 0");
    }
    script.push_str(" -prove fail 0 observer\n");
    let (status, log) = yosys_run::run(
        program,
        dir,
        &[
            ("cells.lib", CELLS),
            ("net.v", netlist),
            ("observer.v", observer),
        ],
        &script,
        format_args!("{property} over {steps} cycles"),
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
fn with_yosys_present_property_verdicts_agree_with_hand_written_observers() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = StubDir::new("observers");
    for (number, case) in cases().iter().enumerate() {
        let report = checker(case);
        let context = format!("case {number}, `{}`: {report:?}", case.property);
        match first_failure(case, &report) {
            None => {
                assert!(
                    !violable(&program, dir.dir(), case, case.depth + 1),
                    "{context}"
                );
            }
            Some(cycle) => {
                assert!(!violable(&program, dir.dir(), case, cycle), "{context}");
                assert!(violable(&program, dir.dir(), case, cycle + 1), "{context}");
            }
        }
    }
}

#[test]
fn the_cases_reach_every_verdict_at_the_hand_computed_cycle() {
    // The oracle test above has these fixed targets.
    let verdicts: Vec<Option<usize>> = cases()
        .iter()
        .map(|case| first_failure(case, &checker(case)))
        .collect();
    assert_eq!(
        verdicts,
        [
            Some(16),
            None,
            Some(17),
            Some(6),
            Some(0),
            Some(1),
            None,
            Some(2),
            Some(1),
            Some(2),
            None,
            Some(1),
            Some(1)
        ]
    );
}

#[test]
#[should_panic(expected = "unexpected verdict for `absent_net`: Unknown")]
fn an_unbindable_property_cannot_count_as_an_observer_pass() {
    let case = Case {
        property: "absent_net",
        ..cases().remove(1)
    };
    first_failure(&case, &checker(&case));
}

#[test]
fn with_yosys_present_an_observer_without_the_first_cycle_rule_disagrees() {
    // The same `$fell(en) |=> 1'b0` on the counter, with an observer that
    // takes no fall from the unknown value of the first cycle: its first
    // failure is in cycle 2, after `en` has first been 1 and then 0. The
    // checker, like the evaluator, names cycle 1: `en` low in cycle 0 is
    // a fall from the unknown value.
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = StubDir::new("naive");
    let Case {
        netlist,
        property,
        reset,
        depth,
        ..
    } = cases().remove(5);
    let naive = Case {
        netlist,
        property,
        reset,
        depth,
        observer: "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg past = 1'b0;
    reg due = 1'b0;
    always @(posedge clk) past <= en;
    wire fell = !en & past;
    always @(posedge clk) due <= fell;
    assign fail = due;
endmodule",
    };
    let report = checker(&naive);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 1,
                property: 0,
                label: None,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    assert!(!violable(&program, dir.dir(), &naive, 2));
    assert!(violable(&program, dir.dir(), &naive, 3));
}

#[cfg(unix)]
#[test]
#[should_panic(
    expected = "-prove fail 0 observer\nSAT proof finished - no model found: SUCCESS!\n\u{fffd}late error after SAT result"
)]
fn a_failed_yosys_exit_rejects_the_result_and_reports_the_log() {
    let dir = StubDir::new("failed-yosys");
    let program = dir.shell(
        "yosys",
        r"echo 'SAT proof finished - no model found: SUCCESS!'
printf '\377late error after SAT result\n' >&2
exit 1",
    );
    violable(&program, dir.dir(), &cases()[0], 1);
}

#[test]
fn an_existing_oracle_directory_keeps_its_contents() {
    let dir = StubDir::new("collision");
    let marker = dir.dir().join("existing-file");
    fs::write(&marker, "keep").unwrap();
    assert!(std::panic::catch_unwind(|| StubDir::new("collision")).is_err());
    assert_eq!(fs::read_to_string(marker).unwrap(), "keep");
}

/// One proof case: a netlist, the property file as the checker reads it,
/// the assertion of it the observer judges, and the observer: a module that
/// instantiates the netlist and raises `fail` in exactly the cycles in
/// which an attempt of that assertion fails on a trace that meets the
/// assumptions of the file so far.
struct Proof {
    netlist: String,
    /// The property file.
    source: &'static str,
    /// The index of the assertion in the file.
    assertion: usize,
    /// The module `observer`.
    observer: String,
    /// Whether `rst_n` is low in the first cycle.
    reset: bool,
    /// The limit of `k`.
    max_k: usize,
}

/// What the checker and Yosys each conclude on a proof case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Answer {
    /// Proved, by the checker at the given `k`.
    Proved(usize),
    /// Violated from reset, first in the given cycle.
    Violated(usize),
    /// Not proved at the limit.
    Unproved,
}

/// Which tools reach an answer on a proof case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Finish {
    /// Both, and the same answer.
    Both,
    /// The checker proves a case Yosys gives up on at its limit.
    CheckerAlone,
}

const HOLD_SOURCE: &str = "assert property (@(posedge clk) count != 2'b11);\n";
const REQUEST_SOURCE: &str = "assert property (@(posedge clk) req |-> ##3 !req);\n";
const ASSUMED_SOURCE: &str = "assume property (@(posedge clk) req |-> ##3 !req);
held: assert property (@(posedge clk) req |-> ##3 !req);
soon: assert property (@(posedge clk) req |-> ##1 !req);
chained: assert property (@(posedge clk) req ##1 req |-> ##2 !req);
";

/// The observer of an assertion under the assumption of the request file:
/// `pipe` holds `req` one, two and three ticks back, and is 0 before the
/// first tick, when no attempt has started. `stuck` is set from the first
/// cycle in which the assumption fails, and turns `fail` off from the next
/// cycle on; the cycle of that failure is excluded too.
fn assumed_observer(assertion_fails: &str) -> String {
    format!(
        "module observer (input clk, input req, output fail);
    wire c;
    request dut (.clk(clk), .req(req), .c(c));
    reg [3:0] pipe = 4'b0000;
    always @(posedge clk) pipe <= {{pipe[2:0], req}};
    wire assertion_fails = {assertion_fails};
    wire assumption_fails = pipe[2] & req;
    reg stuck = 1'b0;
    always @(posedge clk) stuck <= stuck | assumption_fails;
    assign fail = assertion_fails & ~stuck & ~assumption_fails;
endmodule"
    )
}

fn proofs() -> Vec<(Proof, Answer, Finish)> {
    let proof = |netlist: String, source, assertion, observer: &str, reset, max_k| Proof {
        netlist,
        source,
        assertion,
        observer: observer.to_owned(),
        reset,
        max_k,
    };
    vec![
        // count != 2'b11: proved at k = 2, since nothing reaches 2.
        (
            proof(
                HOLD.to_owned(),
                HOLD_SOURCE,
                0,
                "module observer (input clk, input rst_n, output fail);
    wire [1:0] count;
    hold dut (.clk(clk), .rst_n(rst_n), .count(count));
    assign fail = count == 2'b11;
endmodule",
                true,
                16,
            ),
            Answer::Proved(2),
            Finish::Both,
        ),
        // count != 2'b11 on the island: proved at k = 3 by distinct states.
        // Plain induction cannot rule the island out; Yosys proves it by
        // its own method at another length.
        (
            proof(
                ISLAND.to_owned(),
                HOLD_SOURCE,
                0,
                "module observer (input clk, input rst_n, input go, output fail);
    wire [1:0] count;
    island dut (.clk(clk), .rst_n(rst_n), .go(go), .count(count));
    assign fail = count == 2'b11;
endmodule",
                true,
                16,
            ),
            Answer::Proved(3),
            Finish::Both,
        ),
        // req |-> ##3 !req on the constant register: violated in cycle 3,
        // by the attempt that starts in 0, whatever the limit.
        (
            proof(
                REQUEST.to_owned(),
                REQUEST_SOURCE,
                0,
                "module observer (input clk, input req, output fail);
    wire c;
    request dut (.clk(clk), .req(req), .c(c));
    reg [3:0] pipe = 4'b0000;
    always @(posedge clk) pipe <= {pipe[2:0], req};
    assign fail = pipe[2] & req;
endmodule",
                false,
                8,
            ),
            Answer::Violated(3),
            Finish::Both,
        ),
        // The same property as an assumption proves the assertion, and the
        // chained one, whose failures are all failures of the assumption.
        (
            proof(
                REQUEST.to_owned(),
                ASSUMED_SOURCE,
                1,
                &assumed_observer("pipe[2] & req"),
                false,
                8,
            ),
            Answer::Proved(1),
            Finish::Both,
        ),
        (
            proof(
                REQUEST.to_owned(),
                ASSUMED_SOURCE,
                3,
                &assumed_observer("pipe[2] & pipe[1] & req"),
                false,
                8,
            ),
            Answer::Proved(1),
            Finish::Both,
        ),
        // req |-> ##1 !req under the assumption: violated in cycle 1, where
        // the assumption has not failed.
        (
            proof(
                REQUEST.to_owned(),
                ASSUMED_SOURCE,
                2,
                &assumed_observer("pipe[0] & req"),
                false,
                8,
            ),
            Answer::Violated(1),
            Finish::Both,
        ),
        // count != 4'd15 on the counter: violated in cycle 16.
        (
            proof(
                COUNTER.to_owned(),
                "assert property (@(posedge clk) count != 4'd15);\n",
                0,
                "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = count == 4'd15;
endmodule",
                true,
                16,
            ),
            Answer::Violated(16),
            Finish::Both,
        ),
        // $past(r0) |-> q == $past(r0) on the pipe: proved at k = 1 with a
        // history of one cycle.
        (
            proof(
                pipe_with_r0(),
                "assert property (@(posedge clk) $past(r0) |-> q == $past(r0));\n",
                0,
                "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg past = 1'b0;
    always @(posedge clk) past <= r0;
    assign fail = past & (q != past);
endmodule",
                true,
                8,
            ),
            Answer::Proved(1),
            Finish::Both,
        ),
    ]
}

/// The checker's answer on one assertion of a proof case.
fn proof_checker(proof: &Proof) -> Answer {
    let design = Design::parse(&proof.netlist).expect("the netlist parses");
    let library = Library::parse(CELLS).expect("the library parses");
    let items = parse(proof.source).expect("the properties parse");
    let report = induction::check(
        &Netlist {
            design: &design,
            library: &library,
            top: None,
        },
        &items,
        &induction::Options {
            reset: proof.reset.then_some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            max_k: proof.max_k,
            ..induction::Options::default()
        },
    );
    let induction::Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    let property = |result: &induction::Assertion| match result {
        induction::Assertion::Unknown { property, .. }
        | induction::Assertion::ContradictoryAssumptions { property, .. }
        | induction::Assertion::Proved { property, .. }
        | induction::Assertion::Violated { property, .. } => *property,
    };
    let result = results
        .iter()
        .find(|result| property(result) == proof.assertion)
        .unwrap_or_else(|| panic!("no result for property {}: {report:?}", proof.assertion));
    match result {
        induction::Assertion::Proved { k, .. } => Answer::Proved(*k),
        induction::Assertion::Violated { cycle, .. } => Answer::Violated(*cycle),
        induction::Assertion::Unknown { .. } => Answer::Unproved,
        other => panic!("{other:?}"),
    }
}

/// The oracle's answer on a proof case: its induction outcome, with the
/// version line of its log, and for a failed base case the first cycle
/// `fail` can be 1 in.
fn yosys(program: &Path, dir: &Path, proof: &Proof) -> (Answer, Option<String>) {
    let mut script = String::from(
        "read_liberty cells.lib\n\
         read_verilog net.v\n\
         read_verilog observer.v\n\
         hierarchy -top observer\n\
         proc\n\
         flatten\n\
         async2sync\n\
         sat -tempinduct -seq 1 -maxsteps 40",
    );
    if proof.reset {
        script.push_str(" -set-at 1 rst_n 0");
    }
    script.push_str(" -prove fail 0 observer\n");
    let (_, log) = yosys_run::run(
        program,
        dir,
        &[
            ("cells.lib", CELLS),
            ("net.v", &proof.netlist),
            ("observer.v", &proof.observer),
        ],
        &script,
        format_args!("property {} of the proof cases", proof.assertion),
    );
    let outcome = parse_induction_outcome(&log)
        .unwrap_or_else(|| panic!("no induction result in the log:\n{log}"));
    let answer = match outcome {
        InductionOutcome::Proved => Answer::Proved(0),
        InductionOutcome::BaseCaseFailed => {
            // The first cycle `fail` can be 1 in: none before it, one in it.
            let mut steps = 1;
            while !violable_observer(
                program,
                dir,
                &proof.netlist,
                &proof.observer,
                proof.reset,
                steps,
                "the failed base case",
            ) {
                steps += 1;
                assert!(steps <= 64, "no failure within 64 cycles:\n{log}");
            }
            Answer::Violated(steps - 1)
        }
        InductionOutcome::Unfinished => Answer::Unproved,
    };
    (answer, parse_version(&log))
}

#[test]
fn with_yosys_present_property_proofs_agree_with_hand_written_observers() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = StubDir::new("proofs");
    let mut version = None;
    let mut alone = Vec::new();
    for (number, (proof, expected, finish)) in proofs().into_iter().enumerate() {
        let ours = proof_checker(&proof);
        assert_eq!(
            ours, expected,
            "case {number}: property {}",
            proof.assertion
        );
        let (oracle, seen) = yosys(&program, dir.dir(), &proof);
        version = seen.or(version);
        eprintln!("case {number}: {ours:?} / {oracle:?}");
        let agrees = match (&ours, &oracle) {
            (Answer::Proved(_), Answer::Proved(_)) => true,
            (Answer::Violated(a), Answer::Violated(b)) => a == b,
            (Answer::Unproved, Answer::Unproved) => true,
            _ => false,
        };
        let finish_seen = if agrees {
            Finish::Both
        } else {
            alone.push((number, ours, oracle));
            Finish::CheckerAlone
        };
        assert_eq!(
            finish_seen, finish,
            "case {number}: the checker says {ours:?} and Yosys {oracle:?}"
        );
    }
    // The cases where only one tool finishes, listed.
    assert_eq!(alone, []);
    let version = version.expect("a version line in a log");
    eprintln!("Yosys version: {version}");
    assert!(version.starts_with("Yosys "), "{version}");
}

#[test]
fn the_proof_cases_reach_every_verdict_at_the_hand_computed_depth() {
    // The oracle test above has these fixed targets.
    let answers: Vec<Answer> = proofs()
        .into_iter()
        .map(|(proof, _, _)| proof_checker(&proof))
        .collect();
    assert_eq!(
        answers,
        [
            Answer::Proved(2),
            Answer::Proved(3),
            Answer::Violated(3),
            Answer::Proved(1),
            Answer::Proved(1),
            Answer::Violated(1),
            Answer::Violated(16),
            Answer::Proved(1),
        ]
    );
}

#[test]
fn the_property_file_of_the_assumed_cases_has_the_proved_and_the_violated_assertion() {
    // The whole file, as the checker reports it: the assumption proves the
    // two assertions it covers and leaves the third its violation.
    let design = Design::parse(REQUEST).unwrap();
    let library = Library::parse(CELLS).unwrap();
    let items = parse(ASSUMED_SOURCE).unwrap();
    let report = induction::check(
        &Netlist {
            design: &design,
            library: &library,
            top: None,
        },
        &items,
        &induction::Options {
            max_k: 8,
            ..induction::Options::default()
        },
    );
    let induction::Report::Checked {
        total,
        violated,
        unknown,
        results,
        ..
    } = report
    else {
        panic!("{report:?}")
    };
    assert_eq!((total, violated, unknown), (3, 1, 0));
    assert!(matches!(
        &results[..],
        [
            induction::Assertion::Proved {
                property: 1,
                k: 1,
                base_cycles: 4,
                ..
            },
            induction::Assertion::Violated {
                property: 2,
                cycle: 1,
                start: 0,
                ..
            },
            induction::Assertion::Proved {
                property: 3,
                k: 1,
                base_cycles: 4,
                ..
            },
        ]
    ));
}
