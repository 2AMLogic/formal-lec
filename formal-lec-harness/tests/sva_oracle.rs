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
//! A cover is compared the same way, its observer raising `fail` in the
//! cycles in which an attempt succeeds.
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
use formal_lec::sva::bounded::{check, Assertion, Cover, Options, Report};
use formal_lec::sva::induction;
use formal_lec::sva::{inline, parse};
use formal_lec_harness::oracle::{
    parse_induction_outcome, parse_version, Discovery, InductionOutcome, YosysOracle,
};

mod support;
#[path = "support/yosys_run.rs"]
mod yosys_run;
use support::StubDir;

const CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");
const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const COUNTER: &str = include_str!("../../formal-lec/fixtures/lec/counter_gate.v");
const PIPE: &str = include_str!("../../formal-lec/fixtures/lec/safety_pipe.v");
const PAIR: &str = include_str!("../../formal-lec/fixtures/lec/safety_pair.v");
const FSM: &str = include_str!("../../formal-lec/fixtures/lec/fsm_onehot.v");
const HOLD: &str = include_str!("../../formal-lec/fixtures/lec/hold_gate.v");
const REQUEST: &str = include_str!("../../formal-lec/fixtures/lec/request_gate.v");
const ISLAND: &str = include_str!("../../formal-lec/fixtures/lec/island_gate.v");
/// A hierarchy with its assertions written in the leaf module it
/// instantiates four times.
const INLINE_LEAF: &str = include_str!("../../formal-lec/fixtures/lec/inline_leaf.v");

/// One case: a netlist, a property, and an observer that raises `fail`
/// where an attempt of the property fails.
struct Case {
    /// The netlist under test, with every net the property reads a port.
    netlist: String,
    /// The library of its cells.
    cells: &'static str,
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

/// The one-hot controller with its state as a port, in the gold cells.
fn fsm_with_state() -> String {
    FSM.replace(
        "    output wire done\n",
        "    output wire done,\n    output wire [2:0] state\n",
    )
    .replace("    wire [2:0] state;\n", "")
}

fn cases() -> Vec<Case> {
    let case =
        |netlist: String, observer: &'static str, property: &'static str, reset, depth| Case {
            netlist,
            cells: CELLS,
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
            pipe.clone(),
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
        // $stable(count): unknown before the first cycle, so the count has
        // changed in cycle 0 whatever it is.
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg first = 1'b1;
    reg [3:0] c = 4'b0000;
    always @(posedge clk) begin
        first <= 1'b0;
        c <= count;
    end
    assign fail = first | count != c;
endmodule",
            "$stable(count)",
            true,
            4,
        ),
        // en |=> $stable(count): the clear holds the count in cycle 1, and
        // `en` in cycle 1 makes it change in cycle 2.
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg a = 1'b0;
    reg [3:0] c = 4'b0000;
    always @(posedge clk) begin
        a <= en;
        c <= count;
    end
    assign fail = a & count != c;
endmodule",
            "en |=> $stable(count)",
            true,
            4,
        ),
        // !en |=> $stable(count): a count that is not enabled holds.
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
            "!en |=> $stable(count)",
            false,
            6,
        ),
        // $onehot0(state) on the controller whose state is at most one hot.
        Case {
            netlist: fsm_with_state(),
            cells: GOLD_CELLS,
            observer: "module observer (input clk, input rst_n, input go, input step, output fail);
    wire [2:0] state;
    fsm dut (.clk(clk), .rst_n(rst_n), .go(go), .step(step), .busy(), .done(), .state(state));
    assign fail = (state[0] & state[1]) | (state[1] & state[2]) | (state[0] & state[2]);
endmodule",
            property: "$onehot0(state)",
            reset: true,
            depth: 12,
        },
        // $onehot(state): the reset state is all zeros, with no bit set.
        Case {
            netlist: fsm_with_state(),
            cells: GOLD_CELLS,
            observer: "module observer (input clk, input rst_n, input go, input step, output fail);
    wire [2:0] state;
    fsm dut (.clk(clk), .rst_n(rst_n), .go(go), .step(step), .busy(), .done(), .state(state));
    assign fail = state != 3'b001 && state != 3'b010 && state != 3'b100;
endmodule",
            property: "$onehot(state)",
            reset: true,
            depth: 12,
        },
        // disable iff (!rst_n) d[*2] |=> r0: d held for two cycles out of
        // reset, r0 one cycle after, the attempt disabled from its start
        // through its decision.
        case(
            pipe.clone(),
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg past = 1'b0;
    reg due = 1'b0;
    reg held_1 = 1'b0;
    reg held_2 = 1'b0;
    always @(posedge clk) begin
        past <= d;
        due <= past & d;
        held_1 <= rst_n;
        held_2 <= held_1;
    end
    assign fail = due & !r0 & rst_n & held_1 & held_2;
endmodule",
            "disable iff (!rst_n) d[*2] |=> r0",
            true,
            8,
        ),
        // d[*2] |-> q: q is two cycles behind d, so it is still the free or
        // reset register when d has been held for two cycles.
        case(
            pipe,
            "module observer (input clk, input rst_n, input d, output fail);
    wire q, r0;
    pipe dut (.clk(clk), .rst_n(rst_n), .d(d), .q(q), .r0(r0));
    reg past = 1'b0;
    always @(posedge clk) past <= d;
    assign fail = past & d & !q;
endmodule",
            "d[*2] |-> q",
            true,
            8,
        ),
        // en[*3] |-> count == 4'd3: three enabled cycles have counted two
        // by the third, the reset holding the first at zero.
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg one = 1'b0;
    reg two = 1'b0;
    always @(posedge clk) begin
        one <= en;
        two <= one;
    end
    assign fail = en & one & two & count != 4'd3;
endmodule",
            "en[*3] |-> count == 4'd3",
            true,
            8,
        ),
        // rst_n |-> count < 3'd5
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = rst_n & !(count < 3'd5);
endmodule",
            "rst_n |-> count < 3'd5",
            true,
            10,
        ),
        // rst_n |-> count <= 4'd5
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = rst_n & !(count <= 4'd5);
endmodule",
            "rst_n |-> count <= 4'd5",
            true,
            10,
        ),
        // rst_n && count > 2'd2 |-> count >= 8'd4
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = rst_n & count > 2'd2 & !(count >= 8'd4);
endmodule",
            "rst_n && count > 2'd2 |-> count >= 8'd4",
            true,
            8,
        ),
        // rst_n |-> ~count[1:0] >= 4'd14
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = rst_n & !(~count[1:0] >= 4'd14);
endmodule",
            "rst_n |-> ~count[1:0] >= 4'd14",
            true,
            8,
        ),
        // rst_n |-> ~(en & count[1:0]) != 4'he
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = rst_n & !(~(en & count[1:0]) != 4'he);
endmodule",
            "rst_n |-> ~(en & count[1:0]) != 4'he",
            true,
            8,
        ),
        // ~en == 4'd0
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = !(~en == 4'd0);
endmodule",
            "~en == 4'd0",
            true,
            8,
        ),
        // ~(!en) == 4'd0
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = !(~(!en) == 4'd0);
endmodule",
            "~(!en) == 4'd0",
            true,
            8,
        ),
        // rst_n |-> $countones(count) <= 2'd2
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    wire signed [31:0] ones = $signed({31'b0, count[0]}) + $signed({31'b0, count[1]})
        + $signed({31'b0, count[2]}) + $signed({31'b0, count[3]});
    assign fail = rst_n & !(ones <= 2'd2);
endmodule",
            "rst_n |-> $countones(count) <= 2'd2",
            true,
            10,
        ),
        // ~$countones(count) < $countones(count)
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    wire signed [31:0] ones = $signed({31'b0, count[0]}) + $signed({31'b0, count[1]})
        + $signed({31'b0, count[2]}) + $signed({31'b0, count[3]});
    assign fail = !(~ones < ones);
endmodule",
            "~$countones(count) < $countones(count)",
            true,
            8,
        ),
        // ~$countones(count) > 4'd0
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    wire signed [31:0] ones = $signed({31'b0, count[0]}) + $signed({31'b0, count[1]})
        + $signed({31'b0, count[2]}) + $signed({31'b0, count[3]});
    assign fail = !(~ones > 4'd0);
endmodule",
            "~$countones(count) > 4'd0",
            true,
            8,
        ),
        // rst_n |-> ~$countones(count) >= $countones(count)
        case(
            COUNTER.to_owned(),
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    wire signed [31:0] ones = $signed({31'b0, count[0]}) + $signed({31'b0, count[1]})
        + $signed({31'b0, count[2]}) + $signed({31'b0, count[3]});
    assign fail = rst_n & !(~ones >= ones);
endmodule",
            "rst_n |-> ~$countones(count) >= $countones(count)",
            true,
            8,
        ),
    ]
}

fn checker(case: &Case) -> Assertion {
    let design = Design::parse(&case.netlist).expect("the netlist parses");
    let library = Library::parse(case.cells).expect("the library parses");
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
        case.cells,
        &case.netlist,
        case.observer,
        case.reset,
        steps,
        case.property,
    )
}

/// Whether `fail` can be 1 within `steps` cycles of the observer of a
/// property, with the reset port held in the first cycle when `reset`.
#[allow(clippy::too_many_arguments)]
fn violable_observer(
    program: &Path,
    dir: &Path,
    cells: &str,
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
    let log = yosys_run::run(
        program,
        dir,
        &[
            ("cells.lib", cells),
            ("net.v", netlist),
            ("observer.v", observer),
        ],
        &script,
        format_args!("{property} over {steps} cycles"),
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
            Some(1),
            // $stable(count) fails in cycle 0 by the first-cycle rule; with
            // `en` it fails first in cycle 2, as the clear holds the count
            // in cycle 1. The state is at most one hot from the reset state
            // of all zeros, and exactly one hot in no cycle of the reset.
            Some(0),
            Some(2),
            None,
            None,
            Some(0),
            None,
            Some(1),
            Some(2),
            // Out of reset the count is 0 in cycle 1 and one more each
            // enabled cycle: 5 in cycle 6, 6 in cycle 7, 3 in cycle 4.
            Some(6),
            Some(7),
            Some(4),
            // `~count[1:0]` in four bits is below 14 from a count of 2.
            Some(3),
            // `~(en & count[1:0])` is 4'he at a count of 1.
            Some(2),
            // In four bits `~en` is never 0, and neither is `~(!en)`.
            Some(0),
            Some(0),
            // Three bits of the count are first set at 7.
            Some(8),
            // Signed, `~n < n` always holds, and `~n >= n` never does; as an
            // unsigned number `~n` is large.
            None,
            None,
            Some(1),
        ]
    );
}

/// Covers of the gate counter, each with an observer that raises `fail`
/// where an attempt succeeds, and the cycle of the first success.
fn cover_cases() -> Vec<(Case, usize)> {
    let case = |observer, property, depth| Case {
        netlist: COUNTER.to_owned(),
        cells: CELLS,
        observer,
        property,
        reset: true,
        depth,
    };
    vec![
        (
            case(
                "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    assign fail = count == 4'd5;
endmodule",
                "count == 4'd5",
                10,
            ),
            6,
        ),
        // The request, then the count one or two cycles later.
        (
            case(
                "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg one = 1'b0;
    reg two = 1'b0;
    always @(posedge clk) begin
        one <= count == 4'd3;
        two <= one;
    end
    assign fail = (one | two) & count == 4'd5;
endmodule",
                "count == 4'd3 ##[1:2] count == 4'd5",
                10,
            ),
            6,
        ),
        // A success of the implication needs its antecedent: the consequent
        // alone, or a vacuous attempt, raises nothing.
        (
            case(
                "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    reg due = 1'b0;
    always @(posedge clk) due <= count == 4'd2 & !en;
    assign fail = due & count == 4'd2;
endmodule",
                "count == 4'd2 && !en |=> count == 4'd2",
                10,
            ),
            4,
        ),
    ]
}

#[test]
fn the_cover_cases_hit_at_the_hand_computed_cycle_and_agree_with_yosys() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping the comparison: {reason}");
            None
        }
    };
    let dir = StubDir::new("cover-observers");
    for (mut case, expected) in cover_cases() {
        let library = Library::parse(case.cells).expect("the library parses");
        let design = Design::parse(&case.netlist).expect("the netlist parses");
        let items = parse(&format!(
            "cover property (@(posedge clk) {});",
            case.property
        ))
        .expect("the property parses");
        // At the hit, and at a depth one cycle short of it.
        for depth in [case.depth, expected - 1] {
            case.depth = depth;
            let report = check(
                &Netlist {
                    design: &design,
                    library: &library,
                    top: None,
                },
                &items,
                &Options {
                    depth,
                    reset: Some(Reset {
                        input: "rst_n",
                        polarity: Polarity::ActiveLow,
                        cycles: 1,
                    }),
                    ..Options::default()
                },
            );
            let Report::Checked {
                covers: Some(covers),
                ..
            } = &report
            else {
                panic!("expected a cover: {report:?}")
            };
            let found = match &covers.results[0] {
                Cover::Reached { cycle, .. } => Some(*cycle),
                Cover::NotReached { .. } => None,
                other => panic!("undecided: {other:?}"),
            };
            assert_eq!(found, (depth >= expected).then_some(expected), "{report:?}");
            if let Some(program) = &program {
                match found {
                    Some(cycle) => {
                        assert!(!violable(program, dir.dir(), &case, cycle), "{report:?}");
                        assert!(violable(program, dir.dir(), &case, cycle + 1), "{report:?}");
                    }
                    None => assert!(
                        !violable(program, dir.dir(), &case, depth + 1),
                        "{report:?}"
                    ),
                }
            }
        }
    }
}

/// The `leaf` module of the hierarchy as Yosys can read it: without the
/// assertions, which its Verilog reader refuses.
fn leaf_for_yosys() -> String {
    let start = INLINE_LEAF
        .find("module leaf (")
        .expect("the fixture holds the leaf module");
    INLINE_LEAF[start..]
        .lines()
        .filter(|line| !line.contains("property"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn a_child_modules_assertion_agrees_with_an_observer_of_its_module() {
    // The request `b && a == 2'b11 |=> y` is written in the leaf. The
    // checker reads it in the hierarchy, under the top module, and binds
    // `a` and `b` of `u0` to the inputs `x` and `b0` the instance joins
    // them to. The observer instantiates the same leaf with free inputs
    // and the same statement in plain registers, so Yosys judges the one
    // assertion of the one module: the two agree when the binding through
    // the instance is right.
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping the comparison: {reason}");
            return;
        }
    };
    let dir = StubDir::new("inline-observers");
    let observer =
        "module observer (input clk, input rst_n, input a1, input a0, input b, output fail);
    wire y;
    leaf dut (.ck(clk), .rst_n(rst_n), .a({a1, a0}), .b(b), .y(y));
    reg due = 1'b0;
    always @(posedge clk) due <= b & a1 & a0;
    assign fail = due & !y;
endmodule";
    let case = Case {
        netlist: leaf_for_yosys(),
        cells: CELLS,
        observer,
        property: "b && a == 2'b11 |=> y",
        reset: true,
        depth: 0,
    };
    let library = Library::parse(CELLS).expect("the library parses");
    let design = Design::parse(INLINE_LEAF).expect("the netlist parses");
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = inline::read(&netlist, &[]).expect("the inline assertions read");
    for depth in [0usize, 1, 6] {
        let report = check(
            &netlist,
            &items,
            &Options {
                depth,
                reset: Some(Reset {
                    input: "rst_n",
                    polarity: Polarity::ActiveLow,
                    cycles: 1,
                }),
                ..Options::default()
            },
        );
        let Report::Checked { results, .. } = &report else {
            panic!("{report:?}")
        };
        // The third assertion of the check: the second of `u0`.
        let found = match &results[2] {
            Assertion::Violated {
                cycle,
                property: 2,
                start: 0,
                ..
            } => Some(*cycle),
            Assertion::BoundedPass { property: 2, .. } => None,
            other => panic!("unexpected verdict: {other:?}"),
        };
        assert_eq!(found, (depth >= 1).then_some(1), "{report:?}");
        match found {
            Some(cycle) => {
                assert!(!violable(&program, dir.dir(), &case, cycle), "{report:?}");
                assert!(
                    violable(&program, dir.dir(), &case, cycle + 1),
                    "{report:?}"
                );
            }
            None => assert!(
                !violable(&program, dir.dir(), &case, depth + 1),
                "{report:?}"
            ),
        }
    }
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
        cells,
        property,
        reset,
        depth,
        ..
    } = cases().remove(5);
    let naive = Case {
        netlist,
        cells,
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

/// One case of the zero-lower-bound, goto and non-consecutive repetitions
/// on the gate counter.
struct Repeated {
    /// The properties, the judged one last.
    source: &'static str,
    /// The declarations and logic of the observer after the counter. It
    /// raises `fail` where the judged attempt fails, or succeeds for a
    /// cover, and no assumption has failed yet.
    logic: &'static str,
    /// The first such cycle within the depth.
    expected: Option<usize>,
}

/// `en ##1 !en[*0:2] ##1 en` ends where `en` was last high one to three
/// cycles before. `en[->n]` and `en[=n]` from some start have ended by a
/// cycle when `en` has been high `n` times from cycle 0.
const REPEATED: &[Repeated] = &[
    Repeated {
        source: "assert property (@(posedge clk) en[->3] |-> count != 4'd2);",
        logic: "reg [1:0] seen = 2'd0;
    always @(posedge clk) if (en && seen != 2'd2) seen <= seen + 2'd1;
    assign fail = en & seen == 2'd2 & count == 4'd2;",
        expected: Some(3),
    },
    Repeated {
        source: "assert property (@(posedge clk) en[=2] |=> count != 4'd3);",
        logic: "reg [1:0] seen = 2'd0;
    always @(posedge clk) if (en && seen != 2'd2) seen <= seen + 2'd1;
    reg due = 1'b0;
    always @(posedge clk) due <= seen == 2'd2 | (seen == 2'd1 & en);
    assign fail = due & count == 4'd3;",
        expected: Some(4),
    },
    // The empty match of a `|=>` antecedent obliges every cycle, and that of
    // a `|->` antecedent nothing.
    Repeated {
        source: "assert property (@(posedge clk) en[*0:2] |=> en);",
        logic: "assign fail = !en;",
        expected: Some(0),
    },
    Repeated {
        source: "assert property (@(posedge clk) en[*0:2] |-> en);",
        logic: "assign fail = 1'b0;",
        expected: None,
    },
    Repeated {
        source: "assert property (@(posedge clk) en ##1 !en[*0:2] ##1 en |-> count != 4'd3);",
        logic: "reg one = 1'b0, two = 1'b0, three = 1'b0;
    reg low1 = 1'b0, low2 = 1'b0;
    always @(posedge clk) begin
        one <= en;
        two <= one;
        three <= two;
        low1 <= !en;
        low2 <= low1;
    end
    assign fail = en & (one | (low1 & two) | (low1 & low2 & three)) & count == 4'd3;",
        expected: Some(4),
    },
    // After `en`, the cycle after the first without it has it again.
    Repeated {
        source: "assert property (@(posedge clk) en |-> !en[->1] ##1 en);",
        logic: "reg waiting = 1'b0;
    reg due = 1'b0;
    wire active = en | waiting;
    always @(posedge clk) begin
        waiting <= active & en;
        due <= active & !en;
    end
    assign fail = due & !en;",
        expected: Some(2),
    },
    // At most one `en` in all: the count reaches 1 and never 2.
    Repeated {
        source: "assume property (@(posedge clk) en[->2] |-> 1'b0);
            assert property (@(posedge clk) count != 4'd2);",
        logic: "reg seen = 1'b0, broken = 1'b0;
    wire breaks = broken | (seen & en);
    always @(posedge clk) begin
        seen <= seen | en;
        broken <= breaks;
    end
    assign fail = !breaks & count == 4'd2;",
        expected: None,
    },
    Repeated {
        source: "assume property (@(posedge clk) en[=1] |=> !en);
            assert property (@(posedge clk) count != 4'd1);",
        logic: "reg seen = 1'b0, broken = 1'b0;
    wire breaks = broken | (seen & en);
    always @(posedge clk) begin
        seen <= seen | en;
        broken <= breaks;
    end
    assign fail = !breaks & count == 4'd1;",
        expected: Some(2),
    },
    // The empty match makes this assumption forbid `en` altogether.
    Repeated {
        source: "assume property (@(posedge clk) en[*0:1] |=> !en);
            assert property (@(posedge clk) count == 4'd0);",
        logic: "reg broken = 1'b0;
    wire breaks = broken | en;
    always @(posedge clk) broken <= breaks;
    assign fail = !breaks & count != 4'd0;",
        expected: None,
    },
    Repeated {
        source: "cover property (@(posedge clk) en[->3] ##1 !en);",
        logic: "reg [1:0] seen = 2'd0;
    reg last = 1'b0;
    always @(posedge clk) begin
        if (en && seen != 2'd3) seen <= seen + 2'd1;
        last <= en;
    end
    assign fail = last & seen == 2'd3 & !en;",
        expected: Some(3),
    },
    // The attempt is decided at the third `en` from its start, with the
    // count at 2 in each cycle after the second.
    Repeated {
        source: "cover property (@(posedge clk) en[=2] |-> ##1 count == 4'd2);",
        logic: "assign fail = en & count == 4'd2;",
        expected: Some(3),
    },
    // The count is 1 where the attempt starts, by the empty match, and `en`
    // is low there, or the count would have to stay 1 through `en`.
    Repeated {
        source: "cover property (@(posedge clk) en[*0:2] |=> count == 4'd1);",
        logic: "assign fail = !en & count == 4'd1;",
        expected: Some(2),
    },
];

/// Compares each case with its observer, which `name` keeps apart from
/// those of other tests.
fn counter_observers_agree(name: &str, cases: &[Repeated]) {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping the comparison: {reason}");
            None
        }
    };
    let dir = StubDir::new(name);
    let library = Library::parse(CELLS).expect("the library parses");
    let design = Design::parse(COUNTER).expect("the netlist parses");
    for repeated in cases {
        let depth = 8;
        let report = check(
            &Netlist {
                design: &design,
                library: &library,
                top: None,
            },
            &parse(repeated.source).expect("the properties parse"),
            &Options {
                depth,
                reset: Some(Reset {
                    input: "rst_n",
                    polarity: Polarity::ActiveLow,
                    cycles: 1,
                }),
                ..Options::default()
            },
        );
        let Report::Checked {
            results, covers, ..
        } = &report
        else {
            panic!("expected results: {report:?}")
        };
        let found = match (results.first(), covers) {
            (Some(Assertion::Violated { cycle, .. }), None) => Some(*cycle),
            (Some(Assertion::BoundedPass { .. }), None) => None,
            (None, Some(covers)) => match &covers.results[0] {
                Cover::Reached { cycle, .. } => Some(*cycle),
                other => panic!("not reached: {other:?}"),
            },
            _ => panic!("unexpected results: {report:?}"),
        };
        assert_eq!(found, repeated.expected, "{}: {report:?}", repeated.source);
        let Some(program) = &program else {
            continue;
        };
        let observer = format!(
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    {}
endmodule",
            repeated.logic
        );
        let case = Case {
            netlist: COUNTER.to_owned(),
            cells: CELLS,
            observer: observer.leak(),
            property: repeated.source,
            reset: true,
            depth,
        };
        match found {
            Some(cycle) => {
                assert!(
                    !violable(program, dir.dir(), &case, cycle),
                    "{}",
                    repeated.source
                );
                assert!(
                    violable(program, dir.dir(), &case, cycle + 1),
                    "{}",
                    repeated.source
                );
            }
            None => assert!(
                !violable(program, dir.dir(), &case, depth + 1),
                "{}",
                repeated.source
            ),
        }
    }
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
    let log = yosys_run::run(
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
                CELLS,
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

#[cfg(unix)]
#[test]
#[should_panic(expected = "Yosys exited with exit status: 23")]
fn a_failed_yosys_exit_rejects_an_induction_verdict() {
    let dir = StubDir::new("failed-induction");
    let program = dir.shell(
        "yosys",
        "echo 'Executing SAT pass'
echo 'Induction step proven: SUCCESS!'
echo 'late error after induction result' >&2
exit 23",
    );
    yosys(&program, dir.dir(), &proofs()[0].0);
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

#[test]
fn zero_goto_and_non_consecutive_repetitions_agree_with_yosys() {
    counter_observers_agree("repetition-observers", REPEATED);
}

/// `##[m:$]` and `[*m:$]` with their relatives, each against a hand-written
/// observer of the same meaning.
const OPEN: &[Repeated] = &[
    // An acknowledgement that has not arrived is no failure.
    Repeated {
        source: "assert property (@(posedge clk) en |-> ##[1:$] count == 4'd0);",
        logic: "assign fail = 1'b0;",
        expected: None,
    },
    // `count != 4'd2` at the start and at the tick after it.
    Repeated {
        source: "assert property (@(posedge clk) en |-> (count != 4'd2)[*2:$]);",
        logic: "reg last = 1'b0;
    always @(posedge clk) last <= en;
    assign fail = (en | last) & count == 4'd2;",
        expected: Some(3),
    },
    // Every end of an open antecedent: any tick without `en` after one with.
    Repeated {
        source: "assert property (@(posedge clk) en ##[1:$] !en |-> count != 4'd2);",
        logic: "reg seen = 1'b0;
    always @(posedge clk) if (en) seen <= 1'b1;
    assign fail = seen & !en & count == 4'd2;",
        expected: Some(3),
    },
    // `first_match` keeps the first tick without `en` alone, so the start of
    // the attempt that reaches it may as well be the tick before.
    Repeated {
        source: "assert property (@(posedge clk)
            first_match(en ##[+] !en) |-> ##1 count != 4'd2);",
        logic: "reg last = 1'b0, due = 1'b0;
    always @(posedge clk) begin
        last <= en;
        due <= last & !en;
    end
    assign fail = due & count == 4'd2;",
        expected: Some(4),
    },
    Repeated {
        source: "assert property (@(posedge clk) en[->1:$] |-> count != 4'd2);",
        logic: "assign fail = en & count == 4'd2;",
        expected: Some(3),
    },
    // Two or more `en`, and every tick after the second.
    Repeated {
        source: "assert property (@(posedge clk) en[=2:$] |-> count != 4'd3);",
        logic: "reg [1:0] seen = 2'd0;
    always @(posedge clk) if (en && seen != 2'd2) seen <= seen + 2'd1;
    assign fail = (seen == 2'd2 | (seen == 2'd1 & en)) & count == 4'd3;",
        expected: Some(4),
    },
    // A pending assumption removes no trace.
    Repeated {
        source: "assume property (@(posedge clk) en |-> ##[1:$] !en);
            assert property (@(posedge clk) count != 4'd3);",
        logic: "assign fail = count == 4'd3;",
        expected: Some(4),
    },
    Repeated {
        source: "cover property (@(posedge clk) en[*2:$] ##1 !en);",
        logic: "reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin
        one <= en;
        two <= one & en;
    end
    assign fail = two & !en;",
        expected: Some(2),
    },
];

#[test]
fn open_delays_and_repetitions_agree_with_yosys() {
    counter_observers_agree("open-range-observers", OPEN);
}

/// Yosys reads no clocked concurrent assertion itself, so the comparisons
/// above are with observers written by hand. A version that accepted one of
/// these would make a direct comparison possible.
#[test]
fn with_yosys_present_its_reader_refuses_the_concurrent_open_range_forms() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping the comparison: {reason}");
            return;
        }
    };
    let dir = StubDir::new("open-range-syntax");
    for body in ["a |-> ##[1:$] b", "a |-> b[*2:$]"] {
        let source = format!(
            "module m (input clk, input a, input b);
    assert property (@(posedge clk) {body});
endmodule"
        );
        let file = dir.dir().join("concurrent.sv");
        std::fs::write(&file, source).expect("the source is written");
        let status = std::process::Command::new(&program)
            .args(["-q", "-p", "read_verilog -sv -formal concurrent.sv"])
            .current_dir(dir.dir())
            .output()
            .expect("Yosys runs");
        assert!(!status.status.success(), "{body} is accepted now");
    }
}

/// A composed property of the gate counter (IEEE Std 1800-2017, 16.9.5 to
/// 16.9.10 and 16.12), the observer logic that raises `fail` where an attempt
/// of it fails, and the first such cycle.
struct Composed {
    property: &'static str,
    logic: &'static str,
    expected: Option<usize>,
}

const COMPOSED: &[Composed] = &[
    // `not` of a sequence fails where the sequence first matches.
    Composed {
        property: "not (en ##1 en ##1 count == 4'd3)",
        logic: "reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= en; two <= one; end
    assign fail = two & one & count == 4'd3;",
        expected: Some(4),
    },
    // `and`: the second operand may still match a cycle after the first.
    // `rst_n` is free after the first cycle, and clears the count in cycle 4.
    Composed {
        property: "count == 4'd2 && en |-> (##1 count == 4'd3) and (##[1:2] count == 4'd4)",
        logic: "wire start = count == 4'd2 & en;
    reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= start; two <= one & count != 4'd4; end
    assign fail = one & count != 4'd3 | two & count != 4'd4;",
        expected: Some(4),
    },
    Composed {
        property:
            "count == 4'd2 && en |-> (##1 count == 4'd3 || !rst_n) and (##[0:2] count == 4'd2)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & count != 4'd3 & rst_n;",
        expected: None,
    },
    // `intersect`: only the common length can match.
    Composed {
        property: "count == 4'd1 && en |-> (##[1:2] en) intersect (##2 count == 4'd3)",
        logic: "wire start = count == 4'd1 & en;
    reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= start; two <= one; end
    assign fail = two & !(en & count == 4'd3);",
        expected: Some(4),
    },
    // With no common length that can still match, it fails at once.
    Composed {
        property: "count == 4'd1 |-> (en ##1 en) intersect (##[0:1] count == 4'd2 ##1 1'b1)",
        logic: "assign fail = count == 4'd1;",
        expected: Some(2),
    },
    Composed {
        property: "count == 4'd2 && en |-> (##1 count == 4'd3 || !rst_n) intersect (en ##1 1'b1)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & count != 4'd3 & rst_n;",
        expected: None,
    },
    // `or`: either operand.
    Composed {
        property: "en |-> (##1 count == 4'd1) or (##2 count == 4'd1)",
        logic: "reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= en; two <= one & count != 4'd1; end
    assign fail = two & count != 4'd1;",
        expected: Some(2),
    },
    Composed {
        property: "count == 4'd2 |-> (##1 count == 4'd2) or (##1 count == 4'd3 || !rst_n)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2;
    assign fail = one & count != 4'd2 & count != 4'd3 & rst_n;",
        expected: None,
    },
    // `or` in an antecedent: each match is an obligation.
    Composed {
        property: "(en ##1 en) or (!en ##1 !en) |=> count != 4'd2",
        logic: "reg one = 1'b0, seen = 1'b0, due = 1'b0;
    always @(posedge clk) begin
        one <= en;
        seen <= 1'b1;
        due <= seen & (one & en | !one & !en);
    end
    assign fail = due & count == 4'd2;",
        expected: Some(3),
    },
    // `not` of an implication: a vacuous attempt is true, so it fails.
    Composed {
        property: "not (count == 4'd2 |=> count == 4'd2)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2;
    assign fail = count != 4'd2 | one & count == 4'd2;",
        expected: Some(0),
    },
    Composed {
        property: "count == 4'd2 && en |-> not (##1 count == 4'd3)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & count == 4'd3;",
        expected: Some(4),
    },
    // Property `and` fails with either implication, `or` with both.
    Composed {
        property: "(en |=> count != 4'd0) and (count == 4'd3 |-> !en)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= en;
    assign fail = one & count == 4'd0 | count == 4'd3 & en;",
        expected: Some(1),
    },
    Composed {
        property: "(en |=> count == 4'd1) or (count == 4'd0 |-> !en)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd0 & en;
    assign fail = one & count != 4'd1;",
        expected: Some(1),
    },
    // `throughout`: `en` has to stay through the match.
    Composed {
        property: "count == 4'd2 && en |-> en throughout (##1 count == 4'd3 || !rst_n)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & !(en & (count == 4'd3 | !rst_n));",
        expected: Some(4),
    },
    Composed {
        property: "count == 4'd2 && en |-> (count == 4'd2 || count == 4'd3 || !rst_n) throughout (##1 1'b1)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & !(count == 4'd2 | count == 4'd3 | !rst_n);",
        expected: None,
    },
    // `within`: somewhere in three cycles; a reset in the second defeats it.
    Composed {
        property: "count == 4'd2 && en |-> (count == 4'd3) within (##2 1'b1)",
        logic: "reg one = 1'b0, two = 1'b0, seen = 1'b0;
    always @(posedge clk) begin
        one <= count == 4'd2 & en;
        two <= one;
        seen <= count == 4'd3;
    end
    assign fail = two & !(seen | count == 4'd3);",
        expected: Some(5),
    },
    Composed {
        property: "count == 4'd2 && en |-> (count == 4'd3 || !rst_n) within (##2 1'b1)",
        logic: "reg one = 1'b0, two = 1'b0, seen = 1'b0;
    always @(posedge clk) begin
        one <= count == 4'd2 & en;
        two <= one;
        seen <= count == 4'd3 | !rst_n;
    end
    assign fail = two & !(seen | count == 4'd3 | !rst_n);",
        expected: None,
    },
    // `first_match` drops the obligation of the later end, which the range
    // alone keeps and fails.
    Composed {
        property: "first_match(count == 4'd2 && en ##[1:2] en) |-> count != 4'd4",
        logic: "reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= count == 4'd2 & en; two <= one & !en; end
    assign fail = (one | two) & en & count == 4'd4;",
        expected: None,
    },
    Composed {
        property: "count == 4'd2 && en ##[1:2] en |-> count != 4'd4",
        logic: "reg one = 1'b0, two = 1'b0;
    always @(posedge clk) begin one <= count == 4'd2 & en; two <= one; end
    assign fail = (one | two) & en & count == 4'd4;",
        expected: Some(5),
    },
    // `if` with and without `else`.
    Composed {
        property: "if (en) ##1 count != 4'd0 || !$past(rst_n) || !rst_n else ##1 count == $past(count) || !$past(rst_n) || !rst_n",
        logic: "reg seen = 1'b0, taken = 1'b0, live = 1'b0;
    reg [3:0] before = 4'd0;
    always @(posedge clk) begin seen <= 1'b1; taken <= en; before <= count; live <= rst_n; end
    assign fail = seen & live & rst_n & (taken ? count == 4'd0 : count != before);",
        expected: None,
    },
    Composed {
        property: "if (en) count != 4'd2 else count != 4'd1",
        logic: "assign fail = en ? count == 4'd2 : count == 4'd1;",
        expected: Some(2),
    },
    Composed {
        property: "if (count == 4'd3) en",
        logic: "assign fail = count == 4'd3 & !en;",
        expected: Some(4),
    },
    // `implies` and `iff`.
    Composed {
        property: "(count == 4'd2 && en) implies (##1 count == 4'd3 || !rst_n)",
        logic: "reg one = 1'b0;
    always @(posedge clk) one <= count == 4'd2 & en;
    assign fail = one & count != 4'd3 & rst_n;",
        expected: None,
    },
    Composed {
        property: "count == 4'd2 implies en",
        logic: "assign fail = count == 4'd2 & !en;",
        expected: Some(3),
    },
    Composed {
        property: "(count == 4'd2 && en) iff (en && count == 4'd2)",
        logic: "assign fail = 1'b0;",
        expected: None,
    },
    Composed {
        property: "(count == 4'd0) iff (##1 count == 4'd1)",
        logic: "reg seen = 1'b0, zero = 1'b0;
    always @(posedge clk) begin seen <= 1'b1; zero <= count == 4'd0; end
    assign fail = seen & (zero != (count == 4'd1));",
        expected: Some(1),
    },
    // Followed-by: some match has to have a true consequent, a cycle later
    // after `#=#`.
    Composed {
        property: "1'b1 ##[0:1] 1'b1 #-# count != 4'd15",
        logic: "reg before = 1'b0;
    always @(posedge clk) before <= count == 4'd15;
    assign fail = before & count == 4'd15;",
        expected: None,
    },
    Composed {
        property: "1'b1 #=# count != 4'd2",
        logic: "reg seen = 1'b0;
    always @(posedge clk) seen <= 1'b1;
    assign fail = seen & count == 4'd2;",
        expected: Some(3),
    },
    Composed {
        property: "1'b1 #-# count != 4'd2",
        logic: "assign fail = count == 4'd2;",
        expected: Some(3),
    },
    // Without a match a followed-by fails, where an implication is vacuous.
    Composed {
        property: "count == 4'd0 #-# 1'b1",
        logic: "assign fail = count != 4'd0;",
        expected: Some(2),
    },
];

#[test]
fn composed_properties_agree_with_yosys() {
    let program = match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle.program().to_path_buf()),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping the comparison: {reason}");
            None
        }
    };
    let dir = StubDir::new("composed-observers");
    for composed in COMPOSED {
        let observer = format!(
            "module observer (input clk, input rst_n, input en, output fail);
    wire [3:0] count;
    wire wrap;
    counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count), .wrap(wrap));
    {}
endmodule",
            composed.logic
        );
        let case = Case {
            netlist: COUNTER.to_owned(),
            cells: CELLS,
            observer: observer.leak(),
            property: composed.property,
            reset: true,
            depth: 8,
        };
        let report = checker(&case);
        assert_eq!(
            first_failure(&case, &report),
            composed.expected,
            "{}: {report:?}",
            composed.property
        );
        let Some(program) = &program else {
            continue;
        };
        match composed.expected {
            Some(cycle) => {
                assert!(
                    !violable(program, dir.dir(), &case, cycle),
                    "{}",
                    composed.property
                );
                assert!(
                    violable(program, dir.dir(), &case, cycle + 1),
                    "{}",
                    composed.property
                );
            }
            None => assert!(
                !violable(program, dir.dir(), &case, case.depth + 1),
                "{}",
                composed.property
            ),
        }
        println!("agreed: {} -> {:?}", composed.property, composed.expected);
    }
}
