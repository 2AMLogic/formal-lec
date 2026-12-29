//! SVA bind against explicit observer instances. Yosys receives only the
//! structural observer design, with a fail output at each observed leaf.
use formal_lec::frontend::{liberty::Library, verilog::Design};
use formal_lec::lec::Netlist;
use formal_lec::sva::{
    bounded::{self, Assertion, Options, Report},
    inline,
};
use formal_lec_harness::oracle::{Discovery, YosysOracle};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const DESIGN: &str = "
module top(input clk, input [1:0] bus);
    leaf u0 (clk, bus, 1'b0);
    leaf u1 (clk, bus, 1'b1);
endmodule
module leaf(input clk, input [1:0] bits, input good); endmodule
module observer(input clk, input [1:0] bits, input good);
    wire agrees;
    xnor (agrees, bits[1], bits[0]);
    p: assert property (@(posedge clk) good || agrees);
endmodule";

/// Instantiate the observer by hand inside the selected leaves. A separate
/// leaf module leaves the other instances free of checker logic.
fn explicit(watch_u1: bool) -> String {
    let second = if watch_u1 { "watched" } else { "plain" };
    format!(
        "
module top(input [1:0] bus, output fail0, output fail1);
    watched u0(bus, 1'b0, fail0);
    {second} u1(bus, 1'b1, fail1);
endmodule
module watched(input [1:0] bits, input good, output fail);
    observer chk(bits, good, fail);
endmodule
module plain(input [1:0] bits, input good, output fail);
    assign fail = 1'b0;
endmodule
module observer(input [1:0] bits, input good, output fail);
    assign fail = !good & (bits[1] ^ bits[0]);
endmodule"
    )
}

#[test]
fn binds_agree_with_yosys_on_hand_instantiated_observers() {
    let yosys = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle,
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let dir = run_dir::RunDir::default();
    let library = Library::parse("library (empty) {}").unwrap();
    for (directive, both) in [
        ("bind leaf observer chk (.*);", true),
        (
            "bind top.u0 observer chk (.clk(clk), .bits({bits[1], bits[0]}), .good(good));",
            false,
        ),
        (
            "bind leaf : top.u0, top.u1 observer chk (.good(good), .*);",
            true,
        ),
    ] {
        let design = Design::parse(&format!("{DESIGN}\n{directive}")).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let items = inline::read(&netlist, &[]).unwrap();
        let Report::Checked { results, .. } = bounded::check(&netlist, &items, &Options::default())
        else {
            panic!("could not check {directive}");
        };
        assert_eq!(results.len(), if both { 2 } else { 1 }, "{directive}");
        let equivalent = explicit(both);
        for (i, result) in results.iter().enumerate() {
            let script = format!(
                "read_verilog explicit.v\nhierarchy -top top\nflatten\nsat -prove fail{i} 0 top\n"
            );
            let (status, log) = yosys_run::run(
                yosys.program(),
                dir.dir(),
                &[("explicit.v", &equivalent)],
                &script,
                directive,
            );
            assert!(status.success(), "{directive}: {log}");
            let path = format!("u{i}.chk.p");
            let violated = match result {
                Assertion::Violated {
                    label, cycle: 0, ..
                } if label.as_ref() == Some(&path) => true,
                Assertion::BoundedPass { label, .. } if label.as_ref() == Some(&path) => false,
                _ => panic!("unexpected result for {directive}: {result:?}"),
            };
            let fails = log.contains("SAT proof finished - model found: FAIL!");
            let passes = log.contains("SAT proof finished - no model found: SUCCESS!");
            assert_ne!(fails, passes, "{log}");
            assert_eq!(
                fails,
                i == 0,
                "{directive}: missing expected oracle outcome at {path}"
            );
            assert_eq!(violated, fails, "{directive}, {path}");
        }
    }
}
