//! Single-clock latch fixtures compared at the settled pre-edge sample.
//! The same clock and input driver is inside the miter for BMC and induction.

use formal_lec::frontend::{liberty::Library, verilog::Design};
use formal_lec::lec::Netlist;
use formal_lec::seq::{self, induction, Polarity, Reset};
use formal_lec_harness::oracle::{
    parse_induction_outcome, parse_sequence_outcome, parse_version, Discovery, InductionOutcome,
    SequenceOutcome, YosysOracle,
};

#[path = "support/run_dir.rs"]
mod run_dir;
#[path = "support/yosys_run.rs"]
mod yosys_run;

const CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const LOCKUP: &str = include_str!("../../formal-lec/fixtures/lec/lockup_gold.v");
const FLOP: &str = include_str!("../../formal-lec/fixtures/lec/master_slave_gold.v");

// A fresh input vector arrives while the clock is high. The two global
// steps see exactly the same data and reset, including on reassertion.
const MITER: &str = r#"
module m(input d_in, input reset_n_in, output mismatch);
    reg clk = 1, past_reset_cycle = 0;
    reg saved_d, saved_reset_n;
    always @($global_clock) begin
        clk <= !clk;
        if (clk) begin
            saved_d <= d_in;
            saved_reset_n <= reset_n_in;
        end else past_reset_cycle <= 1;
    end
    wire d = clk ? d_in : saved_d;
    wire rst_n = past_reset_cycle && (clk ? reset_n_in : saved_reset_n);
    wire g, t;
    gold reference (.clk(clk), .rst_n(rst_n), .d(d), .q(g));
    gate implementation (.clk(clk), .rst_n(rst_n), .d(d), .q(t));
    assign mismatch = !clk && (g ^ t);
endmodule
"#;

const PREPARE: &str = "\
read_liberty cells.lib
read_verilog gold.v
rename pipeline gold
read_verilog gate.v
rename pipeline gate
read_verilog -formal miter.v
prep -top m -flatten
clk2fflogic
opt_clean
";

#[test]
fn bounded_and_inductive_latch_verdicts_agree_with_yosys() {
    let program = match YosysOracle::discover() {
        Discovery::Found(yosys) => yosys.program().to_path_buf(),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let cells = Library::parse(CELLS).unwrap();
    let reset = Some(Reset {
        input: "rst_n",
        polarity: Polarity::ActiveLow,
        cycles: 1,
    });
    for (name, reference, implementation, first) in [
        (
            "lockup",
            LOCKUP,
            include_str!("../../formal-lec/fixtures/lec/lockup_gate.v"),
            None,
        ),
        (
            "lockup fault",
            LOCKUP,
            include_str!("../../formal-lec/fixtures/lec/lockup_bug.v"),
            Some(2),
        ),
        (
            "master-slave",
            FLOP,
            include_str!("../../formal-lec/fixtures/lec/master_slave_gate.v"),
            None,
        ),
        (
            "master-slave fault",
            FLOP,
            include_str!("../../formal-lec/fixtures/lec/master_slave_bug.v"),
            Some(1),
        ),
    ] {
        let files = [
            ("gold.v", reference),
            ("gate.v", implementation),
            ("cells.lib", CELLS),
            ("miter.v", MITER),
        ];
        let dir = run_dir::RunDir::default();
        let run = |options: &str| {
            let script = format!("{PREPARE}sat {options} -prove mismatch 0 m\n");
            let (status, log) = yosys_run::run(&program, dir.dir(), &files, &script, name);
            assert!(status.success(), "{name}: {script}\n{log}");
            log
        };
        let gold = Design::parse(reference).unwrap();
        let gate = Design::parse(implementation).unwrap();
        let netlist = |design| Netlist {
            design,
            library: &cells,
            top: None,
        };
        let (gold, gate) = (netlist(&gold), netlist(&gate));
        for depth in 0..=4 {
            let report = seq::check(
                &gold,
                &gate,
                &seq::Options {
                    reset,
                    depth,
                    ..Default::default()
                },
            );
            let expected = match report {
                seq::Report::BoundedEquivalent { .. } => {
                    assert!(first.is_none_or(|n| depth < n), "{name} at depth {depth}");
                    SequenceOutcome::NoDifference
                }
                seq::Report::NonEquivalent { cycle, .. } => {
                    assert_eq!(Some(cycle), first, "{name}");
                    SequenceOutcome::Difference
                }
                report => panic!("{name} at depth {depth}: {report:?}"),
            };
            let log = run(&format!("-seq {}", 2 * (depth + 1)));
            assert_eq!(
                parse_sequence_outcome(&log),
                Some(expected),
                "{name} at depth {depth}\n{log}"
            );
        }
        let report = induction::check(
            &gold,
            &gate,
            &induction::Options {
                reset,
                max_k: 4,
                ..Default::default()
            },
        );
        let expected = match report {
            induction::Report::Equivalent { .. } if first.is_none() => InductionOutcome::Proved,
            induction::Report::NonEquivalent(ref w) if Some(w.cycle) == first => {
                InductionOutcome::BaseCaseFailed
            }
            report => panic!("{name}: {report:?}"),
        };
        let log = run("-tempinduct -seq 1 -maxsteps 20");
        assert_eq!(
            parse_induction_outcome(&log),
            Some(expected),
            "{name}\n{log}"
        );
        eprintln!(
            "{name}: first difference {first:?}, {expected:?}; {}",
            parse_version(&log).expect("Yosys version")
        );
    }
}
