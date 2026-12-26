//! Writes the VCD trace of a sequential counterexample to standard output,
//! and the report it traces to standard error.
//!
//! ```text
//! cargo run -p formal-lec --example trace > counter.vcd
//! ```

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::trace;
use formal_lec::seq::{check, Options, Polarity, Report, Reset};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let gold_cells = Library::parse(include_str!("../fixtures/lec/gold_cells.lib"))?;
    let gate_cells = Library::parse(include_str!("../fixtures/lec/gate_cells.lib"))?;
    let gold = Design::parse(include_str!("../fixtures/lec/counter_gold.v"))?;
    let gate = Design::parse(include_str!("../fixtures/lec/counter_bug.v"))?;
    let (gold, gate) = (
        Netlist {
            design: &gold,
            library: &gold_cells,
            top: None,
        },
        Netlist {
            design: &gate,
            library: &gate_cells,
            top: None,
        },
    );
    let options = Options {
        depth: 20,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        ..Options::default()
    };
    let report = check(&gold, &gate, &options);
    let Report::NonEquivalent { cycle, output, .. } = &report else {
        return Err("the counter pair gives no witness".into());
    };
    eprintln!("the counters first differ in cycle {cycle}, on `{output}`");
    print!("{}", trace::vcd(&gold, &gate, &options, &report)?);
    Ok(())
}
