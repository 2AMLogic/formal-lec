//! Source, verdict and bounded-check helpers for the open-range and
//! group-repetition tests.

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{check, Assertion, Cover, Limits, Options, Report};
use formal_lec::sva::{parse, Item, Trace, Verdict};

pub(super) fn fails(tick: usize) -> Verdict {
    Verdict::Fails { tick }
}

pub(super) fn source(body: &str) -> String {
    format!("assert property (@(posedge clk) {body});")
}

pub(super) fn items(source: &str) -> Vec<Item> {
    parse(source).unwrap_or_else(|error| panic!("{source}: {error}"))
}

/// A trace from one string of `0` and `1` per net.
pub(super) fn traced(nets: &[(&str, &str)]) -> Trace {
    let mut trace = Trace::new(nets[0].1.len());
    for (name, values) in nets {
        let values: Vec<bool> = values.bytes().map(|byte| byte == b'1').collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

pub(super) fn judge(body: &str, nets: &[(&str, &str)]) -> Vec<Verdict> {
    items(&source(body))[0]
        .property
        .evaluate(&traced(nets))
        .unwrap()
}

pub(super) fn first(body: &str, nets: &[(&str, &str)]) -> Verdict {
    judge(body, nets)[0]
}

/// Free inputs `a`, `b` and `c`, sampled on an external clock.
pub(super) fn netlist() -> (Design, Library) {
    (
        Design::parse(
            "module m(input wire a, input wire b, input wire c, output wire q); \
             assign q = a; endmodule",
        )
        .unwrap(),
        Library::parse("library (empty) { }").unwrap(),
    )
}

pub(super) fn options(depth: usize) -> Options<'static> {
    Options {
        depth,
        limits: Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
        ..Options::default()
    }
}

pub(super) fn run(items: &[Item], options: &Options<'_>) -> Report {
    let (design, library) = netlist();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    check(&netlist, items, options)
}

pub(super) fn results(report: &Report) -> &[Assertion] {
    match report {
        Report::Checked { results, .. } => results,
        other => panic!("expected results: {other:?}"),
    }
}

pub(super) fn covers(report: &Report) -> &[Cover] {
    match report {
        Report::Checked {
            covers: Some(covers),
            ..
        } => &covers.results,
        other => panic!("expected covers: {other:?}"),
    }
}

pub(super) fn witness(cycles: &[BTreeMap<String, String>]) -> Trace {
    let mut trace = Trace::new(cycles.len());
    for name in ["a", "b", "c"] {
        let values: Vec<bool> = cycles
            .iter()
            .map(|cycle| cycle.get(name).is_some_and(|value| value == "1'b1"))
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}
