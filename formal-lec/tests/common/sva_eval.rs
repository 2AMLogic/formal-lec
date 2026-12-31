//! Helpers for judging properties with the trace evaluator: parsing a body,
//! building traces and deciding which of them the assumptions allow.

use formal_lec::sva::{parse, Item, Trace, Verdict};

pub fn source(body: &str) -> String {
    format!("assert property (@(posedge clk) {body});")
}

pub fn item(body: &str) -> Item {
    parse(&source(body))
        .unwrap_or_else(|error| panic!("{body}: {error}"))
        .remove(0)
}

pub fn fails(tick: usize) -> Verdict {
    Verdict::Fails { tick }
}

/// A trace from one string of `0` and `1` per net.
pub fn traced(nets: &[(&str, &str)]) -> Trace {
    let mut trace = Trace::new(nets[0].1.len());
    for (name, values) in nets {
        let values: Vec<bool> = values.bytes().map(|byte| byte == b'1').collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

pub fn judge(body: &str, nets: &[(&str, &str)]) -> Vec<Verdict> {
    item(body).property.evaluate(&traced(nets)).unwrap()
}

/// The trace in which bit `3 * t + i` of `bits` is input `i` at tick `t`.
pub fn numbered(bits: u32, ticks: usize) -> Trace {
    let mut trace = Trace::new(ticks);
    for (input, name) in ["a", "b", "r"].iter().enumerate() {
        let values: Vec<bool> = (0..ticks)
            .map(|tick| bits >> (3 * tick + input) & 1 == 1)
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

pub fn legal(assumptions: &[Item], trace: &Trace) -> bool {
    assumptions.iter().all(|item| {
        let verdicts = item.property.evaluate(trace).unwrap();
        !verdicts
            .iter()
            .any(|verdict| matches!(verdict, Verdict::Fails { .. }))
    })
}
