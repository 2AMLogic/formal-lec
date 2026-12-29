//! Zero-lower-bound, goto and non-consecutive repetition: reading and
//! printing, what is refused, and the trace evaluator against a brute-force
//! reading of the definitions (IEEE Std 1800-2017, 16.9.2, 16.9.2.1).

use std::collections::HashMap;

use formal_lec::sva::{
    parse, Body, Construct, ErrorKind, Property, RepetitionKind, Sequence, Trace, Verdict,
};

fn property(body: &str) -> Property {
    let source = format!("assert property (@(posedge clk) {body});");
    parse(&source)
        .unwrap_or_else(|error| panic!("{body}: {error}"))
        .remove(0)
        .property
}

#[test]
fn the_new_repetitions_are_read_and_print_back() {
    for body in [
        "b[*0] ##1 c",
        "b[*0:3] ##1 c",
        "b[->1]",
        "b[->2:5]",
        "b[=1]",
        "b[=2:5]",
        "b[->4294967295]",
        "b[=1:1024]",
        "req |-> ack[->1]",
        "start |=> busy[*0:3] ##1 done",
        // Positions that allow an empty match.
        "b[*0:2] |-> c",
        "b[*0] |=> c",
        "b[*0:2] ##1 c[*0:1] |-> c",
        "a |-> ##1 b[*0]",
        "a |-> b ##1 c[*0]",
        "a ##2 b[*0]",
    ] {
        let source = format!("assert property (@(posedge clk) {body});");
        let items = parse(&source).unwrap_or_else(|error| panic!("{body}: {error}"));
        assert_eq!(items[0].to_string(), source);
        assert_eq!(parse(&items[0].to_string()).unwrap(), items, "{body}");
    }
}

#[test]
fn what_is_refused_names_its_line() {
    let unsupported = ErrorKind::Unsupported(Construct::Repetition);
    let limit = ErrorKind::Limit;
    let syntax = ErrorKind::Syntax;
    for (body, kind) in [
        ("b[->0]", unsupported),
        ("b[->0:2]", unsupported),
        ("b[=0]", unsupported),
        ("b[=0:2]", unsupported),
        ("b[->0:$]", unsupported),
        ("b[=0:$]", unsupported),
        ("b[=$]", syntax),
        ("b[->3:2]", syntax),
        ("b[=3:2]", syntax),
        ("b[*1:0]", syntax),
        ("b[->1:1025]", limit),
        ("b[=1:32] ##1 c[->1:33]", limit),
        ("b[*0:1024] ##1 c", limit),
        ("b[->4294967296]", limit),
        // An empty match, or no other one, where it is not allowed.
        ("b[*0]", syntax),
        ("b[*0:2]", syntax),
        ("b[*0:2] ##1 c[*0]", syntax),
        ("##0 b[*0]", syntax),
        ("a |-> b[*0:2]", syntax),
        ("a |=> b[*0:2]", syntax),
        ("b[*0] |-> c", syntax),
        ("b[*0] ##0 c |-> c", syntax),
        ("b[*0] ##0 c |=> c", syntax),
        ("a ##0 b[*0]", syntax),
        ("a |-> a ##0 b[*0]", syntax),
    ] {
        let source = format!("\nassert property (@(posedge clk) {body});");
        let error = parse(&source).expect_err(body);
        assert_eq!((error.kind, error.line), (kind, 2), "{body}: {error}");
    }
}

/// The evaluator refuses a syntax tree built in Rust as the reader does.
#[test]
fn a_hand_built_empty_match_is_refused_by_the_evaluator() {
    let mut trace = Trace::new(2);
    trace.add_bit("a", &[true, true]).unwrap();
    for (body, overlapping) in [("a", None), ("a |-> a", Some(true)), ("a |=> a", None)] {
        let mut built = property(body);
        let sequence = match (&mut built.body, overlapping) {
            (Body::Sequence(sequence), _) => sequence,
            (Body::Implication { antecedent, .. }, Some(_)) => antecedent,
            (Body::Implication { consequent, .. }, None) => consequent,
            (Body::Composed(_), _) => unreachable!(),
        };
        sequence.terms[0].repetition.min = 0;
        // An antecedent of `|->` is degenerate only with no other count.
        if overlapping.is_some() {
            sequence.terms[0].repetition.max = Some(0);
        }
        let error = built.evaluate(&trace).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Syntax, "{body}");
    }
    let mut built = property("a[->1]");
    let Body::Sequence(sequence) = &mut built.body else {
        unreachable!()
    };
    assert_eq!(sequence.terms[0].repetition.kind, RepetitionKind::Goto);
    sequence.terms[0].repetition.min = 0;
    assert_eq!(
        built.evaluate(&trace).unwrap_err().kind,
        ErrorKind::Unsupported(Construct::Repetition)
    );
}

fn judge(body: &str, a: &str, b: &str) -> Vec<Verdict> {
    let mut trace = Trace::new(a.len());
    for (name, values) in [("a", a), ("b", b)] {
        let values: Vec<bool> = values.chars().map(|c| c == '1').collect();
        trace.add_bit(name, &values).unwrap();
    }
    property(body).evaluate(&trace).unwrap()
}

#[test]
fn goto_and_non_consecutive_repetitions_end_where_they_say() {
    use Verdict::*;
    let first = |body: &str, a: &str, b: &str| judge(body, a, b)[0];
    // Completion at the second tick of `b`, and `a` read right after it.
    assert_eq!(first("b[->2] ##1 a", "00001", "01010"), Holds);
    assert_eq!(first("b[->2] ##1 a", "00000", "01010"), Fails { tick: 4 });
    assert_eq!(first("b[->2] ##0 a", "00010", "01010"), Holds);
    // A goto repetition waits for ever.
    assert_eq!(first("b[->1]", "00000", "00000"), Pending);
    // A non-consecutive one also ends at each later tick without `b`, and
    // fails at the next with it.
    assert_eq!(first("b[=1] ##1 a", "00010", "10000"), Holds);
    assert_eq!(first("b[=1] ##1 a", "00000", "10010"), Fails { tick: 3 });
    assert_eq!(first("b[=1] ##1 a", "00000", "10000"), Pending);
    // Every trailing tick is an obligation of an antecedent.
    assert_eq!(first("b[=1] |-> a", "110", "100"), Fails { tick: 2 });
    assert_eq!(first("b[=1] |-> a", "111", "100"), Pending);
    assert_eq!(first("b[->1] |-> a", "100", "100"), Holds);
    // An empty match starts nothing under `|->`, and the consequent at the
    // attempt's own tick under `|=>`.
    assert_eq!(first("b[*0:1] |-> a", "00", "00"), Vacuous);
    assert_eq!(first("b[*0:1] |=> a", "00", "00"), Fails { tick: 0 });
    assert_eq!(first("b[*0] |=> a", "10", "00"), Holds);
}

#[test]
fn an_unknown_sample_is_neither_counted_nor_waited_through() {
    use Verdict::*;
    // `$past(a)` is `x` at tick 0, where neither it nor `!$past(a)` is true.
    for body in ["$past(a)[->1]", "$past(a)[=1]"] {
        assert_eq!(judge(body, "11", "00")[0], Fails { tick: 0 }, "{body}");
        assert_eq!(judge(body, "11", "00")[1], Holds, "{body}");
    }
    // An alternative that reads it first later is not touched.
    assert_eq!(judge("##1 $past(a)[->1]", "10", "00")[0], Holds);
    assert_eq!(judge("##[0:1] $past(a)[->1]", "10", "00")[0], Holds);
    assert_eq!(judge("##[0:1] $past(a)[->1]", "00", "00")[0], Pending);
    // Unknown for two ticks: the last read to die says where it fails.
    assert_eq!(
        judge("##[0:1] $past(a, 2)[=1]", "000", "000")[0],
        Fails { tick: 1 }
    );
}

#[test]
fn a_huge_count_takes_no_time_or_memory_of_its_size() {
    let ticks = 2000;
    let a: String = "1".repeat(ticks);
    for body in [
        "b[->4000000000]",
        "b[=4000000000]",
        "b[->4294967294:4294967295]",
        "b[=4000000000] |-> a",
        "##4294967295 b[->1]",
        // The sum of this delay and a later start leaves 32 bits.
        "a ##4294967295 b",
        "a ##4294967295 b[*0]",
    ] {
        assert_eq!(judge(body, &a, &a)[0], Verdict::Pending, "{body}");
    }
}

/// One term of the brute-force reading.
type Term = (u32, u32, RepetitionKind, u32, u32, usize);

fn terms(sequence: &Sequence) -> Vec<Term> {
    sequence
        .terms
        .iter()
        .map(|term| {
            let net = usize::from(term.expr.to_string() == "b");
            let (d, r) = (term.delay, term.repetition);
            let most = |max: Option<u32>| max.expect("the brute force reads finite ranges");
            (d.min, most(d.max), r.kind, r.min, most(r.max), net)
        })
        .collect()
}

/// A trace of the nets `a` and `b`: bit `2 * t + net`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Bits {
    ticks: usize,
    bits: u64,
}

impl Bits {
    fn at(self, tick: usize, net: usize) -> bool {
        self.bits >> (2 * tick + net) & 1 == 1
    }
}

/// The ends, exclusive, of the matches of one repeated term that starts at
/// `from`: the definitions of 16.9.2 written out.
fn repeated(trace: Bits, from: usize, (_, _, kind, min, max, net): Term) -> Vec<usize> {
    let mut ends = Vec::new();
    // The positions after `count` repetitions.
    let mut at = vec![from];
    for count in 0..=max {
        if count >= min {
            for &end in &at {
                ends.push(end);
                if kind == RepetitionKind::NonConsecutive {
                    // `##1 !b[*0:$]`
                    let mut later = end;
                    while later < trace.ticks && !trace.at(later, net) {
                        later += 1;
                        ends.push(later);
                    }
                }
            }
        }
        let mut next = Vec::new();
        for &position in &at {
            if kind == RepetitionKind::Consecutive {
                if position < trace.ticks && trace.at(position, net) {
                    next.push(position + 1);
                }
            } else if let Some(tick) = (position..trace.ticks).find(|&t| trace.at(t, net)) {
                // `!b[*0:$] ##1 b`
                next.push(tick + 1);
            }
        }
        at = next;
        if at.is_empty() {
            break;
        }
    }
    ends
}

/// The ends, exclusive, of the matches of a sequence that starts at `start`.
/// An end at `start` is an empty match.
fn matches(trace: Bits, start: usize, sequence: &[Term]) -> Vec<usize> {
    let mut ends = vec![start];
    for (position, &term) in sequence.iter().enumerate() {
        let mut next = Vec::new();
        for &end in &ends {
            for delay in term.0..=term.1 {
                // A leading `##d` is `1'b1[*d] ##1`.
                let (end, delay) = if position == 0 {
                    (start + delay as usize, 1)
                } else {
                    (end, delay as usize)
                };
                if end > trace.ticks {
                    continue;
                }
                if delay == 0 {
                    // Fusion: both sides read a tick they share.
                    if end > start {
                        for found in repeated(trace, end - 1, term) {
                            if found >= end {
                                next.push(found);
                            }
                        }
                    }
                } else {
                    let from = end + delay - 1;
                    if from <= trace.ticks {
                        next.extend(repeated(trace, from, term));
                    }
                }
            }
        }
        next.sort_unstable();
        next.dedup();
        ends = next;
    }
    ends
}

/// How far a trace is extended to see whether a match can still come.
const MORE: usize = 4;

/// Whether some extension of `trace` has a match that ends past it.
fn can_match(
    memo: &mut HashMap<(Bits, usize), bool>,
    trace: Bits,
    start: usize,
    sequence: &[Term],
) -> bool {
    *memo.entry((trace, start)).or_insert_with(|| {
        (0..1u64 << (2 * MORE)).any(|more| {
            let longer = Bits {
                ticks: trace.ticks + MORE,
                bits: trace.bits | more << (2 * trace.ticks),
            };
            matches(longer, start, sequence)
                .iter()
                .any(|&end| end > trace.ticks)
        })
    })
}

#[derive(Default)]
struct Memo {
    antecedent: HashMap<(Bits, usize), bool>,
    consequent: HashMap<(Bits, usize), bool>,
}

fn sequence_verdict(memo: &mut Memo, trace: Bits, start: usize, sequence: &[Term]) -> Verdict {
    if matches(trace, start, sequence)
        .iter()
        .any(|&end| end > start)
    {
        return Verdict::Holds;
    }
    for tick in start..trace.ticks {
        let prefix = Bits {
            ticks: tick + 1,
            bits: trace.bits & ((1 << (2 * (tick + 1))) - 1),
        };
        let matched = matches(prefix, start, sequence)
            .iter()
            .any(|&end| end > start);
        if !matched && !can_match(&mut memo.consequent, prefix, start, sequence) {
            return Verdict::Fails { tick };
        }
    }
    Verdict::Pending
}

#[test]
fn the_evaluator_agrees_with_the_definitions_on_every_trace() {
    let bodies = [
        "a[*0:2] ##1 b",
        "a ##1 b[*0:2] ##1 a",
        "a ##2 b[*0] ##1 a",
        "a ##0 b[*0:1] ##0 a",
        "a[*0:1] ##0 b",
        "a[*0:1] ##2 b",
        "##1 a[*0:2] ##2 b",
        "##[0:2] a[*0:1] ##[0:2] b",
        "a ##[1:2] b[*0]",
        "a[->1]",
        "a[->2] ##1 b",
        "a ##0 b[->1:2] ##0 a",
        "a[=1] ##1 b",
        "a ##1 b[=1:2] ##0 a",
        "b[=2] ##2 a",
        "a[*0:1] ##1 b[->1]",
        "a |-> b[->1]",
        "a[->1] |-> b",
        "a[->1:2] |=> b",
        "a[=1] |-> b",
        "a[*0:2] |-> b",
        "a[*0:2] |=> b",
        "a[*0] |=> b ##1 a",
        "a[*0:1] ##2 b[*0:1] |-> a[=1]",
        "a[=1:2] ##1 b |-> ##1 a[*0:1] ##1 b",
    ];
    for body in bodies {
        let property = property(body);
        let (antecedent, consequent) = match &property.body {
            Body::Sequence(sequence) => (None, sequence),
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => (Some((terms(antecedent), *overlapping)), consequent),
            Body::Composed(_) => unreachable!(),
        };
        let consequent = terms(consequent);
        let mut memo = Memo::default();
        for ticks in 0..=5 {
            for bits in 0..1u64 << (2 * ticks) {
                let trace = Bits { ticks, bits };
                let expected: Vec<Verdict> = (0..ticks)
                    .map(|start| {
                        let Some((antecedent, overlapping)) = &antecedent else {
                            return sequence_verdict(&mut memo, trace, start, &consequent);
                        };
                        let mut pending = can_match(&mut memo.antecedent, trace, start, antecedent);
                        let (mut obliged, mut fail) = (false, None::<usize>);
                        for end in matches(trace, start, antecedent) {
                            if *overlapping && end == start {
                                continue;
                            }
                            obliged = true;
                            let from = end - usize::from(*overlapping);
                            match sequence_verdict(&mut memo, trace, from, &consequent) {
                                Verdict::Fails { tick } => {
                                    fail = Some(fail.map_or(tick, |first| first.min(tick)));
                                }
                                Verdict::Pending => pending = true,
                                _ => {}
                            }
                        }
                        match fail {
                            Some(tick) => Verdict::Fails { tick },
                            None if pending => Verdict::Pending,
                            None if obliged => Verdict::Holds,
                            None => Verdict::Vacuous,
                        }
                    })
                    .collect();
                let mut given = Trace::new(ticks);
                for (net, name) in ["a", "b"].into_iter().enumerate() {
                    let values: Vec<bool> = (0..ticks).map(|t| trace.at(t, net)).collect();
                    given.add_bit(name, &values).unwrap();
                }
                assert_eq!(
                    property.evaluate(&given).unwrap(),
                    expected,
                    "{body} on {ticks} ticks, bits {bits:#b}"
                );
            }
        }
    }
}

/// A named sequence is one operand. It is written out only where that keeps
/// its meaning.
#[test]
fn named_sequences_that_begin_with_an_empty_match_keep_their_meaning() {
    let declared = "sequence s; b[*0:1] ##1 c; endsequence\n\
                    sequence z; b[*0:2]; endsequence\n";
    for (used, written) in [
        ("s", "b[*0:1] ##1 c"),
        ("a ##1 s", "a ##1 b[*0:1] ##1 c"),
        ("##2 s", "##2 b[*0:1] ##1 c"),
        ("s ##0 a", "b[*0:1] ##1 c ##0 a"),
        ("a |-> s", "a |-> b[*0:1] ##1 c"),
        ("z ##1 a", "b[*0:2] ##1 a"),
        ("a ##0 z", "a ##0 b[*0:2]"),
        ("z |=> a", "b[*0:2] |=> a"),
    ] {
        let source = format!("{declared}assert property (@(posedge clk) {used});");
        let items = parse(&source).unwrap_or_else(|error| panic!("{used}: {error}"));
        assert_eq!(items[0].property, property(written), "{used}");
    }
    for used in ["a ##0 s", "a ##[0:1] s"] {
        let source = format!("{declared}assert property (@(posedge clk) {used});");
        let error = parse(&source).expect_err(used);
        assert_eq!(
            error.kind,
            ErrorKind::Unsupported(Construct::Repetition),
            "{used}: {error}"
        );
    }
    // An empty match inside the sequence followed by `##0` matches nothing
    // as one operand, and something after a written delay.
    let source = "sequence s; b[*0:1] ##0 c; endsequence\n\
                  assert property (@(posedge clk) ##1 s);";
    assert_eq!(
        parse(source).unwrap_err().kind,
        ErrorKind::Unsupported(Construct::Repetition)
    );
    // A leading delay of the sequence does not give an empty left operand
    // something to fuse with.
    let delayed = "sequence s; ##1 b; endsequence\n\
                   sequence r; ##[0:1] b; endsequence\n";
    for used in ["a[*0:1] ##0 s", "a[*0:1] ##[0:1] s", "a[*0] ##0 r"] {
        let source = format!("{delayed}assert property (@(posedge clk) {used});");
        let error = parse(&source).expect_err(used);
        assert_eq!(
            error.kind,
            ErrorKind::Unsupported(Construct::Repetition),
            "{used}: {error}"
        );
    }
    for (used, written) in [
        ("a[*0:1] ##1 s", "a[*0:1] ##2 b"),
        ("a ##0 s", "a ##1 b"),
        ("##0 s", "##1 b"),
    ] {
        let source = format!("{delayed}assert property (@(posedge clk) {used});");
        let items = parse(&source).unwrap_or_else(|error| panic!("{used}: {error}"));
        assert_eq!(items[0].property, property(written), "{used}");
    }
    // Alone, a named sequence that admits an empty match is no property.
    let source = format!("{declared}assert property (@(posedge clk) z);");
    assert_eq!(parse(&source).unwrap_err().kind, ErrorKind::Syntax);
}
