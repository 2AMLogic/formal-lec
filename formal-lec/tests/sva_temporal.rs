//! `throughout`, `within`, `first_match`, `if`, `implies`, `iff`, `#-#` and
//! `#=#`: how they read, their verdicts on hand-computed traces, and the
//! bounded check against the trace evaluator over every trace of two
//! netlists.

#[path = "common/sva_eval.rs"]
mod sva_eval;

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{
    check, trace, Antecedent, Assertion, Cover, Limits, Options, Report,
};
use formal_lec::sva::{parse, Construct, Directive, ErrorKind, Trace, Verdict};
use sva_eval::{fails, item, judge, legal, numbered, source};

use Verdict::{Holds, Pending, Vacuous};

fn first(body: &str, nets: &[(&str, &str)]) -> Verdict {
    judge(body, nets)[0]
}

#[test]
fn the_new_operators_bind_as_table_16_3_says() {
    for (written, grouped, other) in [
        (
            "a ##1 b within c[*3]",
            "(a ##1 b) within c[*3]",
            "a ##1 (b within c[*3])",
        ),
        (
            "a throughout b ##1 c",
            "a throughout (b ##1 c)",
            "(a throughout b) ##1 c",
        ),
        (
            "a throughout b within c",
            "(a throughout b) within c",
            "a throughout (b within c)",
        ),
        (
            "a within b within c",
            "(a within b) within c",
            "a within (b within c)",
        ),
        (
            "a within b intersect c",
            "(a within b) intersect c",
            "a within (b intersect c)",
        ),
        (
            "a throughout b intersect c",
            "(a throughout b) intersect c",
            "a throughout (b intersect c)",
        ),
        ("not a within b", "not (a within b)", "(not a) and b"),
        ("a iff b or c", "a iff (b or c)", "(a iff b) or c"),
        ("a iff b iff c", "a iff (b iff c)", "(a iff b) iff c"),
        (
            "a implies b iff c",
            "a implies (b iff c)",
            "(a implies b) iff c",
        ),
        (
            "a iff b implies c",
            "(a iff b) implies c",
            "a iff (b implies c)",
        ),
        (
            "a implies b implies c",
            "a implies (b implies c)",
            "(a implies b) implies c",
        ),
        (
            "a |-> b implies c",
            "a |-> (b implies c)",
            "(a |-> b) implies c",
        ),
        ("a #-# b or c", "a #-# (b or c)", "(a #-# b) or c"),
        ("a or b #=# c", "(a or b) #=# c", "a or (b #=# c)"),
        ("if (a) b or c", "if (a) (b or c)", "(if (a) b) or c"),
        (
            "if (a) b |-> c",
            "if (a) (b |-> c)",
            "(if (a) b) and (b |-> c)",
        ),
        (
            "if (a) b else c implies d",
            "if (a) b else (c implies d)",
            "(if (a) b else c) implies d",
        ),
        (
            "if (a) if (b) c else d",
            "if (a) (if (b) c else d)",
            "if (a) (if (b) c) else d",
        ),
        (
            "a |-> if (b) c else d",
            "a |-> (if (b) c else d)",
            "(a |-> (if (b) c)) and d",
        ),
    ] {
        assert_eq!(item(written), item(grouped), "{written}");
        assert_ne!(item(written), item(other), "{written}");
    }
}

#[test]
fn what_is_printed_reads_back_as_an_equal_item() {
    for body in [
        "a && b throughout (c ##1 d)",
        "a throughout b throughout c",
        "(a throughout b) within c",
        "a within (b within c)",
        "(a within b) within c",
        "(a ##1 b) within c[->2]",
        "(a #-# b) or c",
        "first_match(a ##[1:2] b)",
        "##1 first_match(a or b) ##2 c",
        "first_match(first_match(a ##[0:1] b) ##1 c) |=> d",
        "if (a) b",
        "if (a || b) c else d",
        "if (a) (if (b) c) else d",
        "if (a) if (b) c else d",
        "if (a) b else if (c) d else e",
        "if (a) (b |-> c) else (d implies e)",
        "a |-> if (b) c else not d",
        "not (if (a) b)",
        "a implies b implies c",
        "(a implies b) implies c",
        "a iff (b implies c)",
        "(a iff b) iff c",
        "(a |-> b) iff (c or d)",
        "a #-# b",
        "a[*0] #=# not b",
        "not (a #-# b) and c",
        "a |-> b iff c",
        "disable iff (r) a throughout b |-> c iff d",
    ] {
        let read = item(body);
        let printed = read.to_string();
        let again = parse(&printed).unwrap_or_else(|error| panic!("{printed}: {error}"));
        assert_eq!(again[0], read, "{body} printed as {printed}");
        assert_eq!(again[0].to_string(), printed, "{body}");
    }
}

const DECLARATIONS: &str = "sequence s(c, x, y); c throughout (x ##1 y); endsequence
    sequence w(x, y); x within y; endsequence
    sequence f(x, y); first_match(x ##[1:2] y); endsequence
    property p(c, x, y); if (c) x else y; endproperty
    property i(x, y); x implies y; endproperty
    property e(x, y); x iff y; endproperty
    property o(x, y); x #-# y; endproperty
    property n(x, y); x #=# y; endproperty";

#[test]
fn named_forms_say_what_the_direct_ones_do() {
    for (used, written) in [
        ("s(a, b, c)", "a throughout (b ##1 c)"),
        ("w(a, b)", "a within b"),
        ("f(a, b) |-> c", "first_match(a ##[1:2] b) |-> c"),
        ("p(a, b, c)", "if (a) b else c"),
        ("i(a, b)", "a implies b"),
        ("e(a, b)", "a iff b"),
        ("o(a, b)", "a #-# b"),
        ("n(a, b)", "a #=# b"),
        ("d |=> o(a, b)", "d |=> (a #-# b)"),
        ("d |-> p(a, b, c)", "d |-> if (a) b else c"),
        ("not i(a, b)", "not (a implies b)"),
    ] {
        let found = parse(&format!("{DECLARATIONS}\n{}", source(used)))
            .unwrap_or_else(|error| panic!("{used}: {error}"));
        assert_eq!(found[0], item(written), "{used}");
    }
}

#[test]
fn invalid_operands_and_empty_matches_are_refused_at_their_line() {
    let other = ErrorKind::Unsupported(Construct::Other);
    let syntax = ErrorKind::Syntax;
    let declarations = "sequence s; a; endsequence property q; a; endproperty";
    for (body, kind) in [
        ("a ##1 b throughout c", syntax),
        ("s throughout c", syntax),
        ("a[*2] throughout c", syntax),
        ("##1 a throughout c", syntax),
        ("(a or b) throughout c", syntax),
        ("a throughout (b |-> c)", other),
        ("a throughout not b", other),
        ("(a |-> b) within c", other),
        ("a within (b implies c)", other),
        ("first_match(a |-> b)", other),
        ("first_match(not a)", other),
        ("first_match(q)", ErrorKind::BadReference),
        (
            "first_match(a, x = b)",
            ErrorKind::Unsupported(Construct::LocalVariable),
        ),
        (
            "first_match(a)[*2]",
            ErrorKind::Unsupported(Construct::Repetition),
        ),
        ("first_match(a) && b", other),
        ("(a implies b) |-> c", other),
        ("(a iff b) #-# c", other),
        ("(a #-# b) ##1 c", other),
        ("if (a ##1 b) c", other),
        ("a ##1 if (b) c", other),
        ("first_match(a[*0:1])", syntax),
        ("a throughout b[*0:1]", syntax),
        ("if (a) b[*0:1]", syntax),
        ("if (a) b else c[*0:1]", syntax),
        ("a implies b[*0:1]", syntax),
        ("b[*0:1] iff a", syntax),
        ("a[*0] #-# b", syntax),
        ("a #-# b[*0:1]", syntax),
    ] {
        let text = format!("{declarations}\nassert property (@(posedge clk) {body});");
        let error = parse(&text).expect_err(body);
        assert_eq!((error.kind, error.line), (kind, 2), "{body}: {error}");
    }
    for body in ["a |-> (b\n|-> c) |=> d", "a #=# (b\n#-# c) ##1 d"] {
        let error = parse(&source(body)).expect_err(body);
        assert_eq!((error.kind, error.line), (other, 2), "{body}: {error}");
    }
    // As after `|=>`, an empty match may stand before `#=#`.
    item("a[*0] #=# b");
    let nested = format!("{}a", "if (a) ".repeat(200));
    assert_eq!(
        parse(&source(&nested)).expect_err("too deep").kind,
        ErrorKind::Limit
    );
    let chain = format!("{}a", "a implies ".repeat(200));
    assert_eq!(
        parse(&source(&chain)).expect_err("too deep").kind,
        ErrorKind::Limit
    );
}

#[test]
fn nested_arrows_group_to_the_right() {
    let arrows = ["|->", "|=>", "#-#", "#=#"];
    for outer in arrows {
        for inner in arrows {
            let chain = item(&format!("a {outer} b {inner} c"));
            assert_eq!(chain, item(&format!("a {outer} (b {inner} c)")));
            assert_eq!(parse(&chain.to_string()).unwrap(), [chain]);
        }
    }
    let nets = [("a", "1110"), ("b", "0111"), ("c", "0101"), ("d", "0000")];
    assert_eq!(
        judge("a |-> (b #-# c)", &nets),
        [fails(0), Holds, fails(2), Vacuous]
    );
    assert_eq!(
        judge("a #-# (b |-> c)", &nets),
        [Vacuous, Holds, fails(2), fails(3)]
    );
    assert_eq!(
        judge("a #=# b #=# c", &nets),
        [fails(2), Holds, Pending, fails(3)]
    );
    assert_eq!(
        judge("a |-> if (b) (c |-> d)", &nets),
        [Vacuous, fails(1), Vacuous, Vacuous]
    );
}

#[test]
fn throughout_is_defeated_by_one_false_tick() {
    let nets = |c| [("a", "100"), ("b", "001"), ("c", c)];
    assert_eq!(first("c throughout (a ##2 b)", &nets("111")), Holds);
    assert_eq!(first("c throughout (a ##2 b)", &nets("101")), fails(1));
    assert_eq!(first("a ##2 b", &nets("101")), Holds);
}

#[test]
fn within_needs_both_ends_inside_the_enclosing_match() {
    // The enclosing match is ticks 1 to 3.
    let body = "1'b1 ##1 ((c ##1 c) within (a ##2 b))";
    let at = |c| first(body, &[("a", "01000"), ("b", "00010"), ("c", c)]);
    assert_eq!(at("01100"), Holds);
    assert_eq!(at("00110"), Holds);
    // Starts before it.
    // It is known at tick 2 that no later occurrence can end in time.
    assert_eq!(at("11000"), fails(2));
    // Ends after it.
    assert_eq!(at("00011"), fails(2));
}

#[test]
fn first_match_keeps_only_the_obligation_of_the_earliest_end() {
    let nets = [("req", "100"), ("ack", "011"), ("ok", "010")];
    assert_eq!(first("first_match(req ##[1:2] ack) |-> ok", &nets), Holds);
    assert_eq!(first("req ##[1:2] ack |-> ok", &nets), fails(2));
    // It is decided without waiting for the range to run out.
    let cut = [("req", "10"), ("ack", "01"), ("ok", "01")];
    assert_eq!(first("first_match(req ##[1:2] ack) |-> ok", &cut), Holds);
    assert_eq!(first("req ##[1:2] ack |-> ok", &cut), Pending);
    // The later end is gone for the rest of a sequence too.
    let later = [("a", "100"), ("b", "011"), ("c", "001")];
    assert_eq!(first("a ##[1:2] b ##0 c", &later), Holds);
    assert_eq!(first("first_match(a ##[1:2] b) ##0 c", &later), fails(1));
}

#[test]
fn if_takes_one_branch_and_is_vacuous_without_an_else() {
    let nets = [("c", "10"), ("p", "10"), ("q", "00")];
    assert_eq!(judge("if (c) p else q", &nets), [Holds, fails(1)]);
    assert_eq!(judge("if (c) q else p", &nets), [fails(0), fails(1)]);
    assert_eq!(judge("if (c) p", &nets), [Holds, Vacuous]);
    assert_eq!(judge("not (if (c) p)", &nets), [fails(0), fails(1)]);
    // An unknown condition is not true, at tick 0.
    assert_eq!(first("if ($past(c)) q else p", &nets), Holds);
    assert_eq!(first("if (!$past(c)) q else p", &nets), Holds);
    assert_eq!(first("$past(c) #-# p", &nets), fails(0));
}

#[test]
fn implies_and_iff_judge_both_sides() {
    let nets = [("a", "0011"), ("b", "0101")];
    assert_eq!(
        judge("a implies b", &nets),
        [Vacuous, Vacuous, fails(2), Holds]
    );
    assert_eq!(judge("a iff b", &nets), [Holds, fails(1), fails(2), Holds]);
    // The right side is not needed where the left fails.
    let nets = [("a", "0"), ("b", "0")];
    assert_eq!(first("a implies ##1 b", &nets), Vacuous);
    assert_eq!(first("a iff ##1 b", &nets), Pending);
    assert_eq!(first("(##1 a) implies b", &nets), Pending);
}

#[test]
fn followed_by_needs_a_match_and_times_its_consequent() {
    let nets = [("a", "100"), ("b", "010"), ("c", "010")];
    assert_eq!(first("a ##1 b #-# c", &nets), Holds);
    assert_eq!(first("a ##1 b #=# c", &nets), fails(2));
    // No match: a followed-by fails where an implication is vacuous.
    assert_eq!(first("b #-# c", &nets), fails(0));
    assert_eq!(first("b |-> c", &nets), Vacuous);
    assert_eq!(first("not (b #-# c)", &nets), Vacuous);
    // One match of several is enough.
    let nets = [("a", "100"), ("b", "011"), ("c", "001")];
    assert_eq!(first("a ##[1:2] b #-# c", &nets), Holds);
    assert_eq!(first("a ##[1:2] b |-> c", &nets), fails(1));
}

#[test]
fn unfinished_attempts_are_pending_and_disable_aborts_them() {
    for body in [
        "a throughout (a ##2 b)",
        "(a ##2 b) within (a ##3 b)",
        "first_match(a ##[1:2] b) |-> c",
        "if (a) ##2 b",
        "a implies ##2 b",
        "a iff ##2 b",
        "a #-# ##2 b",
        "a #=# ##1 b",
        "a |=> a |=> b",
        "a #-# a #=# ##[1:$] b",
    ] {
        let nets = [("a", "11"), ("b", "00"), ("c", "00"), ("r", "00")];
        assert_eq!(first(body, &nets), Pending, "{body}");
        let nets = [("a", "11"), ("b", "00"), ("c", "00"), ("r", "01")];
        assert_eq!(
            first(&format!("disable iff (r) {body}"), &nets),
            Vacuous,
            "{body}"
        );
    }
}

/// Two netlists over the nets `a`, `b` and `r`: in one all three are inputs,
/// and in the other `b` is `a` a cycle later, free in the first cycle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Circuit {
    Wires,
    Register,
}

const CIRCUITS: [Circuit; 2] = [Circuit::Wires, Circuit::Register];

fn netlist(circuit: Circuit) -> (Design, Library) {
    let (design, library) = match circuit {
        Circuit::Wires => (
            "module m(input wire a, input wire b, input wire r, output wire q); \
             assign q = a; endmodule",
            "library (empty) { }",
        ),
        Circuit::Register => (
            "module m(input wire clk, input wire a, input wire r, output wire b); \
             dfq store (.D(a), .CP(clk), .Q(b)); endmodule",
            include_str!("../fixtures/lec/gate_cells.lib"),
        ),
    };
    (
        Design::parse(design).unwrap(),
        Library::parse(library).unwrap(),
    )
}

fn options(depth: usize) -> Options<'static> {
    Options {
        depth,
        limits: Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
        ..Options::default()
    }
}

/// Whether the circuit can run the trace.
fn runs(circuit: Circuit, bits: u32, ticks: usize) -> bool {
    circuit == Circuit::Wires
        || (1..ticks).all(|tick| (bits >> (3 * tick + 1) & 1) == (bits >> (3 * (tick - 1)) & 1))
}

/// The trace of a witness. An input no property reads is left at 0, and the
/// register's output follows from its first value and `a`.
fn witness(
    circuit: Circuit,
    initial: &BTreeMap<String, String>,
    cycles: &[BTreeMap<String, String>],
) -> Trace {
    let mut trace = Trace::new(cycles.len());
    let read = |name: &str| -> Vec<bool> {
        cycles
            .iter()
            .map(|c| c.get(name).is_some_and(|value| value == "1'b1"))
            .collect()
    };
    let a = read("a");
    let b = match circuit {
        Circuit::Wires => read("b"),
        Circuit::Register => {
            let first = initial.get("store").is_some_and(|value| value == "1'b1");
            std::iter::once(first)
                .chain(a.iter().copied())
                .take(cycles.len())
                .collect()
        }
    };
    trace.add_bit("a", &a).unwrap();
    trace.add_bit("b", &b).unwrap();
    trace.add_bit("r", &read("r")).unwrap();
    trace
}

/// Compares the check of an assertion and of a cover of `body` at every depth
/// through 4 with every trace of the circuit, judged by the evaluator: the
/// first failing cycle and start, the first cover hit, the first cycle the
/// assumptions do not reach, and the vacuity of a pass.
///
/// `trigger` fails on a trace exactly where an attempt of the body is
/// nonvacuous. A body whose attempts always are has none. Where a disable
/// condition is given, the inputs always allow an enabled attempt.
fn against_every_trace(assumed: &str, body: &str, trigger: Option<&str>, disable: &str) {
    let all = parse(&format!(
        "{assumed} assert property (@(posedge clk) {disable}{body});"
    ))
    .unwrap_or_else(|error| panic!("{body}: {error}"));
    let (assertion, assumptions) = all.split_last().unwrap();
    let mut cover = all.clone();
    cover.last_mut().unwrap().directive = Directive::Cover;
    let trigger = trigger.map(|body| item(&format!("{disable}{body}")));
    for circuit in CIRCUITS {
        let (design, library) = netlist(circuit);
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let mut violated = None;
        let mut reached = None;
        let mut unreachable = None;
        for depth in 0..=4 {
            let at = format!("{assumed} {disable}{body} on {circuit:?} at {depth}");
            let ticks = depth + 1;
            let traces: Vec<Trace> = (0..1u32 << (3 * ticks))
                .filter(|&bits| runs(circuit, bits, ticks))
                .map(|bits| numbered(bits, ticks))
                .filter(|trace| legal(assumptions, trace))
                .collect();
            let earliest = |wanted: Verdict| {
                traces
                    .iter()
                    .filter_map(|trace| {
                        let verdicts = assertion.property.evaluate(trace).unwrap();
                        verdicts.iter().position(|&v| v == wanted)
                    })
                    .min()
                    .map(|start| (depth, start))
            };
            violated = violated.or_else(|| earliest(fails(depth)));
            reached = reached.or_else(|| earliest(Holds));
            if traces.is_empty() {
                unreachable = unreachable.or(Some(depth));
            }

            let options = options(depth);
            let report = check(&netlist, &all, &options);
            let result = match &report {
                Report::Checked { results, .. } => {
                    assert_eq!(unreachable, None, "{at}: {report:?}");
                    &results[0]
                }
                Report::ContradictoryAssumptions { cycle, results, .. } => {
                    assert_eq!(Some(*cycle), unreachable, "{at}: {report:?}");
                    &results[0]
                }
                Report::Unknown { .. } => panic!("{at}: {report:?}"),
            };
            match (result, violated) {
                (
                    Assertion::Violated {
                        cycle,
                        start,
                        initial,
                        cycles,
                        ..
                    },
                    Some(expected),
                ) => {
                    assert_eq!((*cycle, *start), expected, "{at}");
                    let trace = witness(circuit, initial, cycles);
                    assert!(legal(assumptions, &trace), "{at}");
                    assert_eq!(
                        assertion.property.evaluate(&trace).unwrap()[*start],
                        fails(*cycle),
                        "{at}"
                    );
                    trace::vcd(&netlist, &all, &options, result)
                        .unwrap_or_else(|error| panic!("{at}: {error}"));
                }
                (
                    Assertion::BoundedPass {
                        antecedent,
                        pending,
                        ..
                    },
                    None,
                ) => {
                    assert_eq!(unreachable, None, "{at}");
                    let expected = match &trigger {
                        None => Antecedent::None,
                        Some(trigger) => {
                            let matched = traces.iter().any(|trace| {
                                let verdicts = trigger.property.evaluate(trace).unwrap();
                                verdicts.iter().any(|v| matches!(v, Verdict::Fails { .. }))
                            });
                            if matched {
                                Antecedent::Matches
                            } else {
                                Antecedent::NeverMatches
                            }
                        }
                    };
                    assert_eq!(*antecedent, expected, "{at}");
                    let expected = body.contains(":$").then(|| {
                        traces.iter().any(|trace| {
                            assertion
                                .property
                                .evaluate(trace)
                                .unwrap()
                                .contains(&Pending)
                        })
                    });
                    assert_eq!(*pending, expected, "{at}");
                }
                (Assertion::ContradictoryAssumptions { .. }, None) => {
                    assert_ne!(unreachable, None, "{at}");
                }
                (found, expected) => panic!("{at}: {found:?}, expected {expected:?}"),
            }

            let report = check(&netlist, &cover, &options);
            let covers = match &report {
                Report::Checked {
                    covers: Some(covers),
                    ..
                }
                | Report::ContradictoryAssumptions {
                    covers: Some(covers),
                    ..
                } => covers,
                _ => panic!("{at}: {report:?}"),
            };
            match (&covers.results[0], reached) {
                (
                    Cover::Reached {
                        cycle,
                        start,
                        initial,
                        cycles,
                        ..
                    },
                    Some(expected),
                ) => {
                    assert_eq!((*cycle, *start), expected, "cover {at}");
                    let trace = witness(circuit, initial, cycles);
                    assert!(legal(assumptions, &trace), "cover {at}");
                    assert_eq!(
                        assertion.property.evaluate(&trace).unwrap()[*start],
                        Holds,
                        "cover {at}"
                    );
                    trace::cover_vcd(&netlist, &cover, &options, &covers.results[0])
                        .unwrap_or_else(|error| panic!("cover {at}: {error}"));
                }
                (Cover::NotReached { .. }, None) => assert_eq!(unreachable, None, "{at}"),
                (Cover::ContradictoryAssumptions { .. }, None) => {
                    assert_ne!(unreachable, None, "{at}");
                }
                (found, expected) => panic!("cover {at}: {found:?}, expected {expected:?}"),
            }
        }
    }
}

/// Every body alone and under `disable iff`, with the trigger of its
/// vacuity.
fn exhaustive(bodies: &[(&str, Option<&str>)]) {
    for &(body, trigger) in bodies {
        for disable in ["", "disable iff (r) "] {
            against_every_trace("", body, trigger, disable);
        }
    }
}

#[test]
fn sequence_operators_match_an_exhaustive_search() {
    exhaustive(&[
        ("b throughout (a ##[1:2] b)", None),
        ("!r throughout a ##1 b[->1]", None),
        ("a throughout b[=1] ##1 a", None),
        ("not (a throughout b[->1])", None),
        ("(a ##1 b) within (b ##[1:3] a)", None),
        ("b[->1] within a[*1:3]", None),
        ("a[*0:1] within (##1 b)", None),
        ("not ((a ##1 !b) within b[->2])", None),
        ("a ##1 (b within (a ##[1:2] 1'b1)) ##1 b", None),
        (
            "(a throughout ##[1:2] b) within a[*3] |=> b",
            Some("(a throughout ##[1:2] b) within a[*3] |-> 1'b0"),
        ),
    ]);
}

#[test]
fn first_match_matches_an_exhaustive_search() {
    exhaustive(&[
        (
            "first_match(a ##[1:2] b) |-> r",
            Some("first_match(a ##[1:2] b) |-> 1'b0"),
        ),
        (
            "first_match(a ##[0:2] b) |=> a",
            Some("a ##[0:2] b |-> 1'b0"),
        ),
        ("first_match(a ##[0:2] b) intersect (##1 b)", None),
        ("first_match(##[1:2] b) intersect (a ##2 b)", None),
        ("first_match(a[=1]) ##1 b", None),
        ("first_match(##[0:1] a ##[1:2] b) ##0 a", None),
        ("a ##1 first_match(b[->1:2]) ##1 a", None),
        ("first_match(a[*0:2]) ##1 b", None),
        ("first_match((a ##2 b) or (b ##1 a)) ##1 a", None),
        ("not first_match(a ##[0:3] !b)", None),
        (
            "first_match(first_match(a ##[0:1] b) ##[0:1] a) |-> b",
            Some("first_match(first_match(a ##[0:1] b) ##[0:1] a) |-> 1'b0"),
        ),
        (
            "first_match(a ##[0:1] first_match(b ##[0:1] !a)) ##1 b",
            None,
        ),
    ]);
}

#[test]
fn conditional_properties_match_an_exhaustive_search() {
    exhaustive(&[
        ("if (a) b ##1 a else a ##1 !b", None),
        ("if (a) not (b ##1 a)", Some("a |-> 1'b0")),
        ("if ($past(a)) ##1 b else ##1 a", None),
        ("a |-> if (b) a ##1 b", Some("a && b |-> 1'b0")),
        ("a |=> if (b) a", Some("a ##1 b |-> 1'b0")),
        (
            "if (a) (b |=> a) else (a |-> b)",
            Some("a && b || !a && a |-> 1'b0"),
        ),
        ("a implies ##1 b", Some("a |-> 1'b0")),
        ("(a ##1 b) implies not (b ##1 a)", Some("a ##1 b |-> 1'b0")),
        ("(a |-> b) implies (b |=> a)", Some("a && b |-> 1'b0")),
        (
            "(##1 a) implies (##2 b) implies a",
            Some("##1 a ##1 b |-> 1'b0"),
        ),
        ("a ##1 b iff b ##[1:2] a", None),
        ("(a |-> b) iff (b |-> a)", Some("a || b |-> 1'b0")),
    ]);
}

#[test]
fn followed_by_matches_an_exhaustive_search() {
    exhaustive(&[
        ("a ##[0:1] b #-# a", Some("a ##[0:1] b |-> 1'b0")),
        ("a ##[0:1] b #=# a ##1 b", Some("a ##[0:1] b |-> 1'b0")),
        ("b[*0] #=# a", Some("1'b1 |-> 1'b0")),
        ("a[->1] #-# not (b ##1 a)", Some("a[->1] |-> 1'b0")),
        ("not (a #=# b)", Some("a |-> 1'b0")),
        ("$past(a) #-# b", Some("$past(a) |-> 1'b0")),
        ("a #-# (a iff b)", Some("a |-> 1'b0")),
        ("a #=# if (b) a", Some("a ##1 b |-> 1'b0")),
    ]);
}

#[test]
fn nested_implications_and_followed_by_match_an_exhaustive_search() {
    exhaustive(&[
        ("a |-> ##1 b |-> ##1 a", Some("a ##1 b |-> 1'b0")),
        (
            "a |=> b |=> a |=> b |=> !a",
            Some("a ##1 b ##1 a ##1 b |-> 1'b0"),
        ),
        ("a |=> b #=# a", Some("a ##1 b |-> 1'b0")),
        (
            "a ##[0:1] b #-# (a |=> !b)",
            Some("a ##[0:1] b && a |-> 1'b0"),
        ),
        ("1'b1 #=# b #-# a", Some("##1 b |-> 1'b0")),
        ("1'b1 #=# a |=> b", Some("##1 a |-> 1'b0")),
        (
            "a[*1:2] |=> ##[0:1] b |=> !a",
            Some("a[*1:2] ##[1:2] b |-> 1'b0"),
        ),
        ("a |-> if (b) (a |=> b) else (a #=# b)", Some("a |-> 1'b0")),
        (
            "a |-> not (b |-> a) or (b #=# a) and (a |=> b)",
            Some("a |-> 1'b0"),
        ),
        (
            "a |-> ((b |=> a) implies (b #-# a)) iff (a |=> b)",
            Some("a |-> 1'b0"),
        ),
    ]);
}

#[test]
fn nested_open_ranges_match_an_exhaustive_search() {
    exhaustive(&[
        ("a |=> b |-> ##[1:$] a", Some("a ##1 b |-> 1'b0")),
        ("a |-> b[*1:$] |-> b", Some("a && b |-> 1'b0")),
        ("a |-> ##[1:$] b |=> a", Some("a ##[1:$] b |-> 1'b0")),
    ]);
    // No trace can start the wait, so the pass is vacuous and not pending.
    against_every_trace(
        "assume property (@(posedge clk) a |-> !b);",
        "a |-> b |-> ##[1:$] a",
        Some("a && b |-> 1'b0"),
        "",
    );
}

#[test]
fn nested_assumptions_match_an_exhaustive_search() {
    // Require the response, exclude the inner match, or rule out every
    // trace at cycle 2. Disabling the assumption lets a failure through.
    for assumption in [
        "a |=> b |=> !a",
        "1'b1 #-# a |=> !b",
        "1'b1 #=# 1'b1 |=> 1'b0",
        "disable iff (r) a |=> b |=> !a",
    ] {
        against_every_trace(
            &format!(
                "property response(x, y); x |=> !y; endproperty
                      assume property (@(posedge clk) {assumption});"
            ),
            "a |=> response(b, a)",
            Some("a ##1 b |-> 1'b0"),
            "",
        );
    }
}

#[test]
fn assumptions_with_the_new_forms_match_an_exhaustive_search() {
    for assumed in [
        "assume property (@(posedge clk) a implies ##1 b);",
        "assume property (@(posedge clk) if (a) !b else a throughout ##1 b);",
        "assume property (@(posedge clk) first_match(a ##[0:2] b) |=> !a);",
        "assume property (@(posedge clk) 1'b1 ##1 1'b1 #-# (a iff b));",
        "assume property (@(posedge clk) a within (##1 1'b1) or !a #=# !(a && b));",
        // No trace runs past the second cycle.
        "assume property (@(posedge clk) if (a) ##2 1'b0 else ##2 1'b0);",
    ] {
        for (body, trigger) in [
            ("a within (##2 b)", None),
            ("if (a) ##1 b", Some("a |-> 1'b0")),
        ] {
            against_every_trace(assumed, body, trigger, "");
        }
    }
}

#[test]
fn witnesses_of_the_new_forms_are_replayed_as_vcd() {
    for circuit in CIRCUITS {
        let (design, library) = netlist(circuit);
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let items = parse(
            "assert property (@(posedge clk) if (a) first_match(##[1:2] b) |-> a else b throughout b);
             cover property (@(posedge clk) (a ##1 b) within a[*3] #=# (a iff b));",
        )
        .unwrap();
        let options = options(5);
        let Report::Checked {
            results,
            covers: Some(covers),
            ..
        } = check(&netlist, &items, &options)
        else {
            panic!("expected results");
        };
        let vcd = trace::vcd(&netlist, &items, &options, &results[0]).expect("replayed");
        assert!(vcd.contains("$enddefinitions"));
        let vcd = trace::cover_vcd(&netlist, &items, &options, &covers.results[0])
            .unwrap_or_else(|error| panic!("{error}: {:?}", covers.results[0]));
        assert!(vcd.contains("$enddefinitions"));
    }
}
