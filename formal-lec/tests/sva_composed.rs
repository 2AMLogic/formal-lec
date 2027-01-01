//! Composed sequences and properties: `and`, `intersect`, `or`, `not` and
//! parentheses. The trace evaluator is checked on hand-computed traces and
//! against itself on spellings that say what a flat property says, and the
//! bounded check is compared with it over every trace of a combinational
//! netlist.

#[path = "common/sva_eval.rs"]
mod sva_eval;

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{
    check, trace, Antecedent, Assertion, Cover, Limits, Options, Report,
};
use formal_lec::sva::{
    parse, Body, Construct, Delay, Directive, ErrorKind, Item, PropertyExpr, SequenceExpr, Trace,
    Verdict, MAX_COMPOSED_TERMS, MAX_COMPOSITION_DEPTH,
};
use sva_eval::{fails, item, judge, legal, numbered, source, traced};

use Verdict::{Holds, Pending, Vacuous};

#[test]
fn each_adjacent_pair_of_operators_binds_in_order() {
    for (written, grouped, other) in [
        // `##` over `intersect`.
        (
            "a ##1 b intersect c ##1 d",
            "(a ##1 b) intersect (c ##1 d)",
            "a ##1 (b intersect c) ##1 d",
        ),
        // `intersect` over `not`.
        ("not a intersect b", "not (a intersect b)", "(not a) and b"),
        // `not` over `and`.
        ("not a and b", "(not a) and b", "not (a and b)"),
        // `intersect` over `and`.
        (
            "a and b intersect c",
            "a and (b intersect c)",
            "(a and b) intersect c",
        ),
        // `and` over `or`.
        ("a or b and c", "a or (b and c)", "(a or b) and c"),
        ("a and b or c", "(a and b) or c", "a and (b or c)"),
        // `or` over the implications.
        ("a or b |-> c", "(a or b) |-> c", "a or (b |-> c)"),
        ("a |=> b or c", "a |=> (b or c)", "(a |=> b) or c"),
    ] {
        assert_eq!(item(written), item(grouped), "{written}");
        assert_ne!(item(written), item(other), "{written}");
    }
}

#[test]
fn what_is_printed_reads_back_as_an_equal_item() {
    for body in [
        "a or b",
        "a or b or c",
        "a or (b or c)",
        "(a or b) or c",
        "a and b and c",
        "a intersect b intersect c",
        "(a ##1 b) and (c ##[1:2] d)",
        "(a ##1 b) intersect busy[*2:4]",
        "not (err ##1 ack)",
        "not not a",
        "not (not a and b)",
        "a ##1 (b or c) ##[1:2] d",
        "##2 (b or c)",
        "##0 (b or c)",
        "##[1:2] (a and b) ##0 c",
        "(a || b) ##1 c",
        "(a) && b",
        "a ##0 (b[*0] ##1 c)",
        "(a[*0:2] or b) ##1 c",
        "a ##1 ((b ##1 c) or d)",
        "(a ##1 b) |-> c",
        "a |-> not (b ##1 c)",
        "a |=> not b or c",
        "(a |-> b) and (c |=> d)",
        "(a |-> b) or not (c |-> d) and e",
        "not (a |-> b)",
        "(a or b) |-> (c and d)",
        "disable iff (r) (a |-> b) and c",
        "a[->1] intersect b[=2] ##1 c",
        "not a[*0:2] ##1 b",
    ] {
        let read = item(body);
        let printed = read.to_string();
        let again = parse(&printed).unwrap_or_else(|error| panic!("{printed}: {error}"));
        assert_eq!(again[0], read, "{body} printed as {printed}");
        assert_eq!(again[0].to_string(), printed, "{body}");
    }
}

#[test]
fn parentheses_that_change_nothing_give_the_flat_property() {
    for (body, flat) in [
        ("(a ##1 b) ##1 c", "a ##1 b ##1 c"),
        ("a ##1 (##1 b ##1 c)", "a ##2 b ##1 c"),
        ("(a ##1 b) |-> (c)", "a ##1 b |-> c"),
        ("((a ##1 b))", "a ##1 b"),
        ("(a |-> b)", "a |-> b"),
        ("((a) && b) ##1 (a || b)", "a && b ##1 (a || b)"),
    ] {
        assert_eq!(item(body), item(flat), "{body}");
        assert!(!matches!(item(body).property.body, Body::Composed(_)));
    }
}

#[test]
fn named_sequences_and_properties_stand_in_composed_expressions() {
    let declarations = "sequence s(x, y); x ##1 y; endsequence
        sequence t; s(a, b) or c; endsequence
        property n(x); not s(x, x); endproperty
        property i; a |-> b; endproperty
        property k; @(posedge clk) c; endproperty";
    for (used, written) in [
        ("s(a, b) and s(c, d)", "(a ##1 b) and (c ##1 d)"),
        ("t ##1 d", "(a ##1 b or c) ##1 d"),
        ("d ##2 t", "d ##2 (a ##1 b or c)"),
        ("t |-> d", "(a ##1 b or c) |-> d"),
        ("n(c) or d", "not (c ##1 c) or d"),
        ("not i", "not (a |-> b)"),
        ("i and i", "(a |-> b) and (a |-> b)"),
        ("a |-> (i and b)", "a |-> ((a |-> b) and b)"),
        ("d |-> n(c)", "d |-> not (c ##1 c)"),
        ("k and d", "c and d"),
    ] {
        let found = parse(&format!("{declarations}\n{}", source(used)))
            .unwrap_or_else(|error| panic!("{used}: {error}"));
        assert_eq!(found[0], item(written), "{used}");
    }
    let line = declarations.lines().count() + 1;
    for (more, body, kind) in [
        ("", "i |-> b", ErrorKind::BadReference),
        ("", "a ##1 (i)", ErrorKind::BadReference),
        ("", "t[->2]", ErrorKind::Unsupported(Construct::Repetition)),
        (
            "property d; disable iff (r) a; endproperty",
            "not d",
            ErrorKind::Unsupported(Construct::DisableIff),
        ),
        (
            "property o; @(posedge other) a; endproperty",
            "o or b",
            ErrorKind::Unsupported(Construct::Other),
        ),
    ] {
        let text = format!("{declarations} {more}\n{}", source(body));
        let error = parse(&text).expect_err(body);
        assert_eq!((error.kind, error.line), (kind, line), "{body}: {error}");
    }
}

#[test]
fn operators_outside_the_subset_and_misplaced_ones_keep_typed_errors() {
    let other = ErrorKind::Unsupported(Construct::Other);
    let repetition = ErrorKind::Unsupported(Construct::Repetition);
    for (body, kind) in [
        (
            "strong(a ##1 b)",
            ErrorKind::Unsupported(Construct::Liveness),
        ),
        ("(a or b)[=2]", repetition),
        ("(a ##1 b)[->1]", repetition),
        ("a intersect not b", other),
        ("a ##1 not b", other),
        ("a ##1 (not b)", other),
        ("(not a) |-> b", other),
        ("(a |-> b) |-> c", other),
        ("(a |-> b) intersect c", other),
        ("##1 (a |-> b)", other),
        ("!(a or b)", other),
        ("(a or b) && c", other),
        ("(a or b)[0]", other),
        ("$past(a ##1 b)", other),
        // A property, and a consequent, admit no empty match.
        ("b[*0:2] or c", ErrorKind::Syntax),
        ("a |-> b[*0:2] or c", ErrorKind::Syntax),
        ("not (b[*0] or c)", ErrorKind::Syntax),
        ("(a ##1 b) intersect (c ##2 d)", ErrorKind::Syntax),
        ("b[*0] and c[*0] |-> d", ErrorKind::Syntax),
        ("(a or b", ErrorKind::Syntax),
    ] {
        let error = parse(&source(body)).expect_err(body);
        assert_eq!(error.kind, kind, "{body}: {error}");
    }
}

#[test]
fn a_bad_sequence_never_occurring_fails_where_it_completes() {
    assert_eq!(
        judge("not (err ##1 ack)", &[("err", "10"), ("ack", "01")]),
        [fails(1), Holds]
    );
    // Pending while the sequence is.
    assert_eq!(
        judge("not (err ##1 ack)", &[("err", "01"), ("ack", "00")]),
        [Holds, Pending]
    );
}

#[test]
fn and_waits_for_both_and_intersect_needs_one_end() {
    let nets = [("a", "100"), ("b", "010"), ("c", "100"), ("d", "001")];
    let at_start = |body: &str| judge(body, &nets)[0];
    assert_eq!(at_start("(a ##1 b) and (c ##[1:2] d)"), Holds);
    assert_eq!(at_start("(a ##1 b) intersect (c ##[1:2] d)"), fails(1));
    // The verdicts on the prefixes of the trace: `and` is decided at 2.
    let cut = [("a", "10"), ("b", "01"), ("c", "10"), ("d", "00")];
    assert_eq!(judge("(a ##1 b) and (c ##[1:2] d)", &cut)[0], Pending);
    assert_eq!(
        judge("(a ##1 b) intersect (c ##[1:2] d)", &cut)[0],
        fails(1)
    );
    // Lengths that can no longer agree keep nothing alive.
    assert_eq!(
        judge(
            "(a ##1 b) intersect (##[0:1] c ##1 d)",
            &[("a", "11"), ("b", "11"), ("c", "00"), ("d", "11")]
        )[0],
        fails(0)
    );
    assert_eq!(at_start("(a ##1 d) or (c ##2 d)"), Holds);
    assert_eq!(at_start("(a ##1 d) or (c ##1 d)"), fails(1));
}

#[test]
fn every_end_of_a_composed_antecedent_is_an_obligation() {
    let nets = [("a", "1100"), ("b", "1100"), ("c", "1010")];
    assert_eq!(judge("a or b ##1 b |-> c", &nets)[0], fails(1));
    assert_eq!(judge("a or a ##2 !a |-> c", &nets)[0], Holds);
    assert_eq!(judge("a[*2] intersect (!a ##1 a) |-> c", &nets)[0], Vacuous);
}

#[test]
fn vacuity_passes_through_the_property_operators() {
    let nested = [("a", "111"), ("b", "011"), ("c", "001")];
    assert_eq!(
        judge("a |-> (b |-> c)", &nested),
        [Vacuous, fails(1), Holds]
    );
    let nets = [("a", "0"), ("b", "0"), ("c", "1")];
    let at = |body: &str| judge(body, &nets)[0];
    // A vacuous implication is true, so its negation fails.
    assert_eq!(at("not (a |-> b)"), fails(0));
    assert_eq!(at("not not (a |-> b)"), Vacuous);
    assert_eq!(at("(a |-> b) and (a |=> b)"), Vacuous);
    assert_eq!(at("(a |-> b) or (a |-> c)"), Vacuous);
    // Nonvacuous when an operand is (16.14.8).
    assert_eq!(at("(a |-> b) and c"), Holds);
    assert_eq!(at("(a |-> b) or (c |-> c)"), Holds);
    // True by the vacuous operand, nonvacuous by the other's match.
    assert_eq!(at("(a |-> b) or (c |-> a)"), Holds);
    assert_eq!(at("not (c |-> a)"), Holds);
    assert_eq!(at("not (a or b)"), Holds);
}

#[test]
fn disable_aborts_a_composed_attempt_only_while_it_is_pending() {
    let nets = [("a", "111"), ("b", "000"), ("r", "010")];
    let at = |body: &str| judge(&format!("disable iff (r) {body}"), &nets);
    assert_eq!(at("not (a ##1 a)"), [Vacuous, Vacuous, Pending]);
    assert_eq!(at("not a"), [fails(0), Vacuous, fails(2)]);
    assert_eq!(at("not (b ##2 a)"), [Holds, Vacuous, Holds]);
}

/// `s or s`, `s and s` and `s intersect s` match where `s` does, and
/// `not not p` judges as `p`. The composed evaluator, which shares no
/// matching code with the flat one, has to give the same verdicts.
#[test]
fn composed_spellings_of_flat_properties_are_judged_alike() {
    let sequences = [
        "a",
        "$rose(a) ##1 b",
        "$past(a) ##1 b",
        "##2 a",
        "a ##[1:3] b",
        "a[*2:3] ##1 !a",
        "a ##[0:2] b[*2]",
        "a[->2]",
        "a[=1] ##1 b",
        "a ##1 b[*0:2] ##1 a",
        "$past(a)[->1] ##1 b",
        "a ##0 b[=1]",
        "b[*0:2] ##1 a ##[0:1] b[->1:2]",
    ];
    let antecedents = ["a", "a ##[0:1] b", "a[*0:2]", "a[*0]", "a[=1:2]", "a[->1]"];
    let consequents = ["b", "##[1:2] b", "b[->1] ##1 a", "b[=1]"];
    let mut pairs = Vec::new();
    for s in sequences {
        for op in ["or", "and", "intersect"] {
            pairs.push((s.to_string(), format!("({s}) {op} ({s})")));
        }
    }
    for r in antecedents {
        for c in consequents {
            for arrow in ["|->", "|=>"] {
                if r == "a[*0]" && arrow == "|->" {
                    continue;
                }
                let flat = format!("{r} {arrow} {c}");
                pairs.push((flat.clone(), format!("not not ({flat})")));
                pairs.push((flat.clone(), format!("({flat}) and ({flat})")));
                pairs.push((
                    flat,
                    format!("(({r}) or ({r})) {arrow} (({c}) intersect ({c}))"),
                ));
            }
        }
    }
    let pairs: Vec<(Item, Item)> = pairs
        .iter()
        .flat_map(|(flat, composed)| {
            ["", "disable iff (r) "].map(|disable| {
                let composed = item(&format!("{disable}{composed}"));
                assert!(matches!(composed.property.body, Body::Composed(_)));
                (item(&format!("{disable}{flat}")), composed)
            })
        })
        .collect();
    for ticks in 1..=4 {
        for bits in 0..1u32 << (3 * ticks) {
            let trace = numbered(bits, ticks);
            for (flat, composed) in &pairs {
                assert_eq!(
                    composed.property.evaluate(&trace).unwrap(),
                    flat.property.evaluate(&trace).unwrap(),
                    "{composed} and {flat} on {trace:?}"
                );
            }
        }
    }
}

fn wires() -> (Design, Library) {
    let design = Design::parse(
        "module m(input wire a, input wire b, input wire r, output wire q); \
         assign q = a; endmodule",
    )
    .unwrap();
    let library = Library::parse("library (empty) { }").unwrap();
    (design, library)
}

fn run(items: &[Item], depth: usize) -> Report {
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let options = Options {
        depth,
        limits: Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
        ..Options::default()
    };
    check(&netlist, items, &options)
}

fn witness(cycles: &[BTreeMap<String, String>]) -> Trace {
    let mut trace = Trace::new(cycles.len());
    for name in ["a", "b", "r"] {
        let values: Vec<bool> = cycles.iter().map(|c| c[name] == "1'b1").collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

/// The antecedents of a property.
fn antecedents(item: &Item) -> Vec<SequenceExpr> {
    fn walk(property: &PropertyExpr, found: &mut Vec<SequenceExpr>) {
        match property {
            PropertyExpr::Sequence(_) => {}
            PropertyExpr::Implication { antecedent, .. } => found.push(antecedent.clone()),
            PropertyExpr::Not(inner) => walk(inner, found),
            PropertyExpr::And(of) | PropertyExpr::Or(of) => {
                of.iter().for_each(|part| walk(part, found))
            }
            other => panic!("not one of the composed bodies here: {other}"),
        }
    }
    let mut found = Vec::new();
    match &item.property.body {
        Body::Sequence(_) => {}
        Body::Implication { antecedent, .. } => found.push(SequenceExpr::Chain(antecedent.clone())),
        Body::Composed(property) => walk(property, &mut found),
    }
    found
}

/// Whether the property has no sequence outside its antecedents.
fn only_implications(property: &PropertyExpr) -> bool {
    match property {
        PropertyExpr::Sequence(_) => false,
        PropertyExpr::Implication { .. } => true,
        PropertyExpr::Not(inner) => only_implications(inner),
        PropertyExpr::And(of) | PropertyExpr::Or(of) => of.iter().all(only_implications),
        other => panic!("not one of the composed bodies here: {other}"),
    }
}

/// What the vacuity of a pass over these traces of `ticks` ticks is, by the
/// evaluator. An antecedent matches from an enabled attempt exactly when
/// `antecedent |-> 1'b0` fails there; none of those used has only an empty
/// match.
fn vacuity(item: &Item, traces: &[u32], ticks: usize) -> Antecedent {
    let mut body = item.property.clone();
    body.disable = None;
    let enabled = |bits: u32| {
        let reset = |tick: usize| bits >> (3 * tick + 2) & 1 == 1;
        (0..ticks).any(|start| match (start..ticks).find(|&tick| reset(tick)) {
            None => true,
            Some(tick) if tick == start => false,
            Some(tick) => body.evaluate(&numbered(bits, tick)).unwrap()[start] != Pending,
        })
    };
    if item.property.disable.is_some() && !traces.iter().any(|&bits| enabled(bits)) {
        return Antecedent::Disabled;
    }
    let implications_only = match &item.property.body {
        Body::Sequence(_) => false,
        Body::Implication { .. } => true,
        Body::Composed(property) => only_implications(property),
    };
    if !implications_only {
        return Antecedent::None;
    }
    let Body::Sequence(zero) = self::item("1'b0").property.body else {
        unreachable!()
    };
    let triggers: Vec<Item> = antecedents(item)
        .into_iter()
        .map(|antecedent| {
            let mut trigger = item.clone();
            trigger.property.body = Body::Composed(PropertyExpr::Implication {
                antecedent,
                overlapping: true,
                consequent: Box::new(PropertyExpr::Sequence(SequenceExpr::Chain(zero.clone()))),
            });
            trigger
        })
        .collect();
    let matched = traces.iter().any(|&bits| {
        let trace = numbered(bits, ticks);
        triggers.iter().any(|trigger| {
            trigger
                .property
                .evaluate(&trace)
                .unwrap()
                .iter()
                .any(|verdict| matches!(verdict, Verdict::Fails { .. }))
        })
    });
    if matched {
        Antecedent::Matches
    } else {
        Antecedent::NeverMatches
    }
}

/// Compares the check of an assertion and of a cover of `body` at every depth
/// up to `max` with every trace, judged by the evaluator: the bounded pass or
/// the earliest failing cycle and start, vacuity, cover reachability, and
/// what the assumptions prune.
fn against_every_trace(assumed: &str, body: &str, max: usize) {
    let all = parse(&format!(
        "{assumed} assert property (@(posedge clk) {body});"
    ))
    .unwrap_or_else(|error| panic!("{body}: {error}"));
    let (assertion, assumptions) = all.split_last().unwrap();
    let mut cover = all.clone();
    cover.last_mut().unwrap().directive = Directive::Cover;
    let mut violated = None;
    let mut reached = None;
    for depth in 0..=max {
        let ticks = depth + 1;
        let traces: Vec<u32> = (0..1u32 << (3 * ticks))
            .filter(|&bits| assumptions.is_empty() || legal(assumptions, &numbered(bits, ticks)))
            .collect();
        let first = |wanted: Verdict| {
            let mut earliest = None;
            for &bits in &traces {
                let verdicts = assertion.property.evaluate(&numbered(bits, ticks)).unwrap();
                if let Some(start) = verdicts.iter().position(|&v| v == wanted) {
                    earliest = Some(earliest.unwrap_or(start).min(start));
                    if start == 0 {
                        break;
                    }
                }
            }
            earliest.map(|start| (depth, start))
        };
        violated = violated.or_else(|| first(fails(depth)));
        reached = reached.or_else(|| first(Holds));

        let report = run(&all, depth);
        let Report::Checked { results, .. } = &report else {
            assert!(traces.is_empty(), "{body} at {depth}: {report:?}");
            continue;
        };
        assert!(!traces.is_empty(), "{body} at {depth}: {report:?}");
        match (&results[0], violated) {
            (
                Assertion::Violated {
                    cycle,
                    start,
                    cycles,
                    ..
                },
                Some(expected),
            ) => {
                assert_eq!((*cycle, *start), expected, "{assumed} {body} at {depth}");
                let trace = witness(cycles);
                assert!(legal(assumptions, &trace), "{body}");
                assert_eq!(
                    assertion.property.evaluate(&trace).unwrap()[*start],
                    fails(*cycle),
                    "{body}"
                );
            }
            (Assertion::BoundedPass { antecedent, .. }, None) => {
                let expected = vacuity(assertion, &traces, ticks);
                assert_eq!(*antecedent, expected, "{assumed} {body} at {depth}");
            }
            (found, expected) => {
                panic!("{assumed} {body} at {depth}: {found:?}, expected {expected:?}")
            }
        }

        let report = run(&cover, depth);
        let Report::Checked {
            covers: Some(covers),
            ..
        } = &report
        else {
            panic!("{body} at {depth}: {report:?}");
        };
        match (&covers.results[0], reached) {
            (
                Cover::Reached {
                    cycle,
                    start,
                    cycles,
                    ..
                },
                Some(expected),
            ) => {
                assert_eq!((*cycle, *start), expected, "cover {assumed} {body}");
                let trace = witness(cycles);
                assert!(legal(assumptions, &trace), "{body}");
                assert_eq!(
                    assertion.property.evaluate(&trace).unwrap()[*start],
                    Holds,
                    "{body}"
                );
            }
            (Cover::NotReached { .. }, None) => {}
            (found, expected) => {
                panic!("cover {assumed} {body} at {depth}: {found:?}, expected {expected:?}")
            }
        }
    }
}

/// Every body alone and under `disable iff`, at each depth through 4: all
/// traces of 1 to 5 cycles.
fn exhaustive(bodies: &[&str]) {
    for body in bodies {
        for disable in ["", "disable iff (r) "] {
            against_every_trace("", &format!("{disable}{body}"), 4);
        }
    }
}

#[test]
fn composed_sequences_match_an_exhaustive_search() {
    exhaustive(&[
        "a ##1 b or a ##[1:2] !b",
        "(a ##1 b) and (b ##[1:2] a)",
        "(a ##1 b) intersect (b ##[0:2] a)",
        "(a ##[1:3] b) intersect b[*2:3]",
        "a ##1 (b or a ##1 !a) ##1 b",
        "(a or b ##1 a) ##0 (b or !b ##1 b)",
        "a ##0 (b[*0] ##1 a) or ##2 b",
        "$rose(a) and (b ##1 $fell(a))",
        "$past(a) or $past(b) ##1 a",
    ]);
}

#[test]
fn composed_repetitions_match_an_exhaustive_search() {
    exhaustive(&[
        "(b[*0:2] ##1 a) or b[->1]",
        "a[->2] intersect b[=1]",
        "a[=1] and b[->1]",
        "(a[*0:2] and b[*0:1]) ##1 a",
        "not (a[*0:2] ##1 b)",
        "not a[->1]",
        "not (a[=1] ##1 b)",
        "(a[*0] or b[*2]) |=> a",
        "(a[->1] or b[=1:2]) |-> a",
        "a[*0:1] intersect b[*0] |=> a",
    ]);
}

#[test]
fn negated_and_combined_properties_match_an_exhaustive_search() {
    exhaustive(&[
        "not (a ##1 b)",
        "not (a ##[1:2] b)",
        "not $past(a) or not (b ##1 $past(b))",
        "a |-> not (b ##1 a)",
        "a |=> b and not a",
        "(a |-> b) and (b |=> a)",
        "(a |-> ##1 b) or (b |-> a)",
        "(a ##1 a |-> b) or (b ##[1:2] a |=> a)",
        "not (a |-> b)",
        "not ((a |-> ##1 b) or (b |=> a))",
        "(a |-> b) and not (b ##1 a)",
        "(a ##1 b or a[*2]) |-> b",
        "a ##[0:1] b intersect b[*1:2] |=> a",
    ]);
}

#[test]
fn composed_assumptions_match_an_exhaustive_search() {
    for assumed in [
        "assume property (@(posedge clk) not (a ##1 b));",
        "assume property (@(posedge clk) (a |=> b) and (b |-> !a));",
        "assume property (@(posedge clk) disable iff (r) (a ##1 a) or (##1 !a));",
        "assume property (@(posedge clk) not a);",
    ] {
        for body in [
            "not (b ##1 a)",
            "(a |-> ##1 b) or (b |-> a)",
            "a ##1 b",
            "disable iff (r) a |-> b and not a",
        ] {
            against_every_trace(assumed, body, 4);
        }
    }
}

#[test]
fn composed_disable_conditions_and_long_branches_match_an_exhaustive_search() {
    for body in [
        "disable iff (r) (a ##1 b) and (b ##[1:2] $past(a))",
        "disable iff (r) (a[->1] intersect b[=1]) |=> not (a[*0:1] ##1 b)",
        "disable iff (r) not ((a |-> ##[1:2] b) and (b[->1] |-> a))",
        "(a[*0:2] ##1 b) or (b[=2] intersect a[->1:2])",
    ] {
        against_every_trace("", body, 4);
    }
}

#[test]
fn a_violated_composed_assertion_has_a_replayed_vcd() {
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = parse(&source("not (a ##1 (b or a ##1 b))")).unwrap();
    let options = Options {
        depth: 4,
        ..Options::default()
    };
    let Report::Checked { results, .. } = check(&netlist, &items, &options) else {
        panic!("expected results");
    };
    let Assertion::Violated {
        cycle,
        start,
        ref cycles,
        ..
    } = results[0]
    else {
        panic!("{results:?}");
    };
    assert_eq!((cycle, start), (1, 0));
    // `trace::vcd` judges its replay with the evaluator before it writes.
    let vcd = trace::vcd(&netlist, &items, &options, &results[0]).expect("a replayed witness");
    assert!(!format!("{vcd:?}").is_empty());
    assert_eq!(
        items[0].property.evaluate(&witness(cycles)).unwrap()[start],
        fails(cycle)
    );
}

#[test]
fn composition_counts_toward_the_expansion_limit() {
    let many = |count: usize| vec!["a"; count].join(" or ");
    parse(&source(&many(1024))).expect("at the limit");
    for body in [
        many(1025),
        "(##[0:31] a or b) intersect ##[0:31] c".to_string(),
        "(##[0:511] a) or (##[0:512] b)".to_string(),
        "(a or b) ##[0:511] (a or b)".to_string(),
        "(##[0:511] a |-> b) and (##[0:512] a |-> b)".to_string(),
    ] {
        let error = parse(&source(&format!("\n{body}"))).expect_err(&body);
        assert_eq!(error.kind, ErrorKind::Limit, "{body}: {error}");
    }
    // Sums, where one range beside another would be refused as a product.
    parse(&source("##[0:99] a or ##[0:99] b")).expect("200 alternatives");
    // Nesting, in the text and through names.
    let nested = |count: usize| format!("{}a{}", "(not ".repeat(count), ")".repeat(count));
    let error = parse(&source(&nested(200))).expect_err("too deep");
    assert_eq!(error.kind, ErrorKind::Limit);
    let mut chained = "property p0; a; endproperty\n".to_string();
    for k in 1..80 {
        chained += &format!("property p{k}; not p{}; endproperty\n", k - 1);
    }
    let error = parse(&(chained + &source("p79"))).expect_err("too deep");
    assert_eq!(error.kind, ErrorKind::Limit);
}

#[test]
fn nested_ranges_share_consequent_attempts() {
    // Every run of ones has many ways to reach the same inner start.
    // The final zero closes every range, and no innermost antecedent matches.
    let chain = format!("{}b |-> a", "a[*1:$] |-> ".repeat(20));
    let nets = [
        ("a", "111111111111111111110"),
        ("b", "000000000000000000000"),
    ];
    assert_eq!(judge(&chain, &nets), [Vacuous; 21]);
}

#[test]
fn first_match_in_a_chain_round_trips_at_the_depth_limit() {
    // Each layer costs three levels for `not`, the group and the right
    // operand. Only the parentheses of `first_match` itself still fit.
    let count = (MAX_COMPOSITION_DEPTH - 1) / 3;
    for op in ["implies", "iff", "|->", "|=>", "#-#", "#=#"] {
        let prefix = format!("not (a {op} ").repeat(count);
        for tail in ["a ##1 first_match(b)", "first_match(b) ##1 a[*2]"] {
            let body = format!("{prefix}{tail}{}", ")".repeat(count));
            let read = item(&body);
            let printed = read.to_string();
            assert_eq!(printed, source(&body));
            assert_eq!(parse(&printed).unwrap(), [read]);
        }
    }
    // Repeating the match still requires a group around it.
    let repeated = "a ##1 (first_match(b))[*2]";
    assert_eq!(item(repeated).to_string(), source(repeated));
}

#[test]
fn conditional_arrows_round_trip_at_the_depth_limit() {
    // Each pair uses two levels, leaving two for the final sequence.
    let pairs = (MAX_COMPOSITION_DEPTH - 2) / 2;
    for arrow in ["|->", "|=>", "#-#", "#=#"] {
        let chain = format!("if (a) b {arrow} ").repeat(pairs);
        for branch in ["", " else a", " else (if (b) c)"] {
            let body = format!("{chain}a{}", branch.repeat(pairs));
            let items = parse(&format!("assume property (@(posedge clk) {body});")).unwrap();
            let printed = items[0].to_string();
            assert_eq!(parse(&printed).unwrap(), items, "{printed}");
        }
    }

    // The right operand of `implies` or `iff` can also start with `if`.
    for prefix in ["a |-> b implies if (a) ", "a #=# b iff if (a) "] {
        // A run of `not` at the end also needs just one level per operator.
        let count = (MAX_COMPOSITION_DEPTH - 2) / 4;
        let body = format!(
            "{}{}a{}",
            prefix.repeat(count),
            "not ".repeat(count),
            " else b".repeat(count)
        );
        let read = item(&body);
        assert_eq!(parse(&read.to_string()).unwrap(), [read]);
    }

    // An inner `if` must not take the outer `else` or the next operator.
    for body in [
        "if (a) (b |-> c #=# if (d) e) else f",
        "if (a) b |=> if (c) d else (e #-# if (f) g) else h",
        "if (a) b |-> c implies (if (d) e) else f",
        "a #=# (b iff (if (c) d)) implies e",
    ] {
        let read = item(body);
        assert_eq!(parse(&read.to_string()).unwrap(), [read], "{body}");
    }
}

#[test]
fn nested_arrows_share_the_composition_limits() {
    // The final property and its sequence occupy two levels.
    let deep = |count| format!("{}a", "a #-# ".repeat(count));
    let longest = item(&deep(MAX_COMPOSITION_DEPTH - 2));
    assert_eq!(
        longest.property.evaluate(&traced(&[("a", "1")])).unwrap(),
        [Holds]
    );
    let Report::Checked { results, .. } = run(std::slice::from_ref(&longest), 0) else {
        panic!("expected an assertion result");
    };
    assert!(matches!(results[0], Assertion::Violated { cycle: 0, .. }));
    assert_eq!(parse(&longest.to_string()).unwrap(), [longest]);

    let wide = |count| format!("a |=> b #-# {}", vec!["c"; count].join(" ##1 "));
    item(&wide(MAX_COMPOSED_TERMS - 2));
    // The two antecedents contribute 8 and 16 alternatives, the last sequence 8.
    item("a[*1:8] |-> ##[1:16] b #=# c[*1:8]");
    for (body, limit) in [
        (deep(MAX_COMPOSITION_DEPTH + 1), "deep"),
        (wide(MAX_COMPOSED_TERMS - 1), "terms"),
        (
            "a[*1:8] |-> ##[1:16] b #=# c[*1:9]".to_string(),
            "alternatives",
        ),
    ] {
        let error = parse(&source(&body)).expect_err(limit);
        assert_eq!(error.kind, ErrorKind::Limit, "{error}");
        assert!(error.message.contains(limit), "{error}");
    }
}

#[test]
fn rust_built_properties_are_held_to_the_limits() {
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let Body::Composed(PropertyExpr::Sequence(SequenceExpr::Or(operands))) =
        item("a or b").property.body
    else {
        panic!("an `or`");
    };
    let built = |body: PropertyExpr| {
        let mut item = item("a");
        item.property.body = Body::Composed(body);
        item
    };
    let wide = SequenceExpr::Or(vec![operands[0].clone(); 1025]);
    let mut deep = PropertyExpr::Sequence(operands[0].clone());
    for _ in 0..1000 {
        deep = PropertyExpr::Not(Box::new(deep));
    }
    let delayed = SequenceExpr::Concat(vec![(
        Delay {
            min: 2,
            max: Some(1),
        },
        operands[0].clone(),
    )]);
    let nothing = PropertyExpr::And(Vec::new());
    for (item, kind) in [
        (built(PropertyExpr::Sequence(wide)), ErrorKind::Limit),
        (built(deep), ErrorKind::Limit),
        (built(PropertyExpr::Sequence(delayed)), ErrorKind::Syntax),
        (built(nothing), ErrorKind::Syntax),
    ] {
        let mut trace = Trace::new(1);
        trace.add_bit("a", &[true]).unwrap();
        trace.add_bit("b", &[true]).unwrap();
        let error = item.property.evaluate(&trace).expect_err("refused");
        assert_eq!(error.kind, kind, "{error}");
        let report = check(&netlist, &[item], &Options::default());
        let Report::Checked { results, .. } = report else {
            panic!("expected results");
        };
        assert!(matches!(results[0], Assertion::Unknown { .. }));
    }
}

/// Operands nested in concatenations are judged once per start.
#[test]
fn nested_concatenations_share_match_ends() {
    let mut nested = "(b or r)".to_string();
    for _ in 0..20 {
        nested = format!("(a[->1] ##1 {nested})");
    }
    let item = item(&nested);
    let mut trace = Trace::new(21);
    for name in ["a", "b", "r"] {
        trace.add_bit(name, &[true; 21]).unwrap();
    }
    assert_eq!(item.property.evaluate(&trace).unwrap()[0], Holds);
    let report = run(&[item], 20);
    let Report::Checked { results, .. } = report else {
        panic!("{report:?}");
    };
    assert!(
        matches!(
            results[0],
            Assertion::Violated {
                cycle: 20,
                start: 0,
                ..
            }
        ),
        "{results:?}"
    );
}

#[test]
fn maximum_composed_chain_fits_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let chain = vec!["a"; MAX_COMPOSED_TERMS].join(" ##1 ");
            let item = item(&format!("not not (##1 {chain})"));
            assert_eq!(
                item.property.evaluate(&traced(&[("a", "11")])).unwrap()[0],
                Pending
            );
            let report = run(&[item], 1);
            let Report::Checked { results, .. } = report else {
                panic!("{report:?}");
            };
            assert!(
                matches!(
                    results[0],
                    Assertion::Violated {
                        cycle: 1,
                        start: 0,
                        ..
                    }
                ),
                "{results:?}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
