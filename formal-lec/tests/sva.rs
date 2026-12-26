//! The property reader and trace evaluator against hand-worked verdicts.
//!
//! In the tables a net is a string with one character per tick, and the
//! verdicts are one token per tick: `H` holds, `V` vacuous, `P` pending and
//! `Fn` fails at tick `n`.

use formal_lec::sva::{
    parse, Construct, ErrorKind, Item, SvaError, Trace, Verdict, MAX_CONSTANT_BITS, MAX_DEPTH,
    MAX_TOKENS,
};

fn source(body: &str) -> String {
    format!("assert property (@(posedge clk) {body});")
}

fn item(body: &str) -> Item {
    parse(&source(body)).unwrap().remove(0)
}

fn bits(text: &str) -> Vec<bool> {
    text.chars().map(|c| c == '1').collect()
}

fn scalars(nets: &[(&str, &str)]) -> Trace {
    let mut trace = Trace::new(nets.first().map_or(0, |net| net.1.len()));
    for (name, values) in nets {
        trace.add_bit(name, &bits(values)).unwrap();
    }
    trace
}

fn show(verdicts: &[Verdict]) -> String {
    let token = |v: &Verdict| match v {
        Verdict::Holds => "H".to_string(),
        Verdict::Vacuous => "V".to_string(),
        Verdict::Pending => "P".to_string(),
        Verdict::Fails { tick } => format!("F{tick}"),
    };
    verdicts.iter().map(token).collect::<Vec<_>>().join(" ")
}

fn judge(body: &str, trace: &Trace) -> String {
    show(&item(body).property.evaluate(trace).unwrap())
}

#[track_caller]
fn check(body: &str, nets: &[(&str, &str)], expected: &str) {
    assert_eq!(judge(body, &scalars(nets)), expected, "{body} on {nets:?}");
}

#[test]
fn boolean_operators() {
    // tick      0 1 2 3
    let ab: &[(&str, &str)] = &[("a", "0011"), ("b", "0101")];
    // A plain term holds where it is true and fails at its own tick.
    check("a", ab, "F0 F1 H H");
    // ! and ~ of one bit: true where a = 0.
    check("!a", ab, "H H F2 F3");
    check("~a", ab, "H H F2 F3");
    // && and &: true only at tick 3.
    check("a && b", ab, "F0 F1 F2 H");
    check("a & b", ab, "F0 F1 F2 H");
    // || and |: false only at tick 0.
    check("a || b", ab, "F0 H H H");
    check("a | b", ab, "F0 H H H");
    // ^ and !=: the bits differ at ticks 1 and 2.
    check("a ^ b", ab, "F0 H H F3");
    check("a != b", ab, "F0 H H F3");
    // ==: the bits agree at ticks 0 and 3.
    check("a == b", ab, "H F1 F2 H");
    // == binds tighter than &: a & (b == a), true at tick 3 only. The other
    // grouping, (a & b) == a, would also hold at ticks 0 and 1.
    check("a & b == a", ab, "F0 F1 F2 H");
    // && binds tighter than ||: 1 at tick 0 because of the constant.
    check("1'b1 || a && b", ab, "H H H H");
    check("(1'b1 || a) && b", ab, "F0 H F2 H");
}

/// A four-bit bus `v[3:0]` with the values 0000, 0001, 0110, 1111, and a bus
/// `w[0:3]` declared the other way round with the same values.
fn buses() -> Trace {
    let values: Vec<Vec<bool>> = ["0000", "0001", "0110", "1111"].map(bits).to_vec();
    let mut trace = Trace::new(4);
    trace.add_bus("v", (3, 0), values.clone()).unwrap();
    trace.add_bus("w", (0, 3), values).unwrap();
    trace
}

#[test]
fn vectors_selects_and_constants() {
    let trace = buses();
    let check = |body: &str, expected: &str| assert_eq!(judge(body, &trace), expected, "{body}");
    // A vector is true when any bit is 1: not at tick 0.
    check("v", "F0 H H H");
    check("!v", "H F1 F2 F3");
    // ~v is zero only when v is all ones.
    check("~v", "H H H F3");
    // v[0] is the rightmost bit: 0 1 0 1. w[0] is the leftmost: 0 0 0 1.
    check("v[0]", "F0 H F2 H");
    check("w[0]", "F0 F1 F2 H");
    // v[2:1] reads 00 00 11 11; w[1:2] reads the same two middle bits.
    check("v[2:1] == 2'b11", "F0 F1 H H");
    check("w[1:2] == 2'b11", "F0 F1 H H");
    // One value in every base.
    check("v == 4'b0110", "F0 F1 H F3");
    check("v == 4'o06", "F0 F1 H F3");
    check("v == 4'd6", "F0 F1 H F3");
    check("v == 4 'h 6", "F0 F1 H F3");
    // Bitwise on vectors: (v & 0101) is 0000 0001 0100 0101.
    check("(v & 4'b0101) == 4'b0101", "F0 F1 F2 H");
    // (v | 1001) is 1001 1001 1111 1111.
    check("(v | 4'b1001) == 4'hf", "F0 F1 H H");
    // (v ^ 0110) is 0110 0111 0000 1001.
    check("v ^ 4'b0110", "H H F2 H");
    // && and || take operands of any widths.
    check("v && v[0]", "F0 H F2 H");
}

#[test]
fn selects_use_declared_indices_for_signed_and_unsigned_bus_ranges() {
    let mut trace = Trace::new(1);
    let word = vec![bits("1100")];
    trace
        .add_bus_with_signed_bounds("down", (1, -2), word.clone())
        .unwrap();
    trace
        .add_bus_with_signed_bounds("up", (-2, 1), word.clone())
        .unwrap();
    trace
        .add_bus("high", (u32::MAX, u32::MAX - 3), word)
        .unwrap();
    assert_eq!(judge("down[1:0] == 2'b11", &trace), "H");
    assert_eq!(judge("up[0:1] == 2'b00", &trace), "H");
    assert_eq!(judge("high[4294967295:4294967294] == 2'b11", &trace), "H");
}

#[test]
fn delays() {
    // tick         0 1 2 3 4
    let ab: &[(&str, &str)] = &[("a", "11010"), ("b", "01100")];
    // s: a at s, then b at s+1.
    // 0: a0=1, b1=1. 1: a1=1, b2=1. 2: a2=0. 3: a3=1, b4=0. 4: a4=0.
    check("a ##1 b", ab, "H H F2 F4 F4");
    // a at s, b at s+2. 0: b2=1. 1: b3=0. 3: a3=1, b5 is past the end.
    check("a ##2 b", ab, "H F3 F2 P F4");
    // ##0 reads both at s: a&&b is true at tick 1 only. At tick 2, a is 0.
    check("a ##0 b", ab, "F0 H F2 F3 F4");
    // A leading ##1 reads b one tick after the start.
    check("##1 b", ab, "H H F3 F4 P");
    check("##0 b", ab, "F0 H H F3 F4");
    // Three terms: a@s, b@s+1, a@s+2.
    // 0: a0, b1, a2=0 -> F2. 1: a1, b2, a3=1 -> H.
    check("a ##1 b ##1 a", ab, "F2 H F2 F4 F4");
}

#[test]
fn overlapping_implication() {
    // tick         0 1 2 3
    let ab: &[(&str, &str)] = &[("a", "0110"), ("b", "0101")];
    // a is false at 0 and 3 (vacuous); b is read at the same tick.
    check("a |-> b", ab, "V H F2 V");
    // The consequent is a sequence: b@s, then b@s+2. At 1: b1=1, b3=1.
    // At 2: b2=0 fails at 2.
    check("a |-> b ##2 b", ab, "V H F2 V");
    // The antecedent is a sequence: a@s, a@s+1, then b at s+1, where the
    // antecedent ended. Only s=1 matches a twice (a1, a2), and b2=0.
    // At s=2, a3=0: vacuous.
    check("a ##1 a |-> b", ab, "V F2 V V");
}

#[test]
fn non_overlapping_implication() {
    // tick         0 1 2 3
    let ab: &[(&str, &str)] = &[("a", "0111"), ("b", "0010")];
    // b is read one tick after a match. 0: vacuous. 1: b2=1. 2: b3=0.
    // 3: tick 4 is past the end.
    check("a |=> b", ab, "V H F3 P");
    // The match of a ##1 a ends at s+1, so b is read at s+2.
    // 1: a1, a2, b3=0. 2: a2, a3, b4 past the end. 3: a4 past the end.
    check("a ##1 a |=> b", ab, "V F3 P P");
}

#[test]
fn past() {
    // tick              0 1 2 3
    let a: &[(&str, &str)] = &[("a", "1010")];
    // $past(a) is x, 1, 0, 1; x is not true.
    check("$past(a)", a, "F0 H F2 H");
    check("$past(a, 1)", a, "F0 H F2 H");
    // $past(a, 2) is x, x, 1, 0.
    check("$past(a, 2)", a, "F0 F1 H F3");
    // $past of an expression: !a is 0 1 0 1, so its past is x 0 1 0.
    check("$past(!a)", a, "F0 F1 H F3");
    // Nested: two ticks back, as $past(a, 2).
    check("$past($past(a))", a, "F0 F1 H F3");
}

#[test]
fn rose_and_fell() {
    // tick              0 1 2 3 4
    let a: &[(&str, &str)] = &[("a", "01101")];
    // Rises at 1 (0->1) and 4; tick 0 is x->0, not a rise.
    check("$rose(a)", a, "F0 H F2 F3 H");
    // Falls at 0 (x->0) and 3 (1->0).
    check("$fell(a)", a, "H F1 F2 H F4");
    // On a vector only the least significant bit counts.
    // v[0] is 0 1 0 1.
    let trace = buses();
    assert_eq!(judge("$rose(v)", &trace), "F0 H F2 H");
    assert_eq!(judge("$fell(v)", &trace), "H F1 H F3");
}

#[test]
fn first_tick_of_sampled_value_functions() {
    let zero: &[(&str, &str)] = &[("a", "0")];
    let one: &[(&str, &str)] = &[("a", "1")];
    for a in [zero, one] {
        // $past(a) is x: neither it, its negation nor a comparison with it
        // is true.
        check("$past(a)", a, "F0");
        check("!$past(a)", a, "F0");
        check("~$past(a)", a, "F0");
        check("$past(a) == 1'b0", a, "F0");
        check("$past(a) != 1'b0", a, "F0");
        // Known operands decide, as in the four-state tables.
        check("!($past(a) & 1'b0)", a, "H");
        check("$past(a) | 1'b1", a, "H");
        check("$past(a) || 1'b1", a, "H");
        check("!($past(a) && 1'b0)", a, "H");
        // The default value of an expression without nets is its value.
        check("$past(1'b1)", a, "H");
        // Nothing changes before the first tick.
        check("$past($rose(a))", a, "F0");
        check("!$past($fell(a))", a, "H");
        check("$rose($past(a))", a, "F0");
        check("$fell($past(a))", a, "F0");
    }
    // x to 0 is a fall and not a rise; x to 1 is a rise and not a fall.
    check("$rose(a)", zero, "F0");
    check("$fell(a)", zero, "H");
    check("$rose(a)", one, "H");
    check("$fell(a)", one, "F0");
}

#[test]
fn a_known_differing_bit_decides_a_comparison_with_x() {
    // At tick 0, $past(v) | 4'b0001 is xxx1.
    let trace = buses();
    let first = |body: &str| item(body).property.evaluate(&trace).unwrap()[0];
    let fails = Verdict::Fails { tick: 0 };
    // Bit 0 is known and differs from 0, so != is true and == is false.
    assert_eq!(first("($past(v) | 4'b0001) != 4'b0000"), Verdict::Holds);
    assert_eq!(first("!(($past(v) | 4'b0001) == 4'b0000)"), Verdict::Holds);
    // No known bit differs from 1111: both are x.
    assert_eq!(first("($past(v) | 4'b0001) == 4'b1111"), fails);
    assert_eq!(first("($past(v) | 4'b0001) != 4'b1111"), fails);
    // One known 1 makes a vector true.
    assert_eq!(first("$past(v) | 4'b0001"), Verdict::Holds);
}

#[test]
fn a_cut_attempt_is_pending_and_nothing_else() {
    // Negative control: counting Pending as a failure or as holding changes
    // one of these verdicts.
    let trace = scalars(&[("a", "11"), ("b", "11")]);
    for body in ["a |=> b", "a ##1 b", "##1 b"] {
        let verdicts = item(body).property.evaluate(&trace).unwrap();
        assert_eq!(verdicts[1], Verdict::Pending, "{body}");
        assert_ne!(verdicts[1], Verdict::Holds);
        assert!(!matches!(verdicts[1], Verdict::Fails { .. }));
    }
}

#[test]
fn an_antecedent_that_never_matches_is_vacuous() {
    let trace = scalars(&[("a", "000"), ("b", "000")]);
    assert_eq!(judge("a |-> b", &trace), "V V V");
    assert_eq!(judge("a |=> b", &trace), "V V V");
    // False already at its first term, although later terms would be past
    // the end.
    assert_eq!(judge("a ##5 a |-> b", &trace), "V V V");
    // Undecided at the end is pending, not vacuous: a is true, and the
    // second term lies past the end for the last attempt.
    let trace = scalars(&[("a", "001"), ("b", "000")]);
    assert_eq!(judge("a ##1 b |-> b", &trace), "V V P");
}

#[test]
fn non_overlapping_equals_a_delay_of_one() {
    let (next, delayed) = (item("a |=> b"), item("a |-> ##1 b"));
    for length in 0..=6 {
        for pattern in 0..1u32 << (2 * length) {
            let mut trace = Trace::new(length);
            for (net, name) in ["a", "b"].into_iter().enumerate() {
                let values: Vec<bool> = (0..length)
                    .map(|tick| pattern >> (net * length + tick) & 1 == 1)
                    .collect();
                trace.add_bit(name, &values).unwrap();
            }
            assert_eq!(
                next.property.evaluate(&trace),
                delayed.property.evaluate(&trace),
                "length {length}, pattern {pattern}"
            );
        }
    }
}

#[test]
fn huge_delays_do_not_overflow() {
    let a: &[(&str, &str)] = &[("a", "11")];
    check("##4294967295 a", a, "P P");
    check("a ##4294967295 a ##4294967295 a", a, "P P");
    check("$past(a, 4294967295)", a, "F0 F1");
    for body in ["##4294967296 a", "$past(a, 99999999999999999999)"] {
        assert_eq!(parse(&source(body)).unwrap_err().kind, ErrorKind::Limit);
    }
}

#[test]
fn items_labels_edges_and_lines() {
    let text = "// two items\n\
                first: assert property (@(posedge clk) a);\n\
                /* a\n comment */ assume property\r\n(@(negedge ck2)\n a |=> b);";
    let items = parse(text).unwrap();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0].line, 2);
    assert_eq!(items[0].label.as_deref(), Some("first"));
    assert_eq!(items[1].line, 4);
    assert_eq!(
        items[1].to_string(),
        "assume property (@(negedge ck2) a |=> b);"
    );
    assert!(parse("").unwrap().is_empty());
}

#[track_caller]
fn rejects(text: &str, kind: ErrorKind, line: usize) {
    let SvaError {
        kind: found,
        line: at,
        message,
    } = parse(text).expect_err(text);
    assert_eq!((found, at), (kind, line), "{text:?}: {message}");
}

#[test]
fn unsupported_constructs_are_typed_errors_at_their_line() {
    use Construct::*;
    let bodies = [
        ("a ##[1:2] b", DelayRange),
        ("a ##[*] b", DelayRange),
        ("a[*2]", Repetition),
        ("a [+]", Repetition),
        ("a[->1] |-> b", Repetition),
        ("a[=2]", Repetition),
        ("(a)[*2]", Repetition),
        ("$rose(a)[*2]", Repetition),
        ("disable iff (r) a", DisableIff),
        ("(a, x = b) |-> c", LocalVariable),
        ("(a && b, x++) |-> c", LocalVariable),
        ("s1(a) |-> b", NamedSequence),
        ("s_eventually a", Liveness),
        ("a |-> eventually b", Liveness),
        ("a until b", Liveness),
        ("a |-> nexttime b", Liveness),
        ("strong(a ##1 b)", Liveness),
        ("not a", Other),
        ("a and b", Other),
        ("a throughout b", Other),
        ("(a ##1 b) |-> c", Other),
        ("(a |-> b)", Other),
        ("a |-> b |-> c", Other),
        ("a #-# b", Other),
        ("a === b", Other),
        ("a < b", Other),
        ("a.b", Other),
        ("$stable(a)", Other),
        ("$past(a, 1, en)", Other),
        ("a |-> @(posedge c2) b", Other),
    ];
    for (body, construct) in bodies {
        // The body starts on line 3.
        let text = format!("assert property (\n@(posedge clk)\n{body});");
        rejects(&text, ErrorKind::Unsupported(construct), 3);
    }
    let statements = [
        ("cover property (@(posedge clk) a);", Cover),
        ("sequence s; a ##1 b; endsequence", NamedSequence),
        ("property p; a; endproperty", NamedSequence),
        ("int x;", LocalVariable),
        ("restrict property (@(posedge clk) a);", Other),
    ];
    for (statement, construct) in statements {
        let text = format!("assert property (@(posedge clk) a);\n{statement}");
        rejects(&text, ErrorKind::Unsupported(construct), 2);
    }
    // An action block stands where the `;` is expected.
    let action = "\nassert property (@(posedge clk) a) else $error;";
    rejects(action, ErrorKind::Unsupported(Other), 2);
}

#[test]
fn bad_constants_and_syntax() {
    for body in [
        "a == 1",
        "a == 'b1",
        "a == '0",
        "a == 1'bx",
        "a == 4'hz",
        "a == 4'sd1",
        "a == 2'd4",
        "a == 0'b0",
    ] {
        rejects(&source(body), ErrorKind::BadConstant, 1);
    }
    for text in [
        "assert property (@(posedge clk) );",
        "assert property (@(posedge clk) a)",
        "assert property (a);",
        "assert property (@(clk) a);",
        "assert (a);",
        "assert property (@(posedge clk) a ##b c);",
        "assert property (@(posedge clk) $past(a, 0));",
        "assert property (@(posedge clk) a[b]);",
        "assert property (@(posedge clk) &a);",
        "p: assert property (@(posedge clk) a); p: assert property (@(posedge clk) a);",
        "/* open",
        "\u{e9}",
    ] {
        rejects(text, ErrorKind::Syntax, 1);
    }
}

#[test]
fn binding_errors_name_their_line() {
    let trace = buses();
    let cases = [
        ("nothing", ErrorKind::UnknownNet),
        ("v == 3'b0", ErrorKind::WidthMismatch),
        ("v != w[0]", ErrorKind::WidthMismatch),
        ("v & 1'b1", ErrorKind::WidthMismatch),
        ("v[4]", ErrorKind::BadSelect),
        ("v[0:1]", ErrorKind::BadSelect),
        ("w[1:0]", ErrorKind::BadSelect),
    ];
    let mut empty = Trace::new(0);
    empty.add_bus("v", (3, 0), Vec::new()).unwrap();
    empty.add_bus("w", (0, 3), Vec::new()).unwrap();
    for (body, kind) in cases {
        let item = item(&format!("v |-> ##9\n{body}"));
        // The trace length does not matter.
        for trace in [&trace, &empty] {
            let error = item.property.evaluate(trace).unwrap_err();
            assert_eq!((error.kind, error.line), (kind, 2), "{body}");
        }
    }
    let scalar = scalars(&[("a", "1")]);
    let error = item("a[0]").property.evaluate(&scalar).unwrap_err();
    assert_eq!(error.kind, ErrorKind::BadSelect);
}

#[test]
fn a_trace_rejects_inconsistent_nets() {
    let mut trace = Trace::new(2);
    assert!(trace.add_bit("a", &[true]).is_err());
    assert!(trace.add_bus("v", (1, 0), vec![vec![true]; 2]).is_err());
    trace.add_bit("a", &[true, false]).unwrap();
    assert!(trace.add_bit("a", &[true, false]).is_err());
}

/// Runs on the 2 MiB stack of a test thread.
#[test]
fn long_and_deep_input_is_an_error_not_an_overflow() {
    let deep = |open: &str, close: &str, n: usize| {
        source(&format!("{}a{}", open.repeat(n), close.repeat(n)))
    };
    let trace = scalars(&[("a", "1")]);
    for (open, close) in [("(", ")"), ("!", ""), ("$past(", ")"), ("$rose(", ")")] {
        // A leaf counts towards the height of the tree, parentheses do not.
        let most = if open == "(" {
            MAX_DEPTH
        } else {
            MAX_DEPTH - 1
        };
        let item = parse(&deep(open, close, most)).unwrap().remove(0);
        // Everything that walks the tree copes with the deepest one.
        item.property.evaluate(&trace).unwrap();
        assert_eq!(parse(&item.clone().to_string()).unwrap(), [item]);
        for n in [most + 1, 20_000] {
            rejects(&deep(open, close, n), ErrorKind::Limit, 1);
        }
    }
    let chain = |n: usize| source(&vec!["a"; n].join(" & "));
    let item = parse(&chain(MAX_DEPTH)).unwrap().remove(0);
    item.property.evaluate(&trace).unwrap();
    assert_eq!(parse(&item.to_string()).unwrap(), [item]);
    rejects(&chain(MAX_DEPTH + 1), ErrorKind::Limit, 1);
    // Long: too many tokens, and constants too wide in all.
    rejects(&"a ".repeat(MAX_TOKENS + 1), ErrorKind::Limit, 1);
    let wide = format!("{MAX_CONSTANT_BITS}'h0 == 1'b0");
    rejects(&source(&wide), ErrorKind::Limit, 1);
}

#[test]
fn printing_and_reading_again_gives_the_same_tree() {
    let bodies = [
        "a",
        "##0 a",
        "##3 a ##0 b |-> ##1 c",
        "a |=> b ##2 !c",
        "a || b && c | d ^ e & f == g",
        "(a || b) && (c | d) ^ e & (f != g)",
        "a & (b & c) & d",
        "(a == b) == (c == d)",
        "!(a && b) || ~~c",
        "v[3] == w[7:4] && v[0:0] != 8'd200",
        "v == 70'h3f_0000_0000_0000_0001 || v == 3'o5 || v == 5'b0",
        "$past(a) && $past(a ^ b, 7) && $rose(!a) && $fell($past(b, 1))",
    ];
    for body in bodies {
        for text in [
            source(body),
            format!("l_1: assume property (@(negedge c) {body});"),
        ] {
            let first = parse(&text).unwrap();
            let printed = first[0].to_string();
            assert_eq!(parse(&printed).unwrap(), first, "{printed}");
        }
    }
    // The comparison is not blind to grouping or to the operator.
    assert_ne!(item("a & (b & c)"), item("(a & b) & c"));
    assert_ne!(item("a |-> b"), item("a |=> b"));
}
