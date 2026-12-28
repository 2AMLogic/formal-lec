//! The property reader and trace evaluator against hand-worked verdicts.
//!
//! In the tables a net is a string with one character per tick, and the
//! verdicts are one token per tick: `H` holds, `V` vacuous, `P` pending and
//! `Fn` fails at tick `n`.

use formal_lec::sva::{
    parse, Body, Construct, ErrorKind, Item, SvaError, Trace, Verdict, MAX_CONSTANT_BITS,
    MAX_DEPTH, MAX_EXPANSION, MAX_TOKENS,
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
fn stable_and_changed() {
    // The first tick compares a known value with x: changed. A constant and
    // an expression without a net are stable there.
    for values in ["0", "1"] {
        let a: &[(&str, &str)] = &[("a", values)];
        check("$stable(a)", a, "F0");
        check("$changed(a)", a, "H");
        check("$stable(1'b1)", a, "H");
        check("$changed(1'b1)", a, "F0");
        check("$stable($past(a))", a, "H");
        check("$changed($past(a))", a, "F0");
        // Before tick 0 nothing changes: that is what $past reads at tick 0.
        check("$past($stable(a))", a, "H");
        check("$past($changed(a))", a, "F0");
    }
    // tick              0 1 2 3 4
    let a: &[(&str, &str)] = &[("a", "01101")];
    // a is 0 1 1 0 1 and $past(a) is x 0 1 1 0: the same value as one tick
    // earlier at tick 2 only.
    check("$stable(a)", a, "F0 F1 H F3 F4");
    check("$changed(a)", a, "H H F2 H H");
    check("$past($stable(a))", a, "H F1 F2 H F4");
    check("$past($changed(a))", a, "F0 H H F3 H");
    // $past(a) is x 0 1 1 0 and $past($past(a)) is x x 0 1 1: equal where
    // both are x, at tick 0, and at tick 3.
    check("$stable($past(a))", a, "H F1 F2 H F4");
    check("$changed($past(a))", a, "F0 H H F3 H");
    // A value that does not depend on a net never changes.
    check("$stable(a & 1'b0)", a, "H H H H H");
    // The same verdicts with both sides complemented, on every trace.
    alike("$changed(a)", "!$stable(a)");
    alike("$stable(~a)", "$stable(a)");
    alike("$changed(a ^ b)", "$changed(~(a ^ b))");
    // On a vector every bit counts: v is 0000 0001 0110 1111.
    let trace = buses();
    assert_eq!(judge("$stable(v)", &trace), "F0 F1 F2 F3");
    assert_eq!(judge("$changed(v)", &trace), "H H H H");
    // v[2:1] is 00 00 11 11: the same at tick 1 as one tick earlier.
    assert_eq!(judge("$stable(v[2:1])", &trace), "F0 H F2 H");
    // x equals x: $past(v) | 4'b0001 is xxx1 at tick 0, and again at tick 1,
    // where it reads tick 0; then 0001, which it reads at tick 3.
    assert_eq!(judge("$stable($past(v) | 4'b0001)", &trace), "H F1 H F3");
    // A disable condition reads it like any other expression: $changed(r)
    // is true at tick 0 and, r staying 0, false at tick 1.
    let trace = scalars(&[("a", "11"), ("b", "00"), ("r", "00")]);
    assert_eq!(judge("disable iff ($changed(r)) a |-> b", &trace), "V F1");
}

#[test]
fn onehot_onehot0_and_countones() {
    // v is 0000 0001 0110 1111: 0, 1, 2 and 4 of its bits are 1.
    let trace = buses();
    let check = |body: &str, expected: &str| assert_eq!(judge(body, &trace), expected, "{body}");
    check("$onehot(v)", "F0 H F2 F3");
    check("$onehot0(v)", "H H F2 F3");
    // As a Boolean, a count is true when it is not 0.
    check("$countones(v)", "F0 H H H");
    // The count has the 32 bits of an int, and compares with 32-bit
    // constants only.
    check("$countones(v) == 32'd0", "H F1 F2 F3");
    check("$countones(v) == 32'd1", "F0 H F2 F3");
    check("$countones(v) == 32'd2", "F0 F1 H F3");
    check("$countones(v) == 32'd3", "F0 F1 F2 F3");
    check("$countones(v) == 32'd4", "F0 F1 F2 H");
    check("$countones(v) != 32'd2", "H H F2 H");
    // So ~$countones(v) is all ones where no bit of v is 1, and never 1.
    check("~$countones(v) == 32'hffff_ffff", "H F1 F2 F3");
    check("~$countones(v) == 32'd1", "F0 F1 F2 F3");
    // v[2:1] is 00 00 11 11.
    check("$countones(v[2:1]) == 32'd2", "F0 F1 H H");
    check("$onehot(v[2:1])", "F0 F1 F2 F3");
    // A constant argument.
    check("$countones(4'b1011) == 32'd3", "H H H H");
    check("$onehot(4'b0100)", "H H H H");
    check("$onehot0(4'b0101)", "F0 F1 F2 F3");
    // A scalar is a count of 0 or 1.
    let a: &[(&str, &str)] = &[("a", "01")];
    assert_eq!(judge("$onehot(a)", &scalars(a)), "F0 H");
    assert_eq!(judge("$onehot0(a)", &scalars(a)), "H H");
    assert_eq!(judge("$countones(a) == 32'd1", &scalars(a)), "F0 H");
    // Before the first tick, $past(v) is xxxx: no bit is 1, which is at
    // most one. $past(v) is xxxx 0000 0001 0110.
    check("$onehot($past(v))", "F0 F1 H F3");
    check("$onehot0($past(v))", "H H H F3");
    check("$countones($past(v))", "F0 F1 H H");
    check("$countones($past(v)) == 32'd0", "H H F2 F3");
    // An x is not counted: $past(v) | 4'b0001 is xxx1 at tick 0, with one
    // bit known to be 1, and $past(v) | 4'b0011 is xx11 there, with two.
    check("$onehot($past(v) | 4'b0001)", "H H H F3");
    check("$countones($past(v) | 4'b0001) == 32'd1", "H H H F3");
    check("$onehot0($past(v) | 4'b0011)", "F0 F1 F2 F3");
    // Before tick 0 the functions judge the default value, which has no 1:
    // $onehot is false there, $onehot0 true, and the count 0.
    check("$past($onehot(v))", "F0 F1 H F3");
    check("$past($onehot0(v))", "H H H F3");
    check("$past($countones(v)) == 32'd0", "H H F2 F3");
    check("$past($countones(v)) == 32'd1", "F0 F1 H F3");
    // By the clause, on every trace: exactly one, and at most one.
    alike("$onehot(a ^ b)", "$countones(a ^ b) == 32'd1");
    alike(
        "$onehot0(a ^ b)",
        "$countones(a ^ b) == 32'd0 || $countones(a ^ b) == 32'd1",
    );
}

#[test]
fn stable_changed_onehot_and_countones_take_one_argument() {
    // A second argument of a bit vector function is not SystemVerilog: a
    // syntax error at its line.
    for body in ["$onehot(a, b)", "$onehot0(a, 1)", "$countones(v, 1'b1)"] {
        rejects(&source(body), ErrorKind::Syntax, 1);
    }
    // No argument at all is no expression.
    for name in [
        "$stable",
        "$changed",
        "$onehot",
        "$onehot0",
        "$countones",
        "$past",
    ] {
        rejects(&source(&format!("{name}()")), ErrorKind::Syntax, 1);
    }
    // Other system functions stay unsupported, at their line.
    rejects(
        "assert property (@(posedge clk) a);\nassert property (@(posedge clk) $countbits(a, 1));",
        ErrorKind::Unsupported(Construct::Other),
        2,
    );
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
    alike("a |=> b", "a |-> ##1 b");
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
        ("a ##[1:$] b", DelayRange),
        ("a ##[*] b", DelayRange),
        ("a ##[+] b", DelayRange),
        ("a ##[0:$] b", DelayRange),
        ("a [+]", Repetition),
        ("a[->1] |-> b", Repetition),
        ("a[=2]", Repetition),
        ("a[*]", Repetition),
        ("a[*1:$]", Repetition),
        // A repetition with a zero lower bound can match no tick (16.9.2.1).
        ("a[*0]", Repetition),
        ("a[*0:2] |-> b", Repetition),
        // The suffix ends a whole Boolean term of a sequence.
        ("a[*2] && b", Repetition),
        ("$past(a[*2])", Repetition),
        ("(a[*2])", Repetition),
        ("disable iff (a[*2]) b", Repetition),
        // A parenthesized sequence, repetition or not.
        ("(a ##1 b)[*2]", Other),
        ("disable iff (r) disable iff (q) a", DisableIff),
        ("a |-> disable iff (r) b", DisableIff),
        ("a disable iff (r)", DisableIff),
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
        ("a.b", Other),
        ("$isunknown(a)", Other),
        ("$past(a, 1, en)", Other),
        ("$rose(a, en)", Other),
        ("$fell(a, en)", Other),
        ("$stable(a, en)", Other),
        ("$stable(a, 1)", Other),
        ("$changed(a, @(posedge clk))", Other),
        ("a |-> @(posedge c2) b", Other),
    ];
    for (body, construct) in bodies {
        // The body starts on line 3.
        let text = format!("assert property (\n@(posedge clk)\n{body});");
        rejects(&text, ErrorKind::Unsupported(construct), 3);
    }
    let statements = [
        ("cover sequence (@(posedge clk) a);", Cover),
        ("sequence s; a ##1 b; endsequence", NamedSequence),
        ("property p; a; endproperty", NamedSequence),
        ("int x;", LocalVariable),
        ("restrict property (@(posedge clk) a);", Other),
        ("default disable iff (r);", Other),
        (
            "a: assert property (@(posedge clk) disable iff (r) a) else $error;",
            Other,
        ),
    ];
    for (statement, construct) in statements {
        let text = format!("assert property (@(posedge clk) a);\n{statement}");
        rejects(&text, ErrorKind::Unsupported(construct), 2);
    }
    // The condition stands after the clock only, and needs `iff`.
    for text in [
        "assert property (disable iff (r) @(posedge clk) a);",
        "assert property (@(posedge clk) disable (r) a);",
    ] {
        let kind = if text.contains("@(posedge clk) disable") {
            ErrorKind::Syntax
        } else {
            ErrorKind::Unsupported(DisableIff)
        };
        rejects(text, kind, 1);
    }
    // An action block stands where the `;` is expected.
    let action = "\nassert property (@(posedge clk) a) else $error;";
    rejects(action, ErrorKind::Unsupported(Other), 2);
}

#[test]
fn delay_ranges_are_written_with_both_bounds_in_order() {
    for body in [
        "a ##[2:1] b",
        "a ##[1:1:2] b",
        "a ##[1:] b",
        "a ##[:] b",
        "a ##[] b",
        "a ##[1 b",
        "a ##[1:2] ] b",
        "a ##[b:2] c",
        "a ##[1:2'b01] b",
    ] {
        rejects(&source(body), ErrorKind::Syntax, 1);
    }
    // `iff` is a word of the grammar now, and names no net.
    rejects(&source("iff"), ErrorKind::Unsupported(Construct::Other), 1);
    // The error of a range names the line the range is on.
    rejects(
        "assert property (@(posedge clk) a\n##[3:2] b);",
        ErrorKind::Syntax,
        2,
    );
    rejects(
        "assert property (@(posedge clk) a\n##[1:$] b);",
        ErrorKind::Unsupported(Construct::DelayRange),
        2,
    );
}

#[test]
fn delay_ranges_are_bounded_in_how_they_expand() {
    let bound = u32::try_from(MAX_EXPANSION).unwrap();
    // The product of the widths counts, over the antecedent and the
    // consequent together, and the error is at the range that crosses it.
    for (body, line) in [
        (format!("a ##[0:{}] b", bound), 1),
        (format!("a ##[1:{}] b", bound + 1), 1),
        ("a ##[0:31] b ##[0:32] c".to_string(), 1),
        ("a ##[0:9] b ##[0:9] c ##[0:9] d\n##[0:1] e".to_string(), 2),
        ("a ##[0:100] b |-> c\n##[0:100] d".to_string(), 2),
        ("a ##[0:4294967295] b".to_string(), 1),
        (
            "a ##[4294967294:4294967295] b ##[0:4294967295] c".to_string(),
            1,
        ),
    ] {
        rejects(&source(&body), ErrorKind::Limit, line);
    }
    for body in [
        format!("a ##[1:{}] b", bound),
        "a ##[0:31] b ##[0:31] c".to_string(),
        "a ##[0:9] b ##[0:9] c ##[0:9] d".to_string(),
        "a ##[0:31] b |-> c ##[0:31] d".to_string(),
        "a ##[4294967294:4294967295] b".to_string(),
    ] {
        let items = parse(&source(&body)).unwrap_or_else(|error| panic!("{body}: {error}"));
        let trace = scalars(&[("a", "1"), ("b", "1"), ("c", "1"), ("d", "1"), ("e", "1")]);
        items[0].property.evaluate(&trace).unwrap();
    }
}

#[test]
fn delay_ranges_in_a_sequence() {
    // tick         0 1 2 3 4
    // a at s, then b at s+1 or s+2.
    let ab: &[(&str, &str)] = &[("a", "11111"), ("b", "01100")];
    // s=0: b1=0, b2=1: one alternative false and a later one true holds.
    // s=2: b3=0 and b4=0: all false fails at the last one's tick.
    // s=3: b4=0 and b5 past the end: cut, with none matched: pending.
    check("a ##[1:2] b", ab, "H H F4 P P");
    // A leading range.
    let b: &[(&str, &str)] = &[("b", "0010")];
    check("##[1:2] b", b, "H H P P");
    // The range starts at the tick before it: `a ##[0:1] b`.
    let ab: &[(&str, &str)] = &[("a", "1011"), ("b", "0101")];
    check("a ##[0:1] b", ab, "H F1 H H");
    // Two ranges: the death of the last alternative decides the tick.
    // tick         0 1 2 3 4
    let abc: &[(&str, &str)] = &[("a", "11111"), ("b", "00100"), ("c", "11100")];
    // s=0: b1=0; b2=1 then c3=0. The last alternative dies in 3.
    check("a ##[1:2] b ##1 c", abc, "F3 F3 F4 P P");
    // A false term before the range ends every alternative at once, but an
    // alternative past the end still keeps the attempt pending.
    let abc: &[(&str, &str)] = &[("a", "11011"), ("b", "11111"), ("c", "11111")];
    check("a ##[1:2] b ##[1:2] c", abc, "H H F2 P P");
    // `##[m:m]` is `##m`, on every trace.
    alike("a ##[2:2] b", "a ##2 b");
    alike("##[0:0] a", "a");
    alike("a ##[1:1] b ##[0:0] b", "a ##1 b ##0 b");
}

#[test]
fn delay_ranges_in_an_antecedent() {
    // tick         0 1 2 3 4
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01100"), ("c", "11011")];
    // From 0 the antecedent matches at 1 and at 2: two obligations, and
    // the second one fails in 2.
    check("a ##[1:2] b |-> c", abc, "F2 V V V V");
    // One cycle later for `|=>`, with the obligation of the first match
    // holding and the one of the second failing.
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01100"), ("c", "11101")];
    check("a ##[1:2] b |=> c", abc, "F3 V V V V");
    // No match is vacuous.
    let abc: &[(&str, &str)] = &[("a", "1000"), ("b", "0000"), ("c", "1111")];
    check("a ##[1:2] b |-> c", abc, "V V V V");
    check("a ##[1:2] b |=> c", abc, "V V V V");
    // A failed early alternative with a later one past the end of the
    // trace is pending, not vacuous: from 2 and from 3 here.
    let abc: &[(&str, &str)] = &[("a", "1111"), ("b", "0000"), ("c", "1111")];
    check("a ##[1:2] b |-> c", abc, "V V P P");
    check("a ##[1:2] b |=> c", abc, "V V P P");
    // One match, whose obligation holds.
    let abc: &[(&str, &str)] = &[("a", "1000"), ("b", "0100"), ("c", "1111")];
    check("a ##[1:2] b |-> c", abc, "H V V V");
    // A matched obligation does not decide an attempt with a later
    // alternative past the end either.
    let abc: &[(&str, &str)] = &[("a", "10"), ("b", "01"), ("c", "11")];
    check("a ##[1:2] b |-> c", abc, "P V");
    // tick         0 1 2 3
    let abc: &[(&str, &str)] = &[("a", "1000"), ("b", "0110"), ("c", "1101")];
    // Obligations at 1 (c1=1) and 2 (c2=0): fails in 2.
    check("a ##[1:2] b |-> c", abc, "F2 V V V");
    // The earliest failure of the obligations is the failure: c1=0.
    let abc: &[(&str, &str)] = &[("a", "1000"), ("b", "0110"), ("c", "1011")];
    check("a ##[1:2] b |-> c", abc, "F1 V V V");
    // A range in the consequent: c at the match or one tick later.
    // tick         0 1 2 3 4
    let abc: &[(&str, &str)] = &[("a", "11111"), ("b", "11100"), ("c", "00100")];
    // s=0: c0=0 and c1=0: fails at the last one's tick. s=1: c1=0, c2=1:
    // holds. s=3, s=4: b is false.
    check("a |-> b ##[0:1] c", abc, "F1 H H F3 F4");
    // An obligation past the end keeps the attempt pending; a failing one
    // fails it.
    let abc: &[(&str, &str)] = &[("a", "100"), ("c", "010")];
    check("a |=> c ##[1:2] c", abc, "P V V");
    let abc: &[(&str, &str)] = &[("a", "1000"), ("c", "0100")];
    check("a |=> c ##[1:2] c", abc, "F3 V V V");
}

#[test]
fn repetitions_are_written_with_constant_bounds() {
    // The suffix follows the whole Boolean term, after an operand of any
    // kind, and a range of one count is that count.
    assert_eq!(item("(a)[*2]"), item("a[*2]"));
    assert_eq!(item("a[*2:2] ##1 b[*1:1]"), item("a[*2] ##1 b"));
    for body in [
        "a[*2:1]",
        "a[*1:]",
        "a[*:]",
        "a[*1",
        "a[*1:2] ]",
        "a[*b:2]",
        "a[*1:2'b01]",
        "a[*1:2:3]",
    ] {
        rejects(&source(body), ErrorKind::Syntax, 1);
    }
    // The error of a repetition names the line it is on.
    rejects(
        "assert property (@(posedge clk) a\n[*3:2]);",
        ErrorKind::Syntax,
        2,
    );
    rejects(
        "assert property (@(posedge clk) a\n##1 b[*0:2]);",
        ErrorKind::Unsupported(Construct::Repetition),
        2,
    );
    rejects(
        "assert property (@(posedge clk) a[*4294967296]);",
        ErrorKind::Limit,
        1,
    );
}

#[test]
fn repetitions_are_bounded_in_how_they_expand() {
    let bound = u32::try_from(MAX_EXPANSION).unwrap();
    // The width of a repetition counts with the widths of the delay ranges,
    // over the antecedent and the consequent together, and the error is at
    // the range that crosses the limit.
    for (body, line) in [
        (format!("a[*1:{}]", bound + 1), 1),
        ("a[*1:32] ##1 b[*1:33]".to_string(), 1),
        ("a ##[0:31] b[*1:33]".to_string(), 1),
        ("a[*1:31] |-> b[*1:34]\n##1 c".to_string(), 1),
        ("a[*1:4294967295]".to_string(), 1),
        ("a[*2:4294967295]".to_string(), 1),
    ] {
        rejects(&source(&body), ErrorKind::Limit, line);
    }
    for body in [
        format!("a[*1:{}]", bound),
        "a[*1:32] ##1 b[*1:32]".to_string(),
        "a ##[0:31] b[*1:32]".to_string(),
        "a[*1:31] |-> b[*1:32] ##1 c".to_string(),
        "a[*4294967295]".to_string(),
        "a[*4294967294:4294967295]".to_string(),
    ] {
        let items = parse(&source(&body)).unwrap_or_else(|error| panic!("{body}: {error}"));
        let trace = scalars(&[("a", "1"), ("b", "1"), ("c", "1")]);
        items[0].property.evaluate(&trace).unwrap();
    }
}

#[test]
fn huge_repetitions_do_not_overflow() {
    let a: &[(&str, &str)] = &[("a", "11")];
    // No attempt of a count near 2^32 is decided on any trace.
    check("a[*4294967295]", a, "P P");
    check("a[*4294967294:4294967295]", a, "P P");
    check("a ##4294967295 a[*2]", a, "P P");
    check("a[*2] ##4294967295 a", a, "P P");
    check("a[*4294967295] |-> a", a, "P P");
    check("a |-> a[*4294967295]", a, "P P");
    // A term that is false is decided at its first read, whatever the count.
    check("$past(a, 4294967295)[*4294967295]", a, "F0 F1");
}

#[test]
fn repetition_in_a_sequence() {
    // tick         0 1 2 3 4
    let b: &[(&str, &str)] = &[("b", "11101")];
    // b[*3] reads b at s, s+1 and s+2: it holds from 0 and 1, fails at the
    // first false read from 2 and 3, and is cut from 4.
    check("b[*3]", b, "H F3 F3 F3 P");
    // b[*2:3] holds as soon as two reads hold, as from 1, even though the
    // third read fails there.
    check("b[*2:3]", b, "H H F3 F3 P");
    // tick         0 1 2 3 4
    let b: &[(&str, &str)] = &[("b", "11011")];
    // From 0, two reads hold and the third fails: the attempt holds. From
    // 3, two reads hold and the third lies past the end.
    check("b[*2:3]", b, "H F2 F2 H P");
    // A term after the repetition. The obligation of the two-read match
    // fails from 0, and the one of the three-read match holds.
    // tick         0 1 2 3 4
    let bc: &[(&str, &str)] = &[("b", "11101"), ("c", "00011")];
    check("b[*2:3] ##1 c", bc, "H H F3 F3 P");
    // Every obligation fails: at the tick the last one dies.
    let bc: &[(&str, &str)] = &[("b", "11101"), ("c", "00101")];
    check("b[*2:3] ##1 c", bc, "H F3 F3 F3 P");
    // A delay range before a repetition: b twice, one or two ticks later.
    // tick         0 1 2 3 4
    let b: &[(&str, &str)] = &[("b", "01100")];
    check("##[1:2] b[*2]", b, "H F3 F4 P P");
    // The whole Boolean term is repeated, whatever its operands.
    let ab: &[(&str, &str)] = &[("a", "10110"), ("b", "01111")];
    check("a && b[*2]", ab, "F0 F1 H F4 F4");
    check("(a && b)[*2]", ab, "F0 F1 H F4 F4");
    // A constant term reads no net: the attempt from 2 is cut before `1'b0`.
    check("1'b1[*3] ##1 1'b0", b, "F3 F4 P P P");
}

#[test]
fn repetition_in_an_antecedent() {
    // tick         0 1 2 3 4
    // From 0, b is held twice, and three times from 1: one obligation of
    // the consequent at 2, then two, at 2 and 3.
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01100"), ("c", "11011")];
    check("a ##1 b[*2:3] |-> c", abc, "F2 V V V V");
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01100"), ("c", "11101")];
    check("a ##1 b[*2:3] |-> c", abc, "H V V V V");
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01110"), ("c", "11101")];
    // Two obligations: c at 2 holds, c at 3 fails.
    check("a ##1 b[*2:3] |-> c", abc, "F3 V V V V");
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01110"), ("c", "11110")];
    check("a ##1 b[*2:3] |-> c", abc, "H V V V V");
    // The same one tick later for `|=>`: c at 3 and at 4.
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01110"), ("c", "11111")];
    check("a ##1 b[*2:3] |=> c", abc, "H V V V V");
    let abc: &[(&str, &str)] = &[("a", "10000"), ("b", "01110"), ("c", "11001")];
    check("a ##1 b[*2:3] |=> c", abc, "F3 V V V V");
    // A repeated first term of the antecedent.
    // tick         0 1 2 3 4
    let bc: &[(&str, &str)] = &[("b", "11100"), ("c", "11011")];
    // From 0 the antecedent matches at 1 and at 2; the second obligation
    // fails. From 1 it matches at 2 only, and that obligation fails.
    check("b[*2:3] |-> c", bc, "F2 F2 V V V");
    // One tick later, the obligation of the match at 1 fails and the one of
    // the match at 2 holds.
    check("b[*2:3] |=> c", bc, "F2 H V V V");
    // Every antecedent alternative false is vacuous; one that lies past the
    // end keeps the attempt pending, with or without an obligation that
    // already holds.
    let bc: &[(&str, &str)] = &[("b", "101"), ("c", "111")];
    check("b[*2:3] |-> c", bc, "V V P");
    let bc: &[(&str, &str)] = &[("b", "11"), ("c", "01")];
    check("b[*2:3] |-> c", bc, "P P");
    let bc: &[(&str, &str)] = &[("b", "10"), ("c", "01")];
    check("b[*2:3] |-> c", bc, "V V");
    // A repetition in the consequent.
    // tick         0 1 2 3 4
    let abc: &[(&str, &str)] = &[("a", "11110"), ("b", "11100")];
    check("a |-> b[*2:3]", abc, "H H F3 F3 V");
    check("a |=> b[*2:3]", abc, "H F3 F3 F4 V");
    // A consequent holds once one of its alternatives has matched, though
    // a longer one lies past the end.
    let abc: &[(&str, &str)] = &[("a", "10"), ("b", "11")];
    check("a |-> b[*2:3]", abc, "H V");
}

#[test]
fn repetition_under_a_disable_condition() {
    // disable iff (r) a |-> b[*3]: the attempt from 0 reads b at 0, 1 and 2.
    let case = |b: &str, r: &str| {
        let trace = scalars(&[("a", "10000"), ("b", b), ("r", r)]);
        judge("disable iff (r) a |-> b[*3]", &trace)
    };
    // Nothing is disabled while the condition is false.
    assert_eq!(case("11011", "00000"), "F2 V V V V");
    assert_eq!(case("11101", "00000"), "H V V V V");
    // True while the attempt is pending, through the tick of its last read,
    // rescues a failure and discards a match alike.
    assert_eq!(case("11011", "01000"), "V V V V V");
    assert_eq!(case("11011", "00100"), "V V V V V");
    assert_eq!(case("11101", "00100"), "V V V V V");
    // True only after the attempt is decided: the verdict stands.
    assert_eq!(case("11011", "00010"), "F2 V V V V");
    assert_eq!(case("11101", "00010"), "H V V V V");
    // A pending attempt, cut by the end of the trace, is disabled too.
    let trace = scalars(&[("a", "10"), ("b", "11"), ("r", "01")]);
    assert_eq!(judge("disable iff (r) a |-> b[*3]", &trace), "V V");
}

/// Two spellings of a range repetition, combined as the obligations of one
/// antecedent: both must hold, the earliest failure fails, and what is
/// undecided keeps the attempt pending.
fn both(first: Verdict, second: Verdict) -> Verdict {
    match (first, second) {
        (Verdict::Fails { tick: a }, Verdict::Fails { tick: b }) => {
            Verdict::Fails { tick: a.min(b) }
        }
        (Verdict::Fails { tick }, _) | (_, Verdict::Fails { tick }) => Verdict::Fails { tick },
        (Verdict::Pending, _) | (_, Verdict::Pending) => Verdict::Pending,
        (Verdict::Vacuous, Verdict::Vacuous) => Verdict::Vacuous,
        _ => Verdict::Holds,
    }
}

/// Two spellings combined as the alternatives of one attempt, behind an
/// antecedent with a single match: either may hold, both must fail for the
/// attempt to fail, and an undecided one keeps it pending.
fn either(first: Verdict, second: Verdict) -> Verdict {
    match (first, second) {
        (Verdict::Holds, _) | (_, Verdict::Holds) => Verdict::Holds,
        (Verdict::Fails { tick: a }, Verdict::Fails { tick: b }) => {
            Verdict::Fails { tick: a.max(b) }
        }
        (Verdict::Pending, _) | (_, Verdict::Pending) => Verdict::Pending,
        (Verdict::Vacuous, Verdict::Vacuous) => Verdict::Vacuous,
        // Behind one antecedent, either both spellings are vacuous or neither.
        _ => unreachable!(),
    }
}

/// A body with a range repetition `[*m:n]`, and its two spellings `[*m]`
/// and `[*n]`, on every trace of up to five ticks over three nets: the
/// verdicts of the body are those of the spellings, combined. A disable
/// condition is left out: it aborts the attempt of the body while either
/// spelling is still pending, which no combination of decided spellings
/// says.
fn alternatives(body: &str, short: &str, long: &str, combine: fn(Verdict, Verdict) -> Verdict) {
    let (body, short, long) = (item(body), item(short), item(long));
    let (shown, shown_short, shown_long) = (body.to_string(), short.to_string(), long.to_string());
    for length in 0..=5 {
        for pattern in 0..1u32 << (3 * length) {
            let mut trace = Trace::new(length);
            for (net, name) in ["a", "b", "c"].into_iter().enumerate() {
                let values: Vec<bool> = (0..length)
                    .map(|tick| pattern >> (net * length + tick) & 1 == 1)
                    .collect();
                trace.add_bit(name, &values).unwrap();
            }
            let of_short = short.property.evaluate(&trace).unwrap();
            let of_long = long.property.evaluate(&trace).unwrap();
            let expected: Vec<Verdict> = of_short
                .iter()
                .zip(&of_long)
                .map(|(&first, &second)| combine(first, second))
                .collect();
            assert_eq!(
                body.property.evaluate(&trace).unwrap(),
                expected,
                "{shown}, against {shown_short} giving {of_short:?} and {shown_long} giving {of_long:?}, length {length}, pattern {pattern}"
            );
        }
    }
}

#[test]
fn a_fixed_repetition_is_its_written_out_sequence() {
    alike("b[*3]", "b ##1 b ##1 b");
    alike("b[*2]", "b ##1 b");
    alike("b[*1]", "b");
    alike("b[*2:2]", "b[*2]");
    alike("b[*3] |-> a", "b ##1 b ##1 b |-> a");
    alike("b[*3] |=> a", "b ##1 b ##1 b |=> a");
    alike("a |-> b[*3]", "a |-> b ##1 b ##1 b");
    alike("a |=> b[*2] ##1 a", "a |=> b ##1 b ##1 a");
    alike("a ##1 b[*2] |-> a ##2 a", "a ##1 b ##1 b |-> a ##2 a");
    alike("##[1:2] a[*2]", "##[1:2] a ##1 a");
    alike(
        "a ##[0:1] b[*3] ##[2:3] a",
        "a ##[0:1] b ##1 b ##1 b ##[2:3] a",
    );
    alike("a && b[*2]", "a && b ##1 a && b");
    alike("a && b[*2]", "(a && b)[*2]");
    alike("!a[*2] |-> b", "!a ##1 !a |-> b");
    alike("$rose(a)[*2] |-> b", "$rose(a) ##1 $rose(a) |-> b");
    alike("$stable(a)[*2] |-> b", "$stable(a) ##1 $stable(a) |-> b");
    alike(
        "$countones(4'b0101)[*2] |-> b",
        "$countones(4'b0101) ##1 $countones(4'b0101) |-> b",
    );
    alike(
        "disable iff (b) a[*3] |-> b",
        "disable iff (b) a ##1 a ##1 a |-> b",
    );
    alike(
        "disable iff (a) a ##1 b[*2:2]",
        "disable iff (a) a ##1 b ##1 b",
    );
}

#[test]
fn a_range_repetition_is_its_written_out_alternatives() {
    // As a bare sequence, and as a consequent behind an antecedent with one
    // match, either spelling may hold.
    alternatives("b[*2:3]", "b[*2]", "b[*3]", either);
    alternatives("b[*1:3]", "b[*1]", "b[*3]", either);
    alternatives("##[1:2] b[*2:3]", "##[1:2] b[*2]", "##[1:2] b[*3]", either);
    alternatives("a |-> b[*2:3]", "a |-> b[*2]", "a |-> b[*3]", either);
    alternatives("a |=> b[*2:3]", "a |=> b[*2]", "a |=> b[*3]", either);
    alternatives(
        "a |-> b[*2:3] ##1 c",
        "a |-> b[*2] ##1 c",
        "a |-> b[*3] ##1 c",
        either,
    );
    alternatives(
        "a |-> b ##[1:2] c[*2:3]",
        "a |-> b ##[1:2] c[*2]",
        "a |-> b ##[1:2] c[*3]",
        either,
    );
    // As an antecedent, every match of either spelling is an obligation,
    // so both must hold.
    alternatives("b[*2:3] |-> c", "b[*2] |-> c", "b[*3] |-> c", both);
    alternatives("b[*2:3] |=> c", "b[*2] |=> c", "b[*3] |=> c", both);
    alternatives(
        "a ##1 b[*2:3] |-> c",
        "a ##1 b[*2] |-> c",
        "a ##1 b[*3] |-> c",
        both,
    );
    alternatives(
        "a ##[1:2] b[*2:3] |=> c",
        "a ##[1:2] b[*2] |=> c",
        "a ##[1:2] b[*3] |=> c",
        both,
    );
    alternatives(
        "a ##1 b[*2:3] ##1 c |-> b",
        "a ##1 b[*2] ##1 c |-> b",
        "a ##1 b[*3] ##1 c |-> b",
        both,
    );
}

#[test]
fn disable_iff_disables_an_attempt_that_is_still_pending() {
    // a |=> b ##1 c: the attempt from 0 reads b in 1 and c in 2.
    let case = |b: &str, c: &str, r: &str| {
        let trace = scalars(&[("a", "10000"), ("b", b), ("c", c), ("r", r)]);
        judge("disable iff (r) a |=> b ##1 c", &trace)
    };
    // Nothing is disabled while the condition is false.
    assert_eq!(case("01111", "11111", "00000"), "H V V V V");
    // The condition true at the start tick, while the attempt is pending,
    // and at the tick it would have completed: disabled, and vacuous.
    assert_eq!(case("01111", "11111", "10000"), "V V V V V");
    assert_eq!(case("01111", "11111", "01000"), "V V V V V");
    assert_eq!(case("01111", "11111", "00100"), "V V V V V");
    // True only after the attempt is decided: it holds as before.
    assert_eq!(case("01111", "11111", "00010"), "H V V V V");
    // c false in 2: the attempt fails there.
    assert_eq!(case("01111", "11011", "00000"), "F2 V V V V");
    // The condition true at that very tick, or while pending, rescues it.
    assert_eq!(case("01111", "11011", "00100"), "V V V V V");
    assert_eq!(case("01111", "11011", "01000"), "V V V V V");
    assert_eq!(case("01111", "11011", "10000"), "V V V V V");
    // True only after the failure: the attempt stays failed.
    assert_eq!(case("01111", "11011", "00010"), "F2 V V V V");
    assert_eq!(case("01111", "11011", "00001"), "F2 V V V V");
    // A pending attempt, cut by the end of the trace, is disabled too.
    let trace = scalars(&[("a", "10"), ("b", "01"), ("c", "00"), ("r", "01")]);
    assert_eq!(judge("disable iff (r) a |=> b ##1 c", &trace), "V V");
    let trace = scalars(&[("a", "10"), ("b", "01"), ("c", "00"), ("r", "00")]);
    assert_eq!(judge("disable iff (r) a |=> b ##1 c", &trace), "P V");
    // A sequence property is disabled the same way: b ##1 c.
    let trace = scalars(&[("b", "0110"), ("c", "0010"), ("r", "0100")]);
    // s=0: b0=0 fails in 0. s=1: would hold in 2, but r1=1. s=2: c3=0
    // fails in 3. s=3: b3=0 fails in 3.
    assert_eq!(judge("disable iff (r) b ##1 c", &trace), "F0 V F3 F3");
    // An antecedent that cannot match is vacuous, disabled or not, and a
    // condition true at the start disables only that attempt.
    let trace = scalars(&[("a", "0111"), ("b", "0000"), ("r", "1000")]);
    assert_eq!(judge("disable iff (r) a |-> b", &trace), "V F1 F2 F3");
    // `assert` and `assume` are disabled alike.
    let trace = scalars(&[("a", "1111"), ("b", "0000"), ("r", "0110")]);
    let assert = item("disable iff (r) a |-> b");
    let assume = parse("assume property (@(posedge clk) disable iff (r) a |-> b);")
        .unwrap()
        .remove(0);
    assert_eq!(
        show(&assert.property.evaluate(&trace).unwrap()),
        "F0 V V F3"
    );
    assert_eq!(
        show(&assume.property.evaluate(&trace).unwrap()),
        show(&assert.property.evaluate(&trace).unwrap())
    );
}

#[test]
fn extending_a_trace_cannot_revive_an_aborted_antecedent() {
    let body = "disable iff (r) ##[0:2] a |-> b";
    check(body, &[("a", "1"), ("b", "1"), ("r", "0")], "P");
    check(body, &[("a", "10"), ("b", "10"), ("r", "01")], "V V");
    check(body, &[("a", "100"), ("b", "100"), ("r", "010")], "V V P");
    // The last alternative is ruled out at tick 2. A disable at 3 is too late.
    check(
        body,
        &[("a", "1000"), ("b", "1000"), ("r", "0001")],
        "H V V V",
    );
}

#[test]
fn the_disable_condition_is_read_like_any_other_expression() {
    // An x is not true: at tick 0, $past(r) disables nothing.
    let trace = scalars(&[("a", "11"), ("b", "00"), ("r", "10")]);
    assert_eq!(judge("disable iff ($past(r)) a |-> b", &trace), "F0 V");
    assert_eq!(
        judge("disable iff ($past(r) == 1'b1) a |-> b", &trace),
        "F0 V"
    );
    assert_eq!(
        judge("disable iff ($past(r) == 1'b0) a |-> b", &trace),
        "F0 F1"
    );
    // Any Boolean expression, and a multi-bit one is true when a bit is.
    let trace = scalars(&[("a", "1111"), ("b", "0000"), ("r", "0111")]);
    assert_eq!(judge("disable iff (!r) a |-> b", &trace), "V F1 F2 F3");
    assert_eq!(
        judge("disable iff ((r) || 1'b0) a |-> b", &trace),
        "F0 V V V"
    );
    let trace = buses();
    let first = |body: &str| item(body).property.evaluate(&trace).unwrap()[0];
    // v is 0000 at tick 0 and 0001 at tick 1: a vector disables from 1 on.
    assert_eq!(first("disable iff (v) 1'b0"), Verdict::Fails { tick: 0 });
    assert_eq!(first("disable iff (v[0]) 1'b0"), Verdict::Fails { tick: 0 });
    // A name the trace lacks is an error at its line, whatever the trace.
    let error = item("disable iff (nothing)\na |-> b")
        .property
        .evaluate(&Trace::new(0))
        .unwrap_err();
    assert_eq!((error.kind, error.line), (ErrorKind::UnknownNet, 1));
    // The condition is bound before the trace length matters, like the body.
    let error = item("disable iff (v[4] == 3'b0)\na |-> b")
        .property
        .evaluate(&trace)
        .unwrap_err();
    assert_eq!((error.kind, error.line), (ErrorKind::BadSelect, 1));
}

/// Two bodies give the same verdicts on every trace of up to six ticks
/// over two nets.
fn alike(first: &str, second: &str) {
    let (first, second) = (item(first), item(second));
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
                first.property.evaluate(&trace),
                second.property.evaluate(&trace),
                "{first} and {second}, length {length}, pattern {pattern}"
            );
        }
    }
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
        "a < 1",
        "a >= 4'sd1",
        "$countones(a) <= 2",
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
    for (open, close) in [
        ("(", ")"),
        ("!", ""),
        ("$past(", ")"),
        ("$rose(", ")"),
        ("$stable(", ")"),
        ("$countones(", ")"),
    ] {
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
        "a || b && c | d ^ e & f == g < h",
        "a < b <= c > d >= e",
        "a < (b <= c) && (a == b) < c && a == (b == c) > d",
        "(a & b) < ~c && ~(a < b) != !(c >= d)",
        "a <= b |-> c >= d",
        "a > b |=> c < d",
        "(a || b) && (c | d) ^ e & (f != g)",
        "a & (b & c) & d",
        "(a == b) == (c == d)",
        "!(a && b) || ~~c",
        "v[3] == w[7:4] && v[0:0] != 8'd200",
        "v == 70'h3f_0000_0000_0000_0001 || v == 3'o5 || v == 5'b0",
        "$past(a) && $past(a ^ b, 7) && $rose(!a) && $fell($past(b, 1))",
        "$stable(a) && $changed($past(v, 2) ^ w[1:2]) && $onehot(v) && !$onehot0($past(v))",
        "$countones(v | 4'hf) == 32'd3 && $countones($rose(a)) != 32'h0",
        "disable iff ($stable(r) || $changed(q[1])) a ##[1:1] b",
        "disable iff (r) ##[1:3] a ##[0:2] b |=> ##[2:2] c",
        "disable iff ($past(r, 2) || !q[1] && v[3:2] == 2'b01) a ##[1:1] b",
        "disable iff ((r)) a ##[4294967294:4294967295] b",
        "a[*3] ##1 b[*2:4] |-> ##[1:2] c[*1:3] ##0 d",
        "a && b[*2:3] |=> !a[*2]",
        "$rose(a)[*2] |-> $past(b, 3)[*1:2]",
        "(a)[*2] ##1 v[3:2][*4] ##2 w[*4294967295]",
        "disable iff (r) 1'b1[*2:5] ##1 a[*4294967294:4294967295]",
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
    // A range of one delay or one count prints as that delay or count, and
    // the first term keeps a range that starts at 0.
    assert_eq!(
        item("disable iff (r) ##[1:3] a ##[0:2] b |=> ##[2:2] c").to_string(),
        "assert property (@(posedge clk) disable iff (r) ##[1:3] a ##[0:2] b |=> ##2 c);"
    );
    assert_eq!(
        item("##[0:0] a ##[0:0] b").to_string(),
        "assert property (@(posedge clk) a ##0 b);"
    );
    assert_eq!(
        item("##[0:1] a").to_string(),
        "assert property (@(posedge clk) ##[0:1] a);"
    );
    // A repetition of one count prints as nothing, a range of one count as
    // that count, and the parentheses around a Boolean term do not come back.
    assert_eq!(
        item("a[*3:3] ##1 (b && c)[*1:1] |-> ##[1:2] d[*1]").to_string(),
        "assert property (@(posedge clk) a[*3] ##1 b && c |-> ##[1:2] d);"
    );
    assert_eq!(
        item("disable iff ((r)) a[*4294967294:4294967295] ##[1:1] (b)[*1:2]").to_string(),
        "assert property (@(posedge clk) disable iff (r) a[*4294967294:4294967295] ##1 b[*1:2]);"
    );
    // The comparison is not blind to grouping, to the operator, to a bound
    // of a range, to a repetition or to the disable condition.
    assert_ne!(item("a & (b & c)"), item("(a & b) & c"));
    assert_ne!(item("a |-> b"), item("a |=> b"));
    assert_ne!(item("a ##[1:2] b"), item("a ##[1:3] b"));
    assert_ne!(item("a ##[1:2] b"), item("a ##[2:2] b"));
    assert_ne!(item("a[*2]"), item("a[*3]"));
    assert_ne!(item("a[*2:3]"), item("a[*2:4]"));
    assert_ne!(item("a[*2:3]"), item("a[*3:3]"));
    assert_ne!(item("a[*2]"), item("a"));
    assert_ne!(item("a && b[*2]"), item("a && b"));
    assert_ne!(item("a ##1 b[*2]"), item("a[*2] ##1 b"));
    assert_ne!(item("disable iff (r) a"), item("a"));
    assert_ne!(item("disable iff (r) a"), item("disable iff (!r) a"));
}

#[test]
fn relational_operators_bind_tighter_than_equality_and_associate_left() {
    let same = |a: &str, b: &str| assert_eq!(item(a), item(b), "{a} and {b}");
    for op in ["<", "<=", ">", ">="] {
        same(&format!("a == b {op} c"), &format!("a == (b {op} c)"));
        same(&format!("a {op} b != c"), &format!("(a {op} b) != c"));
        same(&format!("a & b {op} c"), &format!("a & (b {op} c)"));
        same(&format!("!a {op} ~b"), &format!("(!a) {op} (~b)"));
        same(&format!("a {op} b {op} c"), &format!("(a {op} b) {op} c"));
        assert_ne!(
            item(&format!("a {op} b {op} c")),
            item(&format!("a {op} (b {op} c)"))
        );
    }
    same("a < b <= c > d >= e", "(((a < b) <= c) > d) >= e");
    // The arrows are still read as arrows.
    for (body, overlapping) in [("a<=b|->c>=d", true), ("a<=b|=>c>=d", false)] {
        let Body::Implication {
            overlapping: found, ..
        } = item(body).property.body
        else {
            panic!("{body}")
        };
        assert_eq!(found, overlapping);
    }
}

/// Whether `body` holds at tick 0 of a one-tick trace of the one-bit `a`,
/// the descending `v[3:0]` and the ascending `w[0:2]`.
fn holds(body: &str, a: bool, v: &str, w: &str) -> bool {
    let mut trace = Trace::new(1);
    trace.add_bit("a", &[a]).unwrap();
    trace.add_bus("v", (3, 0), vec![bits(v)]).unwrap();
    trace.add_bus("w", (0, 2), vec![bits(w)]).unwrap();
    item(body).property.evaluate(&trace).unwrap()[0] == Verdict::Holds
}

#[test]
fn the_width_of_a_comparison_reaches_its_operands() {
    for a in [false, true] {
        let is = |body: &str, expected: bool| {
            assert_eq!(holds(body, a, "0101", "011"), expected, "{body}, a = {a}");
        };
        // `~a` is read in four bits: 1111 or 1110.
        is("~a == 4'd0", false);
        is("~a < 4'd2", false);
        is("4'd2 > ~a", false);
        is("~a >= 4'he", true);
        is("~~a == 4'd1", a);
        is("(~a & 4'b1100) == 4'b1100", true);
        is("(~a ^ v) == 4'b1010", !a);
        is("(a | ~w[2]) == 4'b1110", !a);
        // The fill of an inner operator carries through the outer one.
        is("(~a | w[0:1]) == 4'hf", a || !a);
        is("(~a & w[0:1]) == 4'h0", a);
        // A self-determined result is extended before an outer `~`.
        is("~(!a) == 4'd0", false);
        is("~(a == 1'b1) > 4'hd", true);
        is("~(a < 1'b1) > 4'hd", true);
        is("~(a && a) > 4'hd", true);
        is("~$rose(a) > 4'hd", true);
        is("~$onehot(a) > 4'hd", true);
        is("$past(~a, 1) == 4'd0", false);
        // At the top level, and under `!`, `&&` and `||`, `~a` is one bit.
        is("~a", !a);
        is("~a && 1'b1", !a);
        is("!~a", a);
        is("~a || 4'd0", !a);
    }
}

#[test]
fn relational_operators_compare_unequal_widths_unsigned() {
    let is = |body: &str, expected: bool| {
        assert_eq!(holds(body, true, "0101", "011"), expected, "{body}");
    };
    // v is 5 and w is 3; v[1:0] is 1 and w[0:1] is 1.
    is("w < v", true);
    is("w > v", false);
    is("v <= w", false);
    is("v >= w", true);
    is("v[1:0] <= w[0:1]", true);
    is("v[1:0] >= w[0:1]", true);
    is("v[1:0] < w[0:1]", false);
    is("v[1:0] > w[0:1]", false);
    is("v[3:2] < w[1:2]", true);
    is("a < v", true);
    is("v < 3'd5", false);
    is("v <= 3'd5", true);
    is("v > 8'd4", true);
    is("v < 40'h80_0000_0000", true);
    is("v == 8'd5", true);
    is("w != 1'b1", true);
}

#[test]
fn comparisons_of_counts_are_signed_only_between_two_counts() {
    let is = |body: &str, expected: bool| {
        assert_eq!(holds(body, true, "0101", "011"), expected, "{body}");
    };
    // $countones(v) is 2 and $countones(w) is 2.
    is("$countones(v) <= 4'd2", true);
    is("$countones(v) < 4'd2", false);
    is("$countones(v) == 4'd2", true);
    is("$countones(v) <= $countones(w)", true);
    // Both signed: ~2 is -3.
    is("~$countones(v) < $countones(w)", true);
    is("$countones(w) > ~$countones(v)", true);
    is("~$countones(v) >= $countones(w)", false);
    is("$past(~$countones(a), 1) < $countones(w)", true);
    is("(~$countones(v) & ~$countones(w)) < $countones(w)", true);
    is("(~$countones(v) | $countones(w)) < $countones(w)", true);
    is("(~$countones(v) ^ $countones(a)) < $countones(w)", true);
    // One unsigned operand makes the comparison unsigned.
    is("~$countones(v) < 4'd2", false);
    is("~$countones(v) > v", true);
    is("(~$countones(v) | 1'b0) < $countones(w)", false);
    is("~$countones(v) < $onehot(w)", false);
    // The count is extended, with zeros, before `~` applies.
    is("~$countones(v) == 40'hff_ffff_fffd", true);
}

#[test]
fn before_the_first_tick_an_unknown_bit_makes_a_relation_unknown() {
    let trace = buses();
    let first = |body: &str| item(body).property.evaluate(&trace).unwrap()[0];
    let fails = Verdict::Fails { tick: 0 };
    for body in [
        "$past(v) < 4'd1",
        "$past(v) >= 4'd0",
        "($past(v) | 4'b1000) > 4'd0",
        "$past(v[0]) <= 4'hf",
    ] {
        assert_eq!(first(body), fails, "{body}");
        assert_eq!(first(&format!("!({body})")), fails, "!({body})");
    }
    // A known bit decides an equality, one added by extension too.
    assert_eq!(first("$past(v[0]) != 4'b0010"), Verdict::Holds);
    assert_eq!(first("!(~$past(v[0]) == 4'd0)"), Verdict::Holds);
    // Every bit of `$past(v) & 1'b0` is 0, those extended included.
    assert_eq!(first("($past(v) & 4'd0) <= 1'b0"), Verdict::Holds);
    assert_eq!(first("$countones($past(v)) < 1'b1"), Verdict::Holds);
}
