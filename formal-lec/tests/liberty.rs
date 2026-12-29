//! The Liberty front end against original cell fixtures.

use formal_lec::frontend::liberty::{
    Direction, Expr, LibertyError, Library, Reference, Sequential,
};

const COMBINATIONAL: &str = include_str!("../fixtures/liberty/combinational.lib");
const SEQUENTIAL: &str = include_str!("../fixtures/liberty/sequential.lib");

fn error(line: usize, message: &str) -> LibertyError {
    LibertyError {
        line,
        message: message.to_owned(),
    }
}

fn state(symbol: &str) -> String {
    symbol.to_owned()
}

/// Evaluates `function` on every assignment to its supports, in lexicographic
/// order, with the first support as the most significant bit.
fn truth_table(function: &Expr) -> String {
    let supports: Vec<&str> = function.supports().into_iter().collect();
    (0..1usize << supports.len())
        .map(|pattern| {
            let value = |name: &str| {
                let bit = supports.len() - 1 - supports.iter().position(|s| *s == name).unwrap();
                pattern >> bit & 1 == 1
            };
            if function.evaluate(value) {
                '1'
            } else {
                '0'
            }
        })
        .collect()
}

fn output(library: &Library, cell: &str, pin: &str) -> Expr {
    library
        .cell(cell)
        .unwrap()
        .pin(pin)
        .unwrap()
        .function()
        .unwrap()
        .clone()
}

fn sorted<'a>(items: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    items.collect()
}

/// Wraps a cell listing so that `body` starts on line 2 of the library.
fn wrap(body: &str) -> String {
    format!("library ( diag ) {{\n{body}}}\n")
}

fn diagnostic(body: &str) -> Result<Library, LibertyError> {
    Library::parse(&wrap(body))
}

#[test]
fn fixtures_cover_every_function_operator_and_sequential_attribute() {
    for operator in ["!", "'", "*", "&", "+", "|", "^", "(", ")"] {
        assert!(
            COMBINATIONAL.contains(operator),
            "combinational.lib lost operator {operator:?}"
        );
    }
    for attribute in [
        "next_state",
        "clocked_on",
        "data_in",
        "enable",
        "clear",
        "preset",
    ] {
        assert!(
            SEQUENTIAL.contains(&format!("{attribute} :")),
            "sequential.lib lost attribute {attribute}"
        );
    }
}

#[test]
fn functions_evaluate_to_fixed_truth_tables() {
    let library = Library::parse(COMBINATIONAL).unwrap();
    assert_eq!(library.name(), "lec_comb_fixture");
    let cases = [
        ("INV", "Y", vec!["A"], "10"),
        ("INV_POSTFIX", "Y", vec!["A"], "10"),
        ("AND_STAR", "Y", vec!["A", "B"], "0001"),
        ("AND_AMP", "Y", vec!["A", "B"], "0001"),
        ("AND_SPACE", "Y", vec!["A", "B"], "0001"),
        ("OR_PLUS", "Y", vec!["A", "B"], "0111"),
        ("OR_PIPE", "Y", vec!["A", "B"], "0111"),
        ("XOR", "Y", vec!["A", "B"], "0110"),
        ("NAND_PARENS", "Y", vec!["A", "B"], "1110"),
        ("NOR_PARENS", "Y", vec!["A", "B"], "1000"),
        ("OR_OF_AND", "Y", vec!["A", "B", "C"], "00011111"),
        ("AND_OF_OR", "Y", vec!["A", "B", "C"], "00010101"),
        ("XOR_OF_AND", "Y", vec!["A", "B", "C"], "01010110"),
        ("AND_OF_XOR", "Y", vec!["A", "B", "C"], "00000110"),
        ("AND_SPACE_OF_XOR", "Y", vec!["A", "B", "C"], "00000110"),
        ("XOR_OF_OR", "Y", vec!["A", "B", "C"], "01111101"),
        ("OR_OF_XOR", "Y", vec!["A", "B", "C"], "01111000"),
        ("OR_OF_AND_SPACE", "Y", vec!["A", "B", "C"], "01010111"),
        ("MIXED", "Y", vec!["A", "B", "C", "D"], "1111011001100110"),
        ("MIXED_SPACE", "Y", vec!["A", "B", "C"], "00101010"),
        ("TIE_LO", "Y", vec![], "0"),
        ("TIE_HI", "Y", vec![], "1"),
        ("SPLIT", "N1", vec!["A", "B"], "0001"),
        ("SPLIT", "Y", vec!["C", "N1"], "0111"),
        ("BUSY", "Y", vec!["A"], "01"),
    ];
    for (cell, pin, supports, table) in cases {
        let function = output(&library, cell, pin);
        assert_eq!(
            sorted(function.supports().into_iter()),
            supports,
            "{cell}.{pin} supports"
        );
        assert_eq!(truth_table(&function), table, "{cell}.{pin}");
    }
}

#[test]
fn parentheses_group_against_operator_precedence() {
    let library = Library::parse(COMBINATIONAL).unwrap();
    // NOT > XOR > AND > OR: each flat function parses as its own name says,
    // and differs from the opposite parenthesized grouping.
    let pairs = [
        ("AND_OF_XOR", "A & B ^ C", "XOR_OF_AND", "(A & B) ^ C"),
        ("XOR_OF_OR", "A ^ B | C", "OR_OF_XOR", "A ^ (B | C)"),
        ("OR_OF_AND", "A | B & C", "AND_OF_OR", "(A | B) & C"),
    ];
    for (flat, flat_text, grouped, grouped_text) in pairs {
        let flat_function = output(&library, flat, "Y");
        let grouped_function = output(&library, grouped, "Y");
        assert_eq!(flat_function.to_string(), flat_text, "{flat}");
        assert_eq!(grouped_function.to_string(), grouped_text, "{grouped}");
        assert_ne!(
            truth_table(&flat_function),
            truth_table(&grouped_function),
            "{flat} and {grouped} must be different groupings"
        );
    }
    // A blank space is AND at the binding strength of * and &: each
    // space-separated function equals its explicit "&" form, whether read
    // from the fixture or on its own.
    let spaced = [
        ("AND_SPACE", "A B", "A & B"),
        ("AND_SPACE_OF_XOR", "A B ^ C", "A & B ^ C"),
        ("OR_OF_AND_SPACE", "A B | C", "A & B | C"),
        ("MIXED_SPACE", "(A | B) C'", "(A | B) & !C"),
    ];
    for (cell, text, explicit) in spaced {
        let explicit = Expr::parse(explicit).unwrap();
        assert_eq!(output(&library, cell, "Y"), explicit, "{cell}");
        assert_eq!(Expr::parse(text).unwrap(), explicit, "{text}");
    }
    // Against XOR and OR it binds as an explicit AND does.
    for (text, other) in [("A B ^ C", "(A & B) ^ C"), ("A B | C", "A & (B | C)")] {
        assert_ne!(
            truth_table(&Expr::parse(text).unwrap()),
            truth_table(&Expr::parse(other).unwrap()),
            "{text} must bind like its explicit AND"
        );
    }
    let printed = [
        ("A' + !B * C", "!A | !B & C"),
        ("(A | B) ^ C & D", "(A | B) ^ C & D"),
        ("A ^ B & C", "A ^ B & C"),
        ("(A ^ B) & C", "A ^ B & C"),
        ("!(A & B) | C'", "!(A & B) | !C"),
        ("(A' + B)'", "!(!A | B)"),
        ("!!A", "!!A"),
        ("(A'')''", "!!!!A"),
        ("0 & A", "0 & A"),
        ("1 ^ A'", "1 ^ !A"),
        ("!A B'", "!A & !B"),
        ("A1 B2", "A1 & B2"),
        ("A1B2", "A1B2"),
        ("A 1", "A & 1"),
        ("(A' B) (C | D)", "!A & B & (C | D)"),
        ("A B C D", "A & B & C & D"),
    ];
    for (text, canonical) in printed {
        assert_eq!(Expr::parse(text).unwrap().to_string(), canonical, "{text}");
    }
}

#[test]
fn malformed_expressions_report_their_position() {
    let cases = [
        ("", "expected an operand at column 1"),
        ("A +", "expected an operand at column 4"),
        ("*A", "expected an operand at column 1"),
        ("A & | B", "expected an operand at column 5"),
        ("(A", "expected ')' at column 3"),
        ("A + (B", "expected ')' at column 7"),
        (
            "A)",
            "expected an operator or the end of the expression at column 2",
        ),
        ("!'", "expected an operand at column 2"),
        // Operands need a blank between them to be ANDed.
        (
            "(A B)C",
            "expected an operator or the end of the expression at column 6",
        ),
        (
            "A!B",
            "expected an operator or the end of the expression at column 2",
        ),
        (
            "A $ B",
            "expected an operator or the end of the expression at column 3",
        ),
        (
            "1A",
            "expected an operator or the end of the expression at column 2",
        ),
        (
            "A @",
            "expected an operator or the end of the expression at column 3",
        ),
    ];
    for (text, message) in cases {
        assert_eq!(
            Expr::parse(text).unwrap_err().to_string(),
            message,
            "{text:?}"
        );
    }
}

#[test]
fn non_functional_groups_are_skipped() {
    let library = Library::parse(COMBINATIONAL).unwrap();
    assert_eq!(
        sorted(library.cells().map(|(name, _)| name)),
        [
            "AND_AMP",
            "AND_OF_OR",
            "AND_OF_XOR",
            "AND_SPACE",
            "AND_SPACE_OF_XOR",
            "AND_STAR",
            "BUSY",
            "INV",
            "INV_POSTFIX",
            "MIXED",
            "MIXED_SPACE",
            "NAND_PARENS",
            "NOR_PARENS",
            "OR_OF_AND",
            "OR_OF_AND_SPACE",
            "OR_OF_XOR",
            "OR_PIPE",
            "OR_PLUS",
            "SPLIT",
            "TIE_HI",
            "TIE_LO",
            "XOR",
            "XOR_OF_AND",
            "XOR_OF_OR",
        ]
    );
    assert!(library.cell("type").is_none());
    assert!(library.cell("lu_table_template").is_none());
    assert!(library.cell("inv").is_none());

    // Bus bits and bundle members inside BUSY are not cell pins.
    let busy = library.cell("BUSY").unwrap();
    assert_eq!(sorted(busy.pins().map(|(name, _)| name)), ["A", "Y"]);
    assert!(busy.sequential().is_empty());

    let inv = library.cell("INV").unwrap();
    assert_eq!(sorted(inv.pins().map(|(name, _)| name)), ["A", "Y"]);
    assert_eq!(inv.pin("A").unwrap().direction(), Some(Direction::Input));
    assert_eq!(inv.pin("A").unwrap().function(), None);
    assert_eq!(inv.pin("Y").unwrap().direction(), Some(Direction::Output));

    let split = library.cell("SPLIT").unwrap();
    assert_eq!(
        split.pin("N1").unwrap().direction(),
        Some(Direction::Internal)
    );
    assert_eq!(output(&library, "SPLIT", "N1").to_string(), "A & B");
    assert!(matches!(split.resolve("N1"), Some(Reference::Pin(_))));
    assert!(split.resolve("missing").is_none());
}

#[test]
fn three_state_conditions_are_retained_and_checked_like_functions() {
    let cell = |pin_y: &str| {
        format!(
            "  cell ( C ) {{\n\
             \x20   pin ( A ) {{ direction : input; }}\n\
             \x20   pin ( E ) {{ direction : input; }}\n\
             \x20   pin ( Y ) {{ direction : output; function : \"A\"; {pin_y} }}\n\
             \x20   pin ( Z ) {{ direction : output; function : \"A\"; }}\n\
             \x20 }}\n"
        )
    };

    // The condition stays with its pin, next to the function it qualifies.
    let library = diagnostic(&cell("three_state : \"!E\";")).unwrap();
    let pins = library.cell("C").unwrap();
    let y = pins.pin("Y").unwrap();
    assert_eq!(y.function().unwrap().to_string(), "A");
    assert_eq!(y.three_state().unwrap().to_string(), "!E");
    assert_eq!(pins.pin("Z").unwrap().three_state(), None);
    assert_eq!(pins.pin("A").unwrap().three_state(), None);

    // It is an expression of the cell like any other.
    assert_eq!(
        diagnostic(&cell("three_state : \"!X\";")),
        Err(error(
            5,
            "unresolved reference \"X\" in three_state of pin \"Y\" in cell \"C\"",
        ))
    );
    assert_eq!(
        diagnostic(&cell("three_state : \"!E\"; three_state : \"E\";")),
        Err(error(
            5,
            "duplicate three_state attribute on pin \"Y\" in cell \"C\"",
        ))
    );
    let malformed = diagnostic(&cell("three_state : \"E +\";")).unwrap_err();
    assert_eq!(malformed.line, 5);
    assert!(
        malformed
            .message
            .starts_with("malformed three_state expression \"E +\" on pin \"Y\" in cell \"C\": "),
        "{malformed}"
    );
}

#[test]
fn retains_and_resolves_x_function_and_clocked_on_also() {
    let cell = r#"cell (C) {
        ff (IQ, IQN) { next_state : "D"; clocked_on : "CK"; clocked_on_also : "!S"; }
        pin (Q) { direction : output; function : "IQ"; x_function : "D & S"; }
        pin (D) { direction : input; }
        pin (CK) { direction : input; }
        pin (S) { direction : input; }
    }"#;
    let library = diagnostic(cell).unwrap();
    let model = library.cell("C").unwrap();
    assert_eq!(
        model.pin("Q").unwrap().x_function(),
        Some(&Expr::parse("D & S").unwrap())
    );
    assert_eq!(model.pin("D").unwrap().x_function(), None);
    let [Sequential::FlipFlop {
        clocked_on_also, ..
    }] = model.sequential()
    else {
        panic!("expected a flip-flop");
    };
    assert_eq!(clocked_on_also.as_ref(), Some(&Expr::parse("!S").unwrap()));

    for (expr, attribute) in [("D & S", "x_function"), ("!S", "clocked_on_also")] {
        let err = diagnostic(&cell.replace(expr, "missing")).unwrap_err();
        assert!(
            err.message
                .contains(&format!("unresolved reference \"missing\" in {attribute}")),
            "{err}"
        );
    }
}

#[test]
fn sequential_groups_retain_state_and_control_expressions() {
    let library = Library::parse(SEQUENTIAL).unwrap();
    assert_eq!(library.name(), "lec_seq_fixture");
    assert_eq!(
        sorted(library.cells().map(|(name, _)| name)),
        ["DFF", "DFFRP", "LDEN", "LDRS", "LOOP", "MUXFF"]
    );

    let dff = library.cell("DFF").unwrap();
    let expected = Sequential::FlipFlop {
        states: [state("IQ"), state("IQN")],
        next_state: Some(Expr::parse("D").unwrap()),
        clocked_on: Some(Expr::parse("CK").unwrap()),
        clocked_on_also: None,
        clear: Some(Expr::parse("RN").unwrap()),
        preset: None,
    };
    assert_eq!(dff.sequential(), &[expected]);
    assert_eq!(dff.sequential()[0].symbols(), ["IQ", "IQN"]);
    assert_eq!(dff.sequential()[0].clear().unwrap().to_string(), "RN");
    assert_eq!(dff.sequential()[0].preset(), None);
    assert_eq!(output(&library, "DFF", "Q").to_string(), "IQ");
    assert_eq!(output(&library, "DFF", "QN").to_string(), "IQN");
    assert_eq!(dff.pin("D").unwrap().direction(), Some(Direction::Input));
    assert_eq!(dff.pin("D").unwrap().function(), None);
    assert_eq!(dff.pin("Q").unwrap().direction(), Some(Direction::Output));
    assert_eq!(
        sorted(dff.pins().map(|(name, _)| name)),
        ["CK", "D", "Q", "QN", "RN"]
    );

    // The asynchronous preset is retained only where present.
    let Sequential::FlipFlop { clear, preset, .. } =
        &library.cell("DFFRP").unwrap().sequential()[0]
    else {
        panic!("DFFRP holds a flip-flop");
    };
    assert_eq!(clear.as_ref().unwrap().to_string(), "RN");
    assert_eq!(preset.as_ref().unwrap().to_string(), "SN");

    let latch = Sequential::Latch {
        states: [state("IQ"), state("IQN")],
        data_in: Some(Expr::parse("D").unwrap()),
        enable: Some(Expr::parse("E").unwrap()),
        clear: None,
        preset: None,
    };
    assert_eq!(library.cell("LDEN").unwrap().sequential(), &[latch]);
    let Sequential::Latch {
        data_in,
        enable,
        clear,
        preset,
        ..
    } = &library.cell("LDRS").unwrap().sequential()[0]
    else {
        panic!("LDRS holds a latch");
    };
    assert_eq!(data_in.as_ref().unwrap().to_string(), "D");
    assert_eq!(enable.as_ref().unwrap().to_string(), "E");
    assert_eq!(clear.as_ref().unwrap().to_string(), "R");
    assert_eq!(preset.as_ref().unwrap().to_string(), "S");

    // Data, clock, enable, and clear attributes keep their full expressions.
    let Sequential::FlipFlop { next_state, .. } = &library.cell("MUXFF").unwrap().sequential()[0]
    else {
        panic!("MUXFF holds a flip-flop");
    };
    let next_state = next_state.as_ref().unwrap();
    assert_eq!(next_state.to_string(), "S & D | !S & SI");
    assert_eq!(sorted(next_state.supports().into_iter()), ["D", "S", "SI"]);
    assert!(next_state.evaluate(|name| matches!(name, "S" | "D")));
    assert!(next_state.evaluate(|name| name == "SI"));
    assert!(!next_state.evaluate(|name| name == "D"));
    assert_eq!(output(&library, "MUXFF", "QN").to_string(), "!IQ");

    let r#loop = library.cell("LOOP").unwrap();
    let Sequential::Latch {
        data_in,
        enable,
        clear,
        ..
    } = &r#loop.sequential()[0]
    else {
        panic!("LOOP holds a latch");
    };
    let data_in = data_in.as_ref().unwrap();
    assert_eq!(data_in.to_string(), "HOLD & IQ | !HOLD & D");
    assert_eq!(enable.as_ref().unwrap().to_string(), "!G & E");
    assert_eq!(clear.as_ref().unwrap().to_string(), "RN");
    assert!(data_in.evaluate(|name| matches!(name, "HOLD" | "IQ")));
    assert!(data_in.evaluate(|name| name == "D"));
    assert!(!data_in.evaluate(|name| name == "IQ"));

    // State symbols resolve to the sequential element that declares them.
    let element = &r#loop.sequential()[0];
    assert!(std::ptr::eq(r#loop.state("IQ").unwrap(), element));
    assert!(std::ptr::eq(r#loop.state("IQN").unwrap(), element));
    assert!(r#loop.state("D").is_none());
    assert!(matches!(r#loop.resolve("IQ"), Some(Reference::State(_))));
    assert!(matches!(r#loop.resolve("D"), Some(Reference::Pin(_))));
    assert!(matches!(
        r#loop.resolve("IQN"),
        Some(Reference::State(Sequential::Latch { .. }))
    ));
}

#[test]
fn references_may_be_forward_and_may_name_a_pin_like_the_state() {
    let library = diagnostic(
        "  cell ( C ) {\n\
         \x20   pin ( Q ) { direction : output; function : \"Q & D | QN & SI\"; }\n\
         \x20   ff ( Q, QN ) { next_state : \"D & SI\"; clocked_on : \"CK\"; }\n\
         \x20   pin ( D ) { direction : input; }\n\
         \x20   pin ( SI ) { direction : input; }\n\
         \x20   pin ( CK ) { direction : input; }\n\
         \x20 }\n",
    )
    .unwrap();
    let cell = library.cell("C").unwrap();
    assert_eq!(output(&library, "C", "Q").to_string(), "Q & D | QN & SI");
    assert!(matches!(cell.resolve("Q"), Some(Reference::State(_))));
    assert!(matches!(cell.resolve("CK"), Some(Reference::Pin(_))));
}

#[test]
fn duplicate_state_symbols_report_the_conflicting_declaration() {
    let cases = [
        (
            "ff ( S, T ) { next_state : \"A\"; }",
            "ff ( U, S ) { next_state : \"B\"; }",
        ),
        (
            "ff ( U, S ) { next_state : \"B\"; }",
            "ff ( S, T ) { next_state : \"A\"; }",
        ),
        (
            "ff ( T, S ) { next_state : \"A\"; }",
            "latch ( U, S ) { data_in : \"B\"; }",
        ),
        (
            "latch ( T, U ) { data_in : \"A\"; }",
            "latch ( S, S ) { data_in : \"B\"; }",
        ),
    ];
    for (first, second) in cases {
        let body = format!(
            "  cell ( C ) {{\n\
             \x20   pin ( A ) {{ direction : input; }}\n\
             \x20   pin ( B ) {{ direction : input; }}\n\
             \x20   pin ( Y ) {{ direction : output; function : \"S\"; }}\n\
             \x20   {first}\n\
             \x20   {second}\n\
             \x20 }}\n"
        );
        assert_eq!(
            diagnostic(&body),
            Err(error(7, "duplicate state symbol \"S\" in cell \"C\"")),
            "{first} followed by {second}"
        );
    }
}

#[test]
fn malformed_expressions_and_unresolved_references_are_diagnosed() {
    let cases = [
        // Malformed expressions name the attribute, its owner, and the column.
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : input; }\n\
             \x20   pin ( Y ) { direction : output; function : \"A +\"; }\n\
             \x20 }\n",
            error(
                4,
                "malformed function expression \"A +\" on pin \"Y\" in cell \"C\": \
                 expected an operand at column 4",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( Y ) { direction : output; function : \"\"; }\n\
             \x20 }\n",
            error(
                3,
                "malformed function expression \"\" on pin \"Y\" in cell \"C\": \
                 expected an operand at column 1",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   ff ( IQ, IQN ) { next_state : \"D +\"; clocked_on : \"CK\"; }\n\
             \x20 }\n",
            error(
                3,
                "malformed next_state expression \"D +\" on ff \"IQ\" in cell \"C\": \
                 expected an operand at column 4",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   latch ( IQ, IQN ) { data_in : \"D\"; enable : \"(\"; }\n\
             \x20 }\n",
            error(
                3,
                "malformed enable expression \"(\" on latch \"IQ\" in cell \"C\": \
                 expected an operand at column 2",
            ),
        ),
        // Unresolved pin and state references name the reference and its use.
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : input; }\n\
             \x20   pin ( Y ) { direction : output; function : \"A & X\"; }\n\
             \x20 }\n",
            error(
                4,
                "unresolved reference \"X\" in function of pin \"Y\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : input; }\n\
             \x20   pin ( Y ) { direction : output; function : \"A B\"; }\n\
             \x20 }\n",
            error(
                4,
                "unresolved reference \"B\" in function of pin \"Y\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( Q ) { direction : output; function : \"IQ\"; }\n\
             \x20 }\n",
            error(
                3,
                "unresolved reference \"IQ\" in function of pin \"Q\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( D ) { direction : input; }\n\
             \x20   pin ( CK ) { direction : input; }\n\
             \x20   ff ( IQ, IQN ) { next_state : \"D & X\"; clocked_on : \"CK\"; }\n\
             \x20   pin ( Q ) { direction : output; function : \"IQ\"; }\n\
             \x20 }\n",
            error(
                5,
                "unresolved reference \"X\" in next_state of ff \"IQ\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( D ) { direction : input; }\n\
             \x20   latch ( IQ, IQN ) { data_in : \"D\"; enable : \"E\"; }\n\
             \x20 }\n",
            error(
                4,
                "unresolved reference \"E\" in enable of latch \"IQ\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( Q ) { direction : output; function : \"Z & A\"; }\n\
             \x20 }\n",
            error(
                3,
                "unresolved reference \"A\" in function of pin \"Q\" in cell \"C\"",
            ),
        ),
        // The earliest line in the cell wins, whether found while reading or
        // at the cell's end.
        (
            "  cell ( C ) {\n\
             \x20   pin ( Y ) { direction : output; function : \"A\"; }\n\
             \x20   pin ( Z ) { direction : output; function : \"A +\"; }\n\
             \x20 }\n",
            error(
                3,
                "unresolved reference \"A\" in function of pin \"Y\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( Y ) { direction : output; function : \"A +\"; }\n\
             \x20   pin ( Z ) { direction : output; function : \"B\"; }\n\
             \x20 }\n\
             \x20 cell ( D ) {\n\
             \x20   pin ( Y ) { direction : output; function : \"C\"; }\n\
             \x20 }\n",
            error(
                3,
                "malformed function expression \"A +\" on pin \"Y\" in cell \"C\": \
                 expected an operand at column 4",
            ),
        ),
        // Duplicate names and retained attributes break plain string lookup.
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : input; }\n\
             \x20   pin ( A ) { direction : input; }\n\
             \x20 }\n",
            error(4, "duplicate pin \"A\" in cell \"C\""),
        ),
        (
            "  cell ( C ) { }\n\
             \x20 cell ( C ) { }\n",
            error(3, "duplicate cell \"C\""),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( Y ) { direction : output; function : \"A\"; function : \"A'\"; }\n\
             \x20 }\n",
            error(
                3,
                "duplicate function attribute on pin \"Y\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   ff ( IQ, IQN ) { next_state : \"D\"; next_state : \"A\"; clocked_on : \"CK\"; }\n\
             \x20 }\n",
            error(
                3,
                "duplicate next_state attribute on ff \"IQ\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : input; direction : output; }\n\
             \x20 }\n",
            error(3, "duplicate direction attribute on pin \"A\" in cell \"C\""),
        ),
        (
            "  cell ( C ) {\n\
             \x20   pin ( A ) { direction : sideways; }\n\
             \x20 }\n",
            error(
                3,
                "unknown direction \"sideways\" on pin \"A\" in cell \"C\"",
            ),
        ),
        (
            "  cell ( C ) {\n\
             \x20   ff ( IQ ) { next_state : \"D\"; clocked_on : \"CK\"; }\n\
             \x20 }\n",
            error(3, "the ff group needs exactly two state names"),
        ),
        (
            "  cell ( C ) {\n\
             \x20   latch ( IQ, IQN, IQX ) { data_in : \"D\"; enable : \"E\"; }\n\
             \x20 }\n",
            error(3, "the latch group needs exactly two state names"),
        ),
        ("  cell ( ) { }\n", error(2, "the cell group needs exactly one name")),
        (
            "  cell ( C ) {\n\
             \x20   pin ( ) { direction : input; }\n\
             \x20 }\n",
            error(3, "the pin group needs exactly one name"),
        ),
    ];
    for (body, expected) in cases {
        let actual = diagnostic(body);
        assert_eq!(actual, Err(expected), "{body}");
        // The same text diagnoses the same way every time.
        assert_eq!(diagnostic(body), diagnostic(body), "{body}");
    }
    let shown = diagnostic(
        "  cell ( C ) {\n\
         \x20   pin ( Y ) { direction : output; function : \"A +\"; }\n\
         \x20 }\n",
    )
    .unwrap_err();
    assert_eq!(
        shown.to_string(),
        "Liberty line 3: malformed function expression \"A +\" on pin \"Y\" in cell \"C\": \
         expected an operand at column 4"
    );
}

#[test]
fn syntax_errors_are_reported_at_their_line() {
    let cases = [
        ("", 1, "expected a library group"),
        ("\n\n", 3, "expected a library group"),
        ("cell ( C ) { }\n", 1, "expected a library group"),
        (
            "library ( L ) { }\nlibrary ( M ) { }\n",
            2,
            "unexpected content after the library group",
        ),
        ("library ( L ) { } }\n", 1, "unexpected content after the library group"),
        ("library ( L ) { }\n}\n", 2, "unexpected content after the library group"),
        ("library ( ) { }\n", 1, "the library group needs exactly one name"),
        ("library ( L, M ) { }\n", 1, "the library group needs exactly one name"),
        ("library ( L ) area : 1;\n", 1, "expected '{' to open the library group"),
        ("library ( L ) {\n  area 1.0;\n}\n", 2, "expected ':', '(' or '{' after the name"),
        ("library ( L ) {\n  area;\n}\n", 2, "expected ':', '(' or '{' after the name"),
        ("library ( L ) {\n  area : ;\n}\n", 2, "expected a value"),
        ("library ( L ) {\n  area : 1.0\n}\n", 3, "expected ';' after the attribute value"),
        ("library ( L ) {\n  cell ( C ) {\n", 3, "unexpected end of file inside a group"),
        (
            "library ( L ) {\n  description : \"open;\n}\n",
            2,
            "unterminated string",
        ),
        ("library ( L ) {\n  /* open\n}\n", 2, "unterminated comment"),
        ("library ( L ) {\n  \"quoted\" : 1;\n}\n", 2, "expected a group or attribute name"),
        (
            "library ( L ) {\n  lu_table_template ( \"a\" \"b\" );\n}\n",
            2,
            "expected ',' or ')' after the value",
        ),
        (
            "library ( L ) {\n  cell ( C ) {\n    timing ( , ) { }\n  }\n}\n",
            3,
            "expected a value",
        ),
        (
            "library ( L ) {\n  cell ( C ) {\n    pin ( A ) {\n      function : \"A\" \"B\";\n    }\n  }\n}\n",
            4,
            "expected ';' after the attribute value",
        ),
        (
            "library ( L ) {\n  cell ( C ) {\n    pin ( A ) {\n      function : \\\n        \"A\"\n    }\n  }\n}\n",
            6,
            "expected ';' after the attribute value",
        ),
    ];
    for (text, line, message) in cases {
        assert_eq!(Library::parse(text), Err(error(line, message)), "{text:?}");
    }
}

#[test]
fn line_continuations_separate_liberty_tokens() {
    let text = r#"library ( continued ) {
  capacitive_load_unit ( 1, \
    pf\
  );
  cell ( BUF ) {
    pin ( A ) { direction : input; }
    pin ( Y ) {
      direction : output;
      function : \
        "A";
    }
  }
}
"#;
    for text in [text.to_owned(), text.replace('\n', "\r\n")] {
        let library = Library::parse(&text).unwrap();
        assert_eq!(truth_table(&output(&library, "BUF", "Y")), "01");
    }
}

#[test]
fn syntax_variations_are_accepted() {
    let library = Library::parse(
        "\u{feff}library ( quoted ) {\n\
         \x20 /* block */ // line\n\
         \x20 cell ( \"C\" ) {\n\
         \x20   pin ( \"A\" ) { direction:input; capacitance:0.0; }\n\
         \x20   pin ( Y ) { direction : output; function : A; timing ( A ) { related_pin : \"A\"; } }\n\
         \x20   pin ( Z ) { direction : OUTPUT; function : \"A'\"; } // inverted\n\
         \x20 }\n\
         \x20 cell ( D ) { pin ( B ) { direction : inout; } }\n\
         }\n",
    )
    .unwrap();
    assert_eq!(library.name(), "quoted");
    let cell = library.cell("C").unwrap();
    assert_eq!(output(&library, "C", "Y").to_string(), "A");
    assert_eq!(output(&library, "C", "Z").to_string(), "!A");
    assert_eq!(cell.pin("A").unwrap().direction(), Some(Direction::Input));
    assert_eq!(cell.pin("Z").unwrap().direction(), Some(Direction::Output));
    assert_eq!(
        library.cell("D").unwrap().pin("B").unwrap().direction(),
        Some(Direction::Inout)
    );
}

const STATETABLE_CELLS: &str = include_str!("../fixtures/lec/clock_gate_statetable.lib");

/// A cell `C` with inputs `A`, `B` and `CK`, an internal node `N`, an output
/// `Q` that is the node, and a `statetable` with `table` on line 7.
fn table_cell(inputs: &str, table: &str) -> Result<Library, LibertyError> {
    Library::parse(&format!(
        r#"library (t) {{
  cell (C) {{
    pin (A) {{ direction : input; }}
    pin (B) {{ direction : input; }}
    pin (CK) {{ direction : input; }}
    statetable ("{inputs}", "N") {{
      table : "{table}";
    }}
    pin (N) {{ direction : internal; internal_node : "N"; }}
    pin (Q) {{ direction : output; internal_node : "N"; }}
    pin (QN) {{ direction : output; internal_node : "N"; inverted_output : true; }}
  }}
}}"#
    ))
}

#[test]
fn a_statetable_latch_is_the_latch_of_its_table() {
    let library = Library::parse(STATETABLE_CELLS).unwrap();
    for (name, data, table_data) in [
        ("cg_plain", "EN", &["EN"][..]),
        ("cg_test", "TE | EN", &["EN", "TE"][..]),
    ] {
        let cell = library.cell(name).unwrap();
        let [Sequential::Latch {
            states,
            data_in: Some(data_in),
            enable: Some(enable),
            clear: None,
            preset: None,
        }] = cell.sequential()
        else {
            panic!("{name} holds one latch: {:?}", cell.sequential());
        };
        assert_eq!(states, &["IQ", "!IQ"]);
        assert_eq!(enable.to_string(), "!CK", "{name}");
        assert_eq!(data_in.supports(), Expr::parse(data).unwrap().supports());
        for values in 0..1u32 << table_data.len() {
            let value = |pin: &str| {
                let bit = table_data.iter().position(|&found| found == pin).unwrap();
                values >> bit & 1 == 1
            };
            assert_eq!(data_in.evaluate(value), values != 0, "{name} at {values}");
        }
        let output = cell.pin("GCK").unwrap().function().unwrap();
        assert_eq!(output.to_string(), "CK & IQ");
    }
}

#[test]
fn a_statetable_with_an_edge_is_a_flip_flop() {
    let library = table_cell(
        "A B CK",
        "- L ~F : - : N, L H F : - : L, H H F : - : H, - - - : - : N",
    );
    // The last row holds at a falling edge too, where it disagrees.
    assert!(library.is_err());

    let library = table_cell(
        "A B CK",
        "- L ~R : - : N, L H R : - : L, H H R : - : H, - L R : - : N, - H ~R : - : N",
    )
    .unwrap();
    let cell = library.cell("C").unwrap();
    let [Sequential::FlipFlop {
        next_state: Some(next_state),
        clocked_on: Some(clocked_on),
        clocked_on_also: None,
        clear: None,
        preset: None,
        ..
    }] = cell.sequential()
    else {
        panic!("one flip-flop: {:?}", cell.sequential());
    };
    assert_eq!(clocked_on.to_string(), "CK");
    // `A` loads while `B` is high, and the node holds otherwise.
    for values in 0..8u32 {
        let value = |name: &str| {
            values >> ["A", "B", "N"].iter().position(|&n| n == name).unwrap() & 1 == 1
        };
        let expected = if value("B") { value("A") } else { value("N") };
        assert_eq!(next_state.evaluate(value), expected, "{values}");
    }
    assert_eq!(cell.pin("Q").unwrap().function().unwrap().to_string(), "N");
    assert_eq!(
        cell.pin("QN").unwrap().function().unwrap().to_string(),
        "!N"
    );
}

#[test]
fn a_statetable_flip_flop_has_its_clear_preset_and_falling_edge() {
    // `B` clears and, with `B` low, `A` presets.
    let library = table_cell(
        "A B CK",
        "- H - : - : L, H L - : - : H, L L ~F : - : N, L L F : - : L",
    )
    .unwrap();
    let [Sequential::FlipFlop {
        next_state: Some(next_state),
        clocked_on: Some(clocked_on),
        clear: Some(clear),
        preset: Some(preset),
        ..
    }] = library.cell("C").unwrap().sequential()
    else {
        panic!("one flip-flop with a clear and a preset");
    };
    assert_eq!(clocked_on.to_string(), "!CK");
    assert_eq!(clear.to_string(), "B");
    assert_eq!(preset.to_string(), "!B & A");
    assert_eq!(next_state.to_string(), "0");
}

#[test]
fn an_internal_pin_may_name_the_node_otherwise() {
    let library = Library::parse(
        r#"library (t) { cell (C) {
            pin (D) { direction : input; }
            pin (CK) { direction : input; }
            statetable ("CK D", "N") { table : "L L : - : L, L H : - : H, H - : - : N"; }
            pin (P) { direction : internal; internal_node : "N"; }
            pin (G) { direction : output; state_function : "CK * P"; }
        } }"#,
    )
    .unwrap();
    let function = library.cell("C").unwrap().pin("G").unwrap().function();
    assert_eq!(function.unwrap().to_string(), "CK & N");
}

#[test]
fn a_statetable_that_is_no_latch_or_flip_flop_is_a_diagnostic_at_its_table() {
    for (inputs, table, why) in [
        ("A", "L : - : L", "no row covers A=H"),
        ("A", "- : - : N, H : - : H", "rows disagree at A=H"),
        ("A", "L : - : N, H : L : H, H : H : L", "oscillates"),
        ("A", "- : - : X", "next value \"X\""),
        ("A", "- : - : -", "next value \"-\""),
        ("A", "Z : - : N", "input value \"Z\""),
        ("A", "- - : - : N", "2 input values for 1 inputs"),
        ("A", "- : N", "three fields"),
        (
            "A CK",
            "- R : - : H, - F : - : L, - ~R : - : N",
            "rows disagree",
        ),
        (
            "A CK",
            "- R : - : H, - F : - : L, - L/H : - : N",
            "both edges",
        ),
        ("A CK", "- R : - : N, - ~R : - : N", "no edge"),
        (
            "A CK",
            "- L : - : L, - H : - : H, - R : - : H, - F : - : L",
            "level of the clock",
        ),
        (
            "A CK",
            "H ~F : - : H, H F : - : L, L - : - : N",
            "overrides",
        ),
        ("A B", "R - : - : H, - R : - : H", "more than one input"),
    ] {
        let err = table_cell(inputs, table).unwrap_err();
        assert!(err.message.contains(why), "{table}: {err}");
        assert_eq!(err.line, 7, "{table}: {err}");
    }
}

#[test]
fn a_statetable_beside_what_it_does_not_fit_is_a_diagnostic() {
    let table = r#"statetable ("A", "N") { table : "- : - : N"; }"#;
    for (body, why) in [
        (format!("{table} {table}"), "second statetable"),
        (
            format!("{table} latch (IQ, IQN) {{ }}"),
            "beside an ff or latch",
        ),
        (
            r#"statetable ("A", "N M") { table : "- : - : N"; }"#.to_owned(),
            "exactly one internal node",
        ),
        (r#"statetable ("A", "N") { }"#.to_owned(), "has no table"),
        (
            r#"statetable ("Z", "N") { table : "- : - : N"; }"#.to_owned(),
            "not an input pin",
        ),
        (
            format!(r#"{table} pin (P) {{ internal_node : "M"; }}"#),
            "unknown internal_node",
        ),
        (
            format!(r#"{table} pin (P) {{ input_map : "A"; }}"#),
            "input_map",
        ),
        (
            r#"pin (P) { function : "A"; state_function : "A"; }"#.to_owned(),
            "both function and state_function",
        ),
    ] {
        let text = format!("library (t) {{ cell (C) {{ pin (A) {{ }} {body} }} }}");
        let err = Library::parse(&text).unwrap_err();
        assert!(err.message.contains(why), "{body}: {err}");
    }
}
