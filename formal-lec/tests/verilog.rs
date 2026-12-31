//! The structural Verilog front end against original netlist fixtures.

use formal_lec::frontend::verilog::{
    Bit, BitExpr, Connection, Design, Direction, Gate, Module, Net, PinConnection, Signal,
    VerilogError,
};

const GATES: &str = include_str!("../fixtures/verilog/gates.v");
const BUS: &str = include_str!("../fixtures/verilog/bus_selects.v");
const ASSIGNS: &str = include_str!("../fixtures/verilog/boolean_assigns.v");
const CELLS: &str = include_str!("../fixtures/verilog/cells.v");

/// A port: its name, direction and declared range.
type Port<'a> = (&'a str, Direction, Option<(i32, i32)>);
/// A gate: its output net and index, `None` for a scalar, and its inputs.
type GateRow<'a> = (&'a str, Option<i32>, &'a [(&'a str, i32)]);
/// An instance: its name, cell type and pin bindings.
type CellRow<'a> = (&'a str, &'a str, &'a [(&'a str, &'a [(&'a str, i32)])]);
/// An instance with bus pins: its name, cell type and pin bindings.
type BusRow = (&'static str, &'static str, Vec<(&'static str, Vec<Bit>)>);

fn module(source: &str, name: &str) -> Module {
    Design::parse(source).unwrap().module(name).unwrap().clone()
}

fn scalar(module: &Module, name: &str) -> Bit {
    module.net(name).unwrap().bits().next().unwrap()
}

fn bit(module: &Module, name: &str, index: i32) -> Bit {
    let net = module.net(name).unwrap();
    net.bit(index).unwrap_or_else(|| {
        assert_eq!(index, 0, "{name} is a scalar");
        net.bits().next().unwrap()
    })
}

fn indices(module: &Module, name: &str, left: i32, right: i32) -> Vec<Bit> {
    let net = module.net(name).unwrap();
    let step = if net.range().unwrap().msb() >= net.range().unwrap().lsb() {
        -1
    } else {
        1
    };
    (0..left.abs_diff(right) + 1)
        .map(|k| net.bit(left + step * k as i32).unwrap())
        .collect()
}

fn names<'a>(nets: impl Iterator<Item = &'a Net>) -> Vec<&'a str> {
    nets.map(Net::name).collect()
}

fn ports(module: &Module) -> Vec<Port<'_>> {
    module
        .ports()
        .map(|port| {
            (
                port.name(),
                port.direction().unwrap(),
                port.range().map(|range| (range.msb(), range.lsb())),
            )
        })
        .collect()
}

fn net(bit: Bit) -> BitExpr {
    BitExpr::Net(bit)
}

/// The connection of net bits.
fn signals(bits: &[Bit]) -> Vec<Signal> {
    bits.iter().copied().map(Signal::Net).collect()
}

fn not(operand: BitExpr) -> BitExpr {
    BitExpr::Not(Box::new(operand))
}

fn and(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::And(Box::new(left), Box::new(right))
}

fn or(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::Or(Box::new(left), Box::new(right))
}

fn xor(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::Xor(Box::new(left), Box::new(right))
}

/// The `(target, source)` pairs of every continuous assignment, in order.
fn assignments(module: &Module) -> Vec<(Bit, BitExpr)> {
    module
        .connections()
        .iter()
        .filter_map(|connection| match connection {
            Connection::Assign { assignments } => Some(assignments),
            _ => None,
        })
        .flatten()
        .map(|assignment| (assignment.target, assignment.source.clone()))
        .collect()
}

fn source(lines: &[&str]) -> String {
    lines.join("\n")
}

/// The value of a bit function when exactly the bits of `ones` are one.
fn value(function: &BitExpr, ones: &[Bit]) -> bool {
    match function {
        BitExpr::Const(value) => *value,
        BitExpr::Net(bit) => ones.contains(bit),
        BitExpr::Not(operand) => !value(operand, ones),
        BitExpr::And(left, right) => value(left, ones) && value(right, ones),
        BitExpr::Or(left, right) => value(left, ones) || value(right, ones),
        BitExpr::Xor(left, right) => value(left, ones) != value(right, ones),
        BitExpr::Mux(select, then, otherwise) => {
            if value(select, ones) {
                value(then, ones)
            } else {
                value(otherwise, ones)
            }
        }
    }
}

/// The bits of `net` that are one when the net holds `number`, whose bit
/// zero is the right bound of the net.
fn ones(module: &Module, net: &str, number: u32) -> Vec<Bit> {
    let net = module.net(net).unwrap();
    net.bits()
        .enumerate()
        .filter(|&(position, _)| number >> (net.width() - 1 - position) & 1 == 1)
        .map(|(_, bit)| bit)
        .collect()
}

/// The number the continuous assignments of `module` drive onto the bits
/// `targets`, most significant first, when exactly the bits of `ones` are
/// one.
fn driven(module: &Module, targets: &[Bit], ones: &[Bit]) -> u32 {
    let assignments = assignments(module);
    targets.iter().fold(0, |number, target| {
        let (_, function) = assignments
            .iter()
            .find(|(driven, _)| driven == target)
            .unwrap_or_else(|| panic!("{target:?} is not driven"));
        number << 1 | u32::from(value(function, ones))
    })
}

fn diagnostic(source: &str) -> VerilogError {
    Design::parse(source).unwrap_err()
}

/// The bits that `assign y = <constant>;` drives onto a `y` of `width` bits,
/// most significant first.
fn constant(width: usize, constant: &str) -> Vec<bool> {
    let module = module(
        &format!(
            "module t (output [{}:0] y);\n  assign y = {constant};\nendmodule\n",
            width - 1
        ),
        "t",
    );
    assignments(&module)
        .into_iter()
        .map(|(_, source)| match source {
            BitExpr::Const(value) => value,
            function => panic!("{constant} drives {function:?}"),
        })
        .collect()
}

/// The bits of `number` at `width` bits, most significant first.
fn bits(width: usize, number: u32) -> Vec<bool> {
    (0..width).rev().map(|k| number >> k & 1 == 1).collect()
}

#[test]
fn fixtures_exercise_the_grammar() {
    for gate in ["and", "or", "nand", "nor", "xor", "xnor", "not", "buf"] {
        assert!(GATES.contains(&format!(" {gate}")), "gates.v lost {gate}");
    }
    for fragment in ["[7:0]", "[0:3]", "[15:8]"] {
        assert!(BUS.contains(fragment), "bus_selects.v lost {fragment}");
    }
    for operator in ["~", "&", "|", "^", "^~", "~^", "(", "1'b0", "1'b1"] {
        assert!(
            ASSIGNS.contains(operator),
            "boolean_assigns.v lost {operator}"
        );
    }
    for pin in [".A(", ".B(", ".Y(", ".C(", ".D("] {
        assert!(CELLS.contains(pin), "cells.v lost {pin}");
    }
    assert!(CELLS.contains("{s, s}"), "cells.v lost a concatenation");
}

#[test]
fn gate_instances_keep_their_terminals_in_order() {
    let module = module(GATES, "gate_kinds");
    assert_eq!(module.name(), "gate_kinds");
    assert_eq!(
        names(module.inputs()),
        ["a", "b", "c"],
        "inputs in header order"
    );
    assert_eq!(
        names(module.outputs()),
        ["y_and", "y_or", "y_nand", "y_nor", "y_xor", "y_xnor", "y_not", "y_buf"]
    );
    assert_eq!(names(module.nets().iter()).last().copied(), Some("n_b"));
    assert_eq!(module.nets().len(), 12);
    assert_eq!(module.bit_count(), 12, "twelve scalars");
    assert_eq!(module.net("n_b").unwrap().direction(), None);
    assert_eq!(module.net("a").unwrap().width(), 1);
    assert_eq!(
        module.location(scalar(&module, "a")),
        Some((module.net("a").unwrap(), None))
    );

    let cases: [(Option<&str>, Gate, &str, &[&str]); 9] = [
        (None, Gate::Not, "n_b", &["b"]),
        (None, Gate::And, "y_and", &["a", "n_b", "c"]),
        (Some("g_or"), Gate::Or, "y_or", &["a", "b"]),
        (None, Gate::Nand, "y_nand", &["a", "b"]),
        (Some("g_nor"), Gate::Nor, "y_nor", &["a", "b", "c"]),
        (None, Gate::Xor, "y_xor", &["a", "b"]),
        (None, Gate::Xnor, "y_xnor", &["a", "b"]),
        (None, Gate::Not, "y_not", &["c"]),
        (Some("g_buf"), Gate::Buf, "y_buf", &["n_b"]),
    ];
    assert_eq!(module.connections().len(), cases.len());
    for (connection, (name, gate, output, inputs)) in module.connections().iter().zip(cases) {
        let Connection::Gate {
            name: found,
            gate: found_gate,
            outputs: found_outputs,
            inputs: found_inputs,
        } = connection
        else {
            panic!("every statement of gate_kinds is a gate: {connection:?}");
        };
        assert_eq!(found.as_deref(), name, "{gate:?} name");
        assert_eq!(*found_gate, gate);
        assert_eq!(*found_outputs, [scalar(&module, output)], "{gate:?} output");
        let expected: Vec<Bit> = inputs.iter().map(|&input| scalar(&module, input)).collect();
        assert_eq!(*found_inputs, signals(&expected), "{gate:?} inputs");
    }
    assert_eq!(Gate::Xnor.name(), "xnor");
    assert_eq!(Gate::Buf.name(), "buf");
}

#[test]
fn bus_selects_keep_declared_indices_and_ordering() {
    let module = module(BUS, "bus_selects");
    assert_eq!(
        ports(&module),
        [
            ("data", Direction::Input, Some((7, 0))),
            ("asc", Direction::Input, Some((0, 3))),
            ("offset", Direction::Input, Some((15, 8))),
            ("en", Direction::Input, None),
            ("q", Direction::Output, Some((7, 0))),
            ("hi", Direction::Output, Some((3, 0))),
            ("pair", Direction::Output, Some((1, 0))),
            ("asc_q", Direction::Output, Some((0, 3))),
            ("off_q", Direction::Output, Some((9, 8))),
            ("top", Direction::Output, None),
            ("bottom", Direction::Output, None),
            ("mixed", Direction::Output, None),
        ]
    );
    assert_eq!(module.bit_count(), 55);
    assert_eq!(module.net("data").unwrap().width(), 8);
    assert_eq!(module.net("asc").unwrap().width(), 4);
    assert_eq!(module.net("offset").unwrap().width(), 8);

    // Bits are numbered in declaration order, each bus from its left bound.
    let data = module.net("data").unwrap();
    assert_eq!(data.bit(7).map(Bit::index), Some(0));
    assert_eq!(data.bit(0).map(Bit::index), Some(7));
    assert_eq!(data.bit(8), None);
    assert_eq!(data.bit(-1), None);
    let asc = module.net("asc").unwrap();
    assert_eq!(
        asc.bit(0).map(Bit::index),
        Some(8),
        "the left bound of [0:3]"
    );
    assert_eq!(asc.bit(3).map(Bit::index), Some(11));
    assert_eq!(asc.bit(4), None);
    let offset = module.net("offset").unwrap();
    assert_eq!(
        offset.bit(15).map(Bit::index),
        Some(12),
        "the left bound of [15:8]"
    );
    assert_eq!(offset.bit(8).map(Bit::index), Some(19));
    assert_eq!(offset.bit(7), None);
    assert_eq!(offset.bit(16), None);
    assert_eq!(
        module.net("en").unwrap().bit(0),
        None,
        "a scalar has no index"
    );
    assert_eq!(
        data.bits().collect::<Vec<_>>(),
        indices(&module, "data", 7, 0)
    );
    assert_eq!(
        asc.bits().collect::<Vec<_>>(),
        indices(&module, "asc", 0, 3)
    );
    assert_eq!(
        module.location(Bit::from_index(12)),
        Some((module.net("offset").unwrap(), Some(15)))
    );
    assert_eq!(
        module.location(Bit::from_index(20)),
        Some((module.net("en").unwrap(), None))
    );
    assert_eq!(module.location(Bit::from_index(55)), None);

    let gates: Vec<GateRow<'_>> = vec![
        ("en_n", None, &[("en", 0)]),
        ("gated", Some(7), &[("data", 7), ("en", 0)]),
        ("gated", Some(6), &[("data", 6), ("en", 0)]),
        ("gated", Some(5), &[("data", 5), ("en", 0)]),
        ("gated", Some(4), &[("data", 4), ("en", 0)]),
        ("gated", Some(3), &[("data", 3), ("en_n", 0)]),
        ("gated", Some(2), &[("data", 2), ("en_n", 0)]),
        ("gated", Some(1), &[("data", 1), ("en", 0)]),
        ("gated", Some(0), &[("data", 0), ("en", 0)]),
    ];
    assert_eq!(module.connections().len(), gates.len() + 13);
    for (connection, (output_net, output, inputs)) in module.connections().iter().zip(&gates) {
        let Connection::Gate {
            gate,
            outputs: found,
            inputs: found_inputs,
            ..
        } = connection
        else {
            panic!("the first statements of bus_selects are gates: {connection:?}");
        };
        let expected = match output {
            Some(index) => bit(&module, output_net, *index),
            None => scalar(&module, output_net),
        };
        assert_eq!(*found, [expected], "output of {connection:?}");
        assert_eq!(
            *gate,
            if output.is_none() {
                Gate::Not
            } else {
                Gate::And
            }
        );
        let expected: Vec<Bit> = inputs
            .iter()
            .map(|&(name, index)| bit(&module, name, index))
            .collect();
        assert_eq!(
            *found_inputs,
            signals(&expected),
            "inputs of {connection:?}"
        );
    }

    // Whole buses, slices and single bits on either side, most significant
    // end first as declared.
    let mut expected = Vec::new();
    for i in (4..=7).rev() {
        expected.push((bit(&module, "q", i), net(bit(&module, "gated", i))));
    }
    for i in [3, 2] {
        expected.push((bit(&module, "q", i), net(bit(&module, "gated", i))));
    }
    expected.push((bit(&module, "q", 1), net(bit(&module, "gated", 1))));
    expected.push((bit(&module, "q", 0), net(bit(&module, "gated", 0))));
    for (k, i) in (0..4).zip((4..=7).rev()) {
        expected.push((bit(&module, "hi", 3 - k), net(bit(&module, "data", i))));
    }
    expected.push((bit(&module, "pair", 1), net(bit(&module, "data", 2))));
    expected.push((bit(&module, "pair", 0), net(bit(&module, "data", 1))));
    expected.push((bit(&module, "asc_q", 0), net(bit(&module, "asc", 0))));
    for i in [1, 2, 3] {
        expected.push((bit(&module, "asc_q", i), net(bit(&module, "asc", i))));
    }
    expected.push((bit(&module, "asc_pair", 0), net(bit(&module, "asc", 1))));
    expected.push((bit(&module, "asc_pair", 1), net(bit(&module, "asc", 2))));
    expected.push((bit(&module, "off_q", 9), net(bit(&module, "offset", 9))));
    expected.push((bit(&module, "off_q", 8), net(bit(&module, "offset", 8))));
    expected.push((scalar(&module, "top"), net(bit(&module, "data", 7))));
    expected.push((scalar(&module, "bottom"), net(bit(&module, "asc", 3))));
    expected.push((
        scalar(&module, "mixed"),
        xor(
            net(bit(&module, "offset", 10)),
            net(bit(&module, "asc_pair", 0)),
        ),
    ));
    assert_eq!(assignments(&module), expected);
}

#[test]
fn boolean_assigns_follow_operator_precedence() {
    let module = module(ASSIGNS, "boolean_assigns");
    assert_eq!(module.connections().len(), 13);
    let (a, b, c) = (
        scalar(&module, "a"),
        scalar(&module, "b"),
        scalar(&module, "c"),
    );
    let expected = [
        ("y_and", and(net(a), net(b))),
        ("y_or", or(net(a), net(b))),
        ("y_xor", xor(net(a), net(b))),
        ("y_xnor", not(xor(net(a), net(b)))),
        ("y_xnor_alt", not(xor(net(a), net(b)))),
        ("y_not", not(net(a))),
        // NOT binds over AND, AND over XOR and XOR over OR.
        ("y_flat", or(net(a), xor(and(net(b), net(c)), not(net(a))))),
        ("y_grouped", xor(and(or(net(a), net(b)), net(c)), net(a))),
        ("y_zero", BitExpr::Const(false)),
        ("y_one", BitExpr::Const(true)),
    ];
    let found = assignments(&module);
    for ((target, source), (name, expected_source)) in found.iter().zip(expected.iter()) {
        assert_eq!(*target, scalar(&module, name), "{name} target");
        assert_eq!(source, expected_source, "{name} source");
    }
    // Bit-wise application to buses, pairwise from each most significant end.
    let rest = &found[expected.len()..];
    for (k, found) in rest.iter().take(4).enumerate() {
        let i = 3 - k as i32;
        assert_eq!(
            found,
            &(
                bit(&module, "z", i),
                and(net(bit(&module, "x", i)), not(net(bit(&module, "y", i))))
            ),
            "z[{i}]"
        );
    }
    assert_eq!(rest[4].0, bit(&module, "w", 3));
    assert_eq!(
        rest[4].1,
        xor(net(bit(&module, "x", 3)), net(bit(&module, "y", 2)))
    );
    assert_eq!(rest[5].0, bit(&module, "w", 2));
    assert_eq!(
        rest[5].1,
        xor(net(bit(&module, "x", 2)), net(bit(&module, "y", 1)))
    );
    assert_eq!(rest[6].0, bit(&module, "w", 1));
    assert_eq!(
        rest[6].1,
        xor(net(bit(&module, "x", 1)), net(bit(&module, "y", 0)))
    );
    assert_eq!(rest[7], (bit(&module, "w", 0), net(bit(&module, "x", 0))));
    assert_eq!(rest.len(), 8);
}

#[test]
fn continuous_assignments_extend_narrow_operands_with_zeros_and_cut_wide_results() {
    let module = module(
        &source(&[
            "module t (input a, input [1:0] b, input [3:0] x, output [3:0] y, output s);",
            "  wire [7:0] wide;",
            "  assign y = a & b;",
            "  assign s = x | a;",
            "  assign wide = x;",
            "  assign y[1:0] = ~b;",
            "endmodule",
        ]),
        "t",
    );
    let (a, b0, b1) = (
        scalar(&module, "a"),
        bit(&module, "b", 0),
        bit(&module, "b", 1),
    );
    let zero = BitExpr::Const(false);
    let found = assignments(&module);
    let mut expected = Vec::new();
    // Both operands of `a & b` take the four bits of `y`: each is extended
    // with zeros above its own bits, and the operator is applied there too.
    for i in [3, 2] {
        expected.push((bit(&module, "y", i), and(zero.clone(), zero.clone())));
    }
    expected.push((bit(&module, "y", 1), and(zero.clone(), net(b1))));
    expected.push((bit(&module, "y", 0), and(net(a), net(b0))));
    expected.push((scalar(&module, "s"), or(net(bit(&module, "x", 0)), net(a))));
    for i in (0..8).rev() {
        let source = if i < 4 {
            net(bit(&module, "x", i))
        } else {
            BitExpr::Const(false)
        };
        expected.push((bit(&module, "wide", i), source));
    }
    expected.push((bit(&module, "y", 1), not(net(b1))));
    expected.push((bit(&module, "y", 0), not(net(b0))));
    assert_eq!(found, expected);
}

#[test]
fn cell_instances_keep_named_pin_bindings() {
    let design = Design::parse(CELLS).unwrap();
    assert_eq!(
        design
            .modules()
            .iter()
            .map(Module::name)
            .collect::<Vec<_>>(),
        ["mapped_full_adder", "bus_pins"]
    );
    assert_eq!(design.module("missing"), None);

    let module = design.module("mapped_full_adder").unwrap();
    // A plain header: the ports keep the header order while the nets follow
    // the declarations of the body.
    assert_eq!(
        ports(module),
        [
            ("a", Direction::Input, Some((3, 0))),
            ("b", Direction::Input, Some((3, 0))),
            ("cin", Direction::Input, None),
            ("sum", Direction::Output, Some((3, 0))),
            ("cout", Direction::Output, None),
        ]
    );
    assert_eq!(
        names(module.nets().iter()),
        ["a", "b", "cin", "sum", "cout", "p", "c", "cin_n", "carry_lo", "carry_hi"]
    );

    let cases: Vec<CellRow<'_>> = vec![
        (
            "x0",
            "XOR2",
            &[("A", &[("a", 0)]), ("B", &[("b", 0)]), ("Y", &[("p", 0)])],
        ),
        (
            "x1",
            "XOR2",
            &[("A", &[("a", 1)]), ("B", &[("b", 1)]), ("Y", &[("p", 1)])],
        ),
        (
            "x2",
            "XOR2",
            &[("A", &[("a", 2)]), ("B", &[("b", 2)]), ("Y", &[("p", 2)])],
        ),
        (
            "x3",
            "XOR2",
            &[("A", &[("a", 3)]), ("B", &[("b", 3)]), ("Y", &[("p", 3)])],
        ),
        (
            "u_cin",
            "INV",
            &[("A", &[("cin", 0)]), ("Y", &[("cin_n", 0)])],
        ),
        ("u_buf", "BUFX", &[("A", &[("cin", 0)]), ("Y", &[("c", 0)])]),
        (
            "g0",
            "AND2",
            &[
                ("A", &[("a", 0)]),
                ("B", &[("b", 0)]),
                ("Y", &[("carry_lo", 1)]),
            ],
        ),
        (
            "o0",
            "OR2",
            &[
                ("A", &[("a", 0)]),
                ("B", &[("b", 0)]),
                ("Y", &[("carry_lo", 0)]),
            ],
        ),
        (
            "a0",
            "AOI21",
            &[
                ("A0", &[("p", 1)]),
                ("A1", &[("c", 1)]),
                ("B0", &[("carry_lo", 1)]),
                ("Y", &[("c", 2)]),
            ],
        ),
        (
            "a1",
            "AOI21",
            &[
                ("A0", &[("p", 2)]),
                ("A1", &[("c", 2)]),
                ("B0", &[("carry_hi", 0)]),
                ("Y", &[("c", 3)]),
            ],
        ),
        (
            "a2",
            "AOI21",
            &[
                ("A0", &[("p", 3)]),
                ("A1", &[("c", 3)]),
                ("B0", &[("a", 3)]),
                ("Y", &[("c", 4)]),
            ],
        ),
        (
            "s0",
            "XOR3",
            &[
                ("A", &[("p", 0)]),
                ("B", &[("b", 0)]),
                ("C", &[("cin", 0)]),
                ("Y", &[("sum", 0)]),
            ],
        ),
        (
            "s1",
            "XOR3",
            &[
                ("A", &[("p", 1)]),
                ("B", &[("a", 1)]),
                ("C", &[("c", 1)]),
                ("Y", &[("sum", 1)]),
            ],
        ),
        ("s2", "BUFX", &[("A", &[("p", 2)]), ("Y", &[("sum", 2)])]),
        ("s3", "BUFX", &[("A", &[("p", 3)]), ("Y", &[("sum", 3)])]),
    ];
    let instances: Vec<&Connection> = module
        .connections()
        .iter()
        .filter(|connection| matches!(connection, Connection::Instance { .. }))
        .collect();
    assert_eq!(instances.len(), 15);
    for (connection, (name, cell, pins)) in instances.iter().zip(&cases) {
        let Connection::Instance {
            name: found_name,
            cell: found_cell,
            pins: found_pins,
        } = *connection
        else {
            unreachable!()
        };
        assert_eq!(found_name, name);
        assert_eq!(found_cell, cell);
        let expected: Vec<PinConnection> = pins
            .iter()
            .map(|(pin, bits)| PinConnection {
                pin: pin.to_string(),
                bits: bits
                    .iter()
                    .map(|&(net, index)| Signal::Net(bit(module, net, index)))
                    .collect(),
            })
            .collect();
        assert_eq!(*found_pins, expected, "{name}");
    }
    let tail = assignments(module);
    assert_eq!(tail.len(), 3);
    assert_eq!(
        tail[0],
        (bit(module, "c", 1), net(bit(module, "carry_lo", 0)))
    );
    assert_eq!(tail[2], (scalar(module, "cout"), net(bit(module, "c", 4))));

    // Whole buses, slices and concatenations, most significant end first.
    let module = design.module("bus_pins").unwrap();
    let instances: Vec<&Connection> = module
        .connections()
        .iter()
        .filter(|connection| matches!(connection, Connection::Instance { .. }))
        .collect();
    let expected: Vec<BusRow> = vec![
        (
            "u_sel",
            "INV",
            vec![
                (
                    "A",
                    vec![
                        bit(module, "s", 1),
                        bit(module, "s", 0),
                        bit(module, "s", 1),
                        bit(module, "s", 0),
                    ],
                ),
                ("Y", indices(module, "sel", 3, 0)),
            ],
        ),
        (
            "u_lo",
            "BUFX",
            vec![
                ("A", indices(module, "d", 3, 0)),
                ("Y", indices(module, "q", 3, 0)),
            ],
        ),
        (
            "u_hi",
            "BUFX",
            vec![
                ("A", indices(module, "d", 7, 4)),
                (
                    "Y",
                    vec![
                        bit(module, "q", 4),
                        bit(module, "q", 5),
                        bit(module, "q", 6),
                        bit(module, "q", 7),
                    ],
                ),
            ],
        ),
        (
            "u_t",
            "NAND4",
            vec![
                ("A", vec![bit(module, "d", 0), bit(module, "d", 2)]),
                ("B", indices(module, "sel", 3, 2)),
                ("Y", vec![bit(module, "t", 1), bit(module, "t", 0)]),
                ("C", indices(module, "sel", 1, 0)),
                ("D", vec![bit(module, "d", 1), bit(module, "d", 3)]),
            ],
        ),
    ];
    assert_eq!(instances.len(), expected.len());
    for (connection, (name, cell, pins)) in instances.iter().zip(&expected) {
        let Connection::Instance {
            name: found_name,
            cell: found_cell,
            pins: found_pins,
        } = *connection
        else {
            unreachable!()
        };
        assert_eq!(found_name, name);
        assert_eq!(found_cell, cell);
        let expected: Vec<PinConnection> = pins
            .iter()
            .map(|(pin, bits)| PinConnection {
                pin: pin.to_string(),
                bits: signals(bits),
            })
            .collect();
        assert_eq!(*found_pins, expected, "{name}");
    }
}

#[test]
fn plain_headers_keep_the_port_list_order() {
    let module = module(
        &source(&[
            "module t (y, b, a);",
            "  input a;",
            "  input b;",
            "  output y;",
            "  wire w;",
            "  wire [1:0] v;",
            "  not (w, b);",
            "  and (y, w, a);",
            "  buf (v[1], a);",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(
        ports(&module),
        [
            ("y", Direction::Output, None),
            ("b", Direction::Input, None),
            ("a", Direction::Input, None),
        ]
    );
    assert_eq!(names(module.nets().iter()), ["a", "b", "y", "w", "v"]);
    assert_eq!(names(module.inputs()), ["b", "a"]);
    assert_eq!(module.connections().len(), 3);
}

#[test]
fn comments_and_empty_port_lists_are_read() {
    let module = module(
        &source(&[
            "/* leading block comment */",
            "module t /* after the name */ ();",
            "  // a line comment with module endmodule keywords",
            "  wire w; /* a",
            "     multi-line comment */ wire v;",
            "  buf (v /* inline */, w);",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(module.ports().count(), 0);
    assert_eq!(names(module.nets().iter()), ["w", "v"]);
    assert_eq!(module.connections().len(), 1);
}

#[test]
fn ansi_headers_declare_outputs_before_inputs() {
    let module = module(
        &source(&[
            "module t (output y, output [1:0] z, input a, input wire [3:0] b);",
            "  assign y = a & b[3];",
            "  assign z = b[1:0];",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(
        ports(&module),
        [
            ("y", Direction::Output, None),
            ("z", Direction::Output, Some((1, 0))),
            ("a", Direction::Input, None),
            ("b", Direction::Input, Some((3, 0))),
        ]
    );
    assert_eq!(names(module.nets().iter()), ["y", "z", "a", "b"]);
}

#[test]
fn operands_take_the_width_of_their_context_before_an_operator_applies() {
    let module = module(
        &source(&[
            "module t (",
            "  input a, input [1:0] b, input [3:0] x,",
            "  output [3:0] y_not, output [3:0] y_xnor, output [3:0] y_or,",
            "  output [3:0] y_nested, output [3:0] y_group, output [1:0] y_cut,",
            "  output [3:0] y_slice, output [3:0] y_one",
            ");",
            "  assign y_not = ~a;",
            "  assign y_xnor = a ^~ 1'b0;",
            "  assign y_or = (~a) | 1'b0;",
            "  assign y_nested = ~(a & b) ^ ~x;",
            "  assign y_group = ~(~a | b) & x;",
            "  assign y_cut = ~x;",
            "  assign y_slice[2:1] = ~a;",
            "  assign y_slice[3] = ~b;",
            "  assign y_slice[0] = ~x ^ a;",
            "  assign y_one = ~1'b1;",
            "endmodule",
        ]),
        "t",
    );

    // The complement reaches the bits above its operand: the operand is
    // extended with zeros first, and the operator is applied to every bit.
    let (a, zero) = (scalar(&module, "a"), BitExpr::Const(false));
    assert_eq!(
        assignments(&module)[..4],
        [
            (bit(&module, "y_not", 3), not(zero.clone())),
            (bit(&module, "y_not", 2), not(zero.clone())),
            (bit(&module, "y_not", 1), not(zero.clone())),
            (bit(&module, "y_not", 0), not(net(a))),
        ]
    );

    let whole = |name: &str| module.net(name).unwrap().bits().collect::<Vec<_>>();
    let slice = |left: i32, right: i32| indices(&module, "y_slice", left, right);
    for (a, b, x) in (0..2).flat_map(|a| (0..4).flat_map(move |b| (0..16).map(move |x| (a, b, x))))
    {
        let inputs = [
            ones(&module, "a", a),
            ones(&module, "b", b),
            ones(&module, "x", x),
        ]
        .concat();
        // Each expected number is the expression over operands of the width
        // of its context, kept to the bits of the target.
        let cases = [
            ("y_not", whole("y_not"), !a & 0xf),
            ("y_xnor", whole("y_xnor"), !a & 0xf),
            ("y_or", whole("y_or"), !a & 0xf),
            ("y_nested", whole("y_nested"), (!(a & b) ^ !x) & 0xf),
            ("y_group", whole("y_group"), !(!a | b) & x & 0xf),
            ("y_cut", whole("y_cut"), !x & 0x3),
            ("y_slice[2:1]", slice(2, 1), !a & 0x3),
            ("y_slice[3]", slice(3, 3), !b & 0x1),
            ("y_slice[0]", slice(0, 0), (!x ^ a) & 0x1),
            ("y_one", whole("y_one"), !1 & 0xf),
        ];
        for (name, targets, expected) in cases {
            assert_eq!(
                driven(&module, &targets, &inputs),
                expected,
                "{name} with a={a} b={b:#04b} x={x:#06b}"
            );
        }
    }
    // The values an event-driven simulator settles on for a = 0 and a = 1.
    assert_eq!(driven(&module, &whole("y_not"), &[]), 0b1111);
    assert_eq!(driven(&module, &whole("y_not"), &[a]), 0b1110);
    assert_eq!(driven(&module, &whole("y_xnor"), &[]), 0b1111);
    assert_eq!(driven(&module, &whole("y_or"), &[]), 0b1111);
    assert_eq!(driven(&module, &whole("y_one"), &[]), 0b1110);
}

#[test]
fn adjacent_operators_are_separate_tokens() {
    let module = module(
        &source(&[
            "module t (input a, input b, output [9:0] y);",
            "  assign y[0]=~a;",
            "  assign y[1] = a&~a;",
            "  assign y[2]=/*invert*/~a;",
            "  assign y[3]=a^~b;",
            "  assign y[4]=a~^b;",
            "  assign y[5]=a|~b;",
            "  assign y[6]=a^~~b;",
            "  assign y[7]=~(~a);",
            "  assign y[8]=a&~b|~a&b;",
            "  assign y[9]=a//|b",
            "    ^b;",
            "endmodule",
        ]),
        "t",
    );
    let (a, b) = (scalar(&module, "a"), scalar(&module, "b"));
    let expected = [
        not(net(a)),
        and(net(a), not(net(a))),
        not(net(a)),
        not(xor(net(a), net(b))),
        not(xor(net(a), net(b))),
        or(net(a), not(net(b))),
        // The longest operator is taken first: `^~`, then `~`.
        not(xor(net(a), not(net(b)))),
        not(not(net(a))),
        or(and(net(a), not(net(b))), and(not(net(a)), net(b))),
        xor(net(a), net(b)),
    ];
    let found = assignments(&module);
    assert_eq!(found.len(), expected.len());
    for (index, ((target, function), expected)) in found.iter().zip(&expected).enumerate() {
        assert_eq!(
            *target,
            bit(&module, "y", index as i32),
            "y[{index}] target"
        );
        assert_eq!(function, expected, "y[{index}]");
    }
}

#[test]
fn plain_headers_join_the_direction_and_the_net_type_of_a_port() {
    // A port declared in two parts, as a netlist writer emits them: its
    // direction and its net type, in either order.
    let module = module(
        &source(&[
            "module t (a, b, y, z);",
            "  input a;",
            "  wire a;",
            "  wire [3:0] b;",
            "  wire w;",
            "  input [3:0] b;",
            "  output [3:0] y;",
            "  wire [3:0] y;",
            "  output z;",
            "  wire z;",
            "  assign w = a;",
            "  assign y = b;",
            "  assign z = w;",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(
        ports(&module),
        [
            ("a", Direction::Input, None),
            ("b", Direction::Input, Some((3, 0))),
            ("y", Direction::Output, Some((3, 0))),
            ("z", Direction::Output, None),
        ]
    );
    // One net for each name, in the place and with the bits of its first
    // declaration.
    assert_eq!(names(module.nets().iter()), ["a", "b", "w", "y", "z"]);
    assert_eq!(module.bit_count(), 11);
    assert_eq!(scalar(&module, "a").index(), 0);
    assert_eq!(
        module
            .net("b")
            .unwrap()
            .bits()
            .map(Bit::index)
            .collect::<Vec<_>>(),
        [1, 2, 3, 4]
    );
    assert_eq!(module.net("b").unwrap().direction(), Some(Direction::Input));
    assert_eq!(module.net("w").unwrap().direction(), None);
    assert_eq!(scalar(&module, "w").index(), 5);
    assert_eq!(module.net("y").unwrap().bit(3).map(Bit::index), Some(6));
    assert_eq!(scalar(&module, "z").index(), 10);
    assert_eq!(names(module.inputs()), ["a", "b"]);
    assert_eq!(names(module.outputs()), ["y", "z"]);

    let mut expected = vec![(scalar(&module, "w"), net(scalar(&module, "a")))];
    for i in (0..4).rev() {
        expected.push((bit(&module, "y", i), net(bit(&module, "b", i))));
    }
    expected.push((scalar(&module, "z"), net(scalar(&module, "w"))));
    assert_eq!(assignments(&module), expected);
}

#[test]
fn buf_and_not_drive_every_terminal_but_the_last() {
    let module = module(
        &source(&[
            "module t (input a, input [1:0] d, output y, output z, output [2:0] v, output w);",
            "  buf g (y, z, a);",
            "  not h (v[2], v[0], v[1], d[1]);",
            "  buf (w, d[0]);",
            "endmodule",
        ]),
        "t",
    );
    let cases: [(Option<&str>, Gate, Vec<Bit>, Bit); 3] = [
        (
            Some("g"),
            Gate::Buf,
            vec![scalar(&module, "y"), scalar(&module, "z")],
            scalar(&module, "a"),
        ),
        (
            Some("h"),
            Gate::Not,
            vec![
                bit(&module, "v", 2),
                bit(&module, "v", 0),
                bit(&module, "v", 1),
            ],
            bit(&module, "d", 1),
        ),
        (
            None,
            Gate::Buf,
            vec![scalar(&module, "w")],
            bit(&module, "d", 0),
        ),
    ];
    assert_eq!(module.connections().len(), cases.len());
    for (connection, (name, gate, outputs, input)) in module.connections().iter().zip(cases) {
        assert_eq!(
            *connection,
            Connection::Gate {
                name: name.map(str::to_owned),
                gate,
                outputs,
                inputs: vec![Signal::Net(input)],
            }
        );
    }
}

#[test]
fn names_that_are_not_reserved_words_are_kept() {
    // Reserved words are lower case, and a name may hold one.
    let module = module(
        &source(&[
            "module Module (input AND, output wire_1);",
            "  wire Wire, andy, cell_1, endmodule_;",
            "  buf Buf (Wire, AND);",
            "  INV Not (.Input(Wire), .output_(wire_1));",
            "endmodule",
        ]),
        "Module",
    );
    assert_eq!(
        names(module.nets().iter()),
        ["AND", "wire_1", "Wire", "andy", "cell_1", "endmodule_"]
    );
    assert_eq!(module.connections().len(), 2);
}

#[test]
fn every_line_ending_ends_a_comment_and_counts_as_one_line() {
    let lines = [
        "module t (input a, output y);",
        "  // inverter",
        "  assign y = ~a; /* a comment",
        "  over two lines */",
        "endmodule",
    ];
    let parsed = Design::parse(&lines.join("\n")).unwrap();
    let module = parsed.module("t").unwrap();
    assert_eq!(
        assignments(module),
        [(scalar(module, "y"), not(net(scalar(module, "a"))))]
    );
    for ending in ["\r\n", "\r"] {
        assert_eq!(
            Design::parse(&lines.join(ending)).as_ref(),
            Ok(&parsed),
            "{ending:?}"
        );
    }

    let mut lines = lines.to_vec();
    lines.insert(4, "  buf (y, b);");
    for ending in ["\n", "\r\n", "\r"] {
        assert_eq!(
            diagnostic(&lines.join(ending)).line,
            5,
            "after comments, {ending:?}"
        );
    }
}

#[test]
fn constants_tie_inputs_to_a_known_value() {
    let module = module(
        &source(&[
            "module t (input a, output y, output z, output [3:0] q, output [3:0] k, output n);",
            "  AND2 g (.A(a), .B(1'b1), .Y(y));",
            "  AND2 h (.A(1'h0), .B(a), .Y(z));",
            "  RAM r (.D(4'ha), .E({a, 1'h1, 2'd2}), .F({6'o52, 8'B0000_0_1}), .Q(q));",
            "  xor (y, a, 1'b1);",
            "  nor (z, 1'B0, a);",
            "  not (y, 1'd1);",
            "  assign k = 4'hA;",
            "  assign n = a ^ 1'h1;",
            "endmodule",
        ]),
        "t",
    );
    let a = Signal::Net(scalar(&module, "a"));
    let (zero, one) = (Signal::Const(false), Signal::Const(true));
    let pins = |instance: usize, pin: usize| {
        let Connection::Instance { pins, .. } = &module.connections()[instance] else {
            panic!("connection {instance} is an instance");
        };
        (pins[pin].pin.as_str(), pins[pin].bits.clone())
    };
    assert_eq!(pins(0, 1), ("B", vec![one]));
    assert_eq!(pins(1, 0), ("A", vec![zero]));
    // Most significant first, extended with zeros to the size.
    assert_eq!(pins(2, 0), ("D", vec![one, zero, one, zero]));
    assert_eq!(pins(2, 1), ("E", vec![a, one, one, zero]));
    assert_eq!(
        pins(2, 2),
        (
            "F",
            vec![one, zero, one, zero, one, zero, zero, zero, zero, zero, zero, zero, zero, one]
        )
    );
    let inputs: Vec<Vec<Signal>> = module
        .connections()
        .iter()
        .filter_map(|connection| match connection {
            Connection::Gate { inputs, .. } => Some(inputs.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(inputs, [vec![a, one], vec![zero, a], vec![one]]);
    let targets: Vec<Bit> = module.net("k").unwrap().bits().collect();
    assert_eq!(driven(&module, &targets, &[]), 0b1010);
    assert_eq!(
        assignments(&module).last().unwrap(),
        &(
            scalar(&module, "n"),
            xor(net(scalar(&module, "a")), BitExpr::Const(true))
        )
    );
}

#[test]
fn the_parts_of_a_sized_constant_may_stand_apart() {
    // White space or a comment between the size and the base, and white
    // space between the base and the digits.
    let spellings = [
        "1'b1",
        "1'b 1",
        "1 'b1",
        "1 'b 1",
        "1\t'b\t1",
        "1\n'b\n1",
        "1\r\n'b\r\n1",
        "1\r'b\r1",
        "1\x0c'b\x0c1",
        "1/* size */'b1",
        "1 // size\n  'b1",
        "1 /* size */ 'b  1",
    ];
    for constant in spellings {
        let module = module(
            &source(&[
                "module t (input a, output y, output z, output [1:0] q, output n);",
                &format!("  assign y = {constant};"),
                &format!("  buf (z, {constant});"),
                &format!("  BUF2 u (.A({constant}), .B({{a, {constant}}}), .Q(q));"),
                &format!("  assign n = a & {constant};"),
                "endmodule",
            ]),
            "t",
        );
        let a = scalar(&module, "a");
        let one = Signal::Const(true);
        // The bit stays high in an assignment, at a gate input, at a pin
        // and in a concatenation at a pin.
        assert_eq!(
            assignments(&module),
            [
                (scalar(&module, "y"), BitExpr::Const(true)),
                (scalar(&module, "n"), and(net(a), BitExpr::Const(true))),
            ],
            "{constant:?}"
        );
        let [_, Connection::Gate { inputs, .. }, Connection::Instance { pins, .. }, _] =
            module.connections()
        else {
            panic!("{constant:?}: an assignment, a gate, an instance and an assignment");
        };
        assert_eq!(*inputs, [one], "{constant:?}");
        assert_eq!(pins[0].bits, [one], "{constant:?}");
        assert_eq!(pins[1].bits, [Signal::Net(a), one], "{constant:?}");
    }

    // Every base, with digits of more than one bit.
    assert_eq!(constant(8, "8 'h a5"), bits(8, 0xa5));
    assert_eq!(constant(8, "8'H\tA5"), bits(8, 0xa5));
    assert_eq!(constant(8, "8 'b 1010_0101"), bits(8, 0xa5));
    assert_eq!(constant(6, "6 'o 52"), bits(6, 0o52));
    assert_eq!(constant(4, "4 'd 10"), bits(4, 10));
    assert_eq!(constant(4, "4\n'D\n1_0"), bits(4, 10));

    // A line end inside a constant counts once, and a constant is reported
    // at the line of its size, spelled without its white space.
    for ending in ["\n", "\r\n", "\r"] {
        let apart = ["module t (input a, output y);", "  assign y = 1", "  'b"];
        let after = [&apart[..], &["  1;", "  buf (y, b);", "endmodule"]].concat();
        assert_eq!(
            diagnostic(&after.join(ending)),
            VerilogError {
                line: 5,
                message: "unresolved reference to net `b`".to_owned(),
            },
            "{ending:?}"
        );
        let inside = [&apart[..], &["  2;", "endmodule"]].concat();
        assert_eq!(
            diagnostic(&inside.join(ending)),
            VerilogError {
                line: 2,
                message: "the constant 1'b2 is malformed".to_owned(),
            },
            "{ending:?}"
        );
    }
}

#[test]
fn decimal_constants_are_read_at_their_size() {
    // 2^128 takes 129 bits: one, then 128 zeros.
    let two_to_128 = constant(129, "129'd340282366920938463463374607431768211456");
    assert_eq!(two_to_128.len(), 129);
    assert!(two_to_128[0]);
    assert!(two_to_128[1..].iter().all(|&bit| !bit));

    // The decimal and the hexadecimal spelling of one value are the same
    // bits: (size, decimal, hexadecimal).
    let values = [
        (1, "1", "1"),
        (8, "255", "ff"),
        // 2^63, 2^64 - 1 and 2^64: nineteen and twenty digits.
        (64, "9223372036854775808", "8000000000000000"),
        (64, "18446744073709551615", "ffffffffffffffff"),
        (65, "18446744073709551616", "10000000000000000"),
        // 10^38, 2^128 - 1 and 2^128: thirty-nine digits.
        (
            127,
            "100000000000000000000000000000000000000",
            "4b3b4ca85a86c47a098a224000000000",
        ),
        (
            128,
            "340282366920938463463374607431768211455",
            "ffffffffffffffffffffffffffffffff",
        ),
        (
            129,
            "340282366920938463463374607431768211456",
            "100000000000000000000000000000000",
        ),
        (
            197,
            "123456789012345678901234567890123456789012345678901234567890",
            "13aaf504e4bc1e62173f87a4378c37b49c8ccff196ce3f0ad2",
        ),
        // 10^60 and 2^256.
        (
            200,
            "1000000000000000000000000000000000000000000000000000000000000",
            "9f4f2726179a224501d762422c946590d91000000000000000",
        ),
        (
            257,
            "115792089237316195423570985008687907853269984665640564039457584007913129639936",
            "10000000000000000000000000000000000000000000000000000000000000000",
        ),
        // Wider than the value, with zeros and underscores before it.
        (
            300,
            "0000000000000000000000_340_282_366_920_938_463_463_374_607_431_768_211_456",
            "100000000000000000000000000000000",
        ),
    ];
    for (size, decimal, hexadecimal) in values {
        assert_eq!(
            constant(size, &format!("{size}'d{decimal}")),
            constant(size, &format!("{size}'h{hexadecimal}")),
            "{size}'d{decimal}"
        );
    }

    // A value of more bits than its size is rejected in either spelling:
    // by one bit, by a bit that starts a new limb, and by many digits.
    let nines = "9".repeat(60);
    let rejected = [
        "128'd340282366920938463463374607431768211456",
        "128'h100000000000000000000000000000000",
        "129'd680564733841876926926749214863536422912",
        "129'h200000000000000000000000000000000",
        "64'd18446744073709551616",
        "3'd8",
        &format!("1'd{nines}"),
    ];
    for constant in rejected {
        assert_eq!(
            diagnostic(&format!(
                "module t (output [299:0] y);\n  assign y = {constant};\nendmodule\n"
            )),
            VerilogError {
                line: 2,
                message: format!("the constant {constant} does not fit its size"),
            }
        );
    }
}

#[test]
fn one_statement_may_list_several_items() {
    let listed = module(
        &source(&[
            "module t (input a, output y, output z, output v, output w);",
            "  wire n, m;",
            "  assign n = a, y = ~n;",
            "  buf g1 (m, a), g2 (z, m);",
            "  INV u1 (.A(a), .Y(v)), u2 (.A(v), .Y(w));",
            "endmodule",
        ]),
        "t",
    );
    let apart = module(
        &source(&[
            "module t (input a, output y, output z, output v, output w);",
            "  wire n, m;",
            "  assign n = a;",
            "  assign y = ~n;",
            "  buf g1 (m, a);",
            "  buf g2 (z, m);",
            "  INV u1 (.A(a), .Y(v));",
            "  INV u2 (.A(v), .Y(w));",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(listed.connections().len(), 6);
    assert_eq!(listed, apart);
}

#[test]
fn words_only_systemverilog_reserves_are_names() {
    let design = Design::parse(&source(&[
        "module final (input bit, output y);",
        "  wire logic, int;",
        "  buf (logic, bit), (y, logic);",
        "endmodule",
        "module t (input a, output y);",
        "  wire bit;",
        "  final u (.bit(a), .y(bit));",
        "  buf (y, bit);",
        "endmodule",
    ]))
    .unwrap();
    assert_eq!(
        names(design.module("final").unwrap().nets().iter()),
        ["bit", "y", "logic", "int"]
    );
    assert_eq!(design.module("t").unwrap().connections().len(), 2);
}

#[test]
fn diagnostics_are_deterministic() {
    const LEFT: &str =
        "only a net, a select or a concatenation of them can be on the left of an assignment";
    let header = "module t (input a, output y);";
    let cases: Vec<(Vec<&str>, usize, &str)> = vec![
        (
            vec![header, "  xor (y, b, a);", "endmodule"],
            2,
            "unresolved reference to net `b`",
        ),
        (
            vec![
                "module t (input [7:0] a, output y);",
                "  assign y = a[8];",
                "endmodule",
            ],
            2,
            "bit 8 of `a` is outside [7:0]",
        ),
        (
            vec![
                "module t (input [7:0] a, output [3:0] y);",
                "  assign y = a[3:9];",
                "endmodule",
            ],
            2,
            "the slice [3:9] of `a` is outside [7:0]",
        ),
        (
            vec![
                "module t (input [0:3] a, output y);",
                "  assign y = a[2:0];",
                "endmodule",
            ],
            2,
            "the slice [2:0] of `a` runs against its declared range [0:3]",
        ),
        (
            vec![
                "module t (input [3:0] a, output y);",
                "  assign y = a[0:1];",
                "endmodule",
            ],
            2,
            "the slice [0:1] of `a` runs against its declared range [3:0]",
        ),
        (
            vec![header, "  assign y = a[0];", "endmodule"],
            2,
            "`a` is a scalar and has no bit 0",
        ),
        (
            vec![header, "  assign y = a[0:0];", "endmodule"],
            2,
            "`a` is a scalar and has no slice",
        ),
        (
            vec![header, "  wire a;", "endmodule"],
            2,
            "the net `a` is declared twice",
        ),
        (
            vec!["module t (input a, input a, output y);", "endmodule"],
            1,
            "the net `a` is declared twice",
        ),
        (
            vec![header, "  wire w, w;", "endmodule"],
            2,
            "the net `w` is declared twice",
        ),
        (
            vec![header, "  INV u (.A(a), .B(a), .A(a), .Y(y));", "endmodule"],
            2,
            "the pin `A` is connected twice on instance `u`",
        ),
        (
            vec![header, "  INV u (.*);", "endmodule"],
            2,
            "the wildcard connection `.*` is not supported",
        ),
        // An escaped identifier names something, and white space ends it.
        (
            vec![header, "  wire \\ ;", "endmodule"],
            2,
            "an escaped identifier has no name",
        ),
        (
            vec![header, "  wire \\a"],
            2,
            "an escaped identifier is not ended by white space",
        ),
        (
            vec![header, "  INV u (.A(a), .Y(w));", "endmodule"],
            2,
            "unresolved reference to net `w`",
        ),
        (
            vec!["module t (input a, inout b, output y);", "endmodule"],
            1,
            "`inout` ports are not supported",
        ),
        (
            vec!["module t (input a, output reg y);", "endmodule"],
            1,
            "the `reg` type is not supported; nets are `wire`",
        ),
        (
            vec!["module t (input tri a, output y);", "endmodule"],
            1,
            "the `tri` type is not supported; nets are `wire`",
        ),
        (
            vec![header, "  wire logic w;", "endmodule"],
            2,
            "the `logic` type is not supported; nets are `wire`",
        ),
        (
            vec![header, "  always @(*) y = a;", "endmodule"],
            2,
            "`always` is not part of a structural netlist",
        ),
        (
            vec![header, "  initial y = 1'b0;", "endmodule"],
            2,
            "`initial` is not part of a structural netlist",
        ),
        (
            vec![header, "  bufif0 (y, a, a);", "endmodule"],
            2,
            "the `bufif0` primitive is not supported",
        ),
        (
            vec![header, "  assign y = a && a;", "endmodule"],
            2,
            "the operator `&&` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = !a;", "endmodule"],
            2,
            "the operator `!` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a + a;", "endmodule"],
            2,
            "the operator `+` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a >> a;", "endmodule"],
            2,
            "the operator `>>` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = {a, 1};", "endmodule"],
            2,
            "the constant 1 has no size; write one such as 1'b0",
        ),
        (
            vec![header, "  assign {y, y} = a;", "endmodule"],
            2,
            "`y` is listed twice on the left of an assignment",
        ),
        (
            vec![
                "module t (input a, output [0:3] y);",
                "  assign {y[0:2], {y[2]}} = a;",
                "endmodule",
            ],
            2,
            "`y[2]` is listed twice on the left of an assignment",
        ),
        (
            vec![header, "  assign {y, a} = a;", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![
                "module t (a, y);",
                "  output y;",
                "  wire a;",
                "  assign {y, {a}} = 2'b01;",
                "  input a;",
                "endmodule",
            ],
            4,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  assign {y, 1'b0} = a;", "endmodule"],
            2,
            LEFT,
        ),
        (vec![header, "  assign {2{y}} = a;", "endmodule"], 2, LEFT),
        (vec![header, "  assign {y {y}} = a;", "endmodule"], 2, LEFT),
        (vec![header, "  assign {y & a} = a;", "endmodule"], 2, LEFT),
        (vec![header, "  assign {~y} = a;", "endmodule"], 2, LEFT),
        (vec![header, "  assign {(y)} = a;", "endmodule"], 2, LEFT),
        (
            vec![header, "  assign y = 1'bx;", "endmodule"],
            2,
            "the constant 1'bx has an unknown or high-impedance bit",
        ),
        (
            vec![header, "  INV u (.A(4'hz), .Y(y));", "endmodule"],
            2,
            "the constant 4'hz has an unknown or high-impedance bit",
        ),
        (
            vec![header, "  assign y = 1;", "endmodule"],
            2,
            "the constant 1 has no size; write one such as 1'b0",
        ),
        (
            vec![header, "  INV u (.A(0), .Y(y));", "endmodule"],
            2,
            "the constant 0 has no size; write one such as 1'b0",
        ),
        (
            vec![header, "  assign y = 1'h2;", "endmodule"],
            2,
            "the constant 1'h2 does not fit its size",
        ),
        (
            vec![header, "  xor (y, a, 3'd8);", "endmodule"],
            2,
            "the constant 3'd8 does not fit its size",
        ),
        (
            vec![header, "  assign y = 1'b2;", "endmodule"],
            2,
            "the constant 1'b2 is malformed",
        ),
        (
            vec![header, "  assign y = 4'da;", "endmodule"],
            2,
            "the constant 4'da is malformed",
        ),
        (
            vec![header, "  assign y = 1'b_1;", "endmodule"],
            2,
            "the constant 1'b_1 is malformed",
        ),
        (
            vec![header, "  assign y = 0'b0;", "endmodule"],
            2,
            "the size of the constant 0'b0 is not between 1 and 1048576",
        ),
        (
            vec![header, "  assign y = 1048577'b0;", "endmodule"],
            2,
            "the size of the constant 1048577'b0 is not between 1 and 1048576",
        ),
        // The base follows its apostrophe with no space, the digits hold
        // none, and no comment stands between the base and the digits.
        (
            vec![header, "  assign y = 1' b1;", "endmodule"],
            2,
            "unexpected character U+0027",
        ),
        (
            vec![header, "  assign y = 4'b 10 10;", "endmodule"],
            2,
            "expected `;`",
        ),
        (
            vec![header, "  assign y = 1'b/* one */1;", "endmodule"],
            2,
            "the constant 1'b is malformed",
        ),
        (
            vec![header, "  assign y = 1'b // one", "  1;", "endmodule"],
            2,
            "the constant 1'b is malformed",
        ),
        // A constant is spelled without the white space between its parts.
        (
            vec![header, "  assign y = 1 'h 2;", "endmodule"],
            2,
            "the constant 1'h2 does not fit its size",
        ),
        (
            vec![header, "  INV u (.A(4 'h z), .Y(y));", "endmodule"],
            2,
            "the constant 4'hz has an unknown or high-impedance bit",
        ),
        (
            vec![header, "  assign y = 0 'b 0;", "endmodule"],
            2,
            "the size of the constant 0'b0 is not between 1 and 1048576",
        ),
        // A base makes a number a constant wherever it stands.
        (
            vec!["module t (input [8 'h0:0] a, output y);", "endmodule"],
            1,
            "a range bound is a decimal number",
        ),
        // A base without a size before it is not read.
        (
            vec![header, "  assign y = 'b1;", "endmodule"],
            2,
            "unexpected character U+0027",
        ),
        (
            vec![header, "  and (y, a, 2'b01);", "endmodule"],
            2,
            "a gate terminal must be one bit",
        ),
        (
            vec![header, "  and (1'b1, a, a);", "endmodule"],
            2,
            "a `and` instance cannot drive a constant",
        ),
        (
            vec![header, "  buf (y, 1'b0, a);", "endmodule"],
            2,
            "a `buf` instance cannot drive a constant",
        ),
        (vec![header, "  assign 1'b0 = a;", "endmodule"], 2, LEFT),
        // A word only SystemVerilog reserves is a type before a name.
        (
            vec![header, "  wire bit w;", "endmodule"],
            2,
            "the `bit` type is not supported; nets are `wire`",
        ),
        (
            vec!["module t (input bit [1:0] a);", "endmodule"],
            1,
            "the `bit` type is not supported; nets are `wire`",
        ),
        (
            vec![header, "  final y = a;", "endmodule"],
            2,
            "`final` is not part of a structural netlist",
        ),
        // Every item of a list is checked.
        (
            vec![header, "  assign y = a,;", "endmodule"],
            2,
            "expected a net name",
        ),
        (
            vec![header, "  buf g (y, a), g (y, a);", "endmodule"],
            2,
            "the instance `g` is declared twice",
        ),
        (
            vec![header, "  INV u (.A(a), .Y(y)),", "  (.A(a));", "endmodule"],
            3,
            "expected an instance name after the cell type `INV`",
        ),
        (
            vec![header, "  assign a = y;", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  buf (a, y);", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  assign y = ;", "endmodule"],
            2,
            "expected an operand",
        ),
        (
            vec![header, "  assign y a;", "endmodule"],
            2,
            "expected `=`",
        ),
        (
            vec![header, "  assign y = a & ;", "endmodule"],
            2,
            "expected an operand",
        ),
        (
            vec![header, "  assign y = (a;", "endmodule"],
            2,
            "expected `)`",
        ),
        (
            vec![header, "  assign y = a", "endmodule"],
            3,
            "expected `;`",
        ),
        (
            vec![header, "  assign #1 y = a;", "endmodule"],
            2,
            "a delay on `assign` is not supported",
        ),
        (
            vec![header, "  assign w = a;", "endmodule"],
            2,
            "unresolved reference to net `w`",
        ),
        (
            vec![header, "  wire w = a;", "endmodule"],
            2,
            "expected `;`",
        ),
        (
            vec![header, "  and (y, a[0]);", "endmodule"],
            2,
            "`a` is a scalar and has no bit 0",
        ),
        (
            vec![
                "module t (input [7:0] a, output y);",
                "  buf (y, a);",
                "endmodule",
            ],
            2,
            "a gate terminal must be one bit",
        ),
        (
            vec![
                "module t (input [7:0] a, output [7:0] y);",
                "  buf (y, a[3:0]);",
                "endmodule",
            ],
            2,
            "a gate terminal must be one bit",
        ),
        (
            vec![header, "  buf (y);", "endmodule"],
            2,
            "a `buf` instance has at least one output and one input",
        ),
        (
            vec![header, "  not (y);", "endmodule"],
            2,
            "a `not` instance has at least one output and one input",
        ),
        (
            // Every terminal of a `buf` but the last is an output.
            vec![header, "  buf (y, a, a);", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  xor (y);", "endmodule"],
            2,
            "a `xor` instance has an output and at least one input",
        ),
        (
            vec![header, "  and #1 (y, a);", "endmodule"],
            2,
            "gate delays and drive strength are not supported",
        ),
        (
            vec![header, "  INV #(.X(1)) u (.A(a), .Y(y));", "endmodule"],
            2,
            "instance parameter values are not supported",
        ),
        (
            vec![header, "  INV u [1:0] (.A(a), .Y(y));", "endmodule"],
            2,
            "instance arrays are not supported",
        ),
        (
            vec![
                header,
                "  INV u (.A(a), .Y(y));",
                "  INV u (.A(a), .Y(y));",
                "endmodule",
            ],
            3,
            "the instance `u` is declared twice",
        ),
        (
            vec![header, "  and g (y, a);", "  or g (y, a);", "endmodule"],
            3,
            "the instance `g` is declared twice",
        ),
        (
            vec![header, "  INV u (.A(a) .Y(y));", "endmodule"],
            2,
            "expected `)`",
        ),
        (
            vec![header, "  INV u (.A a, .Y(y));", "endmodule"],
            2,
            "expected `(`",
        ),
        (
            vec![header, "  INV u (.3(a), .Y(y));", "endmodule"],
            2,
            "expected a pin name after `.`",
        ),
        (
            vec![header, "  INV u (.A(a), .Y(y))", "endmodule"],
            3,
            "expected `;`",
        ),
        (
            vec![header, "  y = a;", "endmodule"],
            2,
            "expected an instance name after the cell type `y`",
        ),
        (
            vec![header, "  ;", "endmodule"],
            2,
            "expected a declaration, an instance or `assign`",
        ),
        (
            vec![header, "endmodule : t"],
            2,
            "a label after `endmodule` is not supported",
        ),
        (
            vec![header, "  reg r;", "endmodule"],
            2,
            "`reg` is not part of a structural netlist",
        ),
        (vec![header], 1, "the module is not closed with `endmodule`"),
        (
            vec![header, "  /* open", "endmodule"],
            2,
            "unterminated comment",
        ),
        (
            vec!["module t (a, y);", "endmodule"],
            1,
            "the port `a` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input a;", "endmodule"],
            1,
            "the port `y` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input a;", "  wire y;", "endmodule"],
            1,
            "the port `y` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input b;", "endmodule"],
            2,
            "the port `b` is not in the port list",
        ),
        (
            vec!["module t (a, a);", "  input a;", "endmodule"],
            1,
            "the port `a` is listed twice",
        ),
        (
            vec![header, "  input b;", "endmodule"],
            2,
            "the port `b` is declared in the body of a module with an ANSI header",
        ),
        (
            vec![
                "module t (output y input a);",
                "  assign y = a;",
                "endmodule",
            ],
            1,
            "expected `)`",
        ),
        (
            vec!["module t #(1) (input a, output y);", "endmodule"],
            1,
            "a module parameter list is not supported",
        ),
        (
            vec!["module t (input [7:a] a, output y);", "endmodule"],
            1,
            "a range bound is a decimal number",
        ),
        (
            vec!["module t (input [7] a, output y);", "endmodule"],
            1,
            "expected `:`",
        ),
        (
            vec!["module t (input [7:0 a, output y);", "endmodule"],
            1,
            "expected `]`",
        ),
        (
            vec!["module t (input [99999999999:0] a, output y);", "endmodule"],
            1,
            "the range bound is too large",
        ),
        (
            vec!["module t (input [1048577:0] a, output y);", "endmodule"],
            1,
            "the range [1048577:0] is too wide",
        ),
        (
            vec!["module t (input [8'h0:0] a, output y);", "endmodule"],
            1,
            "a range bound is a decimal number",
        ),
        (
            vec!["module 9 (input a);", "endmodule"],
            1,
            "expected a module name after `module`",
        ),
        (vec!["endmodule"], 1, "expected `module`"),
        (
            vec!["", "module t;", "endmodule", "module t;", "endmodule"],
            4,
            "the module `t` is defined twice",
        ),
        (
            vec![header, "  @;", "endmodule"],
            2,
            "unexpected character U+0040",
        ),
        (
            vec![header, "  `define X 1", "endmodule"],
            2,
            "a compiler directive is not supported",
        ),
        (
            vec![header, "  wire 'b0;", "endmodule"],
            2,
            "unexpected character U+0027",
        ),
        // Operators are scanned one at a time, and each keeps its meaning.
        (
            vec![header, "  assign y = a ~& a;", "endmodule"],
            2,
            "the operator `~&` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = ~|a;", "endmodule"],
            2,
            "the operator `~|` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a===a;", "endmodule"],
            2,
            "the operator `===` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a<<<a;", "endmodule"],
            2,
            "the operator `<<<` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a&-a;", "endmodule"],
            2,
            "the operator `-` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a&&~a;", "endmodule"],
            2,
            "the operator `&&` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = ~~a;", "endmodule"],
            2,
            "a `~` directly after `~` needs parentheses",
        ),
        (
            vec![header, "  assign y = a & ~ ~a;", "endmodule"],
            2,
            "a `~` directly after `~` needs parentheses",
        ),
        // A port of a plain header is declared once in each part.
        (
            vec![
                "module t (a, y);",
                "  input a;",
                "  wire a;",
                "  wire a;",
                "endmodule",
            ],
            4,
            "the net `a` is declared twice",
        ),
        (
            vec!["module t (a, y);", "  input a;", "  input a;", "endmodule"],
            3,
            "the net `a` is declared twice",
        ),
        (
            vec!["module t (a, y);", "  input a;", "  output a;", "endmodule"],
            3,
            "the net `a` is declared twice",
        ),
        (
            vec![
                "module t (a, y);",
                "  input wire a;",
                "  wire a;",
                "endmodule",
            ],
            3,
            "the net `a` is declared twice",
        ),
        (
            vec![
                "module t (a, y);",
                "  wire a;",
                "  input wire a;",
                "endmodule",
            ],
            3,
            "the net `a` is declared twice",
        ),
        (
            vec![
                "module t (a, y);",
                "  wire a;",
                "  input a;",
                "  input a;",
                "endmodule",
            ],
            4,
            "the net `a` is declared twice",
        ),
        (
            vec![
                "module t (a, y);",
                "  input [3:0] a;",
                "  wire a;",
                "endmodule",
            ],
            3,
            "the declarations of the port `a` disagree: [3:0] and a scalar",
        ),
        (
            vec![
                "module t (a, y);",
                "  input a;",
                "  wire [3:0] a;",
                "endmodule",
            ],
            3,
            "the declarations of the port `a` disagree: a scalar and [3:0]",
        ),
        (
            vec![
                "module t (a, y);",
                "  output [3:0] y;",
                "  wire [0:3] y;",
                "endmodule",
            ],
            3,
            "the declarations of the port `y` disagree: [3:0] and [0:3]",
        ),
        (
            vec![
                "module t (a, y);",
                "  wire [7:0] a;",
                "  input [3:0] a;",
                "endmodule",
            ],
            3,
            "the declarations of the port `a` disagree: [7:0] and [3:0]",
        ),
        (
            vec!["module t (a, y);", "  wire w;", "  input w;", "endmodule"],
            3,
            "the port `w` is not in the port list",
        ),
        (
            // A net driven before it is declared an input.
            vec![
                "module t (a, y);",
                "  output y;",
                "  wire a;",
                "  assign a = y;",
                "  input a;",
                "endmodule",
            ],
            4,
            "the input `a` cannot be driven",
        ),
        (
            vec![
                "module t (a, y);",
                "  output y;",
                "  wire [1:0] a;",
                "  not (a[0], y);",
                "  buf (a[1], y);",
                "  input [1:0] a;",
                "endmodule",
            ],
            4,
            "the input `a` cannot be driven",
        ),
        (
            vec![
                "module t (a, y);",
                "  input a;",
                "  wire a;",
                "  output y;",
                "  assign a = y;",
                "endmodule",
            ],
            5,
            "the input `a` cannot be driven",
        ),
        // Nets and instances share the names of a module.
        (
            vec![header, "  wire n;", "  buf n (y, a);", "endmodule"],
            3,
            "the instance `n` is already declared as a net",
        ),
        (
            vec![header, "  buf n (y, a);", "  wire n;", "endmodule"],
            3,
            "the net `n` is already declared as an instance",
        ),
        (
            vec![header, "  INV y (.A(a), .Y(y));", "endmodule"],
            2,
            "the instance `y` is already declared as a net",
        ),
        (
            vec![
                header,
                "  INV u (.A(a), .Y(y));",
                "  wire w, u;",
                "endmodule",
            ],
            3,
            "the net `u` is already declared as an instance",
        ),
        (
            vec![header, "  and a (y, a);", "endmodule"],
            2,
            "the instance `a` is already declared as a net",
        ),
        (
            vec![
                "module t (a, y, u);",
                "  input a;",
                "  output y;",
                "  INV u (.A(a), .Y(y));",
                "  output u;",
                "endmodule",
            ],
            5,
            "the net `u` is already declared as an instance",
        ),
        // A reserved word names nothing, and a net type is written once.
        (
            vec![
                "module t (input a, output and);",
                "  assign and = a;",
                "endmodule",
            ],
            1,
            "the reserved word `and` cannot be used as a name",
        ),
        (
            vec!["module t ();", "  wire wire w;", "endmodule"],
            2,
            "the reserved word `wire` cannot be used as a name",
        ),
        (
            vec!["module t (input wire wire a);", "endmodule"],
            1,
            "the reserved word `wire` cannot be used as a name",
        ),
        (
            vec!["module t (a, y);", "  output wire wire y;", "endmodule"],
            2,
            "the reserved word `wire` cannot be used as a name",
        ),
        (
            vec!["module reg (input a);", "endmodule"],
            1,
            "the reserved word `reg` cannot be used as a name",
        ),
        (
            vec!["module t (a, output);", "endmodule"],
            1,
            "the reserved word `output` cannot be used as a name",
        ),
        (
            vec![header, "  wire w, for;", "endmodule"],
            2,
            "the reserved word `for` cannot be used as a name",
        ),
        (
            vec![header, "  buf wire (y, a);", "endmodule"],
            2,
            "the reserved word `wire` cannot be used as a name",
        ),
        (
            vec![header, "  INV table (.A(a), .Y(y));", "endmodule"],
            2,
            "the reserved word `table` cannot be used as a name",
        ),
        (
            vec![header, "  INV u (.and(a), .Y(y));", "endmodule"],
            2,
            "the reserved word `and` cannot be used as a name",
        ),
        (
            vec![header, "  assign y = or;", "endmodule"],
            2,
            "the reserved word `or` cannot be used as a name",
        ),
        (
            vec![header, "  xor (y, a, uwire);", "endmodule"],
            2,
            "the reserved word `uwire` cannot be used as a name",
        ),
        (
            vec![header, "  default u (.A(a), .Y(y));", "endmodule"],
            2,
            "`default` is not part of a structural netlist",
        ),
        (
            vec![header, "  module u (.A(a), .Y(y));", "endmodule"],
            2,
            "`module` is not part of a structural netlist",
        ),
    ];
    for (lines, line, message) in cases {
        let source = source(&lines);
        assert_eq!(
            diagnostic(&source),
            VerilogError {
                line,
                message: message.to_owned(),
            },
            "source: {source:?}"
        );
    }
    // The first construct outside the grammar stops the read.
    assert_eq!(
        diagnostic(&source(&[
            header,
            "  xor (y, b, a);",
            "  not (q, a);",
            "endmodule"
        ])),
        VerilogError {
            line: 2,
            message: "unresolved reference to net `b`".to_owned(),
        }
    );
}

#[test]
fn diagnostics_display_their_line() {
    let error = Design::parse(&source(&[
        "module t (input a, output y);",
        "  xor (y, b, a);",
        "endmodule",
    ]))
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Verilog line 2: unresolved reference to net `b`"
    );
    assert_eq!(
        error,
        VerilogError {
            line: 2,
            message: "unresolved reference to net `b`".to_owned(),
        }
    );
}

#[test]
fn reads_escaped_identifiers_by_their_names() {
    // A backslash, the name, and the white space that ends it (IEEE Std
    // 1364-2005, 3.7.1). The name is what stands between, so a dot, a
    // bracket or a reserved word can be part of it, and the backslash and
    // the space are not. This is how Yosys writes a flattened hierarchy.
    let source = "module \\top  (\\a , \\b , \\out );
  input \\a ;
  input [1:0] \\b ;
  output \\out ;
  wire \\n.x , \\n.y , \\module , \\begin ;
  assign \\n.x  = \\a  & \\b [1];
  assign \\n.y  = \\n.x ;
  INV \\u.i  (.A(\\n.y ), .Y(\\module ));
  assign \\begin  = \\module ;
  BUF \\u.j  (\\begin , \\out );
endmodule";
    let top = module(source, "top");
    let m = &top;
    assert_eq!(
        names(m.nets().iter()),
        ["a", "b", "out", "n.x", "n.y", "module", "begin"]
    );
    let instances: Vec<&Connection> = m
        .connections()
        .iter()
        .filter(|connection| {
            matches!(
                connection,
                Connection::Instance { .. } | Connection::Positional { .. }
            )
        })
        .collect();
    // By name, and by position: each instance under its path, each pin
    // and term the net it is tied to.
    let pin_names = ["A", "Y"];
    let described: Vec<NameRow> = instances
        .iter()
        .map(|connection| match connection {
            Connection::Instance { name, cell, pins } => (
                name.as_str(),
                cell.as_str(),
                pins.iter()
                    .map(|pin| (pin.pin.as_str(), net_name(m, &pin.bits)))
                    .collect(),
            ),
            Connection::Positional { name, cell, ports } => (
                name.as_str(),
                cell.as_str(),
                ports
                    .iter()
                    .enumerate()
                    .map(|(index, bits)| (pin_names[index], net_name(m, bits.as_deref().unwrap())))
                    .collect(),
            ),
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(
        described,
        [
            ("u.i", "INV", vec![("A", "n.y"), ("Y", "module")]),
            ("u.j", "BUF", vec![("A", "begin"), ("Y", "out")]),
        ]
    );
    // A plain header whose first port is escaped is not an ANSI one.
    let escaped = module("module m (\\input ); input \\input ; endmodule", "m");
    assert_eq!(names(escaped.inputs()), ["input"]);

    // The ending white space is part of the token: a line end after an
    // escaped name ends the line, and what follows is read on the next.
    let error =
        Design::parse("module m (input a, output y);\n  wire \\w\n  @;\nendmodule").unwrap_err();
    assert_eq!(
        (error.line, error.message.as_str()),
        (3, "unexpected character U+0040")
    );
    // A carriage return, with or without a line feed, ends it the same way.
    for end in ["\r", "\r\n"] {
        let error = Design::parse(&format!(
            "module m (input a, output y);{end}  wire \\w{end}  @;{end}endmodule"
        ))
        .unwrap_err();
        assert_eq!(error.line, 3);
    }
    // Anything but white space continues the name.
    let dotted = module("module m; wire \\a;b ; endmodule", "m");
    assert!(dotted.net("a;b").is_some());
    // A name that nothing follows is not ended.
    let error = Design::parse("module m; wire \\a").unwrap_err();
    assert_eq!(
        error.message,
        "an escaped identifier is not ended by white space"
    );
}

/// An instance with its cell and, per pin or term, the net it is tied to.
type NameRow<'s> = (&'s str, &'s str, Vec<(&'s str, &'s str)>);

/// The name of the one net a connection holds, or `constant`.
fn net_name<'m>(module: &'m Module, bits: &[Signal]) -> &'m str {
    match bits {
        [Signal::Net(bit)] => module.location(*bit).expect("a bit of the module").0.name(),
        [Signal::Const(_)] => "constant",
        _ => panic!("one bit, {bits:?}"),
    }
}

#[test]
fn keeps_connections_by_position_in_source_order() {
    // The ports a positional connection stands for are the module's to
    // say, so the reader keeps the terms as written: an empty term is
    // `None`, and a constant or a concatenation is a term like any other.
    let source = "module t (input a, input b, output y, output z);
  INV u (y, a, , 1'b0, {a, b});
  INV v (), w (.A(a), .Y(z));
  BUF x (.A(), .Y());
endmodule";
    let t = module(source, "t");
    let m = &t;
    let described: Vec<&Connection> = m.connections().iter().collect();
    let a = scalar(m, "a");
    let b = scalar(m, "b");
    let y = scalar(m, "y");
    let z = scalar(m, "z");
    assert_eq!(
        described[0],
        &Connection::Positional {
            name: "u".to_owned(),
            cell: "INV".to_owned(),
            ports: vec![
                Some(vec![Signal::Net(y)]),
                Some(vec![Signal::Net(a)]),
                None,
                Some(vec![Signal::Const(false)]),
                Some(vec![Signal::Net(a), Signal::Net(b)]),
            ],
        }
    );
    // An instance with empty brackets connects no pin, and a pin with
    // empty brackets is unconnected: it holds no bit.
    assert_eq!(
        described[1],
        &Connection::Instance {
            name: "v".to_owned(),
            cell: "INV".to_owned(),
            pins: vec![],
        }
    );
    assert_eq!(
        described[2],
        &Connection::Instance {
            name: "w".to_owned(),
            cell: "INV".to_owned(),
            pins: vec![
                PinConnection {
                    pin: "A".to_owned(),
                    bits: vec![Signal::Net(a)]
                },
                PinConnection {
                    pin: "Y".to_owned(),
                    bits: vec![Signal::Net(z)]
                },
            ],
        }
    );
    assert_eq!(
        described[3],
        &Connection::Instance {
            name: "x".to_owned(),
            cell: "BUF".to_owned(),
            pins: vec![
                PinConnection {
                    pin: "A".to_owned(),
                    bits: vec![]
                },
                PinConnection {
                    pin: "Y".to_owned(),
                    bits: vec![]
                },
            ],
        }
    );
    // The instance names are apart from the nets, and a pin named twice is
    // still an error, written with empty brackets or not.
    for (statement, message) in [
        (
            "  INV y (a, a);",
            "the instance `y` is already declared as a net",
        ),
        (
            "  INV u (.A(), .A());",
            "the pin `A` is connected twice on instance `u`",
        ),
        (
            "  INV u (.*);",
            "the wildcard connection `.*` is not supported",
        ),
    ] {
        let source = format!("module t (input a, output y);\n{statement}\nendmodule");
        let error = Design::parse(&source).unwrap_err();
        assert_eq!((error.line, error.message.as_str()), (2, message));
    }
}

#[test]
fn concatenations_are_read_on_both_sides_of_an_assignment() {
    let text = source(&[
        "module t (input [7:0] a, input [0:3] b, input c,",
        "          output [3:0] y, output [0:3] z, output w, output v);",
        "  wire [5:0] n;",
        "  assign { y[3:2], {z[0:1], y[1:0]}, w } = { a[7:6], {b[1:2], {1'b1, c}}, a[0] };",
        "  assign {z[2:3], v} = {b[0], c, a[1]}, n = {a[3], {2'b10}};",
        "endmodule",
    ]);
    let module = module(&text, "t");
    let one = |name: &str, index: i32| net(bit(&module, name, index));
    let constant = BitExpr::Const;
    let expected = vec![
        (bit(&module, "y", 3), one("a", 7)),
        (bit(&module, "y", 2), one("a", 6)),
        (bit(&module, "z", 0), one("b", 1)),
        (bit(&module, "z", 1), one("b", 2)),
        (bit(&module, "y", 1), constant(true)),
        (bit(&module, "y", 0), net(scalar(&module, "c"))),
        (scalar(&module, "w"), one("a", 0)),
        (bit(&module, "z", 2), one("b", 0)),
        (bit(&module, "z", 3), net(scalar(&module, "c"))),
        (scalar(&module, "v"), one("a", 1)),
        // `{a[3], {2'b10}}` has three bits, extended to the six of `n`.
        (bit(&module, "n", 5), constant(false)),
        (bit(&module, "n", 4), constant(false)),
        (bit(&module, "n", 3), constant(false)),
        (bit(&module, "n", 2), one("a", 3)),
        (bit(&module, "n", 1), constant(true)),
        (bit(&module, "n", 0), constant(false)),
    ];
    assert_eq!(assignments(&module), expected);
}

#[test]
fn a_concatenation_takes_the_total_width_of_its_items() {
    let text = source(&[
        "module t (input [1:0] a, input b, output [1:0] h, output l,",
        "          output [3:0] y, output [3:0] n, output [2:0] m);",
        // Cut to the three bits of the left side.
        "  assign {h, l} = {b, a, a};",
        // Extended with zeros, before and after an operator.
        "  assign y = {a, b};",
        "  assign n = ~{a, b};",
        "  assign m = {a, b} & {1'b1, a};",
        "endmodule",
    ]);
    let module = module(&text, "t");
    let targets = |names: &[&str]| -> Vec<Bit> {
        names
            .iter()
            .flat_map(|name| module.net(name).unwrap().bits())
            .collect()
    };
    for a in 0..4 {
        for b in 0..2 {
            let mut set = ones(&module, "a", a);
            set.extend(ones(&module, "b", b));
            let ab = a << 1 | b;
            let read = |names: &[&str]| driven(&module, &targets(names), &set);
            assert_eq!(read(&["h", "l"]), (b << 4 | a << 2 | a) & 7);
            assert_eq!(read(&["y"]), ab);
            assert_eq!(read(&["n"]), !ab & 15);
            assert_eq!(read(&["m"]), ab & (4 | a));
        }
    }
}

#[test]
fn bounds_how_deep_concatenations_nest() {
    const DEEPEST: usize = 256;
    let nested =
        |depth: usize, name: &str| format!("{}{name}{}", "{".repeat(depth), "}".repeat(depth));
    // Each place that reads a concatenation, with the deepest one on a line
    // of its own.
    let statements: [fn(&str) -> String; 4] = [
        |item| format!("  assign\n{item} = a;"),
        |item| format!("  assign y =\n{};", item.replace('y', "a")),
        |item| format!("  BUF u (.A(\n{}), .Y(y));", item.replace('y', "a")),
        |item| format!("  buf (y,\n{});", item.replace('y', "a")),
    ];
    for statement in statements {
        let parse = |depth| {
            Design::parse(&source(&[
                "module t (input a, output y);",
                &statement(&nested(depth, "y")),
                "endmodule",
            ]))
        };
        assert!(parse(DEEPEST).is_ok());
        for depth in [DEEPEST + 1, 1_000_000] {
            let error = parse(depth).unwrap_err();
            assert_eq!(
                (error.line, error.message.as_str()),
                (3, "concatenations nest more than 256 deep")
            );
        }
    }
    // The level is left at each `}`: it bounds depth, not how many there are.
    let many = vec![nested(DEEPEST - 1, "a"); 3].join(", ");
    let text = source(&[
        "module t (input a, output [2:0] y);",
        &format!("  assign y = {{{many}}};"),
        "endmodule",
    ]);
    assert!(Design::parse(&text).is_ok());
}

/// The value the assignments of a module with the body `assign y = <rhs>;`
/// drive onto its `width` bits of `y`, under every assignment to its inputs
/// `a`, `b` (two bits), `c`, `d`, `e`, `f` and `v` (three bits).
fn truth_table(width: usize, rhs: &str) -> Vec<u32> {
    let text = format!(
        "module t (input a, input [1:0] b, input c, input d, input e, input f,\n  \
         input [2:0] v, output [{}:0] y);\n  assign y = {rhs};\nendmodule\n",
        width - 1
    );
    let module = module(&text, "t");
    let inputs: Vec<Bit> = module.inputs().flat_map(|net| net.bits()).collect();
    let targets: Vec<Bit> = module.net("y").unwrap().bits().collect();
    (0..1u32 << inputs.len())
        .map(|assignment| {
            let ones: Vec<Bit> = inputs
                .iter()
                .enumerate()
                .filter(|&(k, _)| assignment >> k & 1 == 1)
                .map(|(_, &bit)| bit)
                .collect();
            driven(&module, &targets, &ones)
        })
        .collect()
}

#[test]
fn reads_expressions_as_concatenation_items_at_their_own_widths() {
    for (width, written, explicit) in [
        (4, "{~a, b}", "{1'b0, ~a, b}"),
        (4, "~a", "{~a, ~a, ~a, ~a} ^ 4'b0000"),
        (4, "{a & c, ~d}", "{2'b00, a & c, ~d}"),
        (4, "{{a ^ c, ~b}, d}", "{a ^ c, ~b[1], ~b[0], d}"),
        (2, "{~a, b, d | e}", "{b[0], d | e}"),
        (
            4,
            "{c ? a : b, d}",
            "{1'b0, c & b[1], c & a | ~c & b[0], d}",
        ),
    ] {
        // The second row is `~a` extended before it is negated.
        let explicit = if written == "~a" {
            "{3'b111, ~a}"
        } else if written.starts_with("{c ?") {
            "{1'b0, ~c & b[1], c & a | ~c & b[0], d}"
        } else {
            explicit
        };
        assert_eq!(
            truth_table(width, written),
            truth_table(width, explicit),
            "{written}"
        );
    }
}

#[test]
fn reads_replications_of_whole_groups() {
    for (written, explicit) in [
        ("{2{a, 1'b0}}", "{a, 1'b0, a, 1'b0}"),
        ("{4{a}}", "{a, a, a, a}"),
        ("{2{{2{a}}}}", "{a, a, a, a}"),
        ("{c, {2{d, {1{~e}}}}}", "{c, d, ~e, d, ~e}"),
        ("{1_0{a}}", "{a, a, a, a}"),
        ("{2{b}} & {a, c, d, e}", "{b, b} & {a, c, d, e}"),
    ] {
        assert_eq!(
            truth_table(4, written),
            truth_table(4, explicit),
            "{written}"
        );
    }
}

#[test]
fn reads_conditionals() {
    let same = |written: &str, explicit: &str| {
        assert_eq!(
            truth_table(4, written),
            truth_table(4, explicit),
            "{written}"
        );
    };
    // Below `|`, and to the right.
    same("a | c ? d : e ? f : b", "(a | c) ? d : (e ? f : b)");
    same("a ? c ? d : e : f", "a ? (c ? d : e) : f");
    assert_ne!(
        truth_table(4, "a | c ? d : e"),
        truth_table(4, "a | (c ? d : e)")
    );
    // Any set bit of the condition, at its own width: the high one alone.
    same("v ? c : d", "(v[2] | v[1] | v[0]) ? c : d");
    same("{a, 2'b00} ? c : d", "a ? c : d");
    same("3'b000 ? c : d", "d");
    same("~a ? c : d", "a ? d : c");
    // The branches take the width of the context before the operator.
    same("c ? ~a : b", "c ? {3'b111, ~a} : {2'b00, b}");
    same("{c ? ~a : b}", "c ? {2'b00, 1'b1, ~a} : {2'b00, b}");
    // Branches wider than the target are cut.
    assert_eq!(
        truth_table(1, "c ? b : {d, e}"),
        truth_table(1, "c ? b[0] : e")
    );
}

#[test]
fn replicates_signals_at_instance_pins_in_order() {
    let text = "module top (input a, input c, output y);
        sub u (.p({2{a, c}}), .q(y));
        sub w ({1{{2{c}}, a, a}}, );
        LIB l (.A({1{a}}), .Y(y));
        buf (y, {1{a}});
      endmodule
      module sub (input [3:0] p, output q); endmodule";
    let module = module(text, "top");
    let bit = |name: &str| Signal::Net(module.net(name).unwrap().bits().next().unwrap());
    let (a, c) = (bit("a"), bit("c"));
    let [Connection::Instance { pins, .. }, Connection::Positional { ports, .. }, ..] =
        module.connections()
    else {
        panic!("two instances of `sub`");
    };
    assert_eq!(pins[0].bits, [a, c, a, c]);
    assert_eq!(ports[0].as_deref(), Some(&[c, c, a, a][..]));
}

#[test]
fn rejects_malformed_replications_conditionals_and_reductions() {
    const COUNT: &str = "a replication count is a positive decimal number";
    const WIDE: &str = "wider than 1048576 bits";
    for (statement, expected) in [
        ("assign y = {0{a}};", COUNT),
        ("assign y = {a{a}};", COUNT),
        ("assign y = {2'd2{a}};", COUNT),
        ("assign y = {(2){a}};", "has no size"),
        ("assign y = {a, {a {a}}};", COUNT),
        ("assign y = {2{a}, a};", "expected `}`"),
        ("assign y = {a, 2{a}};", "a replication is written"),
        ("assign y = 2{a};", "a replication is written"),
        ("assign y = {2{3{a}}};", "a replication is written"),
        (
            "assign y = {99999999999999999999{a}};",
            "count is too large",
        ),
        ("assign y = {1000000000{a}};", WIDE),
        ("assign y = {18446744073709551615{a, a}};", WIDE),
        ("assign y = {1024{{1025{a}}}};", WIDE),
        ("assign y = {{1048576{a}}, a};", WIDE),
        ("sub u (.p({1000000000{a}}));", WIDE),
        ("sub u (.p({1024{{1025{a}}}}));", WIDE),
        ("assign y = a ? a;", "expected `:`"),
        ("assign y = a ? : a;", "expected an operand"),
        ("assign y = a ? a : ;", "expected an operand"),
        ("assign y = a : a;", "expected `;`"),
        ("assign y = {a ? a, a};", "expected `:`"),
        ("assign {2{y}} = a;", "can be on the left of an assignment"),
        ("assign {a & y} = a;", "the input `a` cannot be driven"),
        ("assign {y & a} = a;", "can be on the left of an assignment"),
        ("assign y ? a : a = a;", "expected `=`"),
        ("assign y = ~^a;", "the operator `~^` is not supported"),
        ("assign y = ^~a;", "the operator `^~` is not supported"),
        ("assign y = {a, ~^a};", "the operator `~^` is not supported"),
        ("buf ({1{y}}, a);", "a replication cannot be on an output"),
        ("sub u (.q({1{y}}));", "output port `q` of module `sub`"),
        ("sub u (a, {1{y}});", "output port `q` of module `sub`"),
    ] {
        let text = format!(
            "module t (input a, output y);\n  {statement}\nendmodule\n\
             module sub (input p, output q); endmodule\n"
        );
        let error = diagnostic(&text);
        assert_eq!(error.line, 2, "{statement}: {}", error.message);
        assert!(
            error.message.contains(expected),
            "{statement}: {}",
            error.message
        );
    }
}

#[test]
fn bounds_the_width_and_the_total_of_an_expansion() {
    let parse = |body: &str| {
        Design::parse(&format!(
            "module t (input a, output y);\n{body}\nendmodule\n\
             module sub (input p); endmodule\n"
        ))
    };
    // The widest replication, and one bit more.
    assert!(parse("  assign y = {1048576{a}};").is_ok());
    assert!(parse("  assign y = {1048577{a}};").is_err());
    // A pin costs its width, and the source expands to 2^22 units at most.
    let pins = |count: usize| {
        (0..count)
            .map(|k| format!("sub u{k} (.p({{1048576{{a}}}}));"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(parse(&pins(4)).is_ok());
    let error = parse(&format!("{}\nsub z (.p({{1{{a}}}}));", pins(4))).unwrap_err();
    assert_eq!(error.line, 6);
    assert!(error.message.contains("past 4194304 units"), "{error}");
    // So is a concatenation of bitwise expressions: `~(m & n)` has 4 terms
    // a bit, so 2^20 bits of it are the whole bound.
    let packed = |rest: &str| {
        parse(&format!(
            "  wire [1048575:0] m, n, w;\n  assign w = {{~(m & n)}};\n{rest}"
        ))
    };
    assert!(packed("").is_ok());
    let error = packed("  assign y = {~a};").unwrap_err();
    assert_eq!(error.line, 4);
    assert!(error.message.contains("past 4194304 units"), "{error}");
    // Nesting and an operator around the concatenation do not hide it.
    for source in ["{{~(m & n)}} | n", "{{~(m & n & m)}}"] {
        let error = parse(&format!(
            "  wire [1048575:0] m, n, w;\n  assign w = {source};"
        ))
        .unwrap_err();
        assert!(error.message.contains("past 4194304 units"), "{error}");
    }
    // A concatenation of nets alone builds one term a bit and costs nothing.
    assert!(packed("  assign y = {a};").is_ok());
    // Conditions that multiply are counted before they are built.
    let error = parse("  assign y = {1048576{a & a}} ? a : a;").unwrap_err();
    assert!(error.message.contains("past 4194304 units"), "{error}");
    let nested = (0..6).fold("a".to_owned(), |inner, _| {
        format!("({{64{{{inner} ? a : a}}}} ? a : a)")
    });
    let error = parse(&format!("  assign y = {nested};")).unwrap_err();
    assert!(error.message.contains("past 4194304 units"), "{error}");
}

#[test]
fn bounds_how_deep_an_expression_nests() {
    let parse = |rhs: String| {
        Design::parse(&format!(
            "module t (input a, output y);\n  assign y = {rhs};\nendmodule\n"
        ))
    };
    for (open, close) in [("(", ")"), ("a ? ", " : a"), ("a ? a : ", "")] {
        let nested = |depth: usize| format!("{}a{}", open.repeat(depth), close.repeat(depth));
        assert!(parse(nested(256)).is_ok(), "{open}");
        for depth in [257, 1_000_000] {
            let error = parse(nested(depth)).unwrap_err();
            assert_eq!(
                (error.line, error.message.as_str()),
                (2, "an expression nests more than 256 deep")
            );
        }
    }
    // A long chain of one operator is balanced.
    for operator in ["&", "|", "^", "^~"] {
        let chain = vec!["a"; 100_000].join(operator);
        assert!(parse(chain).is_ok(), "{operator}");
    }
    // Operators that alternate under parentheses do add depth.
    let tall = |levels: usize| {
        parse((0..levels).fold("a".to_owned(), |inner, _| {
            format!("~({inner} & a ^~ a | a)")
        }))
    };
    assert!(tall(200).is_ok());
    let Err(error) = tall(250) else {
        panic!("250 levels of five operators are too deep");
    };
    assert_eq!(
        error.message,
        "an expression is more than 1024 operators deep"
    );
}

/// The concurrent assertions of a module body, as the reader keeps them:
/// `(text, line)`.
fn assertions(module: &Module) -> Vec<(&str, usize)> {
    module
        .assertions()
        .iter()
        .map(|assertion| (assertion.text.as_str(), assertion.line))
        .collect()
}

#[test]
fn concurrent_assertions_are_read_as_text_under_their_line() {
    let design = Design::parse(&source(&[
        "module t (input clk, input a, output y);",
        "  // The request is acknowledged, in a comment with a ) and a ;.",
        "  p_hold: assert property (@(posedge clk) /* ( ) */ a |-> y);",
        "  assume property (@(posedge clk)",
        "      disable iff (a)",
        "      ##[1:2] a);",
        "  cover property (@(posedge negedge_ck) y);",
        "  assign y = a;",
        "  assert property (@(posedge clk) (a until y) || ##[*] a);",
        "endmodule",
    ]))
    .unwrap();
    let module = design.module("t").unwrap();
    assert_eq!(
        assertions(module),
        [
            (
                "p_hold: assert property (@(posedge clk) /* ( ) */ a |-> y);",
                3
            ),
            (
                "assume property (@(posedge clk)\n      disable iff (a)\n      ##[1:2] a);",
                4
            ),
            ("cover property (@(posedge negedge_ck) y);", 7),
            (
                "assert property (@(posedge clk) (a until y) || ##[*] a);",
                9
            ),
        ]
    );
    // A statement read in its module is its own: no instance, no expansion.
    for assertion in module.assertions() {
        assert_eq!(
            (assertion.instance.as_deref(), assertion.expansion),
            (None, None)
        );
    }
    // The nets and connections are read as if the statements were comments,
    // and the statement after the assertion is read in its turn.
    assert_eq!(names(module.nets().iter()), ["clk", "a", "y"]);
    assert_eq!(module.assertions()[1].text.lines().count(), 3);
}

#[test]
fn a_line_ending_inside_an_assertion_counts_once_whatever_it_is() {
    for ending in ["\n", "\r\n", "\r"] {
        let text = format!(
            "module t (input clk, input a, output y);{ending}  /* a comment{ending}     over two lines */{ending}  \
             assert property (@(posedge clk){ending}     a{ending}     |-> y);{ending}  assign y = a;{ending}endmodule{ending}"
        );
        let design = Design::parse(&text).unwrap();
        let module = design.module("t").unwrap();
        assert_eq!(module.assertions().len(), 1, "{ending:?}");
        assert_eq!(module.assertions()[0].line, 4, "{ending:?}");
        assert_eq!(module.connections().len(), 1, "{ending:?}");
    }
}

#[test]
fn a_delimited_assertion_outside_the_property_subset_is_read_too() {
    // What a comparison reads is the netlist: a delimited statement is cut
    // out of it whatever its property says, and the property checker alone
    // judges the text.
    let design = Design::parse(&source(&[
        "module t (input clk, input [1:0] a, output y);",
        "  assert property (@(posedge clk) a[->2] within ##[+] a);",
        "  assert property (@(posedge clk) $onehot(a) and (a intersect ##[*] a));",
        "  assign y = a[0];",
        "endmodule",
    ]))
    .unwrap();
    assert_eq!(design.module("t").unwrap().assertions().len(), 2);
}

#[test]
fn an_assertion_that_is_not_delimited_is_an_error_at_its_line() {
    let parse = |statement: &str| {
        Design::parse(&source(&[
            "module t (input clk, input a, output y);",
            "  assign y = a;",
            statement,
            "endmodule",
        ]))
    };
    for (statement, line, message) in [
        (
            "  assert property (@(posedge clk) a",
            3,
            "expected `)` to close the property",
        ),
        // The error stands at what is there instead of the `;`.
        (
            "  assert property (@(posedge clk) a) /* ; */",
            4,
            "expected `;` after the property",
        ),
        (
            "  p: assert property (@(posedge clk) a) else y = 1'b0;",
            3,
            "expected `;` after the property",
        ),
        (
            "  assert property (@(posedge clk) a));",
            3,
            "expected `;` after the property",
        ),
        (
            "  assert property (@(posedge clk) a /* not closed",
            3,
            "unterminated comment",
        ),
        (
            "  assert property named_property;",
            3,
            "expected `(` after `property`",
        ),
        (
            "  begin: assert property (@(posedge clk) a);",
            3,
            "the reserved word `begin` cannot be used as a name",
        ),
    ] {
        let error = parse(statement).unwrap_err();
        assert_eq!(
            (error.line, error.message.as_str()),
            (line, message),
            "{statement}"
        );
    }
}

#[test]
fn cells_and_instances_named_like_the_words_of_an_assertion_are_read_as_before() {
    let design = Design::parse(&source(&[
        "module t (input property, input a, output y);",
        "  assert u (.property(property), .a(a), .y(y));",
        "  cover w (.a(a), .y(y));",
        "  assume v (.a(a), .y(y));",
        "endmodule",
    ]))
    .unwrap();
    let module = design.module("t").unwrap();
    assert!(module.assertions().is_empty());
    let cells: Vec<_> = module
        .connections()
        .iter()
        .map(|connection| match connection {
            Connection::Instance { name, cell, .. } => (name.as_str(), cell.as_str()),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(cells, [("u", "assert"), ("w", "cover"), ("v", "assume")]);
}

#[test]
fn an_escaped_label_is_kept_as_written_for_the_property_reader_to_refuse() {
    let design = Design::parse(&source(&[
        "module t (input clk, input a, output y);",
        "  \\p : assert property (@(posedge clk) a |-> y);",
        "  assign y = a;",
        "endmodule",
    ]))
    .unwrap();
    let module = design.module("t").unwrap();
    assert_eq!(
        assertions(module),
        [("\\p : assert property (@(posedge clk) a |-> y);", 2)]
    );
}

#[test]
fn an_instance_named_property_of_a_cell_named_like_an_assertion_is_an_instance() {
    for pins in [
        "(.a(a), .y(y))",
        "(a, y)",
        "({a, 1'b0}, y[0:0], , 2'b01)",
        "({2{a, 1'b0}}, y)",
        "({a, {2{{1{a}}}}}, y)",
        "()",
    ] {
        for cell in ["assert", "assume", "cover"] {
            let design = Design::parse(&source(&[
                "module t (input a, output [0:0] y);",
                &format!("  {cell} property {pins};"),
                "endmodule",
            ]))
            .unwrap();
            let module = design.module("t").unwrap();
            assert!(module.assertions().is_empty(), "{cell} {pins}");
            assert!(
                matches!(
                    module.connections(),
                    [Connection::Instance { name, .. } | Connection::Positional { name, .. }]
                        if name == "property"
                ),
                "{cell} {pins}"
            );
        }
    }
    // A property that is no pin list is still an assertion.
    for property in ["(a |-> y)", "((a))", "(a == y)", "(@(posedge a) y)", "(!a)"] {
        let design = Design::parse(&source(&[
            "module t (input a, output y);",
            &format!("  assert property {property};"),
            "endmodule",
        ]))
        .unwrap();
        let module = design.module("t").unwrap();
        assert_eq!(module.assertions().len(), 1, "{property}");
    }
}

#[test]
fn a_parenthesis_of_a_string_or_an_escaped_identifier_does_not_delimit_an_assertion() {
    // Counted, each opening one would take what follows into the property up
    // to the closing one, and the netlist would lose the statements between.
    for (open, close) in [
        (r#"$test$plusargs("mode(")"#, r#"$test$plusargs("mode)")"#),
        (r#"$test$plusargs("\"(")"#, r#"$test$plusargs("\\", ")")"#),
        ("$test$plusargs(\"a\\\n(\")", "$test$plusargs(\")\")"),
        (r"\n( ", r"\n) "),
        (r#"\n" "#, r#"\"n "#),
        (r"\n//( ", r"\n/*) "),
    ] {
        let text = source(&[
            "module t (input clk, input a, output y);",
            &format!("  assert property (@(posedge clk) {open});"),
            "  assign y = a;",
            &format!("  assert property (@(posedge clk) {close});"),
            "endmodule",
        ]);
        let design = Design::parse(&text).unwrap_or_else(|error| panic!("{text}: {error:?}"));
        let module = design.module("t").unwrap();
        assert_eq!(module.assertions().len(), 2, "{text}");
        assert_eq!(module.connections().len(), 1, "{text}");
    }
    for (property, message) in [
        ("\"a)", "unterminated string"),
        (r#""""a)""""#, "a triple-quoted string is not supported"),
        ("`A", "a compiler directive is not supported"),
    ] {
        let text = source(&[
            "module t (input clk);",
            &format!("  assert property ({property});"),
            "endmodule",
        ]);
        let error = Design::parse(&text).unwrap_err();
        assert_eq!((error.line, error.message.as_str()), (2, message), "{text}");
    }
}

#[test]
fn attributes_leave_the_complete_design_unchanged() {
    let plain = "module m(input a, b, output y);
        wire w;
        and g(w, a, b);
        assign y = w;
        leaf u(.B(b), .Z(), .A(a));
        cell_t v(, a, , b,);
        leaf empty();
    endmodule
    module leaf(A, B, Z);
        input A, B;
        output Z;
    endmodule";
    let attributed = r#"(* keep, top = 1, gain = -1.25e+2, bits = {2{4'sh3, 'bx}},
       sel = FLAG ? fn1(P[0+:2], 3) : (2:3:4) *) (* src = "foo\", *) bar.v:7" *)
    module m((* keep *) input a, b, (* width = (1 + 2 * 3) *) output y);
        (* keep = 1'b1 /* , *) */, // , *)
           mark *) wire w;
        (* strength = 4'hA *) and g(w, a, b);
        (* keep *) assign y = w;
        (* keep *) leaf u((* b *) .B(b), (* empty *) .Z(), .A(a));
        cell_t v((* first *), (* second *) a, (* open *), b, (* last *));
        leaf empty((* open *));
    endmodule
    (* keep *) module leaf(A, B, Z);
        (* keep *) input A, B;
        (* keep *) output Z;
    endmodule"#;
    assert_eq!(
        Design::parse(attributed).unwrap(),
        Design::parse(plain).unwrap()
    );
}

#[test]
fn attribute_errors_report_the_opening_or_offending_line() {
    for (source, line, message) in [
        ("\n(* keep\n", 2, "unterminated attribute instance"),
        (
            "\n(* src = \"*)\"\nmodule m; endmodule",
            2,
            "unterminated attribute instance",
        ),
        ("(* keep,\n = 1 *)", 2, "expected an attribute name"),
        ("(* src =\n *)", 2, "expected an attribute value"),
        ("(* src = 2 +\n *)", 2, "expected an attribute value"),
        ("(* src = 1\n keep *)", 2, "expected `,`"),
        (
            "(* bits =\n 3'b2 *)",
            2,
            "invalid digits in an attribute constant",
        ),
        ("(* keep,\n *)", 2, "expected an attribute name"),
    ] {
        let err = diagnostic(source);
        assert_eq!(
            (err.line, err.message.as_str()),
            (line, message),
            "{source}"
        );
    }
    for ending in ["\n", "\r", "\r\n"] {
        let source = [
            "(* top = 1,",
            "   src = \"test.v\" *)",
            "module m;",
            "always @(*) ;",
            "endmodule",
        ]
        .join(ending);
        let err = diagnostic(&source);
        assert_eq!(
            (err.line, err.message.as_str()),
            (4, "`always` is not part of a structural netlist")
        );
    }
}

#[test]
fn misplaced_attributes_are_rejected() {
    for source in [
        "module m; wire a(* keep *)b; endmodule",
        "module (* keep *) m; endmodule",
        "module m; wire (* keep *) a; endmodule",
        "module m(input a); leaf u(.A((* keep *) a)); endmodule",
        "module m; (* keep *) endmodule",
    ] {
        assert!(Design::parse(source).is_err(), "{source}");
    }
}

#[test]
fn attribute_size_and_nesting_are_bounded() {
    let source = |bytes| {
        let padding = " ".repeat(bytes - "(*keep*)".len());
        format!("(*keep{padding}*) module m; endmodule")
    };
    Design::parse(&source(65536)).unwrap();
    let err = diagnostic(&source(65537));
    assert_eq!(err.line, 1);
    assert!(err.message.contains("65536"), "{err}");

    let nested = format!(
        "(* n = {}1{} *) module m; endmodule",
        "f(".repeat(257),
        ")".repeat(257)
    );
    assert!(diagnostic(&nested).message.contains("nesting"));
}

#[test]
fn attribute_names_do_not_turn_cell_instances_into_sva_items() {
    let plain = "module m(input a);
        assert property (a);
        sequence s(.A(a));
        property p(a);
        leaf other();
    endmodule";
    let attributed = "module m(input a);
        assert property (a);
        sequence s((* marker *) .A(a));
        property p((* keep *) a);
        (* endsequence, endproperty *) leaf other();
    endmodule";
    assert_eq!(
        Design::parse(attributed).unwrap(),
        Design::parse(plain).unwrap()
    );
}
