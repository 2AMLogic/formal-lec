//! The VCD writer through its public interface, read back by the VCD reader
//! of `common/vcd.rs`, which shares nothing with it.

#[path = "common/vcd.rs"]
mod vcd;

use formal_lec::vcd::{Error, Type, Value, Variable, Writer};
use vcd::Vcd;

#[test]
fn a_file_reads_back_with_its_scopes_ranges_and_values() {
    let mut writer = Writer::new();
    writer.scope("top").unwrap();
    let clock = writer.variable(Type::Wire, "clk", None).unwrap();
    writer.scope("gold").unwrap();
    let count = writer.variable(Type::Reg, "count", Some((3, 0))).unwrap();
    let ascending = writer.variable(Type::Wire, "bus", Some((0, 3))).unwrap();
    writer.upscope().unwrap();
    writer.scope("gate").unwrap();
    writer.upscope().unwrap();
    writer.upscope().unwrap();
    let mut dump = writer.end_definitions().unwrap();
    dump.time(0).unwrap();
    dump.dumpvars().unwrap();
    dump.change(clock, &[Value::One]).unwrap();
    dump.change(count, &[Value::Unknown; 4]).unwrap();
    dump.change(
        ascending,
        &[Value::One, Value::Zero, Value::Unknown, Value::One],
    )
    .unwrap();
    dump.time(10).unwrap();
    dump.change(clock, &[Value::Zero]).unwrap();
    dump.change(
        count,
        &[Value::Zero, Value::One, Value::Zero, Value::Unknown],
    )
    .unwrap();
    dump.time(20).unwrap();
    let file = dump.finish();

    let parsed = Vcd::parse(&file);
    let paths: Vec<String> = parsed
        .variables()
        .iter()
        .map(|variable| format!("{}.{}", variable.scope, variable.name))
        .collect();
    assert_eq!(paths, ["top.clk", "top.gold.count", "top.gold.bus"]);
    assert_eq!(parsed.variables()[1].kind, "reg");
    assert_eq!(parsed.variables()[2].range, Some((0, 3)));
    assert_eq!(parsed.times(), [0, 10, 20]);
    let (clock, count, bus) = (
        parsed.find("top.clk"),
        parsed.find("top.gold.count"),
        parsed.find("top.gold.bus"),
    );
    assert_eq!(parsed.value(clock, 0), "1");
    assert_eq!(parsed.value(clock, 9), "1");
    assert_eq!(parsed.value(clock, 10), "0");
    assert_eq!(parsed.value(count, 0), "xxxx");
    assert_eq!(parsed.value(count, 10), "010x");
    assert_eq!(parsed.value(bus, 25), "10x1");
    assert_eq!(parsed.changes(bus).len(), 1);
    assert_eq!(parsed.written(count, 20), None);
    assert_eq!(parsed.written(count, 10).unwrap(), "010x");
}

#[test]
fn more_variables_than_one_character_numbers_read_back_under_distinct_codes() {
    let mut writer = Writer::new();
    writer.scope("wide").unwrap();
    let variables: Vec<Variable> = (0..300)
        .map(|index| {
            writer
                .variable(Type::Wire, &format!("w{index}"), None)
                .unwrap()
        })
        .collect();
    writer.upscope().unwrap();
    let mut dump = writer.end_definitions().unwrap();
    dump.time(0).unwrap();
    dump.dumpvars().unwrap();
    // Each variable shows its own number as a bit pattern over time.
    for (time, bit) in (0..9).enumerate() {
        dump.time(time as u64).unwrap();
        for (index, variable) in variables.iter().enumerate() {
            dump.change(*variable, &[Value::from(index >> bit & 1 == 1)])
                .unwrap();
        }
    }
    let file = dump.finish();

    let parsed = Vcd::parse(&file);
    assert_eq!(parsed.variables().len(), 300);
    for (index, variable) in parsed.variables().iter().enumerate() {
        assert_eq!(variable.name, format!("w{index}"));
        assert_eq!(variable.code.len(), if index < 92 { 1 } else { 2 });
        for bit in 0..9 {
            assert_eq!(
                parsed.value(index, bit as u64),
                if index >> bit & 1 == 1 { "1" } else { "0" },
                "`w{index}` at bit {bit}"
            );
        }
    }
}

#[test]
fn names_the_format_cannot_hold_are_refused_and_leave_nothing_behind() {
    for name in [
        "", "$end", "$comment", "a b", "a\tb", "a\nb", "a\u{0}", "\u{7f}", "é", "名",
    ] {
        let mut writer = Writer::new();
        assert_eq!(
            writer.scope(name).unwrap_err(),
            Error::Name(name.to_owned())
        );
        writer.scope("top").unwrap();
        assert_eq!(
            writer.variable(Type::Wire, name, None).unwrap_err(),
            Error::Name(name.to_owned())
        );
        writer.upscope().unwrap();
        let file = writer.end_definitions().unwrap().finish();
        assert_eq!(
            file.lines().skip(2).collect::<Vec<_>>(),
            [
                "$scope module top $end",
                "$upscope $end",
                "$enddefinitions $end"
            ]
        );
    }
}

#[test]
fn a_value_of_another_width_a_time_going_back_and_an_open_scope_are_errors() {
    let mut writer = Writer::new();
    writer.scope("top").unwrap();
    let word = writer.variable(Type::Wire, "w", Some((7, 0))).unwrap();
    writer.upscope().unwrap();
    let mut dump = writer.end_definitions().unwrap();
    assert_eq!(
        dump.change(word, &[Value::One]).unwrap_err(),
        Error::Width {
            name: "w".to_owned(),
            expected: 8,
            found: 1
        }
    );
    dump.time(5).unwrap();
    assert_eq!(
        dump.time(4).unwrap_err(),
        Error::Time {
            previous: 5,
            next: 4
        }
    );
    // The refused value and time are not in the file.
    dump.time(5).unwrap();
    dump.change(word, &[Value::One; 8]).unwrap();
    assert_eq!(
        dump.finish().lines().skip(6).collect::<Vec<_>>(),
        ["#5", "#5", "b11111111 !"]
    );

    let mut open = Writer::new();
    open.scope("top").unwrap();
    assert_eq!(open.end_definitions().unwrap_err(), Error::OpenScope);
}

#[test]
fn range_width_is_checked_before_declaring_a_variable() {
    let mut writer = Writer::new();
    writer.scope("top").unwrap();
    let full_range = Some((i32::MAX, i32::MIN));
    let full_width = 1_u64 << 32;
    let wide = writer.variable(Type::Wire, "bus", full_range);
    let width = match usize::try_from(full_width) {
        Ok(width) => {
            wide.unwrap();
            width
        }
        Err(_) => {
            assert_eq!(
                wide,
                Err(Error::RangeWidth {
                    name: "bus".to_owned(),
                    width: full_width,
                })
            );
            // The failed declaration leaves the name and first code free.
            writer
                .variable(Type::Wire, "bus", Some((i32::MIN + 1, i32::MAX)))
                .unwrap();
            usize::MAX
        }
    };
    writer.upscope().unwrap();
    let file = Vcd::parse(&writer.end_definitions().unwrap().finish());
    assert_eq!(file.variables().len(), 1);
    let bus = &file.variables()[file.find("top.bus")];
    assert_eq!(bus.width, width);
    assert_eq!(bus.code, "!");
}

#[test]
fn rejected_scope_and_dump_transitions_leave_a_readable_file() {
    let mut writer = Writer::new();
    assert_eq!(writer.upscope(), Err(Error::NoOpenScope));
    writer.scope("top").unwrap();
    let bit = writer.variable(Type::Wire, "bit", None).unwrap();
    writer.upscope().unwrap();
    assert_eq!(writer.upscope(), Err(Error::NoOpenScope));

    let mut dump = writer.end_definitions().unwrap();
    dump.time(0).unwrap();
    dump.dumpvars().unwrap();
    dump.change(bit, &[Value::Zero]).unwrap();
    assert_eq!(dump.dumpvars(), Err(Error::OpenDumpvars));
    dump.time(5).unwrap();
    dump.change(bit, &[Value::One]).unwrap();
    let file = Vcd::parse(&dump.finish());
    assert_eq!(
        file.changes(file.find("top.bit")),
        [(0, "0".into()), (5, "1".into())]
    );
}

#[test]
fn a_handle_must_identify_a_declaration_in_the_dump() {
    let mut writer = Writer::new();
    writer.scope("top").unwrap();
    let bit = writer.variable(Type::Wire, "bit", None).unwrap();
    let mut fork = writer.clone();
    let sibling = fork.variable(Type::Wire, "later", None).unwrap();
    let later = writer.variable(Type::Wire, "later", None).unwrap();
    writer.upscope().unwrap();
    let mut dump = writer.end_definitions().unwrap();

    let mut other = Writer::new();
    other.scope("other").unwrap();
    let foreign = other.variable(Type::Wire, "bit", None).unwrap();
    other.variable(Type::Wire, "second", None).unwrap();
    let outside = other.variable(Type::Wire, "third", None).unwrap();
    dump.time(0).unwrap();
    for handle in [foreign, outside, sibling] {
        assert_eq!(
            dump.change(handle, &[Value::Zero]),
            Err(Error::ForeignVariable)
        );
    }
    dump.change(bit, &[Value::One]).unwrap();
    dump.change(later, &[Value::One]).unwrap();
    let file = Vcd::parse(&dump.finish());
    for name in ["top.bit", "top.later"] {
        assert_eq!(file.changes(file.find(name)), [(0, "1".into())]);
    }

    // A clone keeps the declarations that already existed when it was made.
    fork.upscope().unwrap();
    let mut fork_dump = fork.end_definitions().unwrap();
    fork_dump.change(bit, &[Value::Zero]).unwrap();
    fork_dump.change(sibling, &[Value::One]).unwrap();
    assert_eq!(
        fork_dump.change(later, &[Value::Zero]),
        Err(Error::ForeignVariable)
    );
}

#[test]
fn the_file_names_the_library_and_the_time_scale_and_nothing_else_of_its_own() {
    let writer = Writer::new();
    let file = writer.end_definitions().unwrap().finish();
    assert_eq!(
        file,
        format!(
            "$version formal-lec {} $end\n$timescale 1 ns $end\n$enddefinitions $end\n",
            env!("CARGO_PKG_VERSION")
        )
    );
    let parsed = Vcd::parse(&file);
    assert_eq!(parsed.date(), None);
    assert_eq!(
        parsed.declarations(),
        ["$version", "$timescale", "$enddefinitions"]
    );
    for error in [
        Error::Name("a b".to_owned()),
        Error::Width {
            name: "w".to_owned(),
            expected: 8,
            found: 7,
        },
        Error::Time {
            previous: 5,
            next: 4,
        },
        Error::OpenScope,
    ] {
        assert!(!error.to_string().is_empty());
    }
    assert_eq!(
        Error::Time {
            previous: 5,
            next: 4
        }
        .to_string(),
        "time 4 precedes 5, the last time written"
    );
}
