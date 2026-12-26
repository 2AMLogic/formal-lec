//! A writer for value change dump (VCD) files, the format of IEEE Std
//! 1364-2005, clause 18.
//!
//! The writer follows the published format. A file is text. Its header gives
//! the version of the writer and the time scale, declares scopes and the
//! variables in them, each under an identifier code, and ends with
//! `$enddefinitions`. What follows is a sequence of timestamps, `#` and a
//! decimal number, each with the values that change at it: a one-bit variable
//! as `0`, `1` or `x` and its code; a wider one as `b`, its bits most
//! significant first, a space and its code. The values of the first timestamp
//! may stand in a `$dumpvars` block, which `$end` closes.
//!
//! Identifier codes are built from the printable ASCII characters but space,
//! `#` and `$`, one character for the first 92 variables, two for the next
//! 8464 and so on, so that no two variables share one and no code reads as a
//! keyword or a timestamp. A scope or variable name is written as it is
//! given: a name that is empty, that starts with `$` or that holds a
//! character outside the printable ASCII characters but space is refused,
//! since the format has no way to escape it.
//!
//! The file names no date and no host, and its time scale is fixed at
//! `1 ns`. The library models no delay, so the unit is a name for the time
//! unit of every file and not a physical time.
//!
//! A [`Writer`] builds the header with [`Writer::scope`],
//! [`Writer::variable`] and [`Writer::upscope`] until
//! [`Writer::end_definitions`] gives the [`Dump`] of the values. The dump
//! writes the value of a variable only where it differs from the last one
//! written, as the format is a dump of changes.
//!
//! ```
//! use formal_lec::vcd::{Error, Type, Value, Writer};
//!
//! let mut writer = Writer::new();
//! writer.scope("top").unwrap();
//! let clock = writer.variable(Type::Wire, "clk", None).unwrap();
//! let count = writer.variable(Type::Wire, "count", Some((3, 0))).unwrap();
//! writer.upscope();
//! let mut dump = writer.end_definitions().unwrap();
//! dump.time(0).unwrap();
//! dump.dumpvars();
//! dump.change(clock, &[Value::One]).unwrap();
//! dump.change(count, &[Value::Zero, Value::Zero, Value::One, Value::Zero]).unwrap();
//! dump.time(10).unwrap();
//! dump.change(clock, &[Value::Zero]).unwrap();
//! // A value that has not changed is left out.
//! dump.change(clock, &[Value::Zero]).unwrap();
//! dump.change(count, &[Value::Zero, Value::Zero, Value::One, Value::One]).unwrap();
//! let file = dump.finish();
//! let mut lines = file.lines();
//! // The first line names this library and its version.
//! assert!(lines.next().unwrap().starts_with("$version formal-lec "));
//! assert_eq!(
//!     lines.collect::<Vec<_>>(),
//!     [
//!         "$timescale 1 ns $end",
//!         "$scope module top $end",
//!         "$var wire 1 ! clk $end",
//!         "$var wire 4 \" count [3:0] $end",
//!         "$upscope $end",
//!         "$enddefinitions $end",
//!         "#0",
//!         "$dumpvars",
//!         "1!",
//!         "b0010 \"",
//!         "$end",
//!         "#10",
//!         "0!",
//!         "b0011 \"",
//!     ]
//! );
//! // A name that would read as a keyword is refused, and nothing is written.
//! let mut writer = Writer::new();
//! writer.scope("top").unwrap();
//! assert_eq!(
//!     writer.variable(Type::Wire, "$end", None).unwrap_err(),
//!     Error::Name("$end".to_owned())
//! );
//! ```

use std::fmt;

/// The first line of every file: this library and its version.
const VERSION: &str = concat!("formal-lec ", env!("CARGO_PKG_VERSION"));

/// The characters an identifier code is built from.
const CODE_CHARS: usize = 92;

/// The type of a variable, as a `$var` declaration names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    /// A net, driven by its inputs.
    Wire,
    /// A variable that keeps its value until it is assigned again: a register.
    Reg,
}

impl Type {
    fn word(self) -> &'static str {
        match self {
            Self::Wire => "wire",
            Self::Reg => "reg",
        }
    }
}

/// The value of one bit of a variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Zero,
    One,
    /// Neither: nothing drives the bit, or its value is not known.
    Unknown,
}

impl Value {
    fn digit(self) -> char {
        match self {
            Self::Zero => '0',
            Self::One => '1',
            Self::Unknown => 'x',
        }
    }
}

impl From<bool> for Value {
    fn from(bit: bool) -> Self {
        if bit {
            Self::One
        } else {
            Self::Zero
        }
    }
}

/// A variable a [`Writer`] declared, to give its values to the [`Dump`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Variable {
    index: usize,
}

/// Why a file cannot be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// A scope or variable name that is empty, that starts with `$`, or that
    /// holds a character outside the printable ASCII characters but space.
    Name(String),
    /// A value of `found` bits for the variable `name`, which is `expected`
    /// bits wide.
    Width {
        name: String,
        expected: usize,
        found: usize,
    },
    /// The timestamp `next`, which precedes the last one written,
    /// `previous`.
    Time { previous: u64, next: u64 },
    /// [`Writer::end_definitions`] was called with a scope still open.
    OpenScope,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Name(name) => write!(
                f,
                "`{name}` is not a VCD name: a name is not empty, does not start with `$`, and \
                 holds only printable ASCII characters but space"
            ),
            Self::Width {
                name,
                expected,
                found,
            } => write!(
                f,
                "`{name}` is {expected} bits wide and was given a value of {found} bits"
            ),
            Self::Time { previous, next } => {
                write!(f, "time {next} precedes {previous}, the last time written")
            }
            Self::OpenScope => write!(f, "a scope is still open at `$enddefinitions`"),
        }
    }
}

impl std::error::Error for Error {}

/// The `index`th character of an identifier code, counting from `!` over the
/// printable ASCII characters but space, `#` and `$`.
fn code_char(index: usize) -> char {
    char::from(if index < 2 {
        b'!' + index as u8
    } else {
        b'%' + (index - 2) as u8
    })
}

/// The identifier code of the variable of number `index`.
fn code(mut index: usize) -> String {
    let mut chars = vec![code_char(index % CODE_CHARS)];
    index /= CODE_CHARS;
    while index > 0 {
        chars.push(code_char(index % CODE_CHARS));
        index /= CODE_CHARS;
    }
    chars.reverse();
    chars.into_iter().collect()
}

/// Whether the format can hold `name` as it is.
fn writable(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('$')
        && name.bytes().all(|byte| (0x21..=0x7e).contains(&byte))
}

/// Builds the header of a VCD file, then gives its [`Dump`].
#[derive(Clone, Debug)]
pub struct Writer {
    text: String,
    /// The name and width of each variable, in the order of declaration.
    variables: Vec<(String, usize)>,
    /// The scopes open at this point of the header.
    depth: usize,
}

impl Default for Writer {
    /// A file by this library, at the fixed time scale.
    fn default() -> Self {
        Self {
            text: format!("$version {VERSION} $end\n$timescale 1 ns $end\n"),
            variables: Vec::new(),
            depth: 0,
        }
    }
}

impl Writer {
    /// A file by this library, at the fixed time scale.
    pub fn new() -> Self {
        Self::default()
    }

    /// Opens the scope `name`, a module scope, inside the innermost one open.
    pub fn scope(&mut self, name: &str) -> Result<(), Error> {
        if !writable(name) {
            return Err(Error::Name(name.to_owned()));
        }
        self.text.push_str("$scope module ");
        self.text.push_str(name);
        self.text.push_str(" $end\n");
        self.depth += 1;
        Ok(())
    }

    /// Closes the innermost scope open.
    pub fn upscope(&mut self) {
        self.depth = self.depth.saturating_sub(1);
        self.text.push_str("$upscope $end\n");
    }

    /// Declares a variable `name` in the innermost scope open: one bit, or
    /// the bits from `msb` to `lsb` of a bus declared `[msb:lsb]`, most
    /// significant first.
    pub fn variable(
        &mut self,
        type_: Type,
        name: &str,
        range: Option<(i32, i32)>,
    ) -> Result<Variable, Error> {
        if !writable(name) {
            return Err(Error::Name(name.to_owned()));
        }
        let width = range.map_or(1, |(msb, lsb)| msb.abs_diff(lsb) as usize + 1);
        let variable = Variable {
            index: self.variables.len(),
        };
        self.text.push_str("$var ");
        self.text.push_str(type_.word());
        self.text.push(' ');
        self.text.push_str(&width.to_string());
        self.text.push(' ');
        self.text.push_str(&code(variable.index));
        self.text.push(' ');
        self.text.push_str(name);
        if let Some((msb, lsb)) = range {
            self.text.push_str(&format!(" [{msb}:{lsb}]"));
        }
        self.text.push_str(" $end\n");
        self.variables.push((name.to_owned(), width));
        Ok(variable)
    }

    /// Ends the header. Every scope must have been closed.
    pub fn end_definitions(mut self) -> Result<Dump, Error> {
        if self.depth != 0 {
            return Err(Error::OpenScope);
        }
        self.text.push_str("$enddefinitions $end\n");
        Ok(Dump {
            text: self.text,
            codes: (0..self.variables.len()).map(code).collect(),
            last: vec![None; self.variables.len()],
            variables: self.variables,
            time: None,
            block: false,
        })
    }
}

/// The values of a VCD file after its header, from [`Writer::end_definitions`].
#[derive(Clone, Debug)]
pub struct Dump {
    text: String,
    codes: Vec<String>,
    /// The value of each variable last written, as its digits.
    last: Vec<Option<String>>,
    /// The name and width of each variable, in the order of declaration.
    variables: Vec<(String, usize)>,
    /// The last time written.
    time: Option<u64>,
    /// Whether a `$dumpvars` block is open.
    block: bool,
}

impl Dump {
    /// Moves to the time `time`, in the units of the time scale. Times do
    /// not decrease.
    pub fn time(&mut self, time: u64) -> Result<(), Error> {
        if let Some(previous) = self.time {
            if time < previous {
                return Err(Error::Time {
                    previous,
                    next: time,
                });
            }
        }
        self.close_block();
        self.time = Some(time);
        self.text.push_str(&format!("#{time}\n"));
        Ok(())
    }

    /// Opens a `$dumpvars` block, which the next time or [`Dump::finish`]
    /// closes. The first values of a file stand in one.
    pub fn dumpvars(&mut self) {
        self.text.push_str("$dumpvars\n");
        self.block = true;
    }

    /// Gives `variable` the value `value`, one [`Value`] per bit, most
    /// significant first. A value equal to the last one written is left out.
    pub fn change(&mut self, variable: Variable, value: &[Value]) -> Result<(), Error> {
        let (name, width) = &self.variables[variable.index];
        if value.len() != *width {
            return Err(Error::Width {
                name: name.clone(),
                expected: *width,
                found: value.len(),
            });
        }
        let digits: String = value.iter().map(|bit| bit.digit()).collect();
        if self.last[variable.index].as_deref() == Some(digits.as_str()) {
            return Ok(());
        }
        if *width == 1 {
            self.text.push_str(&digits);
        } else {
            self.text.push('b');
            self.text.push_str(&digits);
            self.text.push(' ');
        }
        self.text.push_str(&self.codes[variable.index]);
        self.text.push('\n');
        self.last[variable.index] = Some(digits);
        Ok(())
    }

    /// The file.
    pub fn finish(mut self) -> String {
        self.close_block();
        self.text
    }

    fn close_block(&mut self) {
        if self.block {
            self.text.push_str("$end\n");
            self.block = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifier_codes_are_distinct_as_long_as_they_grow() {
        let codes: Vec<String> = (0..20_000).map(code).collect();
        let distinct: std::collections::BTreeSet<&String> = codes.iter().collect();
        assert_eq!(distinct.len(), codes.len());
        assert_eq!(
            (
                &codes[0][..],
                &codes[91][..],
                &codes[92][..],
                &codes[183][..]
            ),
            ("!", "~", "\"!", "\"~")
        );
        assert!(codes
            .iter()
            .flat_map(|code| code.chars())
            .all(|char| char.is_ascii_graphic() && !matches!(char, '#' | '$')));
        assert_eq!(codes[8463].len(), 2);
        assert_eq!(codes[8464].len(), 3);
    }

    #[test]
    fn every_character_of_a_name_is_checked() {
        let mut writer = Writer::new();
        writer.scope("top").unwrap();
        for name in [
            "", "$end", "$", "a b", "a\tb", "a\nb", "a\u{7f}", "é", "a\u{0}",
        ] {
            assert_eq!(
                writer.variable(Type::Wire, name, None).unwrap_err(),
                Error::Name(name.to_owned())
            );
        }
        // A `$` or a `.` inside a name is written as it is, and a bus keeps
        // its range. No code holds a `#`, which a reader would take for a time.
        writer.variable(Type::Wire, "data$in", None).unwrap();
        writer.variable(Type::Reg, "u.IQ", None).unwrap();
        writer.variable(Type::Wire, "bus", Some((0, 3))).unwrap();
        writer.upscope();
        let file = writer.end_definitions().unwrap().finish();
        assert!(file.ends_with(concat!(
            "$var wire 1 ! data$in $end\n",
            "$var reg 1 \" u.IQ $end\n",
            "$var wire 4 % bus [0:3] $end\n",
            "$upscope $end\n",
            "$enddefinitions $end\n",
        )));
        let refused = |name: &str| header(|writer| writer.scope(name)).err();
        assert_eq!(refused("a b"), Some(Error::Name("a b".to_owned())));
        assert_eq!(refused(""), Some(Error::Name(String::new())));
    }

    #[test]
    fn a_scope_left_open_a_wrong_width_and_a_time_going_back_are_errors() {
        let mut open = Writer::new();
        open.scope("top").unwrap();
        assert_eq!(open.end_definitions().unwrap_err(), Error::OpenScope);

        let mut writer = Writer::new();
        writer.scope("top").unwrap();
        let word = writer.variable(Type::Wire, "w", Some((7, 0))).unwrap();
        writer.upscope();
        let mut dump = writer.end_definitions().unwrap();
        assert_eq!(
            dump.change(word, &[Value::One; 7]).unwrap_err(),
            Error::Width {
                name: "w".to_owned(),
                expected: 8,
                found: 7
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
        // The time that was refused leaves nothing behind.
        dump.time(5).unwrap();
        let file = dump.finish();
        assert_eq!(
            file,
            format!(
                "{}$scope module top $end\n$var wire 8 ! w [7:0] $end\n$upscope $end\n\
                 $enddefinitions $end\n#5\n#5\n",
                header_prefix()
            )
        );
    }

    /// The dump of a file whose header `write` wrote.
    fn header(write: impl FnOnce(&mut Writer) -> Result<(), Error>) -> Result<Dump, Error> {
        let mut writer = Writer::new();
        write(&mut writer)?;
        writer.end_definitions()
    }

    fn header_prefix() -> String {
        format!("$version {VERSION} $end\n$timescale 1 ns $end\n")
    }
}
