//! A small VCD reader for the tests, written from IEEE Std 1364-2005,
//! clause 18. It shares nothing with the writer of the library.
//!
//! The reader splits the text on white space. The header ends at
//! `$enddefinitions`: `$date`, `$version`, `$comment` and `$timescale` run to
//! their `$end`, `$scope` opens a scope and `$upscope` closes the innermost
//! one, and `$var` declares a variable under its identifier code, with its
//! range after its name when it has one. After the header, `#` and a decimal
//! number move to that time, and `$dumpvars` and `$dumpon` open a block of
//! changes that `$end` closes. `0`, `1`, `x` or `z` and a code change a
//! one-bit variable; `b`, the bits most significant first, a space and a code
//! change a wider one. Anything else is a panic with a message: the reader
//! checks the file as it reads it. In particular, no two variables share a
//! code, and a value has exactly the width of its variable.

use std::collections::BTreeMap;

/// A declared variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variable {
    /// The scopes around it, from the outermost, joined by `.`.
    pub scope: String,
    pub name: String,
    /// The `$var` type: `wire`, `reg`, ...
    pub kind: String,
    pub width: usize,
    /// The declared `[msb:lsb]`.
    pub range: Option<(i32, i32)>,
    pub code: String,
}

/// A parsed file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vcd {
    variables: Vec<Variable>,
    /// Per variable, the times it was written at and the value written, in
    /// file order.
    values: Vec<Vec<(u64, String)>>,
    /// Every `#` of the file, in order.
    times: Vec<u64>,
    /// The declarations of the header before `$enddefinitions`, by keyword.
    declarations: Vec<String>,
    /// The text of `$date`, when the header has one.
    date: Option<String>,
}

impl Vcd {
    pub fn parse(text: &str) -> Self {
        let mut tokens = text.split_ascii_whitespace();
        let mut scopes: Vec<&str> = Vec::new();
        let mut variables = Vec::new();
        let mut codes: BTreeMap<&str, usize> = BTreeMap::new();
        let mut declarations = Vec::new();
        let mut date = None;
        loop {
            let token = tokens.next().expect("a header declaration");
            declarations.push(token.to_owned());
            match token {
                "$enddefinitions" => {
                    assert_eq!(tokens.next(), Some("$end"));
                    assert!(scopes.is_empty(), "a scope is still open");
                    break;
                }
                "$date" | "$version" | "$comment" | "$timescale" => {
                    let text = block(&mut tokens);
                    if token == "$date" {
                        date = Some(text);
                    }
                }
                "$scope" => {
                    let kind = tokens.next().expect("a scope type");
                    assert_eq!(kind, "module", "the tests write module scopes");
                    let name = tokens.next().expect("a scope name");
                    assert_eq!(tokens.next(), Some("$end"));
                    scopes.push(name);
                }
                "$upscope" => {
                    assert_eq!(tokens.next(), Some("$end"));
                    scopes.pop().expect("a scope to close");
                }
                "$var" => {
                    let kind = tokens.next().expect("a variable type");
                    let width: usize = tokens.next().expect("a width").parse().expect("a width");
                    let code = tokens.next().expect("an identifier code");
                    let name = tokens.next().expect("a variable name");
                    let mut range = String::new();
                    for token in tokens.by_ref() {
                        if token == "$end" {
                            break;
                        }
                        range.push_str(token);
                    }
                    let range = if range.is_empty() {
                        None
                    } else {
                        let (msb, lsb) =
                            range[1..range.len() - 1].split_once(':').expect("a range");
                        Some((msb.parse().expect("a bound"), lsb.parse().expect("a bound")))
                    };
                    assert_eq!(
                        range.map_or(1, |(msb, lsb): (i32, i32)| {
                            (i64::from(msb) - i64::from(lsb)).unsigned_abs() + 1
                        }),
                        width as u64,
                        "the width of `{name}` is not that of its range"
                    );
                    let scope = scopes.join(".");
                    assert!(
                        codes.insert(code, variables.len()).is_none(),
                        "the identifier code `{code}` is declared twice"
                    );
                    assert!(
                        !variables
                            .iter()
                            .any(|it: &Variable| it.scope == scope && it.name == name),
                        "`{scope}.{name}` is declared twice"
                    );
                    variables.push(Variable {
                        scope,
                        name: name.to_owned(),
                        kind: kind.to_owned(),
                        width,
                        range,
                        code: code.to_owned(),
                    });
                }
                other => panic!("`{other}` is not a VCD header declaration"),
            }
        }

        let mut values: Vec<Vec<(u64, String)>> = vec![Vec::new(); variables.len()];
        let mut times = Vec::new();
        let mut time = 0;
        let mut in_block = false;
        while let Some(token) = tokens.next() {
            match token.as_bytes().first() {
                Some(b'#') => {
                    assert!(!in_block, "a time inside a dump block");
                    time = token[1..].parse().expect("a time");
                    assert!(
                        times.last().is_none_or(|&last| last <= time),
                        "time {time} precedes an earlier one"
                    );
                    times.push(time);
                }
                Some(b'$') => match token {
                    "$dumpvars" | "$dumpon" => {
                        assert!(!in_block, "nested dump block");
                        in_block = true;
                    }
                    "$end" => {
                        assert!(in_block, "`$end` outside a dump block");
                        in_block = false;
                    }
                    "$comment" => {
                        block(&mut tokens);
                    }
                    other => panic!("`{other}` is not expected in a VCD file of the library"),
                },
                Some(b'b' | b'B') => {
                    let code = tokens.next().expect("a code after a vector value");
                    record(&codes, &mut values, &variables, code, &token[1..], time);
                }
                Some(b'0' | b'1' | b'x' | b'X' | b'z' | b'Z') if token.len() >= 2 => {
                    record(
                        &codes,
                        &mut values,
                        &variables,
                        &token[1..],
                        &token[..1],
                        time,
                    );
                }
                _ => panic!("`{token}` is not a value change"),
            }
        }
        assert!(!in_block, "a dump block is still open");
        Self {
            variables,
            values,
            times,
            declarations,
            date,
        }
    }

    /// The variables in the order of their declarations.
    pub fn variables(&self) -> &[Variable] {
        &self.variables
    }

    /// The keywords of the header before `$enddefinitions`, in file order.
    pub fn declarations(&self) -> &[String] {
        &self.declarations
    }

    /// The text of `$date`, when the header has one.
    pub fn date(&self) -> Option<&str> {
        self.date.as_deref()
    }

    /// The index of the variable at `path`: its scopes and its name, as
    /// `top.gold.count` or `gate.u.IQ`.
    pub fn find(&self, path: &str) -> usize {
        self.variables
            .iter()
            .position(|variable| self.path_of(variable) == path)
            .unwrap_or_else(|| panic!("no variable `{path}`"))
    }

    /// The scopes of `variable` and its name, joined by `.`.
    fn path_of(&self, variable: &Variable) -> String {
        format!("{}.{}", variable.scope, variable.name)
    }

    /// Every `#` of the file, in order.
    pub fn times(&self) -> &[u64] {
        &self.times
    }

    /// The value of the variable `index` in force at `time`: the last one
    /// written at or before it.
    pub fn value(&self, index: usize, time: u64) -> &str {
        &self.values[index]
            .iter()
            .take_while(|&&(at, _)| at <= time)
            .last()
            .unwrap_or_else(|| panic!("no value for `{}` at or before {time}", self.path(index)))
            .1
    }

    /// The times at which the variable `index` was written, with its values.
    #[allow(dead_code)]
    pub fn changes(&self, index: usize) -> &[(u64, String)] {
        &self.values[index]
    }

    /// The value `index` was given at exactly `time`, if it was.
    #[allow(dead_code)]
    pub fn written(&self, index: usize, time: u64) -> Option<&str> {
        self.values[index]
            .iter()
            .find(|&&(at, _)| at == time)
            .map(|(_, value)| value.as_str())
    }

    fn path(&self, index: usize) -> String {
        format!(
            "{}.{}",
            self.variables[index].scope, self.variables[index].name
        )
    }
}

/// The digit a bit of the simulator gives: `x` when it does not settle.
#[allow(dead_code)]
pub(super) fn digit(bit: Option<bool>) -> char {
    match bit {
        Some(true) => '1',
        Some(false) => '0',
        None => 'x',
    }
}

/// The words of a block, to its `$end`, joined by one space.
fn block<'a>(tokens: &mut impl Iterator<Item = &'a str>) -> String {
    let mut words = Vec::new();
    for token in tokens.by_ref() {
        if token == "$end" {
            return words.join(" ");
        }
        words.push(token);
    }
    panic!("a block without `$end`");
}

/// Writes the change of the variable of `code` at `time`.
fn record(
    codes: &BTreeMap<&str, usize>,
    values: &mut [Vec<(u64, String)>],
    variables: &[Variable],
    code: &str,
    value: &str,
    time: u64,
) {
    let index = *codes
        .get(code)
        .unwrap_or_else(|| panic!("no variable has the code `{code}`"));
    assert_eq!(value.len(), variables[index].width, "the value of `{code}`");
    assert!(
        value.bytes().all(|byte| b"01xXzZ".contains(&byte)),
        "the digits of `{value}`"
    );
    let values = &mut values[index];
    assert!(
        values.last().is_none_or(|&(at, _)| at <= time),
        "a change before an earlier one"
    );
    values.push((time, value.to_owned()));
}
