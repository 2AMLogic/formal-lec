//! `formal-lec`, the command-line program of the library. It compares two
//! structural Verilog netlists, or checks SystemVerilog assertions on one,
//! and prints one JSON object with the verdict.
//!
//! ```text
//! formal-lec comb --gold adder8_gold.v --gate adder8_gate.v
//!                --gold-lib gold_cells.lib --gate-lib gate_cells.lib
//! formal-lec seq --gold counter_gold.v --gate counter_bug.v
//!                --gold-lib gold_cells.lib --gate-lib gate_cells.lib
//!                --depth 20 --reset rst_n --reset-polarity active-low
//!                --vcd counter.vcd
//! formal-lec sva --netlist counter_gate.v --lib gate_cells.lib
//!                --properties counter.sva --depth 20
//!                --reset rst_n --reset-polarity active-low --vcd counter.vcd
//! ```
//!
//! `comb` is the combinational checker, `formal_lec::lec::certify`: an
//! `equivalent` verdict comes with a DRAT refutation that
//! `formal_lec::rup` checked before it was printed, and `--drat` and
//! `--dimacs` write it. `seq` is the bounded sequential checker,
//! `formal_lec::seq::check`: a pass is `bounded_equivalent` with its depth,
//! never a proof, and `--vcd` writes the trace of a difference. `sva` is
//! the bounded property checker, `formal_lec::sva::bounded::check`: one
//! result per assertion, a pass is `bounded_pass` with its depth, never a
//! proof, and `--vcd` writes the trace of the first violated assertion. The
//! JSON is the report of the library, at the top level, with what was
//! compared, or checked, and the requested files after it. Every list the
//! library bounds says in the JSON when it was cut.
//!
//! The exit code is 0 when no difference was found, 1 for `non_equivalent`
//! or a `violated` assertion, 2 for `unknown` and 3 for a usage error, a
//! file that could not be read, or an output file that could not be
//! written. For `sva` it is 2 as well when an assertion could not be bound
//! or the assumptions are contradictory, and 4 when every assertion holds
//! up to the depth but one is vacuous. The README of the crate documents
//! the commands, the JSON and the exit codes.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Basis, Netlist};
use formal_lec::seq::{self, trace, Limits, Polarity, Report as SequentialReport, Reset};
use formal_lec::sva::{
    self,
    bounded::{self, Antecedent, Assertion, Limits as PropertyLimits},
    Directive,
};
use serde::Serialize;

/// No difference: `equivalent`, or `bounded_equivalent` up to the depth;
/// for `sva`, no assertion violated, undecided or vacuous up to the depth.
const NO_DIFFERENCE: u8 = 0;
const DIFFERENT: u8 = 1;
const UNKNOWN: u8 = 2;
/// A usage error, a file that could not be read, or one that could not be
/// written.
const ERROR: u8 = 3;
/// Every assertion holds up to the depth, and one is vacuous: its
/// antecedent never matched, or every attempt of it was disabled.
const VACUOUS: u8 = 4;

/// Why a requested certificate was not written.
const NO_CERTIFICATE: &str = "only an `equivalent` verdict has a certificate";
/// Why a requested trace was not written.
const NO_TRACE: &str = "only a `non_equivalent` verdict has a trace";
/// Why a requested trace of a violated assertion was not written.
const NO_ASSERTION_TRACE: &str = "only a `violated` result has a trace";

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    if arguments
        .iter()
        .any(|argument| argument == "--help" || argument == "-h")
    {
        print(&usage());
        return ExitCode::SUCCESS;
    }
    let run = match arguments.first().map(String::as_str) {
        None => Err(Error::usage(
            "a command is required: `comb`, `seq` or `sva`",
        )),
        Some("help") => {
            print(&usage());
            return ExitCode::SUCCESS;
        }
        Some("comb") => comb(&arguments[1..]),
        Some("seq") => sequence(&arguments[1..]),
        Some("sva") => assertions(&arguments[1..]),
        Some(other) => Err(Error::usage(format!(
            "unknown command `{other}`: `comb`, `seq` or `sva`"
        ))),
    };
    match run {
        Ok(run) => emit(&run.json, run.code),
        Err(error) => {
            let failure = serde_json::to_string(&Failure {
                error: error.kind,
                line: error.line,
                message: &error.message,
            })
            .expect("a failure always serializes");
            let code = emit(&failure, ERROR);
            if error.usage {
                eprint(&usage());
            }
            code
        }
    }
}

/// Why the program stopped before it could compare.
struct Error {
    /// `usage` when the command line is at fault, and `read` for a file.
    kind: &'static str,
    message: String,
    /// Whether the usage is printed too.
    usage: bool,
    /// The line of the file the message is about, when it names one.
    line: Option<usize>,
}

impl Error {
    fn usage(message: impl Into<String>) -> Self {
        Self {
            kind: "usage",
            message: message.into(),
            usage: true,
            line: None,
        }
    }

    fn read(message: impl Into<String>) -> Self {
        Self {
            kind: "read",
            message: message.into(),
            usage: false,
            line: None,
        }
    }

    /// The same error, about line `line` of its file.
    fn at_line(mut self, line: usize) -> Self {
        self.line = Some(line);
        self
    }
}

/// The JSON of an [`Error`]: its kind, the line of the file it is about
/// when it names one, and its message.
#[derive(Serialize)]
struct Failure<'a> {
    error: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    line: Option<usize>,
    message: &'a str,
}

/// What one comparison prints, and how it exits.
struct Run {
    json: String,
    code: u8,
}

impl Run {
    fn new(value: &impl Serialize, verdict: u8, failed: bool) -> Self {
        Self {
            json: serde_json::to_string(value).expect("a report always serializes"),
            code: if failed { ERROR } else { verdict },
        }
    }
}

/// Prints one JSON object on standard output and exits with `code`.
fn emit(json: &str, code: u8) -> ExitCode {
    let _ = writeln!(io::stdout().lock(), "{json}");
    ExitCode::from(code)
}

/// Writes `text` to standard output.
fn print(text: &str) {
    let _ = io::stdout().write_all(text.as_bytes());
}

/// Writes the usage to standard error.
fn eprint(text: &str) {
    let _ = io::stderr().write_all(text.as_bytes());
}

/// The options of one command, each with its value.
struct Options<'a>(BTreeMap<&'a str, &'a str>);

impl<'a> Options<'a> {
    /// Reads `--flag value` pairs. An argument that is not a flag of
    /// `command`, a flag without a value and a flag given twice are usage
    /// errors.
    fn parse(arguments: &'a [String], command: &str, taken: &[&str]) -> Result<Self, Error> {
        let mut map = BTreeMap::new();
        let mut rest = arguments;
        while let Some((flag, tail)) = rest.split_first() {
            rest = tail;
            if !flag.starts_with("--") {
                return Err(Error::usage(format!(
                    "unexpected argument `{flag}`: each option is a flag and its value"
                )));
            }
            if !taken.contains(&flag.as_str()) {
                return Err(Error::usage(format!(
                    "unknown option `{flag}` for `{command}`"
                )));
            }
            let Some((value, tail)) = rest.split_first() else {
                return Err(Error::usage(format!("`{flag}` needs a value")));
            };
            rest = tail;
            if value.starts_with('-') {
                return Err(Error::usage(format!(
                    "`{flag}` needs a value, and `{value}` looks like a flag"
                )));
            }
            if map.insert(flag.as_str(), value.as_str()).is_some() {
                return Err(Error::usage(format!("`{flag}` is given twice")));
            }
        }
        Ok(Self(map))
    }

    /// The value of `flag`.
    fn get(&self, flag: &str) -> Option<&'a str> {
        self.0.get(flag).copied()
    }

    /// The value of `flag`, a `<what>` that `command` needs.
    fn required(&self, flag: &str, what: &str, command: &str) -> Result<&'a str, Error> {
        self.get(flag)
            .ok_or_else(|| Error::usage(format!("`{command}` needs `{flag} <{what}>`")))
    }

    /// The value of `flag` as a whole number, which `command` needs.
    fn number(&self, flag: &str, what: &str, command: &str) -> Result<usize, Error> {
        Self::whole(flag, self.required(flag, what, command)?)
    }

    /// The value of `flag` as a whole number, or `default` without one.
    fn count(&self, flag: &str, default: usize) -> Result<usize, Error> {
        match self.get(flag) {
            None => Ok(default),
            Some(value) => Self::whole(flag, value),
        }
    }

    /// `value` as a whole number.
    fn whole(flag: &str, value: &str) -> Result<usize, Error> {
        value
            .parse()
            .map_err(|_| Error::usage(format!("`{flag}` needs a whole number, not `{value}`")))
    }
}

/// The combinational comparison, `formal_lec::lec::certify`.
fn comb(arguments: &[String]) -> Result<Run, Error> {
    const TAKEN: &[&str] = &[
        "--gold",
        "--gate",
        "--gold-lib",
        "--gate-lib",
        "--top",
        "--max-witnesses",
        "--max-diagnostics",
        "--drat",
        "--dimacs",
    ];
    let options = Options::parse(arguments, "comb", TAKEN)?;
    let compared = Compared::read(&options, "comb")?;
    let defaults = lec::Limits::default();
    let settings = lec::Options {
        limits: lec::Limits {
            witnesses: options.count("--max-witnesses", defaults.witnesses)?,
            diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        },
        ..lec::Options::default()
    };
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    let (report, proof) = match lec::certify(&gold, &gate, &settings) {
        Ok(proof) => (
            lec::Report::Equivalent {
                endpoints: proof.endpoints(),
            },
            Some(proof),
        ),
        Err(report) => (report, None),
    };
    let drat = options.get("--drat").map(|path| {
        save(
            path,
            proof.as_ref().map(lec::Certificate::drat),
            NO_CERTIFICATE,
        )
    });
    let dimacs = options.get("--dimacs").map(|path| {
        save(
            path,
            proof.as_ref().map(lec::Certificate::dimacs),
            NO_CERTIFICATE,
        )
    });
    let verdict = match &report {
        lec::Report::NonEquivalent { .. } => DIFFERENT,
        lec::Report::Unknown { .. } => UNKNOWN,
        lec::Report::Equivalent { .. } => NO_DIFFERENCE,
    };
    let failed = failed(&[&drat, &dimacs]);
    Ok(Run::new(
        &Comb {
            report: &report,
            compared,
            certificate: proof.as_ref().map(|proof| Certificate {
                basis: proof.basis(),
                variables: proof.cnf().num_vars(),
                clauses: proof.cnf().clauses().len(),
                steps: proof.proof().steps().len(),
            }),
            files: Files {
                drat: drat.map(|(file, _)| file),
                dimacs: dimacs.map(|(file, _)| file),
                vcd: None,
            },
        },
        verdict,
        failed,
    ))
}

/// The bounded sequential comparison, `formal_lec::seq::check`.
fn sequence(arguments: &[String]) -> Result<Run, Error> {
    const TAKEN: &[&str] = &[
        "--gold",
        "--gate",
        "--gold-lib",
        "--gate-lib",
        "--top",
        "--depth",
        "--reset",
        "--reset-polarity",
        "--reset-cycles",
        "--max-cycles",
        "--max-diagnostics",
        "--vcd",
    ];
    let options = Options::parse(arguments, "seq", TAKEN)?;
    let compared = Compared::read(&options, "seq")?;
    let defaults = Limits::default();
    let settings = seq::Options {
        depth: options.number("--depth", "n", "seq")?,
        limits: Limits {
            cycles: options.count("--max-cycles", defaults.cycles)?,
            diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        },
        reset: reset(&options)?,
    };
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    let report = seq::check(&gold, &gate, &settings);
    let vcd = options.get("--vcd").map(|path| {
        let (settings, report) = match &report {
            SequentialReport::NonEquivalent {
                truncated: false, ..
            } => (settings, report.clone()),
            // The printed witness is cut before the cycle that differs, and
            // a trace needs every cycle up to it. The search is the same at
            // any limit, so the check runs again with enough cycles to
            // reach the cycle.
            SequentialReport::NonEquivalent {
                cycle,
                truncated: true,
                ..
            } => {
                let full = seq::Options {
                    limits: Limits {
                        cycles: cycle + 1,
                        ..settings.limits
                    },
                    ..settings
                };
                (full, seq::check(&gold, &gate, &full))
            }
            _ => return (File::missing(path, NO_TRACE), false),
        };
        match trace::vcd(&gold, &gate, &settings, &report) {
            Ok(text) => save(path, Some(text), NO_TRACE),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });
    let verdict = match &report {
        SequentialReport::BoundedEquivalent { .. } => NO_DIFFERENCE,
        SequentialReport::NonEquivalent { .. } => DIFFERENT,
        SequentialReport::Unknown { .. } => UNKNOWN,
    };
    let failed = failed(&[&vcd]);
    Ok(Run::new(
        &Seq {
            report: &report,
            compared,
            files: Files {
                drat: None,
                dimacs: None,
                vcd: vcd.map(|(file, _)| file),
            },
        },
        verdict,
        failed,
    ))
}

/// The bounded property check, `formal_lec::sva::bounded::check`.
fn assertions(arguments: &[String]) -> Result<Run, Error> {
    const TAKEN: &[&str] = &[
        "--netlist",
        "--lib",
        "--properties",
        "--depth",
        "--reset",
        "--reset-polarity",
        "--reset-cycles",
        "--top",
        "--max-results",
        "--max-cycles",
        "--max-diagnostics",
        "--vcd",
    ];
    let options = Options::parse(arguments, "sva", TAKEN)?;
    let checked = Checked::read(&options)?;
    let depth = options.number("--depth", "n", "sva")?;
    let defaults = PropertyLimits::default();
    let settings = bounded::Options {
        depth,
        max_results: options.count("--max-results", bounded::Options::default().max_results)?,
        limits: PropertyLimits {
            cycles: options.count("--max-cycles", defaults.cycles)?,
            registers: defaults.registers,
            diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        },
        reset: reset(&options)?,
    };
    let design = parsed(checked.netlist, Design::parse)?;
    let library = parsed(checked.library, Library::parse)?;
    let items = text(checked.properties).and_then(|text| {
        sva::parse(&text).map_err(|error| {
            Error::read(format!("cannot read `{}`: {error}", checked.properties))
                .at_line(error.line)
        })
    })?;
    if items.is_empty() {
        return Err(Error::read(format!(
            "`{}` holds no property",
            checked.properties
        )));
    }
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: checked.top,
    };
    let report = bounded::check(&netlist, &items, &settings);
    // The antecedent of a pass is evaluated for the listed results only,
    // and a vacuous one has no count of its own. So that the exit code and
    // the list of never-triggered assertions miss nothing past the result
    // limit, a cut report is judged on a second check that lists every
    // result. The search is the same at any limit.
    let full = match &report {
        bounded::Report::Checked {
            truncated: true,
            total,
            ..
        }
        | bounded::Report::ContradictoryAssumptions {
            truncated: true,
            total,
            ..
        } => Some(bounded::check(
            &netlist,
            &items,
            &bounded::Options {
                max_results: *total,
                ..settings
            },
        )),
        _ => None,
    };
    let judged = full.as_ref().unwrap_or(&report);
    let never_triggered: Vec<NeverTriggered<'_>> = results(judged)
        .iter()
        .filter_map(|result| match result {
            Assertion::BoundedPass {
                property,
                label,
                antecedent: antecedent @ (Antecedent::NeverMatches | Antecedent::Disabled),
                ..
            } => Some(NeverTriggered {
                property: *property,
                label: label.as_deref(),
                antecedent: *antecedent,
            }),
            _ => None,
        })
        .collect();

    // The trace is of the first violated assertion in item order among the
    // listed results, which the JSON names.
    let traced = results(&report).iter().find_map(|result| match result {
        Assertion::Violated {
            cycle,
            property,
            label,
            start,
            ..
        } => Some((
            result,
            Traced {
                property: *property,
                label: label.as_deref(),
                cycle: *cycle,
                start: *start,
            },
        )),
        _ => None,
    });
    let vcd = options.get("--vcd").map(|path| {
        let Some((violated, traced)) = &traced else {
            return (File::missing(path, NO_ASSERTION_TRACE), false);
        };
        let Assertion::Violated {
            cycle,
            truncated,
            initial_truncated,
            ..
        } = violated
        else {
            unreachable!("a traced result is violated")
        };
        // The printed witness may be cut before the cycle that fails, or
        // leave out registers that start free, and a trace needs both. The
        // search is the same at any limit, so the check runs again with
        // limits that reach the cycle and list every register.
        let enough = bounded::Options {
            limits: PropertyLimits {
                cycles: cycle + 1,
                registers: usize::MAX,
                ..settings.limits
            },
            ..settings
        };
        let rerun;
        let witness = if *truncated || *initial_truncated {
            rerun = bounded::check(&netlist, &items, &enough);
            results(&rerun).iter().find(|result| {
                matches!(result, Assertion::Violated { property, .. } if property == &traced.property)
            })
        } else {
            Some(*violated)
        };
        let Some(witness) = witness else {
            return (File::missing(path, NO_ASSERTION_TRACE), false);
        };
        match bounded::trace::vcd(&netlist, &items, &enough, witness) {
            Ok(text) => save(path, Some(text), NO_ASSERTION_TRACE),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });

    let violated = match &report {
        bounded::Report::Checked { violated, .. }
        | bounded::Report::ContradictoryAssumptions { violated, .. } => *violated > 0,
        bounded::Report::Unknown { .. } => false,
    };
    let undecided = match &report {
        bounded::Report::Unknown { .. } | bounded::Report::ContradictoryAssumptions { .. } => true,
        bounded::Report::Checked { unknown, .. } => *unknown > 0,
    };
    // A violation first, then what could not be decided, then a vacuous
    // pass, then a pass.
    let code = if violated {
        DIFFERENT
    } else if undecided {
        UNKNOWN
    } else if !never_triggered.is_empty() {
        VACUOUS
    } else {
        NO_DIFFERENCE
    };
    let failed = failed(&[&vcd]);
    Ok(Run::new(
        &Sva {
            report: &report,
            depth,
            assumptions: items
                .iter()
                .enumerate()
                .filter(|(_, item)| item.directive == Directive::Assume)
                .map(|(property, item)| Assumption {
                    property,
                    line: item.line,
                    label: item.label.as_deref(),
                    source: item.to_string(),
                })
                .collect(),
            never_triggered,
            checked,
            trace: options.get("--vcd").and(traced.map(|(_, traced)| traced)),
            files: Files {
                drat: None,
                dimacs: None,
                vcd: vcd.map(|(file, _)| file),
            },
        },
        code,
        failed,
    ))
}

/// The results a report lists.
fn results(report: &bounded::Report) -> &[Assertion] {
    match report {
        bounded::Report::Checked { results, .. }
        | bounded::Report::ContradictoryAssumptions { results, .. } => results,
        bounded::Report::Unknown { .. } => &[],
    }
}

/// The reset of `seq` and `sva`: `--reset` with the level and the cycles of
/// its two options, which describe a reset and need one.
fn reset<'a>(options: &Options<'a>) -> Result<Option<Reset<'a>>, Error> {
    let Some(input) = options.get("--reset") else {
        for flag in ["--reset-polarity", "--reset-cycles"] {
            if options.get(flag).is_some() {
                return Err(Error::usage(format!(
                    "`{flag}` describes a reset, and needs `--reset <port>`"
                )));
            }
        }
        return Ok(None);
    };
    let polarity = match options.get("--reset-polarity") {
        None => Polarity::ActiveHigh,
        Some("active-high") => Polarity::ActiveHigh,
        Some("active-low") => Polarity::ActiveLow,
        Some(level) => {
            return Err(Error::usage(format!(
                "`--reset-polarity` is `active-high` or `active-low`, not `{level}`"
            )))
        }
    };
    Ok(Some(Reset {
        input,
        polarity,
        cycles: options.count("--reset-cycles", 1)?,
    }))
}

/// Whether any of the requested `files` could not be produced or written.
fn failed(files: &[&Option<(File<'_>, bool)>]) -> bool {
    files.iter().copied().flatten().any(|(_, failed)| *failed)
}

/// The text of a file, or a `read` error that names it.
fn text(path: &str) -> Result<String, Error> {
    fs::read_to_string(path).map_err(|error| Error::read(format!("cannot read `{path}`: {error}")))
}

/// The file at `path`, read by `parse`, or a `read` error that names it.
fn parsed<T, E: std::fmt::Display>(
    path: &str,
    parse: impl FnOnce(&str) -> Result<T, E>,
) -> Result<T, Error> {
    text(path).and_then(|text| {
        parse(&text).map_err(|error| Error::read(format!("cannot read `{path}`: {error}")))
    })
}

/// What was compared: the four files, and the top module when it is named.
#[derive(Serialize)]
struct Compared<'a> {
    gold: &'a str,
    gate: &'a str,
    gold_library: &'a str,
    gate_library: &'a str,
    top: Option<&'a str>,
}

impl<'a> Compared<'a> {
    /// The four files of `command`, and the top module when it is named.
    fn read(options: &Options<'a>, command: &str) -> Result<Self, Error> {
        Ok(Self {
            gold: options.required("--gold", "file", command)?,
            gate: options.required("--gate", "file", command)?,
            gold_library: options.required("--gold-lib", "file", command)?,
            gate_library: options.required("--gate-lib", "file", command)?,
            top: options.get("--top"),
        })
    }
}

/// The two netlists as read, each with the library of its cells.
struct Sides {
    gold: Design,
    gate: Design,
    gold_library: Library,
    gate_library: Library,
}

impl Sides {
    /// Reads both netlists and both libraries, in that order: the first
    /// one that fails stops the read.
    fn read(compared: &Compared<'_>) -> Result<Self, Error> {
        Ok(Self {
            gold: parsed(compared.gold, Design::parse)?,
            gate: parsed(compared.gate, Design::parse)?,
            gold_library: parsed(compared.gold_library, Library::parse)?,
            gate_library: parsed(compared.gate_library, Library::parse)?,
        })
    }

    /// Both netlists with `top` as the module to compare.
    fn netlists<'a>(&'a self, top: Option<&'a str>) -> (Netlist<'a>, Netlist<'a>) {
        (
            Netlist {
                design: &self.gold,
                library: &self.gold_library,
                top,
            },
            Netlist {
                design: &self.gate,
                library: &self.gate_library,
                top,
            },
        )
    }
}

/// The proof behind an `equivalent` verdict: what it rests on, and the
/// sizes of its formula and of its refutation.
#[derive(Serialize)]
struct Certificate {
    basis: Basis,
    variables: usize,
    clauses: usize,
    steps: usize,
}

/// A requested output file: whether it was written, and why not.
#[derive(Serialize)]
struct File<'a> {
    path: &'a str,
    written: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
}

impl<'a> File<'a> {
    fn written(path: &'a str) -> Self {
        Self {
            path,
            written: true,
            reason: None,
        }
    }

    fn missing(path: &'a str, reason: impl Into<String>) -> Self {
        Self {
            path,
            written: false,
            reason: Some(reason.into()),
        }
    }
}

/// The requested output files, each when it was asked for.
#[derive(Serialize)]
struct Files<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    drat: Option<File<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dimacs: Option<File<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    vcd: Option<File<'a>>,
}

impl Files<'_> {
    fn is_empty(&self) -> bool {
        self.drat.is_none() && self.dimacs.is_none() && self.vcd.is_none()
    }
}

/// The JSON of `comb`.
#[derive(Serialize)]
struct Comb<'a> {
    #[serde(flatten)]
    report: &'a lec::Report,
    compared: Compared<'a>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certificate: Option<Certificate>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// The JSON of `seq`.
#[derive(Serialize)]
struct Seq<'a> {
    #[serde(flatten)]
    report: &'a SequentialReport,
    compared: Compared<'a>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// What was checked: the netlist, its library, the properties, and the top
/// module when it is named.
#[derive(Serialize)]
struct Checked<'a> {
    netlist: &'a str,
    library: &'a str,
    properties: &'a str,
    top: Option<&'a str>,
}

impl<'a> Checked<'a> {
    /// The three files of `sva`, and the top module when it is named.
    fn read(options: &Options<'a>) -> Result<Self, Error> {
        Ok(Self {
            netlist: options.required("--netlist", "file", "sva")?,
            library: options.required("--lib", "file", "sva")?,
            properties: options.required("--properties", "file", "sva")?,
            top: options.get("--top"),
        })
    }
}

/// An `assume` item of the property file, as it was read.
#[derive(Serialize)]
struct Assumption<'a> {
    /// The index of the item in the property file.
    property: usize,
    /// The one-based line the item starts on.
    line: usize,
    label: Option<&'a str>,
    source: String,
}

/// An assertion that holds up to the depth without its antecedent ever
/// matching, or with every attempt of it disabled.
#[derive(Serialize)]
struct NeverTriggered<'a> {
    /// The index of the item in the property file.
    property: usize,
    label: Option<&'a str>,
    antecedent: Antecedent,
}

/// The violated assertion a trace is of.
#[derive(Serialize)]
struct Traced<'a> {
    /// The index of the item in the property file.
    property: usize,
    label: Option<&'a str>,
    /// The cycle in which the attempt fails.
    cycle: usize,
    /// The cycle the failing attempt starts at.
    start: usize,
}

/// The JSON of `sva`.
#[derive(Serialize)]
struct Sva<'a> {
    #[serde(flatten)]
    report: &'a bounded::Report,
    /// The last cycle checked, as asked for.
    depth: usize,
    /// Every `assume` item, in item order. Not cut.
    assumptions: Vec<Assumption<'a>>,
    /// Every assertion whose pass is vacuous, in item order, including
    /// those past the result limit. Not cut.
    never_triggered: Vec<NeverTriggered<'a>>,
    checked: Checked<'a>,
    /// The assertion the trace is of, when one was asked for and a listed
    /// result is violated.
    #[serde(skip_serializing_if = "Option::is_none")]
    trace: Option<Traced<'a>>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// The outcome for a requested file. `text` is its content when the verdict
/// gives one, and `None` when it does not: then the file is not written,
/// for `why`. The second element says whether the file could not be
/// written, which is an error of the run.
fn save<'a>(path: &'a str, text: Option<String>, why: &str) -> (File<'a>, bool) {
    let Some(text) = text else {
        return (File::missing(path, why), false);
    };
    match fs::write(path, text) {
        Ok(()) => (File::written(path), false),
        Err(error) => (
            File::missing(path, format!("cannot write `{path}`: {error}")),
            true,
        ),
    }
}

/// The usage, with the defaults of the library.
fn usage() -> String {
    let combinational = lec::Limits::default();
    let sequential = Limits::default();
    let properties = bounded::Options::default();
    format!(
        "\
formal-lec compares two structural Verilog netlists, or checks SystemVerilog
assertions on one, and prints one JSON object.

Usage:
  formal-lec comb --gold <file> --gate <file> --gold-lib <file> --gate-lib <file>
                  [--top <module>] [--max-witnesses <n>] [--max-diagnostics <n>]
                  [--drat <file>] [--dimacs <file>]
  formal-lec seq --gold <file> --gate <file> --gold-lib <file> --gate-lib <file>
                  --depth <n> [--reset <port> [--reset-polarity <level>]
                  [--reset-cycles <n>]] [--top <module>] [--max-cycles <n>]
                  [--max-diagnostics <n>] [--vcd <file>]
  formal-lec sva --netlist <file> --lib <file> --properties <file> --depth <n>
                  [--reset <port> [--reset-polarity <level>]
                  [--reset-cycles <n>]] [--top <module>] [--max-results <n>]
                  [--max-cycles <n>] [--max-diagnostics <n>] [--vcd <file>]
  formal-lec --help

Commands:
  comb  The combinational checker: every output, and the next state of every
        register, under all inputs and register values.
  seq   The bounded sequential checker: the outputs of every trace from reset,
        up to and including cycle <n>. A pass is no proof.
  sva   The bounded property checker: every assert property of the file, under
        the assume properties, on every trace from reset up to and including
        cycle <n>. A pass is no proof.

Options:
  --gold <file>             The reference netlist, structural Verilog.
  --gate <file>             The netlist under test, structural Verilog.
  --gold-lib <file>         The Liberty library of the cells the gold netlist
                            instantiates.
  --gate-lib <file>         The Liberty library of the cells the gate netlist
                            instantiates.
  --netlist <file>          (sva) The netlist to check, structural Verilog.
  --lib <file>              (sva) The Liberty library of its cells.
  --properties <file>       (sva) The assert and assume properties, one per
                            statement.
  --top <module>            The module to check or compare. Without it, the one
                            module that no other module of its design
                            instantiates.
  --depth <n>               (seq, sva) The last cycle checked.
  --reset <port>            (seq, sva) The one-bit input that resets the netlist
                            or netlists.
  --reset-polarity <level>  (seq, sva) The level that asserts the reset:
                            active-high, the default, or active-low.
  --reset-cycles <n>        (seq, sva) The cycles from the first in which the
                            reset is held. The default is 1.
  --max-witnesses <n>       (comb) The most witnesses printed. The default is {}.
  --max-cycles <n>          (seq, sva) The most cycles of input values a printed
                            witness lists. The default is {}.
  --max-diagnostics <n>     The most diagnostics printed. The default is {}.
  --max-results <n>         (sva) The most assertion results printed, in item
                            order. The default is {}. The exit code and the
                            never_triggered list cover every assertion.
  --drat <file>             (comb) The DRAT refutation behind an equivalent verdict.
  --dimacs <file>           (comb) The formula it refutes, the miter, in DIMACS.
  --vcd <file>              (seq) The witness of a non_equivalent verdict, as a VCD
                            trace of both netlists. (sva) The witness of the first
                            violated assertion, as a VCD trace of the netlist.

Exit codes:
  0  No difference: equivalent, or bounded_equivalent up to the depth; for sva,
     no assertion violated, undecided or vacuous up to the depth.
  1  non_equivalent, or a violated assertion.
  2  unknown: the netlists could not be compared; for sva also an assertion
     that could not be bound, or contradictory assumptions.
  3  A usage error, a file that could not be read, or an output file that could
     not be written.
  4  (sva) Every assertion holds up to the depth, and at least one is vacuous: its
     antecedent never matched, or every attempt of it was disabled.
",
        combinational.witnesses,
        sequential.cycles,
        combinational.diagnostics,
        properties.max_results
    )
}
