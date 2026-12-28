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
//! `--dimacs` write it. `seq` is the sequential checker. With `--depth`, it
//! is the bounded check, `formal_lec::seq::check`: a pass is
//! `bounded_equivalent` with its depth, never a proof. With `--induction`,
//! it is the proof by `k`-induction, `formal_lec::seq::induction::check`: a
//! pass is `equivalent` for all time, with the checked DRAT refutations of
//! its certificate that `--drat` and `--dimacs` write, one file per
//! formula. `--vcd` writes the trace of a difference.
//!
//! `sva` checks each assertion. With `--depth`, it is the bounded check,
//! `formal_lec::sva::bounded::check`, up to the requested depth, and a pass
//! is `bounded_pass`. With `--induction`, it is the proof by `k`-induction,
//! `formal_lec::sva::induction::check`, and a pass is `proved`, with the
//! checked DRAT refutations of its certificate that `--drat` and `--dimacs`
//! write, one file per formula. With `--vcd`, the checker writes the trace
//! of the first violated assertion in file order. Each command prints the
//! library report as JSON, followed by the inputs and requested files.
//! Bounded lists indicate when they were cut.
//!
//! The exit code is 0 when no difference was found, 1 for `non_equivalent`
//! or a `violated` assertion, 2 for `unknown` and 3 for a usage error, a
//! file that could not be read, or an output file that could not be
//! written. For `sva` it is 2 as well when an assertion could not be bound
//! or proved or the assumptions are contradictory, and 4 when every
//! assertion holds up to the depth but one is vacuous. The README of the
//! crate documents the commands, the JSON and the exit codes.

use std::collections::{BTreeMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Basis, Netlist};
use formal_lec::seq::induction::{self, Equality, Refutation};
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
                count: Count {
                    variables: proof.cnf().num_vars(),
                    clauses: proof.cnf().clauses().len(),
                    steps: proof.proof().steps().len(),
                },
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

/// The sequential comparison: the bounded check without `--induction`, and
/// the proof by induction with it.
fn sequence(arguments: &[String]) -> Result<Run, Error> {
    const TAKEN: &[&str] = &[
        "--gold",
        "--gate",
        "--gold-lib",
        "--gate-lib",
        "--top",
        "--depth",
        "--induction",
        "--reset",
        "--reset-polarity",
        "--reset-cycles",
        "--max-cycles",
        "--max-diagnostics",
        "--vcd",
        "--drat",
        "--dimacs",
    ];
    let options = Options::parse(arguments, "seq", TAKEN)?;
    // The options settle the check before any file is read.
    let mode = mode(&options)?;
    let compared = Compared::read(&options, "seq")?;
    match mode {
        None => bounded(&options, compared),
        Some(max_k) => induction(&options, compared, max_k),
    }
}

/// Which sequential check the options of `seq` ask for: `None` for the
/// bounded check, and the largest `k` for the proof by induction. The
/// proof takes no `--depth`, and a certificate belongs to a proof.
fn mode(options: &Options<'_>) -> Result<Option<usize>, Error> {
    let Some(limit) = options.get("--induction") else {
        for flag in ["--drat", "--dimacs"] {
            if options.get(flag).is_some() {
                return Err(Error::usage(format!(
                    "`{flag}` writes the certificate of a proof, and needs `--induction <k>`"
                )));
            }
        }
        return Ok(None);
    };
    if options.get("--depth").is_some() {
        return Err(Error::usage(
            "`--depth <n>` bounds a check and `--induction <k>` proves the pair: give one or the other",
        ));
    }
    Ok(Some(Options::whole("--induction", limit)?))
}

/// The bounded sequential comparison, `formal_lec::seq::check`.
fn bounded<'a>(options: &Options<'a>, compared: Compared<'a>) -> Result<Run, Error> {
    let defaults = Limits::default();
    let settings = seq::Options {
        depth: options.number("--depth", "n", "seq")?,
        limits: Limits {
            cycles: options.count("--max-cycles", defaults.cycles)?,
            diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        },
        reset: reset(options)?,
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

/// The proof by `k`-induction, `formal_lec::seq::induction::check`, with
/// `k` up to the value of `--induction`.
fn induction<'a>(
    options: &Options<'a>,
    compared: Compared<'a>,
    max_k: usize,
) -> Result<Run, Error> {
    let defaults = induction::Limits::default();
    let settings = induction::Options {
        reset: reset(options)?,
        max_k,
        limits: induction::Limits {
            cycles: options.count("--max-cycles", defaults.cycles)?,
            equalities: defaults.equalities,
            unproved: defaults.unproved,
            diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        },
        ..induction::Options::default()
    };
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    let report = induction::check(&gold, &gate, &settings);
    let proof = match &report {
        induction::Report::Equivalent { certificate, .. } => Some(certificate),
        _ => None,
    };
    // Both families are named before either is written: a file that two
    // parts name would hold only the second.
    let parts = proof.map(refutations).unwrap_or_default();
    let destinations = Destinations::reserve(&parts, options, None);
    let save_family = |flag, text| {
        options
            .get(flag)
            .map(|path| match (&proof, &destinations.clash) {
                (None, _) => (File::missing(path, NO_CERTIFICATE), false),
                (Some(_), Some(why)) => (File::missing(path, why.as_str()), true),
                (Some(proof), None) => {
                    let listed = 2 + 2 * settings.limits.equalities.min(proof.equalities().len());
                    save_certificate(&parts, path, text, listed, NO_CERTIFICATE)
                }
            })
    };
    let drat = save_family("--drat", Text::Drat);
    let dimacs = save_family("--dimacs", Text::Dimacs);
    let vcd = options.get("--vcd").map(|path| {
        let witness = match &report {
            induction::Report::NonEquivalent(witness) => Some(witness),
            _ => None,
        };
        let Some(witness) = witness else {
            return (File::missing(path, NO_TRACE), false);
        };
        match witness_trace(&gold, &gate, &settings, witness) {
            Ok(text) => save(path, Some(text), NO_TRACE),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });
    let verdict = match &report {
        induction::Report::Equivalent { .. } => NO_DIFFERENCE,
        induction::Report::NonEquivalent(_) => DIFFERENT,
        induction::Report::Unknown { .. } => UNKNOWN,
    };
    let failed = failed(&[&drat, &dimacs, &vcd]);
    Ok(Run::new(
        &Induction {
            report: &report,
            compared,
            certificate: proof
                .map(|proof| InductionCertificate::new(proof, settings.limits.equalities)),
            files: Files {
                drat: drat.map(|(file, _)| file),
                dimacs: dimacs.map(|(file, _)| file),
                vcd: vcd.map(|(file, _)| file),
            },
        },
        verdict,
        failed,
    ))
}

/// The VCD trace of the witness of a difference that the induction run
/// found. A witness cut at the cycles limit does not reach its cycle, so
/// the check runs again with enough cycles to reach it: the search is the
/// same at any limit. The trace is that of the bounded check on the same
/// reset, up to the cycle that differs.
fn witness_trace(
    gold: &Netlist<'_>,
    gate: &Netlist<'_>,
    settings: &induction::Options<'_>,
    witness: &induction::Witness,
) -> Result<String, trace::Error> {
    let full = induction::Options {
        limits: induction::Limits {
            cycles: witness.cycle.saturating_add(1),
            ..settings.limits
        },
        ..*settings
    };
    let report = if witness.truncated {
        let induction::Report::NonEquivalent(full) = induction::check(gold, gate, &full) else {
            unreachable!("the same search finds the same difference")
        };
        full.report()
    } else {
        witness.report()
    };
    let bounded = seq::Options {
        depth: witness.cycle,
        limits: Limits {
            cycles: full.limits.cycles,
            diagnostics: settings.limits.diagnostics,
        },
        reset: settings.reset,
    };
    trace::vcd(gold, gate, &bounded, &report)
}

/// The property check: the bounded check with `--depth`, and the proof by
/// `k`-induction with `--induction`.
fn assertions(arguments: &[String]) -> Result<Run, Error> {
    const TAKEN: &[&str] = &[
        "--netlist",
        "--lib",
        "--properties",
        "--depth",
        "--induction",
        "--reset",
        "--reset-polarity",
        "--reset-cycles",
        "--top",
        "--max-results",
        "--max-cycles",
        "--max-diagnostics",
        "--vcd",
        "--drat",
        "--dimacs",
    ];
    let options = Options::parse(arguments, "sva", TAKEN)?;
    let checked = Checked::read(&options)?;
    // The options settle the check before any file is read.
    let mode = property_mode(&options)?;
    let defaults = PropertyLimits::default();
    let max_results = options.count("--max-results", bounded::Options::default().max_results)?;
    let limits = PropertyLimits {
        cycles: options.count("--max-cycles", defaults.cycles)?,
        registers: defaults.registers,
        diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
    };
    let reset = reset(&options)?;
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
    // The assumptions of the file, as it was read.
    let assumptions = items
        .iter()
        .enumerate()
        .filter(|(_, item)| item.directive == Directive::Assume);
    let assumptions_total = assumptions.clone().count();
    let assumptions: Vec<_> = assumptions
        .take(max_results)
        .map(|(property, item)| Assumption {
            property,
            line: item.line,
            label: item.label.as_deref(),
            source: item.to_string(),
        })
        .collect();
    match mode {
        PropertyMode::Bounded(depth) => bounded_assertions(
            &options,
            &checked,
            &netlist,
            &items,
            bounded::Options {
                depth,
                max_results,
                limits,
                reset,
            },
            Assumptions {
                total: assumptions_total,
                listed: assumptions,
            },
        ),
        PropertyMode::Induction(max_k) => proved_assertions(
            &options,
            &checked,
            &netlist,
            &items,
            sva::induction::Options {
                reset,
                max_k,
                distinct: true,
                max_results,
                limits,
            },
            Assumptions {
                total: assumptions_total,
                listed: assumptions,
            },
        ),
    }
}

/// Which property check the options of `sva` ask for.
enum PropertyMode {
    /// The bounded check to `--depth`.
    Bounded(usize),
    /// The proof by induction with `k` up to `--induction`.
    Induction(usize),
}

/// The mode of `sva`: one of `--depth` and `--induction`, and a certificate
/// belongs to a proof.
fn property_mode(options: &Options<'_>) -> Result<PropertyMode, Error> {
    match (options.get("--depth"), options.get("--induction")) {
        (Some(_), Some(_)) => Err(Error::usage(
            "`--depth <n>` bounds a check and `--induction <k>` proves the properties: give one or the other",
        )),
        (None, None) => Err(Error::usage(
            "`sva` needs `--depth <n>` or `--induction <k>`",
        )),
        (Some(depth), None) => {
            for flag in ["--drat", "--dimacs"] {
                if options.get(flag).is_some() {
                    return Err(Error::usage(format!(
                        "`{flag}` writes the certificate of a proof, and needs `--induction <k>`"
                    )));
                }
            }
            Ok(PropertyMode::Bounded(Options::whole("--depth", depth)?))
        }
        (None, Some(limit)) => Ok(PropertyMode::Induction(Options::whole(
            "--induction",
            limit,
        )?)),
    }
}

/// The assumptions of the property file: how many there are, and the first
/// ones in item order.
struct Assumptions<'a> {
    total: usize,
    listed: Vec<Assumption<'a>>,
}

/// The bounded property check, `formal_lec::sva::bounded::check`.
fn bounded_assertions<'a>(
    options: &Options<'a>,
    checked: &Checked<'a>,
    netlist: &Netlist<'_>,
    items: &[sva::Item],
    settings: bounded::Options<'a>,
    assumptions: Assumptions<'a>,
) -> Result<Run, Error> {
    let Assumptions { total, listed } = assumptions;
    let path = options.get("--vcd");
    let summary = bounded::check_with_summary(netlist, items, &settings, path.is_some());
    let never_triggered: Vec<_> = summary
        .vacuity
        .passes
        .iter()
        .map(|&(property, antecedent)| NeverTriggered {
            property,
            label: items[property].label.as_deref(),
            antecedent,
        })
        .collect();

    let mut trace = None;
    let vcd = path.map(|path| {
        let Some(
            witness @ Assertion::Violated {
                cycle,
                property,
                label,
                start,
                ..
            },
        ) = &summary.first_violation
        else {
            return (File::missing(path, NO_ASSERTION_TRACE), false);
        };
        trace = Some(Traced {
            property: *property,
            label: label.as_deref(),
            cycle: *cycle,
            start: *start,
        });
        match bounded::trace::vcd(netlist, items, &settings, witness) {
            Ok(text) => save(path, Some(text), NO_ASSERTION_TRACE),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });

    let code = match summary.outcome() {
        bounded::Outcome::Violated => DIFFERENT,
        bounded::Outcome::Undecided => UNKNOWN,
        bounded::Outcome::Vacuous => VACUOUS,
        bounded::Outcome::BoundedPass => NO_DIFFERENCE,
    };
    let failed = failed(&[&vcd]);
    Ok(Run::new(
        &Sva {
            report: &summary.report,
            depth: settings.depth,
            assumptions_total: total,
            assumptions_truncated: total > listed.len(),
            assumptions: listed,
            never_triggered_total: summary.vacuity.total,
            never_triggered_truncated: summary.vacuity.total > never_triggered.len(),
            never_triggered,
            checked: checked.clone(),
            trace,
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

/// The proof of the properties by `k`-induction,
/// `formal_lec::sva::induction::check`, with `k` up to the value of
/// `--induction`.
fn proved_assertions<'a>(
    options: &Options<'a>,
    checked: &Checked<'a>,
    netlist: &Netlist<'_>,
    items: &[sva::Item],
    settings: sva::induction::Options<'a>,
    assumptions: Assumptions<'a>,
) -> Result<Run, Error> {
    let Assumptions {
        total,
        listed: listed_assumptions,
    } = assumptions;
    let path = options.get("--vcd");
    let summary = sva::induction::check_with_summary(netlist, items, &settings, path.is_some());
    let report = &summary.report;
    // The refutations of every proved assertion, in item order: the base
    // and the step of each, named for its property.
    let parts: Vec<(String, &Refutation)> = summary
        .proofs
        .iter()
        .flat_map(|proof| {
            [
                (
                    format!("property-{}.base", proof.property),
                    proof.certificate.base(),
                ),
                (
                    format!("property-{}.step", proof.property),
                    proof.certificate.step(),
                ),
            ]
        })
        .collect();
    // The certificate of each proved assertion whose result the report
    // lists: the first assertions, in item order, since the report cuts
    // the results there.
    let listed_proofs = match report {
        sva::induction::Report::Checked { results, .. }
        | sva::induction::Report::ContradictoryAssumptions { results, .. } => results
            .iter()
            .filter(|result| matches!(result, sva::induction::Assertion::Proved { .. }))
            .count(),
        sva::induction::Report::Unknown { .. } => 0,
    };
    let certificate: Vec<_> = summary
        .proofs
        .iter()
        .take(listed_proofs)
        .map(|proof| ProvedAssertion {
            property: proof.property,
            base: Count::of(proof.certificate.base()),
            step: Count::of(proof.certificate.step()),
        })
        .collect();

    let trace_path = path.filter(|_| summary.first_violation.is_some());
    let destinations = Destinations::reserve(&parts, options, trace_path);
    let save_family = |flag, text| {
        options.get(flag).map(|path| match &destinations.clash {
            Some(why) => (File::missing(path, why.as_str()), true),
            None => save_certificate(&parts, path, text, 2 * listed_proofs, NO_CERTIFICATE),
        })
    };
    let drat = save_family("--drat", Text::Drat);
    let dimacs = save_family("--dimacs", Text::Dimacs);

    let mut trace = None;
    let vcd = path.map(|path| {
        let Some(witness) = &summary.first_violation else {
            return (File::missing(path, NO_ASSERTION_TRACE), false);
        };
        let sva::induction::Assertion::Violated {
            cycle,
            property,
            label,
            start,
            initial,
            initial_truncated,
            cycles,
            truncated,
        } = witness
        else {
            return (File::missing(path, NO_ASSERTION_TRACE), false);
        };
        trace = Some(Traced {
            property: *property,
            label: label.as_deref(),
            cycle: *cycle,
            start: *start,
        });
        if let Some(why) = &destinations.clash {
            return (File::missing(path, why.as_str()), true);
        }
        // The witness is the bounded check's, and replays as one.
        let witness = Assertion::Violated {
            cycle: *cycle,
            property: *property,
            label: label.clone(),
            start: *start,
            initial: initial.clone(),
            initial_truncated: *initial_truncated,
            cycles: cycles.clone(),
            truncated: *truncated,
        };
        let bounded = bounded::Options {
            depth: *cycle,
            max_results: settings.max_results,
            limits: settings.limits,
            reset: settings.reset,
        };
        match bounded::trace::vcd(netlist, items, &bounded, &witness) {
            Ok(text) => save(path, Some(text), NO_ASSERTION_TRACE),
            Err(error) => {
                destinations.discard(path);
                (
                    File::missing(path, format!("the witness has no trace: {error}")),
                    true,
                )
            }
        }
    });

    let code = match report {
        sva::induction::Report::Checked { violated: 1.., .. }
        | sva::induction::Report::ContradictoryAssumptions { violated: 1.., .. } => DIFFERENT,
        sva::induction::Report::Checked { unknown: 0, .. } => NO_DIFFERENCE,
        _ => UNKNOWN,
    };
    let failed = failed(&[&drat, &dimacs, &vcd]);
    Ok(Run::new(
        &SvaInduction {
            report,
            max_k: settings.max_k,
            assumptions_total: total,
            assumptions_truncated: total > listed_assumptions.len(),
            assumptions: listed_assumptions,
            checked: checked.clone(),
            certificate,
            trace,
            files: Files {
                drat: drat.map(|(file, _)| file),
                dimacs: dimacs.map(|(file, _)| file),
                vcd: vcd.map(|(file, _)| file),
            },
        },
        code,
        failed,
    ))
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

/// The sizes of a formula and of its refutation.
#[derive(Serialize)]
struct Count {
    variables: usize,
    clauses: usize,
    steps: usize,
}

impl Count {
    fn of(refutation: &Refutation) -> Self {
        Self {
            variables: refutation.cnf().num_vars(),
            clauses: refutation.cnf().clauses().len(),
            steps: refutation.proof().steps().len(),
        }
    }
}

/// The proof behind an `equivalent` verdict of `comb`: what it rests on,
/// and the sizes of its formula and of its refutation.
#[derive(Serialize)]
struct Certificate {
    basis: Basis,
    #[serde(flatten)]
    count: Count,
}

/// The proof behind an `equivalent` verdict of `seq --induction`: the
/// cycles of its base case and, for the outputs and each reported
/// equality, the sizes of its two formulas and of their refutations.
#[derive(Serialize)]
struct InductionCertificate<'a> {
    base_cycles: usize,
    base: Count,
    step: Count,
    equalities: Vec<Proved<'a>>,
}

impl<'a> InductionCertificate<'a> {
    /// The sizes of `proof`, for the outputs and its first `listed`
    /// equalities.
    fn new(proof: &'a induction::Certificate, listed: usize) -> Self {
        Self {
            base_cycles: proof.base_cycles(),
            base: Count::of(proof.base()),
            step: Count::of(proof.step()),
            equalities: proof.equalities()[..listed.min(proof.equalities().len())]
                .iter()
                .map(|proved| Proved {
                    equality: &proved.equality,
                    base: Count::of(&proved.base),
                    step: Count::of(&proved.step),
                })
                .collect(),
        }
    }
}

#[derive(Serialize)]
struct Proved<'a> {
    equality: &'a Equality,
    base: Count,
    step: Count,
}

/// A requested output file: whether it was written, and why not. A file
/// that stands for several, the certificate of `seq --induction`, lists
/// them under `parts`, which is cut at a limit when `truncated` is set;
/// `total` counts every one of them, listed or not.
#[derive(Serialize)]
struct File<'a> {
    path: &'a str,
    written: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    total: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    parts: Vec<Part>,
    #[serde(skip_serializing_if = "is_false")]
    truncated: bool,
}

impl<'a> File<'a> {
    fn written(path: &'a str) -> Self {
        Self {
            path,
            written: true,
            reason: None,
            total: None,
            parts: Vec::new(),
            truncated: false,
        }
    }

    fn missing(path: &'a str, reason: impl Into<String>) -> Self {
        Self {
            path,
            written: false,
            reason: Some(reason.into()),
            total: None,
            parts: Vec::new(),
            truncated: false,
        }
    }

    /// The entry of a family of `total` files written from `path`, of which
    /// `files` are listed: written when every one was, and otherwise with the `failure` of the first that
    /// was not.
    fn family(path: &'a str, files: Vec<Part>, failure: Option<String>, total: usize) -> Self {
        let truncated = total > files.len();
        Self {
            path,
            written: failure.is_none(),
            reason: failure,
            total: Some(total),
            parts: files,
            truncated,
        }
    }
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// One file of a family: the part of the proof it holds, and whether it
/// was written.
#[derive(Serialize)]
struct Part {
    part: String,
    path: String,
    written: bool,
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

/// The JSON of `seq` without `--induction`.
#[derive(Serialize)]
struct Seq<'a> {
    #[serde(flatten)]
    report: &'a SequentialReport,
    compared: Compared<'a>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// The JSON of `seq --induction`.
#[derive(Serialize)]
struct Induction<'a> {
    #[serde(flatten)]
    report: &'a induction::Report,
    compared: Compared<'a>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certificate: Option<InductionCertificate<'a>>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// What was checked: the netlist, its library, the properties, and the top
/// module when it is named.
#[derive(Clone, Serialize)]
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
    assumptions_total: usize,
    assumptions_truncated: bool,
    /// The first assumptions in item order.
    assumptions: Vec<Assumption<'a>>,
    never_triggered_total: usize,
    never_triggered_truncated: bool,
    /// The first vacuous passes in item order.
    never_triggered: Vec<NeverTriggered<'a>>,
    checked: Checked<'a>,
    /// The assertion the trace is of, when one was asked for and an
    /// assertion is violated.
    #[serde(skip_serializing_if = "Option::is_none")]
    trace: Option<Traced<'a>>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// The JSON of `sva --induction`.
#[derive(Serialize)]
struct SvaInduction<'a> {
    #[serde(flatten)]
    report: &'a sva::induction::Report,
    /// The largest `k` tried, as asked for.
    max_k: usize,
    assumptions_total: usize,
    assumptions_truncated: bool,
    /// The first assumptions in item order.
    assumptions: Vec<Assumption<'a>>,
    checked: Checked<'a>,
    /// The sizes of the two formulas and refutations behind each proved
    /// assertion whose result the report lists, in its order.
    certificate: Vec<ProvedAssertion>,
    /// The assertion the trace is of, when one was asked for and an
    /// assertion is violated.
    #[serde(skip_serializing_if = "Option::is_none")]
    trace: Option<Traced<'a>>,
    #[serde(skip_serializing_if = "Files::is_empty")]
    files: Files<'a>,
}

/// The sizes of the base formula and refutation and of the step formula and
/// refutation behind one proved assertion.
#[derive(Serialize)]
struct ProvedAssertion {
    /// The index of the assertion in the property file.
    property: usize,
    base: Count,
    step: Count,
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

/// Which of the two texts of a refutation a family of files holds.
#[derive(Clone, Copy)]
enum Text {
    Dimacs,
    Drat,
}

/// The actual output destinations of a run: those of every part, including
/// parts omitted from the printed report, and of a trace when a violated
/// assertion has one.
///
/// Only the filesystem knows whether two names are one file: those of a
/// case-insensitive directory can differ in their spelling. So a file that
/// does not exist yet is created, empty, before any output is written, and
/// the write then fills it. No file that exists is opened or changed here.
struct Destinations {
    /// The files created here, under their resolved names.
    created: Vec<PathBuf>,
    /// Why one of the destinations cannot be written beside the others.
    clash: Option<String>,
}

impl Destinations {
    /// With a clash nothing is written, and the files created here are
    /// removed. Without one they stay, so that writing a new file needs no
    /// permission to remove one.
    fn reserve(
        parts: &[(String, &Refutation)],
        options: &Options<'_>,
        trace: Option<&str>,
    ) -> Self {
        let targets = [options.get("--drat"), options.get("--dimacs")]
            .into_iter()
            .flatten()
            .flat_map(|path| parts.iter().map(move |(part, _)| named(path, part)))
            .chain(trace.map(str::to_owned));
        let mut created = Vec::new();
        let clash = repeated(targets, &mut created);
        if clash.is_some() {
            for path in created.drain(..) {
                // The run fails for the clash whether or not this succeeds;
                // at worst an empty file stays.
                let _ = fs::remove_file(path);
            }
        }
        Self { created, clash }
    }

    /// Remove the file created for `path` when it gets no content after all.
    /// One that existed before is left as it is.
    fn discard(&self, path: &str) {
        let name = resolved_name(Path::new(path));
        if self.created.contains(&name) {
            let _ = fs::remove_file(name);
        }
    }
}

/// Why one of `targets` cannot be written beside those before it. Each one
/// that does not exist yet is created and listed in `created`.
fn repeated(targets: impl Iterator<Item = String>, created: &mut Vec<PathBuf>) -> Option<String> {
    let mut seen = HashSet::new();
    for target in targets {
        let name = resolved_name(Path::new(&target));
        // A failure creates nothing: either the file exists, or the write of
        // it will fail too and say why.
        if fs::File::create_new(&name).is_ok() {
            created.push(name);
        }
        let key = match identity(Path::new(&target)) {
            Ok(key) => key,
            Err(error) => return Some(format!("cannot identify output file `{target}`: {error}")),
        };
        if !seen.insert(key) {
            return Some(format!(
                "`{target}` would be written twice: choose distinct output files"
            ));
        }
    }
    None
}

#[derive(PartialEq, Eq, Hash)]
enum FileIdentity {
    Path(PathBuf),
    #[cfg(any(unix, target_os = "wasi"))]
    Inode(u64, u64),
    #[cfg(windows)]
    Handle(same_file::Handle),
}

/// Existing hard links have the same file identity even under different names.
fn identity(path: &Path) -> io::Result<FileIdentity> {
    #[cfg(unix)]
    let existing = {
        use std::os::unix::fs::MetadataExt;
        fs::metadata(path).map(|file| FileIdentity::Inode(file.dev(), file.ino()))
    };
    #[cfg(target_os = "wasi")]
    let existing = rustix::fs::stat(path)
        .map(|file| FileIdentity::Inode(file.st_dev, file.st_ino))
        .map_err(io::Error::from);
    #[cfg(windows)]
    let existing = same_file::Handle::from_path(path).map(FileIdentity::Handle);
    #[cfg(not(any(unix, windows, target_os = "wasi")))]
    let existing = fs::canonicalize(path).map(FileIdentity::Path);
    match existing {
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            Ok(FileIdentity::Path(resolved_name(path)))
        }
        result => result,
    }
}

/// The file that a write to `path` reaches: its symbolic links followed and
/// its directory resolved, whether or not it exists yet.
fn resolved_name(path: &Path) -> PathBuf {
    let mut path = path.to_path_buf();
    // Bounded, so that a cycle of links ends.
    for _ in 0..40 {
        let Ok(link) = fs::read_link(&path) else {
            break;
        };
        path = path.parent().unwrap_or(Path::new("")).join(link);
    }
    let directory = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    match (fs::canonicalize(directory), path.file_name()) {
        (Ok(directory), Some(name)) => directory.join(name),
        _ => path,
    }
}

/// The outcome for a family of files that holds the refutations of `parts`
/// in `text`, one file per refutation, named for its part after `path`.
/// The JSON names the first `listed` of them, the bound of the report, and
/// says when it leaves some out. With no refutation nothing is written, for
/// `why`. The second element says whether a file could not be written,
/// which is an error of the run.
fn save_certificate<'a>(
    parts: &[(String, &Refutation)],
    path: &'a str,
    text: Text,
    listed: usize,
    why: &str,
) -> (File<'a>, bool) {
    if parts.is_empty() {
        return (File::missing(path, why), false);
    }
    let mut files = Vec::new();
    let mut failure = None;
    for (index, (part, refutation)) in parts.iter().enumerate() {
        let target = named(path, part);
        let content = match text {
            Text::Dimacs => refutation.dimacs(),
            Text::Drat => refutation.drat(),
        };
        let written = match fs::write(&target, content) {
            Ok(()) => true,
            Err(error) => {
                failure.get_or_insert(format!("cannot write `{target}`: {error}"));
                false
            }
        };
        if index < listed {
            files.push(Part {
                part: part.clone(),
                path: target,
                written,
            });
        }
    }
    let failed = failure.is_some();
    (File::family(path, files, failure, parts.len()), failed)
}

/// The refutations of `proof`, each with the part of the proof it
/// certifies: the base and the step of the outputs, then those of every
/// equality, in the order of the certificate.
fn refutations(proof: &induction::Certificate) -> Vec<(String, &Refutation)> {
    let mut parts = vec![
        ("base".to_owned(), proof.base()),
        ("step".to_owned(), proof.step()),
    ];
    for (index, proved) in proof.equalities().iter().enumerate() {
        parts.push((format!("equality-{index}.base"), &proved.base));
        parts.push((format!("equality-{index}.step"), &proved.step));
    }
    parts
}

/// `path` with `part` before its extension: `proof.drat` and `base` give
/// `proof.base.drat`.
fn named(path: &str, part: &str) -> String {
    let path = Path::new(path);
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
        return format!("{}.{part}", path.display());
    };
    let name = match name.rsplit_once('.') {
        Some((stem, extension)) if !stem.is_empty() => format!("{stem}.{part}.{extension}"),
        _ => format!("{name}.{part}"),
    };
    path.with_file_name(name).display().to_string()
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
                  (--depth <n> | --induction <k>)
                  [--reset <port> [--reset-polarity <level>] [--reset-cycles <n>]]
                  [--top <module>] [--max-cycles <n>] [--max-diagnostics <n>]
                  [--vcd <file>] [--drat <file>] [--dimacs <file>]
  formal-lec sva --netlist <file> --lib <file> --properties <file>
                  (--depth <n> | --induction <k>)
                  [--reset <port> [--reset-polarity <level>]
                  [--reset-cycles <n>]] [--top <module>] [--max-results <n>]
                  [--max-cycles <n>] [--max-diagnostics <n>] [--vcd <file>]
                  [--drat <file>] [--dimacs <file>]
  formal-lec --help

Commands:
  comb  The combinational checker: every output, and the next state of every
        register, under all inputs and register values.
  seq   The sequential checker: the outputs of every trace from reset. With
        --depth, up to and including cycle <n>: a pass is no proof. With
        --induction, for all time: a pass is a proof with a certificate.
  sva   The property checker: every assert property of the file, under the
        assume properties, on every trace from reset. With --depth, up to and
        including cycle <n>: a pass is no proof. With --induction, for all
        time: a pass is a proof with a certificate.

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
  --depth <n>               (seq, sva) The last cycle of the bounded check.
  --induction <k>           (seq, sva) Prove by k-induction instead of the
                            bounded check, trying k = 1 up to <k>. For seq, an
                            `equivalent` verdict holds for all time; for sva, a
                            `proved` result does. An `unknown` one says how far
                            the base case holds. Not with --depth.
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
  --max-results <n>         (sva) The most entries in each of results, assumptions
                            and never_triggered, in item order. Default {}.
                            Totals and trace selection cover all items.
  --drat <file>             (comb) The DRAT refutation behind an equivalent verdict.
                            (seq, sva --induction) One DRAT file per refutation of
                            the certificate, each named <stem>.<part>.<ext> after it.
  --dimacs <file>           (comb) The formula it refutes, the miter, in DIMACS.
                            (seq, sva --induction) The formulas the refutations
                            refute, named like the DRAT files.
  --vcd <file>              (seq) The witness of a non_equivalent verdict, as a VCD
                            trace of both netlists. (sva) The witness of the first
                            violated assertion, as a VCD trace of the netlist.

Exit codes:
  0  No difference: equivalent, or bounded_equivalent up to the depth; for sva,
     no assertion violated, undecided or vacuous up to the depth, or every
     assertion proved.
  1  non_equivalent, or a violated assertion.
  2  unknown, including an inconclusive induction check, an assertion that
     could not be bound or proved, or contradictory assumptions.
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
