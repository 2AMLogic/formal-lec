//! `formal-lec`, the command-line program of the library. It compares two
//! structural Verilog netlists, or checks SystemVerilog assertions on one,
//! and prints one JSON object with the verdict. The concurrent assertions a
//! netlist holds in its modules take no part in a comparison, and are what
//! `sva` checks when no properties file is given.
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
//! formal-lec sva --netlist counter_rtl.v --lib gate_cells.lib --depth 20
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
//! of the first violated assertion in item order, or for a bounded check
//! with no violation that of the first reached cover. A cover that is
//! reached or not changes no exit code. The items are the concurrent
//! assertions written in the modules of the netlist under its top module,
//! once per instance, followed by those of `--properties` when it is given.
//! A module may hold its own `sequence` and `property` declarations,
//! `default clocking` and `default disable iff`. A comparison reads a
//! netlist with such assertions and items as it reads one
//! without.
//!
//! `--max-conflicts` and `--timeout` limit any command but `sva
//! --induction`: a run that reaches one prints an `unknown` report that says
//! how far it got, and writes no certificate (see `--help`).
//!
//! Each command prints the library report as JSON, followed by the inputs
//! and requested files. Bounded lists indicate when they were cut.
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
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::thread;
use std::time::Duration;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{self, Basis, Constraints as LecConstraints, Held, Netlist};
use formal_lec::limit::{Budget, Limit, Phase, Snapshot};
use formal_lec::seq::induction::{self, Equality, Refutation};
use formal_lec::seq::{self, trace, Limits, Polarity, Report as SequentialReport, Reset};
use formal_lec::sva::{
    self,
    bounded::{self, Antecedent, Assertion, Cover, Limits as PropertyLimits},
    inline, Directive, InlineError,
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
/// The same, for a file that holds covers.
const NO_PROPERTY_TRACE: &str = "only a `violated` assertion or a `reached` cover has a trace";

/// Why a requested file was not written by a run `--timeout` stopped.
const TIMED_OUT: &str = "the time limit stopped the run before the file was written";

/// Why a requested file is reported unwritten when the run has its verdict
/// and [`GRACE`] passes before the file is done.
const UNFINISHED: &str =
    "the time limit passed before the file was finished: it may be missing or incomplete";

/// Why a requested trace was not written by a run `--max-conflicts` stopped
/// while it replayed the witness.
const OUT_OF_CONFLICTS: &str = "the conflict limit stopped the replay of the witness";

/// How long past `--timeout` a run that has its verdict may take to write
/// its files.
const GRACE: Duration = Duration::from_secs(5);

/// The stack of the thread a run with a time limit checks on, no smaller
/// than that of a main thread.
const STACK: usize = 16 << 20;

fn main() -> ExitCode {
    // Read once and kept for the whole run, so that a check on a thread of
    // its own can borrow from them.
    let arguments: &'static [String] = Vec::leak(env::args().skip(1).collect());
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
    match run.and_then(Job::run) {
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

/// The work of a [`Job`].
type Work = dyn FnOnce(&Watch) -> Result<Run, Error> + Send;

/// A check whose options are settled and whose files are not yet read.
struct Job {
    watch: Arc<Watch>,
    timeout: Option<Duration>,
    /// Reads the files, checks and writes the requested outputs.
    work: Box<Work>,
    /// What to print when the time runs out first.
    timed_out: Box<dyn FnOnce(&Watch) -> Run>,
}

impl Job {
    /// Runs the check, on this thread without a time limit. With one, it
    /// runs on a thread of its own: reading, lowering, simulation and proof
    /// checking cannot be interrupted, so the program leaves them behind.
    fn run(self) -> Result<Run, Error> {
        let Self {
            watch,
            timeout,
            work,
            timed_out,
        } = self;
        let Some(timeout) = timeout else {
            return work(&watch);
        };
        let (send, receive) = mpsc::channel();
        let worker = {
            let watch = Arc::clone(&watch);
            thread::Builder::new()
                .stack_size(STACK)
                .spawn(move || send.send(work(&watch)))
                .map_err(|error| Error::read(format!("cannot start the check: {error}")))?
        };
        let result = match receive.recv_timeout(timeout) {
            Err(RecvTimeoutError::Timeout) => {
                if watch.stop() {
                    let run = timed_out(&watch);
                    // Exits with the check still running.
                    let _ = writeln!(io::stdout().lock(), "{}", run.json);
                    std::process::exit(run.code.into());
                }
                // The verdict is in: its files are being written, and
                // one that blocks must not hold the report back.
                match receive.recv_timeout(GRACE) {
                    Err(RecvTimeoutError::Timeout) => {
                        let run = watch.pending().take().expect("a committed run");
                        let _ = writeln!(io::stdout().lock(), "{}", run.json);
                        std::process::exit(run.code.into());
                    }
                    result => result.ok(),
                }
            }
            result => result.ok(),
        };
        match result {
            Some(result) => result,
            None => match worker.join() {
                Err(panic) => std::panic::resume_unwind(panic),
                Ok(_) => unreachable!("a check that returns sends its result"),
            },
        }
    }
}

/// What a check shares with the thread that keeps its time.
struct Watch {
    budget: Budget,
    ending: Mutex<Ending>,
    /// Once committed, what to print if writing the files never ends.
    pending: Mutex<Option<Run>>,
    /// (sva) The items, once the properties are read.
    items: OnceLock<Vec<sva::Item>>,
    /// (sva) The assumptions, once the properties are read.
    assumptions: OnceLock<Vec<Assumption>>,
}

/// Which of the two threads ends the run.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ending {
    Open,
    /// The check has its verdict, and ends the run.
    Committed,
    /// The time ran out first.
    TimedOut,
}

impl Watch {
    fn ending(&self) -> MutexGuard<'_, Ending> {
        self.ending.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn pending(&self) -> MutexGuard<'_, Option<Run>> {
        self.pending.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Replaces what [`Watch::commit`] left, as the files get written.
    fn leave(&self, run: Run) {
        *self.pending() = Some(run);
    }

    /// Called by the check once it has its verdict and before it writes
    /// anything, with the report of a run that has written nothing. Never
    /// returns when the time ran out first.
    fn commit(&self, run: Run) {
        let mut ending = self.ending();
        if *ending == Ending::TimedOut {
            drop(ending);
            loop {
                thread::park();
            }
        }
        self.leave(run);
        *ending = Ending::Committed;
    }

    /// Called when the time runs out. Whether the run is still open, and now
    /// stopped.
    fn stop(&self) -> bool {
        let mut ending = self.ending();
        if *ending == Ending::Open {
            *ending = Ending::TimedOut;
        }
        *ending == Ending::TimedOut
    }
}

/// The options every command takes to limit its work.
fn limits(options: &Options<'_>) -> Result<(Arc<Watch>, Option<Duration>), Error> {
    let conflicts = options
        .get("--max-conflicts")
        .map(|value| Options::whole("--max-conflicts", value))
        .transpose()?
        .map(|conflicts| u64::try_from(conflicts).unwrap_or(u64::MAX));
    let timeout = options
        .get("--timeout")
        .map(|value| {
            value
                .parse::<f64>()
                .ok()
                .and_then(|seconds| Duration::try_from_secs_f64(seconds).ok())
                .ok_or_else(|| {
                    Error::usage(format!(
                        "`--timeout` needs a number of seconds, not `{value}`"
                    ))
                })
        })
        .transpose()?;
    let watch = Watch {
        budget: Budget::new(conflicts),
        ending: Mutex::new(Ending::Open),
        pending: Mutex::new(None),
        items: OnceLock::new(),
        assumptions: OnceLock::new(),
    };
    Ok((Arc::new(watch), timeout))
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

/// The options of one command, each with its value: the flags that may be
/// given once, and those that may be repeated, in the order given.
struct Options<'a> {
    flags: BTreeMap<&'a str, &'a str>,
    repeated: Vec<(&'a str, &'a str)>,
}

impl<'a> Options<'a> {
    /// Reads `--flag value` pairs. An argument that is not a flag of
    /// `command`, a flag without a value and a flag given twice are usage
    /// errors, unless the flag is one of `repeated`, which may be given
    /// again.
    fn parse(
        arguments: &'a [String],
        command: &str,
        taken: &[&str],
        repeated: &[&str],
    ) -> Result<Self, Error> {
        let mut flags = BTreeMap::new();
        let mut again = Vec::new();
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
            if repeated.contains(&flag.as_str()) {
                again.push((flag.as_str(), value.as_str()));
            } else if flags.insert(flag.as_str(), value.as_str()).is_some() {
                return Err(Error::usage(format!("`{flag}` is given twice")));
            }
        }
        Ok(Self {
            flags,
            repeated: again,
        })
    }

    /// The value of `flag`.
    fn get(&self, flag: &str) -> Option<&'a str> {
        self.flags.get(flag).copied()
    }

    /// The values of `flag`, a repeated one, in the order given.
    fn all(&self, flag: &str) -> Vec<&'a str> {
        self.repeated
            .iter()
            .filter(|(given, _)| *given == flag)
            .map(|(_, value)| *value)
            .collect()
    }

    /// The value of `flag`, a `<what>` that `command` needs.
    fn required(&self, flag: &str, what: &str, command: &str) -> Result<&'a str, Error> {
        self.get(flag)
            .ok_or_else(|| Error::usage(format!("`{command}` needs `{flag} <{what}>`")))
    }

    /// The ports to leave out of the comparison, each a `--ignore`.
    fn ignored(&self) -> Vec<&'a str> {
        self.all("--ignore")
    }

    /// The cells and modules to take as black boxes, each a `--blackbox`.
    fn black_boxes(&self) -> Vec<&'a str> {
        self.all("--blackbox")
    }

    /// The inputs to hold, each a `--hold <input>=<value>` or a
    /// `--hold <input>[<bit>]=<value>`.
    fn held(&self) -> Result<Vec<Held<&'a str>>, Error> {
        self.all("--hold")
            .into_iter()
            .map(|hold| {
                let needs = "`--hold` needs `<input>=<value>` or `<input>[<bit>]=<value>`";
                let (input, value) = hold
                    .split_once('=')
                    .ok_or_else(|| Error::usage(format!("{needs}, not `{hold}`")))?;
                let Some(open) = input.rfind('[') else {
                    return Ok(Held {
                        input,
                        bit: None,
                        value,
                    });
                };
                let bit = input[open + 1..].strip_suffix(']').ok_or_else(|| {
                    Error::usage(format!("{needs}, not `{hold}`: `[` has no `]`"))
                })?;
                let bit = bit.parse::<i32>().map_err(|_| {
                    Error::usage(format!(
                        "{needs}, not `{hold}`: a bit is named by its index, an integer"
                    ))
                })?;
                Ok(Held {
                    input: &input[..open],
                    bit: Some(bit),
                    value,
                })
            })
            .collect()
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
fn comb(arguments: &'static [String]) -> Result<Job, Error> {
    const TAKEN: &[&str] = &[
        "--gold",
        "--gate",
        "--gold-lib",
        "--gate-lib",
        "--top",
        "--max-witnesses",
        "--max-diagnostics",
        "--max-registers",
        "--match-registers",
        "--hold",
        "--ignore",
        "--blackbox",
        "--drat",
        "--dimacs",
        "--max-conflicts",
        "--timeout",
    ];
    // The options settle the check before any file is read.
    let options = Options::parse(arguments, "comb", TAKEN, REPEATED)?;
    let compared = Compared::read(&options, "comb")?;
    let defaults = lec::Limits::default();
    let held = options.held()?;
    let ignored = options.ignored();
    let black_boxes = options.black_boxes();
    let match_nets = match options.get("--match-registers") {
        None | Some("net") => true,
        Some("name") => false,
        Some(other) => {
            return Err(Error::usage(format!(
                "`--match-registers` is `net` or `name`, not `{other}`"
            )))
        }
    };
    let limits_of_report = lec::Limits {
        witnesses: options.count("--max-witnesses", defaults.witnesses)?,
        diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
        registers: options.count("--max-registers", defaults.registers)?,
    };
    let (watch, timeout) = limits(&options)?;
    let drat = options.get("--drat");
    let dimacs = options.get("--dimacs");
    let timed_out = move |watch: &Watch| {
        let mut report = match watch.budget.latest() {
            Some(Snapshot::Comb(report)) => report,
            _ => lec::Report::stopped(
                lec::Stopped {
                    hit: Limit::Timeout,
                    phase: Phase::Read,
                    endpoints: 0,
                    decided: 0,
                    differing: 0,
                },
                LecConstraints::default(),
            ),
        };
        if let lec::Report::Unknown {
            limit: Some(limit), ..
        } = &mut report
        {
            limit.hit = Limit::Timeout;
        }
        Run::new(
            &Comb {
                report: &report,
                compared,
                certificate: None,
                files: Files {
                    drat: drat.map(|path| File::missing(path, TIMED_OUT)),
                    dimacs: dimacs.map(|path| File::missing(path, TIMED_OUT)),
                    vcd: None,
                },
            },
            UNKNOWN,
            false,
        )
    };
    let work = move |watch: &Watch| {
        let settings = lec::Options {
            limits: limits_of_report,
            match_nets,
            held: &held,
            ignored: &ignored,
            black_boxes: &black_boxes,
            budget: Some(&watch.budget),
            ..lec::Options::default()
        };
        compare_netlists(watch, compared, &settings, drat, dimacs)
    };
    Ok(Job {
        watch,
        timeout,
        work: Box::new(work),
        timed_out: Box::new(timed_out),
    })
}

/// The work of `comb`.
fn compare_netlists(
    watch: &Watch,
    compared: Compared<'_>,
    settings: &lec::Options<'_>,
    drat: Option<&str>,
    dimacs: Option<&str>,
) -> Result<Run, Error> {
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    let (report, proof) = match lec::certify(&gold, &gate, settings) {
        Ok(proof) => (
            lec::Report::Equivalent {
                endpoints: proof.endpoints(),
                registers: Box::new(proof.registers().clone()),
                constraints: proof.constraints().clone(),
            },
            Some(proof),
        ),
        Err(report) => (report, None),
    };
    let verdict = match &report {
        lec::Report::NonEquivalent { .. } => DIFFERENT,
        lec::Report::Unknown { .. } => UNKNOWN,
        lec::Report::Equivalent { .. } => NO_DIFFERENCE,
    };
    let render = |drat: &Option<(File<'_>, bool)>, dimacs: &Option<(File<'_>, bool)>| {
        Run::new(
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
                    drat: drat.as_ref().map(|(file, _)| file.clone()),
                    dimacs: dimacs.as_ref().map(|(file, _)| file.clone()),
                    vcd: None,
                },
            },
            verdict,
            failed(&[drat, dimacs]),
        )
    };
    let mut drat_file = drat.map(unfinished);
    let mut dimacs_file = dimacs.map(unfinished);
    watch.commit(render(&drat_file, &dimacs_file));
    drat_file = drat.map(|path| {
        save(
            path,
            proof.as_ref().map(lec::Certificate::drat),
            NO_CERTIFICATE,
        )
    });
    watch.leave(render(&drat_file, &dimacs_file));
    dimacs_file = dimacs.map(|path| {
        save(
            path,
            proof.as_ref().map(lec::Certificate::dimacs),
            NO_CERTIFICATE,
        )
    });
    Ok(render(&drat_file, &dimacs_file))
}

/// The sequential comparison: the bounded check without `--induction`, and
/// the proof by induction with it.
fn sequence(arguments: &'static [String]) -> Result<Job, Error> {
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
        "--hold",
        "--ignore",
        "--blackbox",
        "--vcd",
        "--drat",
        "--dimacs",
        "--max-conflicts",
        "--timeout",
    ];
    // The options settle the check before any file is read.
    let options = Options::parse(arguments, "seq", TAKEN, REPEATED)?;
    let mode = mode(&options)?;
    let held = options.held()?;
    let compared = Compared::read(&options, "seq")?;
    let constraints = Constraints {
        held,
        ignored: options.ignored(),
        black_boxes: options.black_boxes(),
    };
    match mode {
        None => bounded(options, compared, constraints),
        Some(max_k) => induction(options, compared, constraints, max_k),
    }
}

/// The options of `comb` and `seq` that may be given more than once.
const REPEATED: &[&str] = &["--hold", "--ignore", "--blackbox"];

/// The holds, ignores and black boxes of a `seq` run, read once for its
/// check and for the trace of its witness.
struct Constraints<'a> {
    held: Vec<Held<&'a str>>,
    ignored: Vec<&'a str>,
    black_boxes: Vec<&'a str>,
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
fn bounded(
    options: Options<'static>,
    compared: Compared<'static>,
    constraints: Constraints<'static>,
) -> Result<Job, Error> {
    let defaults = Limits::default();
    let depth = options.number("--depth", "n", "seq")?;
    let bounds = Limits {
        cycles: options.count("--max-cycles", defaults.cycles)?,
        diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
    };
    let reset = reset(&options)?;
    let (watch, timeout) = limits(&options)?;
    let path = options.get("--vcd");
    let timed_out = move |watch: &Watch| {
        let mut report = match watch.budget.latest() {
            Some(Snapshot::Seq(report)) => report,
            _ => SequentialReport::stopped(
                seq::Stopped {
                    hit: Limit::Timeout,
                    phase: Phase::Read,
                    depth,
                    equivalent_through: None,
                },
                LecConstraints::default(),
            ),
        };
        if let SequentialReport::Unknown {
            limit: Some(limit), ..
        } = &mut report
        {
            limit.hit = Limit::Timeout;
        }
        Run::new(
            &Seq {
                report: &report,
                compared,
                files: Files {
                    drat: None,
                    dimacs: None,
                    vcd: path.map(|path| File::missing(path, TIMED_OUT)),
                },
            },
            UNKNOWN,
            false,
        )
    };
    let work = move |watch: &Watch| {
        let settings = seq::Options {
            depth,
            limits: bounds,
            reset,
            held: &constraints.held,
            ignored: &constraints.ignored,
            black_boxes: &constraints.black_boxes,
            budget: Some(&watch.budget),
        };
        check_bounded(watch, compared, settings, path)
    };
    Ok(Job {
        watch,
        timeout,
        work: Box::new(work),
        timed_out: Box::new(timed_out),
    })
}

/// The work of `seq --depth`.
fn check_bounded(
    watch: &Watch,
    compared: Compared<'_>,
    settings: seq::Options<'_>,
    path: Option<&str>,
) -> Result<Run, Error> {
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    // A trace needs every cycle up to the one that differs, so with `--vcd`
    // the search keeps them all, and the printed witness is cut afterwards.
    // A second search would have to be paid for.
    let listed = settings.limits.cycles;
    let mut searched = settings;
    if path.is_some() {
        searched.limits.cycles = usize::MAX;
    }
    let report = seq::check(&gold, &gate, &searched);
    let mut printed = report.clone();
    if let SequentialReport::NonEquivalent {
        cycles, truncated, ..
    } = &mut printed
    {
        *truncated |= cycles.len() > listed;
        cycles.truncate(listed);
    }
    let verdict = match &report {
        SequentialReport::BoundedEquivalent { .. } => NO_DIFFERENCE,
        SequentialReport::NonEquivalent { .. } => DIFFERENT,
        SequentialReport::Unknown { .. } => UNKNOWN,
    };
    let render = |vcd: &Option<(File<'_>, bool)>| {
        Run::new(
            &Seq {
                report: &printed,
                compared,
                files: Files {
                    drat: None,
                    dimacs: None,
                    vcd: vcd.as_ref().map(|(file, _)| file.clone()),
                },
            },
            verdict,
            failed(&[vcd]),
        )
    };
    watch.commit(render(&path.map(unfinished)));
    let vcd = path.map(|path| {
        if !matches!(report, SequentialReport::NonEquivalent { .. }) {
            return (File::missing(path, NO_TRACE), false);
        }
        match trace::vcd(&gold, &gate, &searched, &report) {
            Ok(text) => save(path, Some(text), NO_TRACE),
            Err(trace::Error::Stopped) => (File::missing(path, OUT_OF_CONFLICTS), false),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });
    Ok(render(&vcd))
}

/// The proof by `k`-induction, `formal_lec::seq::induction::check`, with
/// `k` up to the value of `--induction`.
fn induction(
    options: Options<'static>,
    compared: Compared<'static>,
    constraints: Constraints<'static>,
    max_k: usize,
) -> Result<Job, Error> {
    let defaults = induction::Limits::default();
    let reset = reset(&options)?;
    let bounds = induction::Limits {
        cycles: options.count("--max-cycles", defaults.cycles)?,
        equalities: defaults.equalities,
        unproved: defaults.unproved,
        candidates: defaults.candidates,
        diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
    };
    let (watch, timeout) = limits(&options)?;
    let paths = Outputs {
        drat: options.get("--drat"),
        dimacs: options.get("--dimacs"),
        vcd: options.get("--vcd"),
    };
    // A report of no work done, for the time that runs out while reading.
    let unread = induction::Report::Unknown {
        k: 0,
        base_cycles: 0,
        unproved: Vec::new(),
        unproved_truncated: true,
        candidates_cut: false,
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        constraints: LecConstraints::default(),
        limit: Some(induction::Stopped {
            hit: Limit::Timeout,
            phase: Phase::Read,
        }),
    };
    let timed_out = move |watch: &Watch| {
        let mut report = match watch.budget.latest() {
            Some(Snapshot::Induction(report)) => report,
            _ => unread,
        };
        if let induction::Report::Unknown {
            limit: Some(limit), ..
        } = &mut report
        {
            limit.hit = Limit::Timeout;
        }
        Run::new(
            &Induction {
                report: &report,
                compared,
                certificate: None,
                files: Files {
                    drat: paths.drat.map(|path| File::missing(path, TIMED_OUT)),
                    dimacs: paths.dimacs.map(|path| File::missing(path, TIMED_OUT)),
                    vcd: paths.vcd.map(|path| File::missing(path, TIMED_OUT)),
                },
            },
            UNKNOWN,
            false,
        )
    };
    let work = move |watch: &Watch| {
        let settings = induction::Options {
            reset,
            max_k,
            limits: bounds,
            held: &constraints.held,
            ignored: &constraints.ignored,
            black_boxes: &constraints.black_boxes,
            budget: Some(&watch.budget),
            ..induction::Options::default()
        };
        prove(watch, compared, &settings, paths)
    };
    Ok(Job {
        watch,
        timeout,
        work: Box::new(work),
        timed_out: Box::new(timed_out),
    })
}

/// The files `seq --induction` can be asked for.
#[derive(Clone, Copy)]
struct Outputs<'a> {
    drat: Option<&'a str>,
    dimacs: Option<&'a str>,
    vcd: Option<&'a str>,
}

/// The work of `seq --induction`.
fn prove(
    watch: &Watch,
    compared: Compared<'_>,
    settings: &induction::Options<'_>,
    paths: Outputs<'_>,
) -> Result<Run, Error> {
    let sides = Sides::read(&compared)?;
    let (gold, gate) = sides.netlists(compared.top);
    // As in the bounded check, a trace needs the whole witness, which the
    // one search keeps.
    let listed = settings.limits.cycles;
    let mut searched = *settings;
    if paths.vcd.is_some() {
        searched.limits.cycles = usize::MAX;
    }
    let report = induction::check(&gold, &gate, &searched);
    let mut printed = report.clone();
    if let induction::Report::NonEquivalent(witness) = &mut printed {
        witness.truncated |= witness.cycles.len() > listed;
        witness.cycles.truncate(listed);
    }
    let proof = match &report {
        induction::Report::Equivalent { certificate, .. } => Some(certificate),
        _ => None,
    };
    let verdict = match &report {
        induction::Report::Equivalent { .. } => NO_DIFFERENCE,
        induction::Report::NonEquivalent(_) => DIFFERENT,
        induction::Report::Unknown { .. } => UNKNOWN,
    };
    let render = |drat: &Option<(File<'_>, bool)>,
                  dimacs: &Option<(File<'_>, bool)>,
                  vcd: &Option<(File<'_>, bool)>| {
        Run::new(
            &Induction {
                report: &printed,
                compared,
                certificate: proof
                    .map(|proof| InductionCertificate::new(proof, settings.limits.equalities)),
                files: Files {
                    drat: drat.as_ref().map(|(file, _)| file.clone()),
                    dimacs: dimacs.as_ref().map(|(file, _)| file.clone()),
                    vcd: vcd.as_ref().map(|(file, _)| file.clone()),
                },
            },
            verdict,
            failed(&[drat, dimacs, vcd]),
        )
    };
    let mut drat = paths.drat.map(unfinished);
    let mut dimacs = paths.dimacs.map(unfinished);
    let vcd = paths.vcd.map(unfinished);
    watch.commit(render(&drat, &dimacs, &vcd));
    // Both families are named before either is written: a file that two
    // parts name would hold only the second.
    let parts = proof.map(refutations).unwrap_or_default();
    let listed = proof.map_or(0, |proof| {
        2 + 2 * settings.limits.equalities.min(proof.equalities().len())
    });
    let mut destinations = Destinations::reserve(
        &parts,
        [paths.drat, paths.dimacs].into_iter().flatten(),
        None,
    );
    let mut save_family = |path: Option<_>, text| {
        path.map(|path| match &destinations.clash {
            Some(why) => (File::missing(path, why.as_str()), true),
            None => save_certificate(
                &mut destinations,
                &parts,
                path,
                text,
                listed,
                NO_CERTIFICATE,
            ),
        })
    };
    drat = save_family(paths.drat, Text::Drat);
    watch.leave(render(&drat, &dimacs, &vcd));
    dimacs = save_family(paths.dimacs, Text::Dimacs);
    watch.leave(render(&drat, &dimacs, &vcd));
    let vcd = paths.vcd.map(|path| {
        let induction::Report::NonEquivalent(witness) = &report else {
            return (File::missing(path, NO_TRACE), false);
        };
        match witness_trace(&gold, &gate, &searched, witness) {
            Ok(text) => save(path, Some(text), NO_TRACE),
            Err(trace::Error::Stopped) => (File::missing(path, OUT_OF_CONFLICTS), false),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });
    Ok(render(&drat, &dimacs, &vcd))
}

/// The VCD trace of the witness of a difference that the induction run
/// found, whole. The trace is that of the bounded check on the same reset,
/// up to the cycle that differs.
fn witness_trace(
    gold: &Netlist<'_>,
    gate: &Netlist<'_>,
    settings: &induction::Options<'_>,
    witness: &induction::Witness,
) -> Result<String, trace::Error> {
    let bounded = seq::Options {
        depth: witness.cycle,
        limits: Limits {
            cycles: settings.limits.cycles,
            diagnostics: settings.limits.diagnostics,
        },
        reset: settings.reset,
        held: settings.held,
        ignored: settings.ignored,
        black_boxes: settings.black_boxes,
        budget: settings.budget,
    };
    trace::vcd(gold, gate, &bounded, &witness.report())
}

/// The bounded property check, `formal_lec::sva::bounded::check`.
fn assertions(arguments: &'static [String]) -> Result<Job, Error> {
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
        "--max-conflicts",
        "--timeout",
    ];
    let options = Options::parse(arguments, "sva", TAKEN, &[])?;
    let checked = Checked::read(&options)?;
    // The options settle the check before any file is read.
    let mode = property_mode(&options)?;
    let defaults = PropertyLimits::default();
    let max_results = options.count("--max-results", bounded::Options::default().max_results)?;
    let bounds = PropertyLimits {
        cycles: options.count("--max-cycles", defaults.cycles)?,
        registers: defaults.registers,
        diagnostics: options.count("--max-diagnostics", defaults.diagnostics)?,
    };
    let reset = reset(&options)?;
    let (watch, timeout) = limits(&options)?;
    let path = options.get("--vcd");
    let depth = match mode {
        PropertyMode::Bounded(depth) => depth,
        PropertyMode::Induction(max_k) => {
            let settings = sva::induction::Options {
                reset,
                max_k,
                distinct: true,
                max_results,
                limits: bounds,
                open_range_steps: bounded::MAX_OPEN_RANGE_STEPS,
            };
            let work =
                move |_: &Watch| proved_assertions(&options, &checked, settings, max_results);
            return Ok(Job {
                watch,
                timeout: None,
                work: Box::new(work),
                timed_out: Box::new(|_| unreachable!("induction takes no time limit")),
            });
        }
    };
    let timed_out = move |watch: &Watch| {
        let (mut report, vacuity) = match watch.budget.latest() {
            Some(Snapshot::Sva(report, vacuity)) => (report, vacuity),
            _ => (
                bounded::Report::Unknown {
                    total: 0,
                    truncated: false,
                    diagnostics: Vec::new(),
                    limit: Some(bounded::Stopped {
                        hit: Limit::Timeout,
                        checked_through: None,
                    }),
                },
                bounded::Vacuity::default(),
            ),
        };
        stopped_by_timeout(&mut report);
        // A violation found before the time ran out stands.
        let code = match report {
            bounded::Report::Checked { violated: 1.., .. } => DIFFERENT,
            _ => UNKNOWN,
        };
        let assumptions = watch.assumptions.get().map_or(&[][..], Vec::as_slice);
        let files = Files {
            drat: None,
            dimacs: None,
            vcd: path.map(|path| File::missing(path, TIMED_OUT)),
        };
        let items = watch.items.get().map_or(&[][..], Vec::as_slice);
        Run::new(
            &Sva::new(
                &report,
                depth,
                assumptions,
                max_results,
                &vacuity,
                items,
                checked,
                None,
                files,
            ),
            code,
            false,
        )
    };
    let work = move |watch: &Watch| {
        let settings = bounded::Options {
            depth,
            max_results,
            limits: bounds,
            reset,
            budget: Some(&watch.budget),
            open_range_steps: bounded::MAX_OPEN_RANGE_STEPS,
        };
        check_properties(watch, checked, &settings, path)
    };
    Ok(Job {
        watch,
        timeout,
        work: Box::new(work),
        timed_out: Box::new(timed_out),
    })
}

/// Names the time limit in every part of `report` that a limit stopped.
fn stopped_by_timeout(report: &mut bounded::Report) {
    let timeout = |limit: &mut Option<bounded::Stopped>| {
        if let Some(limit) = limit {
            limit.hit = Limit::Timeout;
        }
    };
    match report {
        bounded::Report::Unknown { limit, .. } => timeout(limit),
        bounded::Report::Checked {
            results,
            covers,
            limit,
            ..
        } => {
            timeout(limit);
            for result in results {
                if let Assertion::Unknown { limit, .. } = result {
                    timeout(limit);
                }
            }
            for result in covers.iter_mut().flat_map(|covers| &mut covers.results) {
                if let Cover::Unknown { limit, .. } = result {
                    timeout(limit);
                }
            }
        }
        bounded::Report::ContradictoryAssumptions { .. } => {}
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
        (None, Some(limit)) => {
            for flag in ["--max-conflicts", "--timeout"] {
                if options.get(flag).is_some() {
                    return Err(Error::usage(format!(
                        "`sva --induction` takes no run limit: `{flag}` needs `--depth <n>`"
                    )));
                }
            }
            Ok(PropertyMode::Induction(Options::whole(
                "--induction",
                limit,
            )?))
        }
    }
}

/// The netlist, the library and the properties of `sva`.
fn property_inputs(checked: &Checked<'_>) -> Result<(Design, Library, Vec<sva::Item>), Error> {
    let design = parsed(checked.netlist, Design::parse)?;
    let library = parsed(checked.library, Library::parse)?;
    // The items of the properties file, when one is given, come after those
    // of the modules of the netlist.
    let file = match checked.properties {
        Some(path) => text(path).and_then(|text| {
            sva::parse_file(&text).map_err(|error| {
                Error::read(format!("cannot read `{path}`: {error}")).at_line(error.line)
            })
        })?,
        None => sva::PropertiesFile {
            items: Vec::new(),
            declared: Default::default(),
        },
    };
    if file.items.is_empty()
        && !design
            .modules()
            .iter()
            .any(|module| !module.assertions().is_empty())
    {
        return Err(Error::read(no_property(checked)));
    }
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: checked.top,
    };
    let items = match inline::read_file(&netlist, &file) {
        Ok(items) if items.is_empty() => {
            return Err(Error::read(format!(
                "no module under the top module of `{}` holds a property",
                checked.netlist
            )))
        }
        Ok(items) => items,
        // The check reports why the hierarchy cannot be expanded, with its
        // diagnostics, as it does for a design without inline properties.
        Err(InlineError::Hierarchy(_)) => file.items,
        Err(failure @ InlineError::Assertion { .. }) => {
            let InlineError::Assertion { error, .. } = &failure else {
                unreachable!("matched above")
            };
            return Err(
                Error::read(format!("cannot read `{}`: {failure}", checked.netlist))
                    .at_line(error.line),
            );
        }
        Err(error) => {
            return Err(Error::read(format!(
                "cannot read `{}`: {error}",
                checked.netlist
            )))
        }
    };
    Ok((design, library, items))
}

/// The assumptions of the property file, as it was read.
fn assumptions_of(items: &[sva::Item]) -> Vec<Assumption> {
    items
        .iter()
        .enumerate()
        .filter(|(_, item)| item.directive == Directive::Assume)
        .map(|(property, item)| Assumption {
            property,
            line: item.line,
            label: item.label.clone(),
            property_name: item.property_name.clone(),
            instance: item.inline.as_ref().map(|inline| inline.instance.clone()),
            source: item.to_string(),
        })
        .collect()
}

/// The work of `sva --depth`.
fn check_properties(
    watch: &Watch,
    checked: Checked<'_>,
    settings: &bounded::Options<'_>,
    path: Option<&str>,
) -> Result<Run, Error> {
    let (design, library, items) = property_inputs(&checked)?;
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: checked.top,
    };
    let items = watch.items.get_or_init(|| items);
    let assumptions = watch.assumptions.get_or_init(|| assumptions_of(items));
    let summary = bounded::check_with_summary(&netlist, items, settings, path.is_some());
    let code = match summary.outcome() {
        bounded::Outcome::Violated => DIFFERENT,
        bounded::Outcome::Undecided => UNKNOWN,
        bounded::Outcome::Vacuous => VACUOUS,
        bounded::Outcome::BoundedPass => NO_DIFFERENCE,
    };
    let render = |vcd: &Option<(File<'_>, bool)>, trace: Option<Traced<'_>>| {
        let files = Files {
            drat: None,
            dimacs: None,
            vcd: vcd.as_ref().map(|(file, _)| file.clone()),
        };
        Run::new(
            &Sva::new(
                &summary.report,
                settings.depth,
                assumptions,
                settings.max_results,
                &summary.vacuity,
                items,
                checked,
                trace,
                files,
            ),
            code,
            failed(&[vcd]),
        )
    };
    watch.commit(render(&path.map(unfinished), None));

    let no_trace = if items.iter().any(|item| item.directive == Directive::Cover) {
        NO_PROPERTY_TRACE
    } else {
        NO_ASSERTION_TRACE
    };
    let mut trace = None;
    let vcd = path.map(|path| {
        let text = if let Some(
            witness @ Assertion::Violated {
                cycle,
                property,
                label,
                property_name,
                start,
                ..
            },
        ) = &summary.first_violation
        {
            trace = Some(Traced {
                directive: None,
                property: *property,
                label: label.as_deref(),
                property_name: property_name.as_deref(),
                cycle: *cycle,
                start: *start,
            });
            bounded::trace::vcd(&netlist, items, settings, witness)
        } else if let Some(
            witness @ Cover::Reached {
                cycle,
                property,
                label,
                property_name,
                start,
                ..
            },
        ) = &summary.first_reached
        {
            trace = Some(Traced {
                directive: Some("cover"),
                property: *property,
                label: label.as_deref(),
                property_name: property_name.as_deref(),
                cycle: *cycle,
                start: *start,
            });
            bounded::trace::cover_vcd(&netlist, items, settings, witness)
        } else {
            return (File::missing(path, no_trace), false);
        };
        match text {
            Ok(text) => save(path, Some(text), no_trace),
            Err(bounded::trace::Error::Stopped) => (File::missing(path, OUT_OF_CONFLICTS), false),
            Err(error) => (
                File::missing(path, format!("the witness has no trace: {error}")),
                true,
            ),
        }
    });

    Ok(render(&vcd, trace))
}

/// The proof of the properties by `k`-induction,
/// `formal_lec::sva::induction::check`, with `k` up to the value of
/// `--induction`.
fn proved_assertions<'a>(
    options: &Options<'a>,
    checked: &Checked<'a>,
    settings: sva::induction::Options<'a>,
    max_results: usize,
) -> Result<Run, Error> {
    let (design, library, items) = property_inputs(checked)?;
    let (items, netlist) = (
        items.as_slice(),
        &Netlist {
            design: &design,
            library: &library,
            top: checked.top,
        },
    );
    let mut listed_assumptions = assumptions_of(items);
    let total = listed_assumptions.len();
    listed_assumptions.truncate(max_results);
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
    let families = ["--drat", "--dimacs"]
        .into_iter()
        .filter_map(|flag| options.get(flag));
    let mut destinations = Destinations::reserve(&parts, families, trace_path);
    let mut save_family = |flag, text| {
        options.get(flag).map(|path| match &destinations.clash {
            Some(why) => (File::missing(path, why.as_str()), true),
            None => save_certificate(
                &mut destinations,
                &parts,
                path,
                text,
                2 * listed_proofs,
                NO_CERTIFICATE,
            ),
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
            property_name,
            inline,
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
            directive: None,
            property: *property,
            label: label.as_deref(),
            property_name: property_name.as_deref(),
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
            property_name: property_name.clone(),
            inline: inline.clone(),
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
            budget: None,
            open_range_steps: settings.open_range_steps,
        };
        match bounded::trace::vcd(netlist, items, &bounded, &witness) {
            Ok(text) => destinations.save(path, &text),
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
        sva::induction::Report::Checked {
            unknown: 0,
            unsupported: None,
            ..
        } => NO_DIFFERENCE,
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
            checked: *checked,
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
#[derive(Clone, Copy, Serialize)]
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

/// The entry of a requested file that is not yet written, which is an error
/// of a run that ends before it is.
fn unfinished(path: &str) -> (File<'_>, bool) {
    (File::missing(path, UNFINISHED), true)
}

/// A requested output file: whether it was written, and why not. A file
/// that stands for several, the certificate of `seq --induction`, lists
/// them under `parts`, which is cut at a limit when `truncated` is set;
/// `total` counts every one of them, listed or not.
#[derive(Clone, Serialize)]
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
#[derive(Clone, Serialize)]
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

/// Why neither source holds a property: the properties file, when one is
/// given, and the modules of the netlist.
fn no_property(checked: &Checked<'_>) -> String {
    match checked.properties {
        Some(path) => format!(
            "`{path}` holds no property, and no module of `{}` holds one",
            checked.netlist
        ),
        None => format!(
            "`sva` needs a property: no module of `{}` holds one, and no `--properties <file>` \
             was given",
            checked.netlist
        ),
    }
}

/// What was checked: the netlist, its library, the properties file when one
/// is given, and the top module when it is named.
#[derive(Clone, Copy, Serialize)]
struct Checked<'a> {
    netlist: &'a str,
    library: &'a str,
    /// `None`, and `null` in the JSON, when the properties are those of the
    /// netlist alone.
    properties: Option<&'a str>,
    top: Option<&'a str>,
}

impl<'a> Checked<'a> {
    /// The two files of `sva`, the properties file when it is given, and
    /// the top module when it is named.
    fn read(options: &Options<'a>) -> Result<Self, Error> {
        Ok(Self {
            netlist: options.required("--netlist", "file", "sva")?,
            library: options.required("--lib", "file", "sva")?,
            properties: options.get("--properties"),
            top: options.get("--top"),
        })
    }
}

/// An `assume` item, as it was read.
#[derive(Serialize)]
struct Assumption {
    /// The index of the item among the items of the check.
    property: usize,
    /// The one-based line the item starts on, in the netlist for an inline
    /// item.
    line: usize,
    label: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    property_name: Option<String>,
    /// The path of the instance whose module holds an inline item, empty in
    /// the top module; left out for an item of a properties file.
    #[serde(skip_serializing_if = "Option::is_none")]
    instance: Option<String>,
    source: String,
}

/// An assertion that holds up to the depth without its antecedent ever
/// matching, or with every attempt of it disabled.
#[derive(Serialize)]
struct NeverTriggered<'a> {
    /// The index of the item in the property file.
    property: usize,
    label: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    property_name: Option<&'a str>,
    antecedent: Antecedent,
}

/// The violated assertion or reached cover a trace is of.
#[derive(Serialize)]
struct Traced<'a> {
    /// `cover` for a cover, and left out for an assertion.
    #[serde(skip_serializing_if = "Option::is_none")]
    directive: Option<&'static str>,
    /// The index of the item in the property file.
    property: usize,
    label: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    property_name: Option<&'a str>,
    /// The cycle in which the attempt fails, or succeeds for a cover.
    cycle: usize,
    /// The cycle that attempt starts at.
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
    assumptions: &'a [Assumption],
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

impl<'a> Sva<'a> {
    /// The JSON of a check, its lists cut at `max_results`.
    #[allow(clippy::too_many_arguments)]
    fn new(
        report: &'a bounded::Report,
        depth: usize,
        assumptions: &'a [Assumption],
        max_results: usize,
        vacuity: &bounded::Vacuity,
        items: &'a [sva::Item],
        checked: Checked<'a>,
        trace: Option<Traced<'a>>,
        files: Files<'a>,
    ) -> Self {
        let listed = &assumptions[..max_results.min(assumptions.len())];
        let never_triggered: Vec<_> = vacuity
            .passes
            .iter()
            .map(|&(property, antecedent)| NeverTriggered {
                property,
                label: items[property].label.as_deref(),
                property_name: items[property].property_name.as_deref(),
                antecedent,
            })
            .collect();
        Self {
            report,
            depth,
            assumptions_total: assumptions.len(),
            assumptions_truncated: assumptions.len() > listed.len(),
            assumptions: listed,
            never_triggered_total: vacuity.total,
            never_triggered_truncated: vacuity.total > never_triggered.len(),
            never_triggered,
            checked,
            trace,
            files,
        }
    }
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
    assumptions: Vec<Assumption>,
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

/// The output files of one run that must not overwrite each other.
struct Destinations {
    /// The files created here, under their resolved names, each with its
    /// handle when the name could not be opened for writing again: a new
    /// file is read-only under a umask that removes the owner's write bit.
    created: BTreeMap<PathBuf, Option<fs::File>>,
    /// Why one of the destinations cannot be written beside the others.
    clash: Option<String>,
    /// Targets that cannot safely be opened, independent of other outputs.
    failures: BTreeMap<String, io::Error>,
}

impl Destinations {
    /// Checks the files of `parts` after each of `families`, and `trace`.
    /// With a clash nothing is written, and the files created here are
    /// removed. Without one they stay, so that writing a new file needs no
    /// permission to remove one.
    fn reserve<'p>(
        parts: &[(String, &Refutation)],
        families: impl Iterator<Item = &'p str>,
        trace: Option<&str>,
    ) -> Self {
        let targets = families
            .flat_map(|path| parts.iter().map(move |(part, _)| named(path, part)))
            .chain(trace.map(str::to_owned));
        let mut created = BTreeMap::new();
        let mut failures = BTreeMap::new();
        let clash = repeated(targets, &mut created, &mut failures);
        if clash.is_some() {
            for path in std::mem::take(&mut created).into_keys() {
                // The run fails for the clash whether or not this succeeds;
                // at worst an empty file stays.
                let _ = fs::remove_file(path);
            }
        }
        Self {
            created,
            clash,
            failures,
        }
    }

    /// Writes `content` to `path`, through the handle kept for it if any.
    fn write(&mut self, path: &str, content: &str) -> io::Result<()> {
        if let Some(error) = self.failures.remove(path) {
            return Err(error);
        }
        let kept = self
            .created
            .get_mut(&resolved_name(Path::new(path)))
            .and_then(Option::take);
        match kept {
            Some(mut file) => file.write_all(content.as_bytes()),
            None => fs::write(path, content),
        }
    }

    /// The outcome for one file that holds `content`.
    fn save<'a>(&mut self, path: &'a str, content: &str) -> (File<'a>, bool) {
        match self.write(path, content) {
            Ok(()) => (File::written(path), false),
            Err(error) => (
                File::missing(path, format!("cannot write it: {error}")),
                true,
            ),
        }
    }

    /// Remove the file created for `path` when it gets no content after all.
    /// One that existed before is left as it is.
    fn discard(&mut self, path: &str) {
        let name = resolved_name(Path::new(path));
        if self.created.remove(&name).is_some() {
            let _ = fs::remove_file(name);
        }
    }
}

/// Find a collision among writable targets. Record individual identity
/// failures separately and reserve new files in `created`.
fn repeated(
    targets: impl Iterator<Item = String>,
    created: &mut BTreeMap<PathBuf, Option<fs::File>>,
    failures: &mut BTreeMap<String, io::Error>,
) -> Option<String> {
    let mut seen = HashSet::new();
    for target in targets {
        let name = resolved_name(Path::new(&target));
        // A failure creates nothing: either the file exists, or the write of
        // it will fail too and say why.
        if let Ok(file) = fs::File::create_new(&name) {
            // Keep the handle only when it is needed, so that a long family
            // of files does not hold one descriptor each.
            let reopens = fs::OpenOptions::new().write(true).open(&name).is_ok();
            created.insert(name, (!reopens).then_some(file));
        }
        let key = match identity(Path::new(&target)) {
            Ok(key) => key,
            Err(error) => {
                // Never open an unidentified target. Continue checking the
                // other destinations for aliases before writing any of them.
                failures.insert(target, error);
                continue;
            }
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
    // A path such as `name/` or `name/.` asks for a directory. Rebuilding it
    // from its name would ask for a file instead, so it stays as written.
    let names_entry = path.file_name().is_some_and(|name| {
        let written = path.as_os_str().as_encoded_bytes();
        written.ends_with(name.as_encoded_bytes())
    });
    if !names_entry {
        return path;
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
    destinations: &mut Destinations,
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
        let written = match destinations.write(&target, &content) {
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
                  [--hold <input>[<bit>]=<value>]... [--ignore <port>]...
                  [--blackbox <cell_or_module>]...
                  [--top <module>] [--max-witnesses <n>] [--max-diagnostics <n>]
                  [--max-registers <n>] [--match-registers net|name]
                  [--drat <file>] [--dimacs <file>]
                  [--max-conflicts <n>] [--timeout <seconds>]
  formal-lec seq --gold <file> --gate <file> --gold-lib <file> --gate-lib <file>
                  (--depth <n> | --induction <k>)
                  [--reset <port> [--reset-polarity <level>] [--reset-cycles <n>]]
                  [--hold <input>[<bit>]=<value>]... [--ignore <port>]...
                  [--blackbox <cell_or_module>]...
                  [--top <module>] [--max-cycles <n>] [--max-diagnostics <n>]
                  [--vcd <file>] [--drat <file>] [--dimacs <file>]
                  [--max-conflicts <n>] [--timeout <seconds>]
  formal-lec sva --netlist <file> --lib <file> [--properties <file>]
                  (--depth <n> | --induction <k>)
                  [--reset <port> [--reset-polarity <level>]
                  [--reset-cycles <n>]] [--top <module>] [--max-results <n>]
                  [--max-cycles <n>] [--max-diagnostics <n>] [--vcd <file>]
                  [--drat <file>] [--dimacs <file>]
                  [--max-conflicts <n>] [--timeout <seconds>]
  formal-lec --help

Commands:
  comb  The combinational checker: every output, and the next state of every
        register, under all inputs and register values.
  seq   The sequential checker: the outputs of every trace from reset. With
        --depth, up to and including cycle <n>: a pass is no proof. With
        --induction, for all time: a pass is a proof with a certificate.
  sva   The property checker: every assert property written in the modules
        of the netlist under the top module, once per instance, then every
        one of the properties file, under the assume properties, on every
        trace from reset. With --depth, up to and including cycle <n>, with a
        search for every cover property: a pass is no proof, and a cover that
        is not reached may be reached later. With --induction, for all time:
        a pass is a proof with a certificate. It takes no cover property and
        no --max-conflicts or --timeout.

Options:
  --gold <file>             The reference netlist, structural Verilog.
  --gate <file>             The netlist under test, structural Verilog.
  --gold-lib <file>         The Liberty library of the cells the gold netlist
                            instantiates.
  --gate-lib <file>         The Liberty library of the cells the gate netlist
                            instantiates.
  --netlist <file>          (sva) The netlist to check, structural Verilog. Its
                            modules may hold `assert property`, `assume property`
                            and `cover property` statements: `sva` checks them,
                            once per instance of their module under the top
                            module, and `comb` and `seq` skip them. A statement
                            outside the accepted subset is a read error of `sva`
                            alone, at its line. A module may also hold
                            `sequence` and `property` declarations, `default
                            clocking` and `default disable iff`, its own only.
  --lib <file>              (sva) The Liberty library of its cells.
  --properties <file>       (sva) A file of assert, assume and cover properties,
                            one per statement, with the sequence and property
                            declarations they use and the file's own
                            defaults, checked after those of the
                            netlist. Optional when the netlist holds one; with
                            neither source holding a property, the command
                            errors. A label of the file that the top module uses
                            too is an error.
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
  --hold <input>=<value>    (comb, seq) Hold an input at a constant for the whole
                            comparison: `scan_en=1'b0` the port, `d[2]=1'b1` one
                            bit by its declared index. The value is a sized binary
                            constant as wide as the port or the bit. Repeatable. A
                            netlist after scan insertion equals the one it came from
                            only while the scan enable is off. The report's
                            `constraints` say what was held.
  --ignore <port>           (comb, seq) Leave a port out of the comparison: an
                            output is not compared, and an input is read by each
                            netlist that has it as a free input of its own. For a
                            port one netlist has alone, as `scan_out`. Repeatable.
  --blackbox <name>         (comb, seq) Take every instance of the cell or module
                            `name` as a black box: its outputs are free variables
                            the two netlists share, and its inputs are compared
                            like outputs, instance by instance of the same name.
                            Repeatable. The report's `constraints` name them.
  --max-witnesses <n>       (comb) The most witnesses printed. The default is {}.
  --max-cycles <n>          (seq, sva) The most cycles of input values a printed
                            witness lists. The default is {}.
  --max-diagnostics <n>     The most diagnostics printed. The default is {}.
  --max-conflicts <n>       Stop once the solvers of the whole run have resolved
                            <n> conflicts and meet another. Equal inputs and <n>
                            give equal output.
  --timeout <seconds>       Stop after this long, wherever the run is: reading,
                            simulating, solving or checking a proof. How far it
                            gets may vary from run to run. A run that has its
                            verdict in time goes on to write its files, for up
                            to 5 seconds past the limit; a file not finished
                            then is reported unwritten, with exit code 3.
  --max-results <n>         (sva) The most entries in each of results,
                            covers.results, assumptions and never_triggered, in
                            item order. Default {}. Totals and trace selection
                            cover all items.
  --drat <file>             (comb) The DRAT refutation behind an equivalent verdict.
                            (seq, sva --induction) One DRAT file per refutation of
                            the certificate, each named <stem>.<part>.<ext> after it.
  --dimacs <file>           (comb) The formula it refutes, the miter, in DIMACS.
                            (seq, sva --induction) The formulas the refutations
                            refute, named like the DRAT files.
  --vcd <file>              (seq) The witness of a non_equivalent verdict, as a VCD
                            trace of both netlists. (sva) The witness of the first
                            violated assertion, or with none violated that of the
                            first reached cover, as a VCD trace of the netlist.

Cover results (sva):
  A file with a cover has a `covers` object: `total`, `reached`, `unknown`,
  `truncated` and `results`, in item order. Each result has `property` (the
  item index), `label`, `property_name` when the cover uses a named property,
  and `verdict`: `reached`, with the earliest completion
  `cycle`, its `start` and a witness (`initial`, `initial_truncated`, `cycles`,
  `truncated`); `not_reached`, with `depth`; `contradictory_assumptions`, with
  `cycle`; or `unknown`, with `diagnostics`. Cycles count from 0.

Item order (sva):
  The `property` index of a result counts every item: first the statements of
  the top module in source order, then, for each instance in source order,
  those of its module and of the modules below it; then the statements of the
  properties file. An item of the netlist carries `inline`, the path of its
  instance (empty in the top module) and its line of the netlist; a diagnostic
  names it under that path, as `u0.p`. The first item of all fixes the
  sampling clock of a combinational netlist.

Stopped runs:
  A run that reaches --max-conflicts or --timeout prints a complete report with
  verdict `unknown`, exit code 2, and writes no certificate. `limit` says which
  was hit (`hit`: `conflicts` or `timeout`) and how far the run got:
    comb            `phase`, `endpoints`, `decided`, `differing`.
    seq --depth     `phase`, `depth`, `equivalent_through`: the outputs agree
                    in every cycle up to that one, or null.
    seq --induction `phase`; `k` is the depth reached and `base_cycles` the
                    cycles in which the outputs agree. `unproved` is empty and
                    `unproved_truncated` true.
    sva             every assertion and cover not yet judged is `unknown`,
                    with `limit`: `checked_through` is the last cycle searched
                    for it. Results found before the limit are kept, and a
                    violation among them still exits 1.
  With --hold, --ignore or --blackbox, a `comb` or `seq` report of a stopped
  run lists them under `constraints`: its progress was made under them.

Exit codes:
  0  No difference: equivalent, or bounded_equivalent up to the depth; for sva,
     no assertion violated, undecided or vacuous up to the depth, or every
     assertion proved. A cover that is reached or not changes no exit code.
  1  non_equivalent, or a violated assertion.
  2  unknown, including an inconclusive induction check, a stopped run, an
     assertion or a cover that could not be bound or proved, or contradictory
     assumptions.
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
