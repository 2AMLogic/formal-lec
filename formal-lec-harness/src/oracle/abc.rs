//! The optional black-box ABC `cec` oracle.
//!
//! Yosys converts each side of a pair to a flattened BLIF network with its
//! ABC synthesis disabled, so the primary inputs and outputs keep the names
//! the module declares, and `abc` compares the two networks with `cec`. The
//! reader accepts only the verdict line of that command and, for a refuted
//! comparison, the `Input pattern:` line that names a value for every input
//! bit. The pattern is mapped back onto the fixture's named inputs and
//! replayed through the independent evaluator before it counts. `abc` exits
//! successfully whether or not the networks differ, so an exit status alone
//! establishes nothing. It is started with `-s`, so that no `abc.rc` beside
//! the run directory can redefine the comparison.

use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use super::yosys::ScriptError;
use super::{
    abc_agreement, absolute, exited, is_executable, run, time_limit, yosys, Agreement, Diagnostics,
    Discovery, Phase, ProcessRun, RunDir, YosysOracle,
};
use crate::check::{self, CheckError};
use crate::design::{Expectation, Pair, Port};
use crate::logic::{Bit, Signal, SignalMap};
use crate::verdict::{Bound, Counterexample};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbcLimits {
    /// The wall-clock budget for each process: the two `yosys` conversions
    /// and the `abc` comparison.
    pub timeout: Duration,
}

impl Default for AbcLimits {
    fn default() -> Self {
        AbcLimits {
            timeout: Duration::from_secs(120),
        }
    }
}

/// The ABC `cec` comparison of two designs, with Yosys as the converter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AbcOracle {
    program: PathBuf,
    converter: PathBuf,
    limits: AbcLimits,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum AbcOutcome {
    Skipped {
        reason: String,
    },
    Equivalent {
        diagnostics: Vec<Diagnostics>,
    },
    Mismatch {
        /// The input pattern ABC reported, after an independent replay confirmed it.
        counterexample: Counterexample,
        diagnostics: Vec<Diagnostics>,
    },
    Unknown {
        bound: Bound,
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
    Failed {
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbcReport {
    pub fixture: String,
    /// The ABC executable that compared the networks.
    pub program: String,
    /// The Yosys executable that converted each side to BLIF.
    pub converter: String,
    pub expected: Expectation,
    pub outcome: AbcOutcome,
    pub agreement: Agreement,
}

impl AbcOracle {
    /// Resolve relative executable paths against the caller's current directory.
    pub fn new(program: impl Into<PathBuf>, converter: impl Into<PathBuf>) -> Self {
        AbcOracle {
            program: absolute(program.into()),
            converter: absolute(converter.into()),
            limits: AbcLimits::default(),
        }
    }

    pub fn with_limits(mut self, limits: AbcLimits) -> Self {
        self.limits = limits;
        self
    }

    /// The ABC executable.
    pub fn program(&self) -> &Path {
        &self.program
    }

    /// The Yosys executable that converts each side to BLIF.
    pub fn converter(&self) -> &Path {
        &self.converter
    }

    /// Each of `ABC_BIN` and `YOSYS_BIN`, when set, must name an executable.
    /// For each unset variable, search `PATH` for `abc` or `yosys-abc`, or
    /// for `yosys`, respectively.
    pub fn discover() -> Discovery<AbcOracle> {
        Self::discover_in(
            std::env::var_os("ABC_BIN"),
            std::env::var_os("YOSYS_BIN"),
            std::env::var_os("PATH"),
        )
    }

    pub fn discover_in(
        abc_bin: Option<OsString>,
        yosys_bin: Option<OsString>,
        path: Option<OsString>,
    ) -> Discovery<AbcOracle> {
        let program = match abc_bin {
            Some(abc_bin) => {
                let reason = format!(
                    "ABC_BIN is not an executable file: {}",
                    abc_bin.to_string_lossy()
                );
                let program = absolute(abc_bin.into());
                if !is_executable(&program) {
                    return Discovery::Unavailable { reason };
                }
                program
            }
            None => match path
                .as_deref()
                .and_then(|path| find_on_path(path, &["abc", "yosys-abc"]))
            {
                Some(program) => program,
                None => {
                    return Discovery::Unavailable {
                        reason: "no abc executable on PATH".to_string(),
                    }
                }
            },
        };
        let converter = match YosysOracle::discover_in(yosys_bin, path) {
            Discovery::Found(yosys) => yosys.program().to_path_buf(),
            Discovery::Unavailable { reason } => return Discovery::Unavailable { reason },
        };
        Discovery::Found(AbcOracle {
            program,
            converter,
            limits: AbcLimits::default(),
        })
    }

    /// Compare the pair's designs with `cec` and set the outcome against the
    /// pair's expectation.
    pub fn check(&self, pair: &Pair) -> AbcReport {
        let outcome = self.outcome(pair);
        AbcReport {
            fixture: pair.name.to_string(),
            program: self.program.display().to_string(),
            converter: self.converter.display().to_string(),
            expected: pair.expected,
            agreement: abc_agreement(&outcome, pair.expected),
            outcome,
        }
    }

    fn outcome(&self, pair: &Pair) -> AbcOutcome {
        if !is_executable(&self.program) {
            return AbcOutcome::Skipped {
                reason: format!("not an executable file: {}", self.program.display()),
            };
        }
        if !is_executable(&self.converter) {
            return AbcOutcome::Skipped {
                reason: format!(
                    "the BLIF converter is not an executable file: {}",
                    self.converter.display()
                ),
            };
        }
        let failed = |reason: String| AbcOutcome::Failed {
            reason,
            diagnostics: Vec::new(),
        };
        if let Err(mismatch) = pair.check_interface() {
            return failed(format!("the designs do not share an interface: {mismatch}"));
        }
        let scripts = (
            convert_script(
                &Side::Gold.source(),
                &Side::Gold.network(),
                pair.gold.module,
            ),
            convert_script(
                &Side::Gate.source(),
                &Side::Gate.network(),
                pair.gate.module,
            ),
        );
        let (gold, gate) = match scripts {
            (Ok(gold), Ok(gate)) => (gold, gate),
            (Err(error), _) | (_, Err(error)) => {
                return failed(format!("cannot script the conversion: {error}"))
            }
        };
        let run_dir = match RunDir::create() {
            Ok(run_dir) => run_dir,
            Err(error) => return failed(format!("could not create a run directory: {error}")),
        };
        let setup = run_dir
            .write(&Side::Gold.source(), pair.gold.source)
            .and_then(|()| run_dir.write(&Side::Gate.source(), pair.gate.source))
            .and_then(|()| run_dir.write(&Side::Gold.script(), &gold))
            .and_then(|()| run_dir.write(&Side::Gate.script(), &gate));
        if let Err(error) = setup {
            return failed(format!(
                "could not write the fixture into {}: {error}",
                run_dir.path.display()
            ));
        }
        self.compare(pair, &run_dir)
    }

    fn compare(&self, pair: &Pair, run_dir: &RunDir) -> AbcOutcome {
        let mut diagnostics = Vec::new();
        for side in [Side::Gold, Side::Gate] {
            if let Err(failed) = self.convert(run_dir, side, &mut diagnostics) {
                return failed;
            }
        }
        let comparison = format!("cec {} {}", Side::Gold.network(), Side::Gate.network());
        let cec = match self.invoke(
            &self.program,
            &["-s", "-c", &comparison],
            Phase::Cec,
            run_dir,
            &mut diagnostics,
        ) {
            Ok(run) => run,
            Err(failed) => return failed,
        };
        if let Some(unfinished) = self.unfinished(&cec, Phase::Cec, &diagnostics) {
            return unfinished;
        }
        if !cec.stdout.capture_complete {
            return AbcOutcome::Failed {
                reason: "the cec stdout exceeded the verdict capture limit".to_string(),
                diagnostics,
            };
        }
        match parse_cec(&cec.stdout.text) {
            CecReading::Equivalent => AbcOutcome::Equivalent { diagnostics },
            CecReading::Mismatch(pattern) => confirm_witness(pair, pattern, diagnostics),
            CecReading::Refuted => AbcOutcome::Failed {
                reason: "the cec phase refutes the comparison but prints no input pattern"
                    .to_string(),
                diagnostics,
            },
            CecReading::Unrecognized => AbcOutcome::Failed {
                reason: "the cec phase printed no recognizable verdict".to_string(),
                diagnostics,
            },
        }
    }

    /// Convert one side to BLIF, keeping the diagnostics of the conversion.
    fn convert(
        &self,
        run_dir: &RunDir,
        side: Side,
        diagnostics: &mut Vec<Diagnostics>,
    ) -> Result<(), AbcOutcome> {
        let phase = side.phase();
        let script = side.script();
        let run = self.invoke(
            &self.converter,
            &["-s", &script],
            phase,
            run_dir,
            diagnostics,
        )?;
        if let Some(unfinished) = self.unfinished(&run, phase, diagnostics) {
            return Err(unfinished);
        }
        let network = run_dir.path.join(side.network());
        if !is_network(&network) {
            return Err(AbcOutcome::Failed {
                reason: format!(
                    "the {} wrote no BLIF network to {}",
                    phase.name(),
                    side.network()
                ),
                diagnostics: diagnostics.clone(),
            });
        }
        Ok(())
    }

    /// Run `program` with `arguments` for `phase` and record its diagnostics.
    fn invoke(
        &self,
        program: &Path,
        arguments: &[&str],
        phase: Phase,
        run_dir: &RunDir,
        diagnostics: &mut Vec<Diagnostics>,
    ) -> Result<ProcessRun, AbcOutcome> {
        let mut command = Command::new(program);
        command.args(arguments);
        match run(&mut command, run_dir, phase.label(), self.limits.timeout) {
            Ok(run) => {
                diagnostics.push(run.diagnostics(phase));
                Ok(run)
            }
            Err(error) => {
                diagnostics.push(Diagnostics::empty(phase));
                Err(AbcOutcome::Failed {
                    reason: format!(
                        "could not run {} for the {} phase: {error}",
                        program.display(),
                        phase.name()
                    ),
                    diagnostics: std::mem::take(diagnostics),
                })
            }
        }
    }

    /// The outcome of a `phase` process that timed out or did not exit cleanly.
    fn unfinished(
        &self,
        run: &ProcessRun,
        phase: Phase,
        diagnostics: &[Diagnostics],
    ) -> Option<AbcOutcome> {
        if run.timed_out {
            let (bound, reason) = time_limit(phase, self.limits.timeout);
            return Some(AbcOutcome::Unknown {
                bound,
                reason,
                diagnostics: diagnostics.to_vec(),
            });
        }
        (run.exit_code != Some(0)).then(|| AbcOutcome::Failed {
            reason: format!("the {} {}", phase.name(), exited(run.exit_code)),
            diagnostics: diagnostics.to_vec(),
        })
    }
}

/// One side of a pair, with the file names its conversion uses.
#[derive(Clone, Copy)]
enum Side {
    Gold,
    Gate,
}

impl Side {
    const fn phase(self) -> Phase {
        match self {
            Side::Gold => Phase::ConvertGold,
            Side::Gate => Phase::ConvertGate,
        }
    }

    /// The stem of the side's Verilog source, Yosys script, BLIF network and logs.
    fn file(self) -> &'static str {
        self.phase().label()
    }

    fn source(self) -> String {
        format!("{}.v", self.file())
    }

    fn script(self) -> String {
        format!("{}.ys", self.file())
    }

    fn network(self) -> String {
        format!("{}.blif", self.file())
    }
}

/// The first executable called `names`, in a directory of `path`, in order.
fn find_on_path(path: &OsStr, names: &[&str]) -> Option<PathBuf> {
    for directory in std::env::split_paths(path) {
        for name in names {
            let program = directory.join(name);
            if is_executable(&program) {
                return Some(absolute(program));
            }
        }
    }
    None
}

/// Whether Yosys wrote a network to `path`: a non-empty file.
fn is_network(path: &Path) -> bool {
    std::fs::metadata(path).is_ok_and(|metadata| metadata.is_file() && metadata.len() > 0)
}

/// The Yosys script that converts one design to a flattened BLIF network,
/// keeping the names of its primary inputs and outputs.
pub fn convert_script(source: &str, network: &str, module: &str) -> Result<String, ScriptError> {
    yosys::plain_identifier(module)?;
    Ok(format!(
        "read_verilog {source}\n\
         hierarchy -top {module}\n\
         flatten\n\
         synth -noabc\n\
         write_blif {network}\n"
    ))
}

/// The input bits of one `Input pattern:` line, by name: `cin`, `data[3]`.
pub type InputPattern = BTreeMap<String, char>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Equivalent,
    NotEquivalent,
}

/// How the output of the `cec` command reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CecReading {
    /// The networks are equivalent, by structural hashing or by the SAT proof.
    Equivalent,
    /// The networks differ, at the input pattern reported for the refutation.
    Mismatch(InputPattern),
    /// The networks are reported unequal, but no single well-formed input
    /// pattern follows.
    Refuted,
    /// No single verdict, or a verdict beside lines that refute it.
    Unrecognized,
}

const VERDICT_PREFIX: &str = "Networks are ";
const HASHING_SUFFIX: &str = " after structural hashing";
const INPUT_PATTERN: &str = "Input pattern:";
const VERIFICATION_FAILED: &str = "Verification failed";

/// Read the `cec` output: its one verdict line and, for a refutation, the one
/// `Input pattern:` line that follows.
pub fn parse_cec(log: &str) -> CecReading {
    let mut lines = log.lines().map(str::trim);
    // Count status lines before interpreting them so an unfamiliar status
    // cannot disappear alongside a recognized verdict.
    let mut statuses = lines
        .clone()
        .enumerate()
        .filter(|(_, line)| line.split_whitespace().next() == Some("Networks"));
    let (Some((position, line)), None) = (statuses.next(), statuses.next()) else {
        return CecReading::Unrecognized;
    };
    let Some(verdict) = verdict_of(line) else {
        return CecReading::Unrecognized;
    };
    let mut patterns = lines
        .clone()
        .enumerate()
        .filter(|(_, line)| line.starts_with(INPUT_PATTERN));
    match verdict {
        Verdict::Equivalent
            if !lines.any(|line| line.starts_with(VERIFICATION_FAILED))
                && patterns.next().is_none() =>
        {
            CecReading::Equivalent
        }
        Verdict::Equivalent => CecReading::Unrecognized,
        Verdict::NotEquivalent => match (patterns.next(), patterns.next()) {
            (Some((index, line)), None) if index > position => match parse_input_pattern(line) {
                Some(pattern) => CecReading::Mismatch(pattern),
                None => CecReading::Refuted,
            },
            _ => CecReading::Refuted,
        },
    }
}

/// A complete verdict sentence, optionally followed by a runtime or the
/// inline input/output summary printed for a structural mismatch.
fn verdict_of(line: &str) -> Option<Verdict> {
    let status = line.strip_prefix(VERDICT_PREFIX)?;
    let (statement, detail) = status.split_once('.').unwrap_or((status, ""));
    let verdict = match statement.strip_suffix(HASHING_SUFFIX).unwrap_or(statement) {
        "equivalent" => Verdict::Equivalent,
        "NOT EQUIVALENT" => Verdict::NotEquivalent,
        _ => return None,
    };
    let detail = detail.trim();
    if detail.is_empty() || is_runtime(detail) {
        return Some(verdict);
    }
    (verdict == Verdict::NotEquivalent
        && statement.ends_with(HASHING_SUFFIX)
        && is_io_summary(detail))
    .then_some(verdict)
}

fn decimal_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_runtime(detail: &str) -> bool {
    let Some(seconds) = detail
        .strip_prefix("Time =")
        .and_then(|s| s.strip_suffix(" sec"))
    else {
        return false;
    };
    let seconds = seconds.trim();
    match seconds.split_once('.') {
        Some((whole, fraction)) => decimal_digits(whole) && decimal_digits(fraction),
        None => decimal_digits(seconds),
    }
}

fn is_io_summary(detail: &str) -> bool {
    let Some((inputs, outputs)) = detail
        .strip_prefix("INPUT: ")
        .and_then(|s| s.split_once(".  OUTPUT: "))
    else {
        return false;
    };
    let Some((gold, gate)) = outputs
        .strip_suffix(" (gate).")
        .and_then(|s| s.split_once(" (gold), "))
    else {
        return false;
    };
    [inputs, gold, gate]
        .into_iter()
        .flat_map(|list| list.split(", "))
        .all(|entry| {
            let Some((name, literal)) = entry.split_once(" = ") else {
                return false;
            };
            let Some((width, hex)) = literal.split_once("'h") else {
                return false;
            };
            yosys::plain_identifier(name).is_ok()
                && decimal_digits(width)
                && !hex.is_empty()
                && hex.bytes().all(|b| b.is_ascii_hexdigit())
        })
}

/// The bits an `Input pattern:` line names, when every entry has the form
/// `name=digit` and no bit is named twice.
fn parse_input_pattern(line: &str) -> Option<InputPattern> {
    let mut pattern = InputPattern::new();
    for entry in line.strip_prefix(INPUT_PATTERN)?.split_whitespace() {
        let (name, digit) = entry.split_once('=')?;
        let mut digits = digit.chars();
        let digit = digits.next()?;
        if name.is_empty()
            || digits.next().is_some()
            || pattern.insert(name.to_string(), digit).is_some()
        {
            return None;
        }
    }
    (!pattern.is_empty()).then_some(pattern)
}

/// Map the input pattern onto the pair's named inputs and replay it. The
/// reported mismatch counts only when the evaluator finds a differing output.
fn confirm_witness(
    pair: &Pair,
    mut pattern: InputPattern,
    diagnostics: Vec<Diagnostics>,
) -> AbcOutcome {
    let failed = |reason: String| AbcOutcome::Failed {
        reason,
        diagnostics: diagnostics.clone(),
    };
    let mut witness = SignalMap::new();
    for port in pair.gold.input_ports() {
        let mut bits = Vec::with_capacity(port.width);
        for index in 0..port.width {
            let indexed = bit_name(port, index);
            let assignment = if port.width == 1 {
                pattern
                    .remove_entry(port.name)
                    .or_else(|| pattern.remove_entry(&indexed))
            } else {
                pattern.remove_entry(&indexed)
            };
            let Some((name, digit)) = assignment else {
                let name = if port.width == 1 { port.name } else { &indexed };
                return failed(format!("the input pattern names no value for `{name}`"));
            };
            bits.push(match digit {
                '0' => Bit::Zero,
                '1' => Bit::One,
                _ => {
                    return failed(format!(
                        "the input pattern gives `{name}` = `{digit}`, not a concrete bit"
                    ))
                }
            });
        }
        witness.insert(port.name.to_string(), Signal::new(bits));
    }
    if let Some((name, _)) = pattern.first_key_value() {
        return failed(format!(
            "the input pattern contains an extra assignment for `{name}`"
        ));
    }
    match check::replay(pair, &witness) {
        Ok(counterexample) => AbcOutcome::Mismatch {
            counterexample,
            diagnostics,
        },
        Err(CheckError::WitnessNoDifference) => failed(
            "the input pattern does not produce a differing output under the independent evaluator"
                .to_string(),
        ),
        Err(error) => failed(format!(
            "the independent evaluator rejected the input pattern: {error}"
        )),
    }
}

/// The name of bit `index` of `port` in the BLIF network.
fn bit_name(port: &Port, index: usize) -> String {
    format!("{}[{index}]", port.name)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HASHING_MISMATCH: &str = "\
Networks are NOT EQUIVALENT after structural hashing.  INPUT: a = 1'h0, b = 1'h0, cin = 1'h0.  OUTPUT: cout = 1'h0, sum = 1'h0 (gold), cout = 1'h1, sum = 1'h0 (gate).
Verification failed for at least 1 outputs:  cout
Output cout: Value in Network1 = 0. Value in Network2 = 1.
Input pattern:  a=0 b=0 cin=0
Time =     0.00 sec
";

    const TAP_PATTERN: &str = "Input pattern:  data[0]=1 sel[0]=0 sel[1]=0 sel[2]=0 data[1]=0 data[2]=0 data[3]=0 data[4]=0 data[5]=0 data[6]=0 data[7]=0\n";

    fn carry_pattern() -> InputPattern {
        [("a", '0'), ("b", '0'), ("cin", '0')]
            .into_iter()
            .map(|(name, digit)| (name.to_string(), digit))
            .collect()
    }

    fn tap_pattern() -> InputPattern {
        [
            ("data[0]", '1'),
            ("sel[0]", '0'),
            ("sel[1]", '0'),
            ("sel[2]", '0'),
            ("data[1]", '0'),
            ("data[2]", '0'),
            ("data[3]", '0'),
            ("data[4]", '0'),
            ("data[5]", '0'),
            ("data[6]", '0'),
            ("data[7]", '0'),
        ]
        .into_iter()
        .map(|(name, digit)| (name.to_string(), digit))
        .collect()
    }

    #[test]
    fn the_verdict_line_is_read_with_the_pattern_that_follows_a_refutation() {
        assert_eq!(
            parse_cec("Networks are equivalent.  Time =     0.03 sec\n"),
            CecReading::Equivalent
        );
        assert_eq!(
            parse_cec("Networks are equivalent after structural hashing.  Time =     0.00 sec\n"),
            CecReading::Equivalent
        );
        assert_eq!(
            parse_cec("Networks are equivalent\n"),
            CecReading::Equivalent
        );
        assert_eq!(
            parse_cec(
                "======== ABC command line \"cec gold.blif gate.blif\"\n\
                 Networks are equivalent.  Time =     0.02 sec\n"
            ),
            CecReading::Equivalent
        );
        assert_eq!(
            parse_cec(
                "Warning: Constant-0 drivers added to 3 non-driven nets.\n\
                 Networks are equivalent.  Time =     0.02 sec\n"
            ),
            CecReading::Equivalent
        );
        assert_eq!(
            parse_cec(HASHING_MISMATCH),
            CecReading::Mismatch(carry_pattern())
        );
        assert_eq!(
            parse_cec(&format!(
                "Networks are NOT EQUIVALENT.  Time =     0.02 sec\n{TAP_PATTERN}"
            )),
            CecReading::Mismatch(tap_pattern())
        );
    }

    #[test]
    fn a_refutation_without_one_well_formed_pattern_is_not_a_mismatch() {
        assert_eq!(
            parse_cec(&HASHING_MISMATCH.replace("Input pattern:", "Pattern:")),
            CecReading::Refuted
        );
        assert_eq!(
            parse_cec("Networks are NOT EQUIVALENT.\n"),
            CecReading::Refuted
        );
        for broken in [
            "Input pattern:  \n",
            "Input pattern:  a b=0 cin=0\n",
            "Input pattern:  =0 b=0 cin=0\n",
            "Input pattern:  a=01 b=0 cin=0\n",
            "Input pattern:  a=0 a=1 b=0 cin=0\n",
        ] {
            let log = HASHING_MISMATCH.replace("Input pattern:  a=0 b=0 cin=0\n", broken);
            assert_eq!(parse_cec(&log), CecReading::Refuted, "{broken:?}");
        }
        let twice = HASHING_MISMATCH.replace(
            "Input pattern:  a=0 b=0 cin=0\n",
            "Input pattern:  a=0 b=0 cin=0\nInput pattern:  a=1 b=0 cin=0\n",
        );
        assert_eq!(parse_cec(&twice), CecReading::Refuted);
        assert_eq!(
            parse_cec("Input pattern: a=1\nNetworks are NOT EQUIVALENT.\n"),
            CecReading::Refuted
        );
    }

    #[test]
    fn an_unrecognized_or_self_contradicting_log_is_never_a_verdict() {
        assert_eq!(parse_cec(""), CecReading::Unrecognized);
        assert_eq!(parse_cec(TAP_PATTERN), CecReading::Unrecognized);
        for broken in [
            "Cannot open input file \"gold.blif\". \n",
            "Io_MvLoadFile(): The file is empty.\nReading network from file has failed.\n",
            "Networks are undetermined.  Time =     5.00 sec\n",
            "Networks are equivalently yours\n",
            "Networks are equivalent.\nNetworks could not be compared.\n",
            "Networks are NOT EQUIVALENT after structural hashing.  INPUT: sampled only\nInput pattern: a=0\n",
            "Networks are NOT EQUIVALENT\nNetworks are equivalent.\n",
            "Networks are equivalent.  Time =     0.02 sec\nInput pattern:  a=0 b=0 cin=0\n",
            "Verification failed for at least 1 outputs:  cout\nNetworks are equivalent.  Time =     0.02 sec\n",
            "Networks are NOT EQUIVALENT\nNetworks are NOT EQUIVALENT\n",
        ] {
            assert_eq!(parse_cec(broken), CecReading::Unrecognized, "{broken}");
        }
    }

    #[test]
    fn the_conversion_script_names_the_declared_top_and_disables_abc() {
        assert_eq!(
            convert_script("gold.v", "gold.blif", "mux4_tree").unwrap(),
            "read_verilog gold.v\n\
             hierarchy -top mux4_tree\n\
             flatten\n\
             synth -noabc\n\
             write_blif gold.blif\n"
        );
        for odd in ["top; abc", "a b", "", "9bit", "x\nread_verilog"] {
            assert_eq!(
                convert_script("gold.v", "gold.blif", odd),
                Err(ScriptError::NotAnIdentifier {
                    module: odd.to_string()
                })
            );
        }
        assert!(convert_script("gate.v", "gate.blif", "$_u2").is_ok());
    }
}
