//! The optional black-box oracles.
//!
//! The Yosys oracle runs `yosys -s <script>` on the embedded Verilog sources
//! of a pair and reads its log; the ABC oracle has Yosys convert each side to
//! BLIF and runs `abc` on the pair of networks. Neither shares code or state
//! with the independent evaluator. Only an explicit proof or a witness that
//! replays to a differing output counts as agreement — a missing executable,
//! a crash, a timeout, an unrecognized log or an inconclusive search never
//! does.
//!
//! The SAT solver and DRAT checker oracles apply the same rule to the crate's
//! own solver: an external SAT solver checks its verdicts on seeded formulas,
//! and an external DRAT checker checks the proofs it emits.
//!
//! [`YosysOracle::check_mapped`] and [`AbcOracle::check_mapped`] compare
//! mapped netlists with their Liberty libraries, as the checker reads them,
//! and take the replay of a witness as a parameter ([`mapped`]).
//!
//! The sequence oracle applies it to the bounded sequential checker: Yosys
//! proves or refutes the same bounded claim on the same pair of netlists,
//! and [`clocked_sequence_script`] does so with the clock for an ordinary
//! input on a pair clocked through a clock gate. The induction oracle
//! applies it to the induction checker with [`induction_script`], and
//! [`clocked_induction_script`] does so on such a clocked pair.

mod abc;
mod mapped;
mod sat;
mod yosys;

pub use abc::{AbcLimits, AbcOracle, AbcOutcome, AbcReport};
pub use mapped::{
    mapped_convert_script, parse_abc_version, parse_eval, EvalQuery, EvalReplay, MappedAbcReport,
    MappedOutcome, MappedTarget, MappedYosysReport, ProofMethod, Replay,
};
pub use sat::{
    Case, DratLimits, DratOracle, DratOutcome, DratReport, Reference, SatLimits, SatOracle,
    SatOutcome, SatReport, SatVerdict,
};
pub use yosys::{
    clocked_induction_script, clocked_sequence_script, induction_script, parse_induction_outcome,
    parse_proof_status, parse_sequence_outcome, parse_version, sequence_script, Edge,
    InductionOutcome, ProofStatus, SequenceOutcome,
};

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use crate::check::{self, CheckError};
use crate::design::{Expectation, Pair};
use crate::logic::{Bit, Signal, SignalMap};
use crate::verdict::{Bound, Counterexample};

/// The largest slice of a log that is read back for parsing.
const CAPTURE_BYTES: u64 = 1 << 20;
/// The start of each log that is read back as well, for what a tool prints
/// before it does any work.
const HEAD_BYTES: u64 = 8 * 1024;
/// The end of each log that is kept in the report.
const TAIL_BYTES: usize = 8 * 1024;
const POLL_INTERVAL: Duration = Duration::from_millis(10);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OracleLimits {
    /// The wall-clock budget for one `yosys` process.
    pub timeout: Duration,
    /// The `-seq` depth given to `equiv_induct`.
    pub induction_steps: u32,
}

impl Default for OracleLimits {
    fn default() -> Self {
        OracleLimits {
            timeout: Duration::from_secs(120),
            induction_steps: 4,
        }
    }
}

/// A usable oracle, or the reason there is none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Discovery<Oracle = YosysOracle> {
    Found(Oracle),
    Unavailable { reason: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct YosysOracle {
    program: PathBuf,
    limits: OracleLimits,
}

/// One process of an oracle comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    Prove,
    Witness,
    ConvertGold,
    ConvertGate,
    Cec,
    Solve,
    CheckProof,
    /// The checker's witness replayed on the reference side with `eval`.
    ReplayGold,
    /// The checker's witness replayed on the gate side with `eval`.
    ReplayGate,
    /// A tool asked for its version.
    Version,
}

impl Phase {
    fn name(self) -> &'static str {
        match self {
            Phase::Prove => "proof",
            Phase::Witness => "witness",
            Phase::ConvertGold => "gold conversion",
            Phase::ConvertGate => "gate conversion",
            Phase::Cec => "cec",
            Phase::Solve => "solve",
            Phase::CheckProof => "proof check",
            Phase::ReplayGold => "reference replay",
            Phase::ReplayGate => "gate replay",
            Phase::Version => "version",
        }
    }

    /// The stem of the process's two log files.
    fn label(self) -> &'static str {
        match self {
            Phase::Prove => "prove",
            Phase::Witness => "witness",
            Phase::ConvertGold => "gold",
            Phase::ConvertGate => "gate",
            Phase::Cec => "cec",
            Phase::Solve => "solve",
            Phase::CheckProof => "check",
            Phase::ReplayGold => "replay_gold",
            Phase::ReplayGate => "replay_gate",
            Phase::Version => "version",
        }
    }
}

/// The bounded end of one oracle process's output.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostics {
    pub phase: Phase,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub stdout_bytes: usize,
    pub stderr_bytes: usize,
    /// `true` when the tails hold only the end of a longer output.
    pub truncated: bool,
    pub stdout_tail: String,
    pub stderr_tail: String,
}

impl Diagnostics {
    fn empty(phase: Phase) -> Diagnostics {
        Diagnostics {
            phase,
            exit_code: None,
            timed_out: false,
            stdout_bytes: 0,
            stderr_bytes: 0,
            truncated: false,
            stdout_tail: String::new(),
            stderr_tail: String::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum OracleOutcome {
    Skipped {
        reason: String,
    },
    ProvenEquivalent {
        proven_cells: usize,
        unproven_cells: usize,
        diagnostics: Vec<Diagnostics>,
    },
    Mismatch {
        /// The oracle's witness, after an independent replay confirmed it.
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

/// Whether the oracle's outcome matches the fixture's expectation. Only a
/// proof or a replayed mismatch can agree; anything else is undetermined.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Agreement {
    Agrees,
    Contradicts,
    Undetermined,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OracleReport {
    pub fixture: String,
    pub program: String,
    /// The version line the Yosys process printed, cut to at most 200 bytes.
    /// `None` when no process ran, or when neither the first 8 KiB nor the
    /// last 1 MiB of its log shows such a line.
    pub version: Option<String>,
    pub expected: Expectation,
    pub outcome: OracleOutcome,
    pub agreement: Agreement,
}

impl YosysOracle {
    /// Resolve a relative executable path against the caller's current directory.
    pub fn new(program: impl Into<PathBuf>) -> Self {
        YosysOracle {
            program: absolute(program.into()),
            limits: OracleLimits::default(),
        }
    }

    pub fn with_limits(mut self, limits: OracleLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn program(&self) -> &Path {
        &self.program
    }

    /// Use the executable named by `YOSYS_BIN` when set. Search `PATH` for
    /// `yosys` only when the variable is unset.
    pub fn discover() -> Discovery {
        Self::discover_in(std::env::var_os("YOSYS_BIN"), std::env::var_os("PATH"))
    }

    pub fn discover_in(yosys_bin: Option<OsString>, path: Option<OsString>) -> Discovery {
        match resolve_program("YOSYS_BIN", yosys_bin, path, &["yosys"]) {
            Ok(program) => Discovery::Found(Self::new(program)),
            Err(reason) => Discovery::Unavailable { reason },
        }
    }

    /// Compare the pair's Verilog designs and set the outcome against the
    /// pair's expectation.
    pub fn check(&self, pair: &Pair) -> OracleReport {
        let mut version = None;
        let outcome = self.outcome(pair, &mut version);
        OracleReport {
            fixture: pair.name.to_string(),
            program: self.program.display().to_string(),
            version,
            expected: pair.expected,
            agreement: agreement(&outcome, pair.expected),
            outcome,
        }
    }

    fn outcome(&self, pair: &Pair, version: &mut Option<String>) -> OracleOutcome {
        let failed = |reason: String| OracleOutcome::Failed {
            reason,
            diagnostics: Vec::new(),
        };
        if !is_executable(&self.program) {
            return OracleOutcome::Skipped {
                reason: format!("not an executable file: {}", self.program.display()),
            };
        }
        if let Err(mismatch) = pair.check_interface() {
            return failed(format!("the designs do not share an interface: {mismatch}"));
        }
        let scripts = yosys::prove_script(
            pair.gold.module,
            pair.gate.module,
            self.limits.induction_steps,
        )
        .and_then(|prove| {
            yosys::witness_script(pair.gold.module, pair.gate.module)
                .map(|witness| (prove, witness))
        });
        let (prove, witness) = match scripts {
            Ok(scripts) => scripts,
            Err(error) => return failed(format!("cannot script the comparison: {error}")),
        };
        let run_dir = match RunDir::create() {
            Ok(run_dir) => run_dir,
            Err(error) => return failed(format!("could not create a run directory: {error}")),
        };
        let setup = run_dir
            .write("gold.v", pair.gold.source)
            .and_then(|()| run_dir.write("gate.v", pair.gate.source))
            .and_then(|()| run_dir.write("prove.ys", &prove))
            .and_then(|()| run_dir.write("witness.ys", &witness));
        if let Err(error) = setup {
            return failed(format!(
                "could not write the fixture into {}: {error}",
                run_dir.path.display()
            ));
        }
        self.compare(pair, &run_dir, version)
    }

    fn compare(
        &self,
        pair: &Pair,
        run_dir: &RunDir,
        version: &mut Option<String>,
    ) -> OracleOutcome {
        let mut diagnostics = Vec::new();
        let proof = match self.invoke(run_dir, Phase::Prove, "prove", &mut diagnostics, version) {
            Ok(run) => run,
            Err(failed) => return failed,
        };
        if proof.timed_out {
            return self.unknown_timeout(&diagnostics, Phase::Prove);
        }
        if proof.exit_code != Some(0) {
            return OracleOutcome::Failed {
                reason: format!("the proof {}", exited(proof.exit_code)),
                diagnostics,
            };
        }
        let Some(status) = yosys::parse_proof_status(&proof.stdout.text) else {
            return OracleOutcome::Failed {
                reason: "the proof phase printed no equiv_status summary".to_string(),
                diagnostics,
            };
        };
        if status.total > 0 && status.unproven == 0 {
            return OracleOutcome::ProvenEquivalent {
                proven_cells: status.proven,
                unproven_cells: 0,
                diagnostics,
            };
        }

        let witness = match self.invoke(
            run_dir,
            Phase::Witness,
            "witness",
            &mut diagnostics,
            version,
        ) {
            Ok(run) => run,
            Err(failed) => return failed,
        };
        if witness.timed_out {
            return self.unknown_timeout(&diagnostics, Phase::Witness);
        }
        if witness.exit_code != Some(0) {
            return OracleOutcome::Failed {
                reason: format!("the witness {}", exited(witness.exit_code)),
                diagnostics,
            };
        }
        match yosys::parse_sat_model(&witness.stdout.text) {
            None => OracleOutcome::Failed {
                reason: "the witness phase printed no SAT result".to_string(),
                diagnostics,
            },
            Some(yosys::SatOutcome::NoModel) => OracleOutcome::Unknown {
                bound: Bound::Steps {
                    steps: self.limits.induction_steps,
                },
                reason: format!(
                    "{} of {} $equiv cells remain unproven after equiv_simple and equiv_induct, \
                     and the SAT search found no concrete mismatch",
                    status.unproven, status.total
                ),
                diagnostics,
            },
            Some(yosys::SatOutcome::Model(model)) => confirm_witness(pair, &model, diagnostics),
        }
    }

    /// Run one script and record the process: its diagnostics and, unless an
    /// earlier process of the comparison already gave one, the version line
    /// in its log. A process that fails or times out is read all the same.
    ///
    /// The line is looked for at the start of the log first. Yosys prints it
    /// there, under its banner, and repeats it at the end only when the run
    /// completes, so the captured end of a long log that aborts has no copy.
    fn invoke(
        &self,
        run_dir: &RunDir,
        phase: Phase,
        script: &str,
        diagnostics: &mut Vec<Diagnostics>,
        version: &mut Option<String>,
    ) -> Result<ProcessRun, OracleOutcome> {
        let mut command = Command::new(&self.program);
        command.arg("-s").arg(format!("{script}.ys"));
        let run = invoke_phase(
            &mut command,
            run_dir,
            phase,
            self.limits.timeout,
            diagnostics,
        )
        .map_err(|reason| OracleOutcome::Failed {
            reason,
            diagnostics: std::mem::take(diagnostics),
        })?;
        if version.is_none() {
            *version = yosys::parse_version(&run.stdout.head)
                .or_else(|| yosys::parse_version(&run.stdout.text));
        }
        Ok(run)
    }

    fn unknown_timeout(&self, diagnostics: &[Diagnostics], phase: Phase) -> OracleOutcome {
        let (bound, reason) = time_limit(phase, self.limits.timeout);
        OracleOutcome::Unknown {
            bound,
            reason,
            diagnostics: diagnostics.to_vec(),
        }
    }
}

fn agreement(outcome: &OracleOutcome, expected: Expectation) -> Agreement {
    let proven = matches!(
        outcome,
        OracleOutcome::ProvenEquivalent {
            unproven_cells: 0,
            ..
        }
    );
    let mismatch = matches!(outcome, OracleOutcome::Mismatch { .. });
    verdict_agreement(proven, mismatch, expected)
}

fn abc_agreement(outcome: &AbcOutcome, expected: Expectation) -> Agreement {
    let proven = matches!(outcome, AbcOutcome::Equivalent { .. });
    let mismatch = matches!(outcome, AbcOutcome::Mismatch { .. });
    verdict_agreement(proven, mismatch, expected)
}

/// Whether a proof or a replayed mismatch matches `expected`. Anything else is
/// undetermined.
fn verdict_agreement(proven: bool, mismatch: bool, expected: Expectation) -> Agreement {
    match (expected, proven, mismatch) {
        (Expectation::Equivalent, true, _) | (Expectation::NonEquivalent, _, true) => {
            Agreement::Agrees
        }
        (Expectation::Equivalent, _, true) | (Expectation::NonEquivalent, true, _) => {
            Agreement::Contradicts
        }
        _ => Agreement::Undetermined,
    }
}

fn exited(exit_code: Option<i32>) -> String {
    match exit_code {
        Some(code) => format!("phase exited with status {code}"),
        None => "phase was terminated by a signal".to_string(),
    }
}

/// The bound and reason of a phase that ran out of time.
fn time_limit(phase: Phase, timeout: Duration) -> (Bound, String) {
    (
        Bound::Seconds {
            seconds: timeout.as_secs(),
        },
        format!(
            "the {} phase exceeded its {} s time limit",
            phase.name(),
            timeout.as_secs()
        ),
    )
}

/// Run `command` in `run_dir` until it exits or `timeout` passes, with its
/// output written to `<label>.out.log` and `<label>.err.log` and read back.
/// A process that outlives `timeout` is killed.
fn run(
    command: &mut Command,
    run_dir: &RunDir,
    label: &str,
    timeout: Duration,
) -> io::Result<ProcessRun> {
    let stdout = run_dir.path.join(format!("{label}.out.log"));
    let stderr = run_dir.path.join(format!("{label}.err.log"));
    command
        .current_dir(&run_dir.path)
        .stdin(Stdio::null())
        .stdout(Stdio::from(File::create(&stdout)?))
        .stderr(Stdio::from(File::create(&stderr)?));
    let mut child = spawn(command)?;
    let started = Instant::now();
    let (exit_code, timed_out) = loop {
        if let Some(status) = child.try_wait()? {
            break (status.code(), false);
        }
        if started.elapsed() >= timeout {
            let _ = child.kill();
            let status = child.wait()?;
            break (status.code(), true);
        }
        thread::sleep(POLL_INTERVAL);
    };
    Ok(ProcessRun {
        exit_code,
        timed_out,
        stdout: Log::read(&stdout)?,
        stderr: Log::read(&stderr)?,
    })
}

/// Run one process of `phase` and append its diagnostic to `diagnostics`: the
/// captured run, or the reason a process that could not be run failed.
fn invoke_phase(
    command: &mut Command,
    run_dir: &RunDir,
    phase: Phase,
    timeout: Duration,
    diagnostics: &mut Vec<Diagnostics>,
) -> Result<ProcessRun, String> {
    match run(command, run_dir, phase.label(), timeout) {
        Ok(run) => {
            diagnostics.push(run.diagnostics(phase));
            Ok(run)
        }
        Err(error) => {
            diagnostics.push(Diagnostics::empty(phase));
            Err(format!(
                "could not run {} for the {} phase: {error}",
                command.get_program().to_string_lossy(),
                phase.name()
            ))
        }
    }
}

fn confirm_witness(
    pair: &Pair,
    model: &BTreeMap<String, String>,
    diagnostics: Vec<Diagnostics>,
) -> OracleOutcome {
    let failed = |reason: String| OracleOutcome::Failed {
        reason,
        diagnostics: diagnostics.clone(),
    };
    if model.get(yosys::MITER_TRIGGER).map(String::as_str) != Some("1") {
        return failed("the SAT model does not raise the trigger".to_string());
    }
    let inputs = match yosys::miter_inputs(model) {
        Ok(inputs) => inputs,
        Err(signal) => {
            return failed(format!(
                "the SAT model shows `{signal}`, which is neither the trigger nor a miter \
                 input named `{}<input>`",
                yosys::MITER_INPUT_PREFIX
            ))
        }
    };
    let declared = |name: &str| pair.gold.input_ports().any(|port| port.name == name);
    if let Some(name) = inputs.keys().find(|name| !declared(name)) {
        return failed(format!(
            "the SAT model shows `{}{name}`, but the designs declare no input `{name}`",
            yosys::MITER_INPUT_PREFIX
        ));
    }
    let mut witness = SignalMap::new();
    for port in pair.gold.input_ports() {
        let Some(digits) = inputs.get(port.name) else {
            return failed(format!(
                "the SAT model names no value for input `{}`",
                port.name
            ));
        };
        if digits.len() != port.width || !digits.chars().all(|digit| digit == '0' || digit == '1') {
            return failed(format!(
                "the SAT model gives `{}` = `{digits}`, not a concrete {}-bit value",
                port.name, port.width
            ));
        }
        let bits = digits
            .chars()
            .rev()
            .map(|digit| if digit == '1' { Bit::One } else { Bit::Zero })
            .collect();
        witness.insert(port.name.to_string(), Signal::new(bits));
    }
    match check::replay(pair, &witness) {
        Ok(counterexample) => OracleOutcome::Mismatch {
            counterexample,
            diagnostics,
        },
        Err(CheckError::WitnessNoDifference) => failed(
            "the SAT witness does not produce a differing output under the independent evaluator"
                .to_string(),
        ),
        Err(error) => failed(format!(
            "the independent evaluator rejected the SAT witness: {error}"
        )),
    }
}

struct ProcessRun {
    exit_code: Option<i32>,
    timed_out: bool,
    stdout: Log,
    stderr: Log,
}

impl ProcessRun {
    fn diagnostics(&self, phase: Phase) -> Diagnostics {
        Diagnostics {
            phase,
            exit_code: self.exit_code,
            timed_out: self.timed_out,
            stdout_bytes: self.stdout.bytes,
            stderr_bytes: self.stderr.bytes,
            truncated: self.stdout.truncated || self.stderr.truncated,
            stdout_tail: self.stdout.tail.clone(),
            stderr_tail: self.stderr.tail.clone(),
        }
    }
}

/// One output stream of a process, read back from its log file.
struct Log {
    bytes: usize,
    /// The start of the stream: all of it when it is at most [`HEAD_BYTES`]
    /// long, and otherwise the whole lines within its first [`HEAD_BYTES`].
    /// A line the bound would cut is left out, so no line is read short.
    head: String,
    /// The end of the stream, at most [`CAPTURE_BYTES`] long.
    text: String,
    /// Whether `text` covers the whole stream, independently of the report tail.
    capture_complete: bool,
    tail: String,
    truncated: bool,
}

impl Log {
    fn read(path: &Path) -> io::Result<Log> {
        let mut file = File::open(path)?;
        let bytes = file.metadata()?.len();
        let mut head = vec![0; bytes.min(HEAD_BYTES) as usize];
        file.read_exact(&mut head)?;
        if bytes > HEAD_BYTES {
            let whole_lines = head
                .iter()
                .rposition(|&byte| byte == b'\n')
                .map_or(0, |newline| newline + 1);
            head.truncate(whole_lines);
        }
        let head = String::from_utf8_lossy(&head).into_owned();
        let captured = bytes.min(CAPTURE_BYTES);
        file.seek(SeekFrom::Start(bytes - captured))?;
        let mut buffer = vec![0; captured as usize];
        file.read_exact(&mut buffer)?;
        let text = String::from_utf8_lossy(&buffer).into_owned();
        let end = buffer.len();
        let mut start = end.saturating_sub(TAIL_BYTES);
        if start > 0 {
            start += buffer[start..]
                .iter()
                .position(|&byte| byte == b'\n')
                .map_or(0, |newline| newline + 1);
        }
        let tail = String::from_utf8_lossy(&buffer[start..]).into_owned();
        let truncated = start > 0 || bytes > captured;
        Ok(Log {
            bytes: bytes as usize,
            head,
            text,
            capture_complete: bytes == captured,
            tail,
            truncated,
        })
    }
}

struct RunDir {
    path: PathBuf,
}

static RUN_SEQUENCE: AtomicU64 = AtomicU64::new(0);

impl RunDir {
    fn create() -> io::Result<RunDir> {
        let sequence = RUN_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "formal-lec-harness-run-{}-{sequence}",
            std::process::id()
        ));
        std::fs::create_dir(&path)?;
        Ok(RunDir { path })
    }

    fn write(&self, name: &str, contents: &str) -> io::Result<()> {
        std::fs::write(self.path.join(name), contents)
    }
}

impl Drop for RunDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn absolute(path: PathBuf) -> PathBuf {
    if path.is_absolute() {
        path
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(&path))
            .unwrap_or(path)
    }
}

fn is_executable(path: &Path) -> bool {
    let Ok(metadata) = std::fs::metadata(path) else {
        return false;
    };
    if !metadata.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_program(
    variable: &str,
    value: Option<OsString>,
    path: Option<OsString>,
    names: &[&str],
) -> Result<PathBuf, String> {
    if let Some(value) = value {
        let reason = format!(
            "{variable} is not an executable file: {}",
            value.to_string_lossy()
        );
        let program = absolute(value.into());
        return is_executable(&program).then_some(program).ok_or(reason);
    }
    path.and_then(|path| {
        std::env::split_paths(&path)
            .flat_map(|directory| names.iter().map(move |name| directory.join(name)))
            .map(absolute)
            .find(|program| is_executable(program))
    })
    .ok_or_else(|| format!("no {} executable on PATH", names[0]))
}

/// `ETXTBSY`: the executable is still open for writing. That lasts only a
/// moment when the program was just replaced or installed, or when a
/// concurrent `fork` inherited a freshly written executable's descriptor.
const ETXTBSY: i32 = 26;
const SPAWN_RETRY: Duration = Duration::from_secs(5);

/// Start the command, waiting out a transient `ETXTBSY`.
fn spawn(command: &mut Command) -> io::Result<Child> {
    let started = Instant::now();
    loop {
        match command.spawn() {
            Err(error)
                if error.raw_os_error() == Some(ETXTBSY) && started.elapsed() < SPAWN_RETRY =>
            {
                thread::sleep(POLL_INTERVAL);
            }
            other => return other,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_log_is_read_from_its_end_for_parsing_and_kept_as_a_bounded_tail() {
        let path =
            std::env::temp_dir().join(format!("formal-lec-harness-log-{}", std::process::id()));
        std::fs::write(
            &path,
            format!("{}\nfinal line\n", "padding line\n".repeat(2000)),
        )
        .expect("log");
        let log = Log::read(&path).expect("read back");
        std::fs::remove_file(&path).expect("remove");
        assert!(log.text.ends_with("final line\n"));
        assert_eq!(log.bytes, log.text.len());
        assert!(log.truncated);
        assert!(log.tail.ends_with("final line\n"));
        assert!(log.tail.starts_with("padding line\n"));
        assert!(log.tail.len() <= TAIL_BYTES);
    }

    #[test]
    fn a_short_log_is_kept_whole() {
        let path = std::env::temp_dir().join(format!(
            "formal-lec-harness-log-short-{}",
            std::process::id()
        ));
        std::fs::write(&path, "all of it\n").expect("log");
        let log = Log::read(&path).expect("read back");
        std::fs::remove_file(&path).expect("remove");
        assert_eq!(log.text, "all of it\n");
        assert_eq!(log.head, log.text);
        assert_eq!(log.tail, log.text);
        assert_eq!(log.bytes, 10);
        assert!(!log.truncated);
    }

    #[test]
    fn the_start_of_a_log_is_kept_apart_from_its_captured_end() {
        let path = std::env::temp_dir().join(format!(
            "formal-lec-harness-log-head-{}",
            std::process::id()
        ));
        let read = |contents: &str| {
            std::fs::write(&path, contents).expect("log");
            let log = Log::read(&path).expect("read back");
            std::fs::remove_file(&path).expect("remove");
            log
        };

        let padding = "padding line\n".repeat(90_000);
        assert!(padding.len() as u64 > CAPTURE_BYTES);
        let log = read(&format!("first line\n{padding}final line\n"));
        // The captured end no longer reaches the first line. The start does.
        assert!(!log.capture_complete);
        assert_eq!(log.text.len() as u64, CAPTURE_BYTES);
        assert!(!log.text.contains("first line"));
        assert!(log.text.ends_with("final line\n"));
        assert!(log.head.starts_with("first line\npadding line\n"));
        // The start is bounded and ends on the last line that fits whole.
        let bound = HEAD_BYTES as usize;
        let whole_lines = (bound - "first line\n".len()) / "padding line\n".len();
        assert_eq!(
            log.head.len(),
            "first line\n".len() + whole_lines * "padding line\n".len()
        );
        assert!(log.head.len() < bound);
        assert!(log.head.ends_with("padding line\n"));

        // A stream that fits is kept whole, with or without a final newline.
        let fits = "x".repeat(bound);
        assert_eq!(read(&fits).head, fits);
        // A first line that the bound would cut is not read short.
        assert_eq!(read(&"x".repeat(bound + 1)).head, "");
    }

    #[test]
    fn a_run_directory_is_unique_and_removed_on_drop() {
        let first = RunDir::create().expect("run directory");
        let second = RunDir::create().expect("run directory");
        assert_ne!(first.path, second.path);
        first.write("file", "contents").expect("write");
        let path = first.path.clone();
        drop(first);
        assert!(!path.exists());
        assert!(second.path.exists());
    }
}
