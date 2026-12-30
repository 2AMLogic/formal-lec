//! Yosys script generation and log reading.
//!
//! The scripts use documented passes only. `equiv_make`, `equiv_simple`,
//! `equiv_induct` and `equiv_status` compare the two designs. For the witness,
//! `miter -equiv -flatten` joins them into one module whose `trigger` output
//! goes high when an output differs, and `sat` searches it for a concrete
//! input assignment. The miter names every input of the designs `in_<name>`;
//! [`miter_inputs`] takes that prefix off again. [`sequence_script`] makes
//! the same miter over two designs read with their Liberty libraries, with an
//! assertion on the trigger that `sat -seq` proves cycle by cycle from a
//! reset: a black-box second opinion on the bounded sequential checker of
//! the library. [`clocked_sequence_script`] makes it with the clock for an
//! ordinary input that the script fixes at every step, for a design whose
//! flip-flops are clocked through a clock gate. [`induction_script`] makes
//! that miter for `sat -tempinduct`, which proves the assertion for all
//! time or gives up at a limit: the second opinion on the induction checker.
//! [`clocked_induction_script`] makes the clocked miter for the same pass,
//! with the clock fixed in the base case and free in the step.
//! The readers accept only the summary lines those passes print; anything
//! else is left unparsed, so an unrecognized log can never be mistaken for
//! a proof.

use std::collections::BTreeMap;
use std::fmt;

/// The `$equiv` cell counts printed by `equiv_status`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofStatus {
    pub total: usize,
    pub proven: usize,
    pub unproven: usize,
}

/// The result of the `sat` witness search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatOutcome {
    /// A model was found: the shown signals with their binary digits.
    Model(BTreeMap<String, String>),
    /// The proof held: no input assignment raises the trigger.
    NoModel,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptError {
    NotAnIdentifier { module: String },
    NotAFileName { name: String },
}

impl fmt::Display for ScriptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScriptError::NotAnIdentifier { module } => {
                write!(f, "`{module}` is not a plain Verilog identifier")
            }
            ScriptError::NotAFileName { name } => {
                write!(f, "`{name}` is not a plain file name")
            }
        }
    }
}

impl std::error::Error for ScriptError {}

/// The prefix `miter` puts in front of every input of the compared designs.
pub const MITER_INPUT_PREFIX: &str = "in_";
/// The one output of the miter: high when an output of the designs differs.
pub const MITER_TRIGGER: &str = "trigger";

/// The script that proves or refutes the equivalence of the two modules.
pub fn prove_script(gold: &str, gate: &str, induction_steps: u32) -> Result<String, ScriptError> {
    let mut script = stashed_designs(gold, gate)?;
    script.push_str("equiv_make ref dut equiv\n");
    script.push_str("hierarchy -top equiv\n");
    script.push_str("equiv_simple\n");
    script.push_str(&format!("equiv_induct -seq {induction_steps}\n"));
    script.push_str("equiv_status\n");
    Ok(script)
}

/// The script that searches for a concrete input assignment on which an
/// output of the two modules differs.
///
/// The miter is built from the two designs themselves, `ref` and `dut`. Both
/// are gone once the `equiv_make` and `hierarchy -top equiv` lines of
/// [`prove_script`] have run, so the two scripts share only the lines before
/// those.
pub fn witness_script(gold: &str, gate: &str) -> Result<String, ScriptError> {
    let mut script = stashed_designs(gold, gate)?;
    script.push_str(
        "miter -equiv -flatten ref dut miter\n\
         hierarchy -top miter\n\
         sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n",
    );
    Ok(script)
}

/// The lines both scripts start with: each design read, flattened and copied
/// into one design as the modules `ref` and `dut`.
fn stashed_designs(gold: &str, gate: &str) -> Result<String, ScriptError> {
    for module in [gold, gate] {
        plain_identifier(module)?;
    }
    Ok(format!(
        "read_verilog gate.v\n\
         hierarchy -top {gate}\n\
         flatten\n\
         design -stash dut\n\
         read_verilog gold.v\n\
         hierarchy -top {gold}\n\
         flatten\n\
         design -stash ref\n\
         design -copy-from ref -as ref {gold}\n\
         design -copy-from dut -as dut {gate}\n"
    ))
}

/// Reject anything but a plain Verilog identifier, which is safe to place on
/// a script line.
pub(super) fn plain_identifier(module: &str) -> Result<(), ScriptError> {
    let mut chars = module.chars();
    let head_ok = matches!(chars.next(), Some('$' | '_' | 'a'..='z' | 'A'..='Z'));
    if !head_ok || !chars.all(|ch| matches!(ch, '$' | '_' | 'a'..='z' | 'A'..='Z' | '0'..='9')) {
        return Err(ScriptError::NotAnIdentifier {
            module: module.to_string(),
        });
    }
    Ok(())
}

/// Reject anything but a plain file name, which is safe to place on a script
/// line: no directory, no blank, and nothing before it that an option
/// could start with.
pub(super) fn plain_file_name(name: &str) -> Result<(), ScriptError> {
    let mut chars = name.chars();
    let head_ok = matches!(
        chars.next(),
        Some('$' | '_' | '.' | 'a'..='z' | 'A'..='Z' | '0'..='9')
    );
    if !head_ok
        || !chars.all(|ch| matches!(ch, '$' | '_' | '.' | '-' | 'a'..='z' | 'A'..='Z' | '0'..='9'))
    {
        return Err(ScriptError::NotAFileName {
            name: name.to_string(),
        });
    }
    Ok(())
}

/// Read the last `equiv_status` summary in `log`.
///
/// Both published wordings of the counts are recognized: the current one,
/// `Of those cells N are proven and M are unproven.`, and the earlier one that
/// splits the unproven cells into those proven not equivalent and those that
/// remain unproven.
pub fn parse_proof_status(log: &str) -> Option<ProofStatus> {
    let start = log.rfind("Executing EQUIV_STATUS pass")?;
    let mut lines = log[start..].lines().skip(1);
    let mut header = lines.next()?.strip_prefix("Found ")?.split_whitespace();
    let total: usize = header.next()?.parse().ok()?;
    if (header.next(), header.next(), header.next()) != (Some("$equiv"), Some("cells"), Some("in"))
    {
        return None;
    }
    let mut counts = lines
        .next()?
        .trim()
        .strip_prefix("Of those cells ")?
        .split_whitespace();
    let proven: usize = counts.next()?.parse().ok()?;
    if (counts.next(), counts.next()) != (Some("are"), Some("proven")) {
        return None;
    }
    let unproven = match counts.next() {
        Some("and") => {
            let unproven: usize = counts.next()?.parse().ok()?;
            if (counts.next(), counts.next()) != (Some("are"), Some("unproven.")) {
                return None;
            }
            unproven
        }
        Some("to") => {
            if counts.next()? != "be" || counts.next()? != "equivalent." {
                return None;
            }
            let not_equivalent =
                parse_legacy_count(lines.next()?, "are proven to be not equivalent.")?;
            let remaining = parse_legacy_count(lines.next()?, "remain unproven.")?;
            not_equivalent + remaining
        }
        _ => return None,
    };
    let status = ProofStatus {
        total,
        proven,
        unproven,
    };
    (status.proven.checked_add(status.unproven) == Some(total)).then_some(status)
}

fn parse_legacy_count(line: &str, suffix: &str) -> Option<usize> {
    let line = line.trim().strip_prefix("Of those cells ")?;
    let (count, rest) = line.split_once(' ')?;
    (rest == suffix).then(|| count.parse().ok()).flatten()
}

/// Read the last `sat` result in `log` together with its shown signals.
pub fn parse_sat_model(log: &str) -> Option<SatOutcome> {
    let tail = &log[log.rfind("Executing SAT pass")?..];
    let (table_start, result) = tail
        .split_inclusive('\n')
        .scan(0usize, |offset, line| {
            let start = *offset;
            *offset += line.len();
            Some((start, line.trim_end_matches(['\r', '\n'])))
        })
        .find(|(_, line)| line.starts_with("SAT proof finished - "))?;
    if result.contains("no model found") {
        return Some(SatOutcome::NoModel);
    }
    if !result.contains("model found") {
        return None;
    }
    let mut lines = tail[table_start + result.len()..]
        .lines()
        .skip_while(|line| !line.contains("Signal Name"));
    lines.next()?;
    if !lines.next()?.contains('-') {
        return None;
    }
    let mut signals = BTreeMap::new();
    for line in lines.take_while(|line| !line.trim().is_empty()) {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() < 4 {
            return None;
        }
        signals.insert(
            tokens[0].trim_start_matches('\\').to_string(),
            tokens[tokens.len() - 1].to_string(),
        );
    }
    (!signals.is_empty()).then_some(SatOutcome::Model(signals))
}

/// The longest version line that is kept.
const VERSION_BYTES: usize = 200;

/// Read the version line of a Yosys log: the first line that starts with
/// `Yosys ` and a digit, such as `Yosys 0.71 (git sha1 b4c586fd3, ...)`.
///
/// Yosys prints the line under its banner, before it reads the script, so a
/// run that aborts still shows it. A run that completes prints it again at
/// the end. The line is kept without its indentation and cut to at most
/// [`VERSION_BYTES`] bytes.
pub fn parse_version(log: &str) -> Option<String> {
    let line = log.lines().map(str::trim).find(|line| {
        line.strip_prefix("Yosys ")
            .is_some_and(|release| release.starts_with(|first: char| first.is_ascii_digit()))
    })?;
    let mut end = line.len().min(VERSION_BYTES);
    while !line.is_char_boundary(end) {
        end -= 1;
    }
    Some(line[..end].to_string())
}

/// The inputs a SAT model of the miter assigns, under the names the designs
/// declare, with their binary digits.
///
/// Exactly one `in_` is taken off each signal, so `in_in_a` is the input
/// `in_a` and `in_trigger` is an input called `trigger`. The miter's own
/// `trigger` output is left out. The error is the first signal that is neither
/// that output nor a prefixed name. Whether each name is an input of the
/// designs is for the caller to check.
pub fn miter_inputs(model: &BTreeMap<String, String>) -> Result<BTreeMap<&str, &str>, &str> {
    model
        .iter()
        .filter(|(signal, _)| *signal != MITER_TRIGGER)
        .map(|(signal, digits)| {
            signal
                .strip_prefix(MITER_INPUT_PREFIX)
                .filter(|name| !name.is_empty())
                .map(|name| (name, digits.as_str()))
                .ok_or(signal.as_str())
        })
        .collect()
}

/// What the `sat` pass concluded about a sequence of cycles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SequenceOutcome {
    /// No input sequence makes an output of the two designs differ within
    /// the sequence.
    NoDifference,
    /// Some input sequence does.
    Difference,
}

/// The script that compares the outputs of two designs over a sequence of
/// `steps` cycles by bounded model checking, as a black-box second opinion
/// on a bounded check of this crate.
///
/// Each design is read with its own library, `gold.lib` with `gold.v` and
/// `gate.lib` with `gate.v`, and both are flattened and passed through
/// `async2sync`, so that an asynchronous clear or preset acts on the value
/// a register shows in the cycle in which it is active. `miter -equiv
/// -flatten -make_assert` then asserts that the outputs of the two agree,
/// and `sat -seq` proves the assertion in every one of the `steps` cycles.
/// The designs are renamed `gold` and `gate`, so they may share a name.
///
/// `reset` names a one-bit input of the designs, the level that asserts it
/// and for how many cycles from the first it is held, up to the last of the
/// `steps`. Like the bounded
/// check, the script leaves every register without a value to start from
/// free, on each design separately, so a pair that needs a reset differs
/// in the first cycle without one.
pub fn sequence_script(
    gold: &str,
    gate: &str,
    steps: usize,
    reset: Option<(&str, bool, usize)>,
) -> Result<String, ScriptError> {
    let mut script = library_miter(gold, gate, &["gold.lib"], &["gate.lib"], ASYNC_2_SYNC)?;
    script.push_str(&format!("sat -seq {steps}"));
    held_reset(&mut script, reset, 1, steps)?;
    script.push_str(" -prove-asserts m\n");
    Ok(script)
}

/// The pass that makes an asynchronous control act on the value a register
/// shows in the cycle in which it is active.
const ASYNC_2_SYNC: &str = "async2sync";

/// The pass that makes the clock of a flip-flop an ordinary input.
const CLK_2_FFLOGIC: &str = "clk2fflogic";

/// The lines up to the `miter` of the two designs, each read with its
/// `libraries` (`gold.v` with the first list, `gate.v` with the second),
/// flattened and passed through `pass`, as [`sequence_script`],
/// [`clocked_sequence_script`] and [`induction_script`] start them. The
/// designs are renamed `gold` and `gate`, so they may share a name.
fn library_miter(
    gold: &str,
    gate: &str,
    gold_libraries: &[&str],
    gate_libraries: &[&str],
    pass: &str,
) -> Result<String, ScriptError> {
    plain_identifier(gold)?;
    plain_identifier(gate)?;
    let side = |source: &str, module: &str, libraries: &[&str], stash: &str| {
        let mut lines = String::new();
        for library in libraries {
            plain_file_name(library)?;
            lines.push_str(&format!("read_liberty {library}\n"));
        }
        lines.push_str(&format!(
            "read_verilog {source}\nhierarchy -top {module}\nflatten\n{pass}\ndesign -stash {stash}\n"
        ));
        Ok(lines)
    };
    Ok(format!(
        "{}{}\
         design -copy-from gold_side -as gold {gold}\n\
         design -copy-from gate_side -as gate {gate}\n\
         miter -equiv -flatten -make_assert gold gate m\n",
        side("gold.v", gold, gold_libraries, "gold_side")?,
        side("gate.v", gate, gate_libraries, "gate_side")?,
    ))
}

/// Appends the `-set-at` options that hold `reset` for its cycles, `steps`
/// of `sat -seq` to a cycle. No option is written for a step after
/// `last_step`, so a reset held past the run adds nothing to the script.
fn held_reset(
    script: &mut String,
    reset: Option<(&str, bool, usize)>,
    steps: usize,
    last_step: usize,
) -> Result<(), ScriptError> {
    if let Some((input, active_high, cycles)) = reset {
        plain_identifier(input)?;
        for step in 1..=cycles.saturating_mul(steps).min(last_step) {
            script.push_str(&format!(
                " -set-at {step} {MITER_INPUT_PREFIX}{input} {}",
                u8::from(active_high)
            ));
        }
    }
    Ok(())
}

/// The edge of the clock that the flip-flops of a design take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Edge {
    /// The clock rises at the edge: it is low before it.
    Rising,
    /// The clock falls at the edge: it is high before it.
    Falling,
}

impl Edge {
    /// The level the clock rests at in a cycle before its edge.
    fn idle(self) -> u8 {
        match self {
            Edge::Rising => 0,
            Edge::Falling => 1,
        }
    }
}

/// The script that compares the outputs of two designs over a sequence of
/// cycles with the clock for an ordinary input, as a black-box second
/// opinion on the bounded check of this crate for a design whose flip-flops
/// are clocked through a clock gate.
///
/// The miter is that of [`sequence_script`], except that each side is read
/// from the libraries of its list rather than `gold.lib` and `gate.lib`,
/// and is passed through `clk2fflogic` instead of `async2sync`. That pass
/// gives every flip-flop a register that takes the edge of its clock
/// between one step and the next, with the data of the step before and the
/// reset value when the reset was active at the step before, and every
/// latch a register that loads at each step at which it is transparent.
/// The clock is then an input like any other, so a gated clock has its
/// effect.
///
/// `clock` names that input and the edge the flip-flops take. The script
/// fixes it at every one of the `steps` steps: at its level before the edge
/// at each odd step and at the other at each even step, so that it makes
/// its edge between each odd step and the even step after it. Two steps
/// are then one cycle of the bounded check: the registers first show the
/// values of cycle `k` at the even step `2k`, the inputs of cycle `k` are
/// those of the odd step `2k + 1`, and cycle 0 is step 1, where the
/// registers start. So a check to depth `d` is `2d + 1` steps.
///
/// That the two agree (no difference over `2d + 1` steps when the checker
/// reports the pair bounded equivalent to depth `d`, and for a first
/// difference at cycle `N` none over `2N - 1` steps and one over `2N + 1`,
/// a difference in a register first shown at the even step `2N`) is
/// measured on the clock-gated fixtures, not claimed for every pair. The
/// checker has one value of each input in a cycle, while here an input may
/// change between the two steps. So an asynchronous clear or preset can
/// pulse at an even step alone, a run the checker does not have, and a pair
/// it reports bounded equivalent can then differ here.
///
/// Every register starts at 0. The checker starts a register with neither a
/// `clear` nor a `preset` free, so the two compare a pair with such a
/// register alike only when the reset gives every register its value.
/// `reset` names the one-bit input held for its cycles as in
/// [`sequence_script`], here for both steps of each, as far as the run
/// goes. Every other input is
/// free at every step, so the enable a latch holds is read at another step
/// than the data: a gate with no latch, or with its latch transparent on
/// the other phase, is refuted.
pub fn clocked_sequence_script(
    gold: &str,
    gate: &str,
    gold_libraries: &[&str],
    gate_libraries: &[&str],
    steps: usize,
    clock: (&str, Edge),
    reset: Option<(&str, bool, usize)>,
) -> Result<String, ScriptError> {
    let mut script = library_miter(gold, gate, gold_libraries, gate_libraries, CLK_2_FFLOGIC)?;
    script.push_str(&format!("sat -seq {steps} -set-init-zero"));
    let (input, edge) = clock;
    plain_identifier(input)?;
    clock_pattern(&mut script, input, edge.idle(), steps);
    held_reset(&mut script, reset, 2, steps)?;
    script.push_str(" -prove-asserts m\n");
    Ok(script)
}

/// Appends the `-set-at` options that give the clock its pattern over steps
/// `1` to `last_step`: at the level before the edge at each odd step and at
/// the other at each even one, so that the edge comes between each odd step
/// and the even step after it.
fn clock_pattern(script: &mut String, input: &str, idle: u8, last_step: usize) {
    for step in 1..=last_step {
        let level = if step % 2 == 1 { idle } else { 1 - idle };
        script.push_str(&format!(
            " -set-at {step} {MITER_INPUT_PREFIX}{input} {level}"
        ));
    }
}

/// The script that proves or refutes the equivalence of two designs for
/// all time by temporal induction, as a black-box second opinion on the
/// induction checker of this crate.
///
/// The miter is that of [`sequence_script`], and `sat -tempinduct` proves
/// its assertion by induction from `-seq 1`, the shortest sequence the
/// asynchronous controls of `async2sync` need, trying lengths up to
/// `max_steps`. `reset` names the one-bit input held for its cycles, as
/// there.
pub fn induction_script(
    gold: &str,
    gate: &str,
    max_steps: usize,
    reset: Option<(&str, bool, usize)>,
) -> Result<String, ScriptError> {
    let mut script = library_miter(gold, gate, &["gold.lib"], &["gate.lib"], ASYNC_2_SYNC)?;
    script.push_str(&format!("sat -tempinduct -seq 1 -maxsteps {max_steps}"));
    held_reset(&mut script, reset, 1, usize::MAX)?;
    script.push_str(" -prove-asserts m\n");
    Ok(script)
}

/// The script that proves or refutes the equivalence of two designs for
/// all time by temporal induction, with the clock for an ordinary input,
/// as a black-box second opinion on the induction checker of this crate
/// for a design whose flip-flops are clocked through a clock gate.
///
/// The miter is that of [`clocked_sequence_script`]: each side read with
/// the libraries of its list and passed through `clk2fflogic`, so that a
/// gated clock has its effect. `sat -tempinduct` then proves its assertion
/// by induction from `-seq 1`, trying lengths up to `max_steps`, and ends
/// as [`induction_script`] does: proven, the base case failed or the limit
/// reached. The base case of a length `k` runs the steps `1` to `k + 1`.
///
/// The base case and the step treat the clock differently, as a `-set-at`
/// option reaches only the base case of `sat -tempinduct`:
///
/// - **Base case.** Every register starts at 0, the reset is held for both
///   steps of its cycle, as in [`clocked_sequence_script`], and the clock
///   makes its pattern: at the level before the edge at each odd step and
///   at the other at each even one, fixed with a `-set-at` for each of the
///   steps `1` to `max_steps + 1`. No step of any base case of the run
///   leaves the clock free. The base case is then the run of
///   [`clocked_sequence_script`], as long as the induction needs, and what
///   it shows is what is measured there: an input may change between the
///   two steps of a cycle, and a register starts at 0 where the checker
///   starts one without a `clear` or a `preset` free.
/// - **Step.** The state at the first step and every input at every step
///   are free, the clock included, so a proven step holds for every clock
///   behaviour, the pattern above among them.
///
/// A proof therefore covers every run from reset under the clock pattern,
/// which is the cycle model of the checker, and a base-case failure is a
/// difference in such a run. `clock` and `reset` are as in
/// [`clocked_sequence_script`].
pub fn clocked_induction_script(
    gold: &str,
    gate: &str,
    gold_libraries: &[&str],
    gate_libraries: &[&str],
    max_steps: usize,
    clock: (&str, Edge),
    reset: Option<(&str, bool, usize)>,
) -> Result<String, ScriptError> {
    let mut script = library_miter(gold, gate, gold_libraries, gate_libraries, CLK_2_FFLOGIC)?;
    script.push_str(&format!(
        "sat -tempinduct -seq 1 -maxsteps {max_steps} -set-init-zero"
    ));
    let (input, edge) = clock;
    plain_identifier(input)?;
    clock_pattern(&mut script, input, edge.idle(), max_steps + 1);
    held_reset(&mut script, reset, 2, usize::MAX)?;
    script.push_str(" -prove-asserts m\n");
    Ok(script)
}

/// Read the last line that says how the `sat -tempinduct` pass ended. Only
/// its three summary lines are recognized, so an aborted or unrecognized log
/// is never mistaken for an answer.
pub fn parse_induction_outcome(log: &str) -> Option<InductionOutcome> {
    let tail = &log[log.rfind("Executing SAT pass")?..];
    tail.lines().rev().find_map(|line| {
        if line.contains("Induction step proven: SUCCESS!") {
            Some(InductionOutcome::Proved)
        } else if line.contains("proof finished - model found for base case: FAIL!") {
            Some(InductionOutcome::BaseCaseFailed)
        } else if line.contains("Reached maximum number of time steps -> proof failed.") {
            Some(InductionOutcome::Unfinished)
        } else {
            None
        }
    })
}

/// What the `sat -tempinduct` pass concluded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InductionOutcome {
    /// The base case and the step both held at some induction length.
    Proved,
    /// The base case failed at some length: a run from the reset cycles
    /// shows a difference.
    BaseCaseFailed,
    /// The step failed at every length up to the limit.
    Unfinished,
}

/// Read the last `sat` result in `log`. Only the two summary lines the pass
/// prints for a proof are recognized, so an aborted or unrecognized log is
/// never mistaken for an answer.
pub fn parse_sequence_outcome(log: &str) -> Option<SequenceOutcome> {
    let tail = &log[log.rfind("Executing SAT pass")?..];
    let line = tail
        .lines()
        .rev()
        .find(|line| line.contains("SAT proof finished - "))?;
    match line.split("SAT proof finished - ").nth(1)?.trim() {
        "no model found: SUCCESS!" => Some(SequenceOutcome::NoDifference),
        "model found: FAIL!" => Some(SequenceOutcome::Difference),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CURRENT: &str = "\
7. Executing EQUIV_STATUS pass.
Found 5 $equiv cells in equiv:
  Of those cells 4 are proven and 1 are unproven.
  Unproven $equiv $auto$equiv_make.cc:258:find_same_wires$15: \\cout_gold \\cout_gate
Found a total of 1 unproven $equiv cells.
";

    const LEGACY: &str = "\
7. Executing EQUIV_STATUS pass.
Found 10 $equiv cells in equiv:
  Of those cells 9 are proven to be equivalent.
  Of those cells 0 are proven to be not equivalent.
  Of those cells 1 remain unproven.
  Unproven $equiv $auto$equiv_make.cc:258:find_same_wires$15: \\y_gold \\y_gate
Found a total of 1 unproven $equiv cells.
";

    #[test]
    fn the_status_counts_are_read_from_the_last_equiv_status_block() {
        let proven = CURRENT.replace(
            "4 are proven and 1 are unproven",
            "5 are proven and 0 are unproven",
        );
        assert_eq!(
            parse_proof_status(&proven),
            Some(ProofStatus {
                total: 5,
                proven: 5,
                unproven: 0
            })
        );
        assert_eq!(
            parse_proof_status(CURRENT),
            Some(ProofStatus {
                total: 5,
                proven: 4,
                unproven: 1
            })
        );
        assert_eq!(
            parse_proof_status(LEGACY),
            Some(ProofStatus {
                total: 10,
                proven: 9,
                unproven: 1
            })
        );
        let refuted = LEGACY
            .replace(
                "0 are proven to be not equivalent",
                "1 are proven to be not equivalent",
            )
            .replace("Found 10 $equiv", "Found 11 $equiv");
        assert_eq!(
            parse_proof_status(&refuted),
            Some(ProofStatus {
                total: 11,
                proven: 9,
                unproven: 2
            })
        );
        assert_eq!(
            parse_proof_status(&LEGACY.replace("Found 10 $equiv", "Found 9 $equiv")),
            None
        );
        assert_eq!(
            parse_proof_status(&format!("{CURRENT}noise{LEGACY}")),
            parse_proof_status(LEGACY)
        );
        assert_eq!(
            parse_proof_status(&format!("{LEGACY}{CURRENT}")),
            parse_proof_status(CURRENT)
        );
    }

    #[test]
    fn an_unrecognized_status_is_not_a_proof() {
        assert_eq!(parse_proof_status(""), None);
        assert_eq!(parse_proof_status("Found 5 $equiv cells in equiv:\n  Of those cells 4 are proven and 1 are unproven.\n"), None);
        for broken in [
            "Executing EQUIV_STATUS pass.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n  Of those cells 3 are proven and 1 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n  Of those cells 5 are proven and 0 are unproven\n",
            "Executing EQUIV_STATUS pass.\nFound five $equiv cells in equiv:\n  Of those cells 5 are proven and 0 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 cells in equiv:\n  Of those cells 5 are proven and 0 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 10 $equiv cells in equiv:\n  Of those cells 9 are proven to be equivalent.\n  Of those cells 0 remain unproven.\n",
        ] {
            assert_eq!(parse_proof_status(broken), None, "{broken}");
        }
    }

    #[test]
    fn the_sat_table_is_read_into_named_binary_digits() {
        const LOG: &str = "\
13. Executing SAT pass (solving SAT problems in the circuit).
Solving problem with 1133 variables and 2932 clauses..
SAT proof finished - model found: FAIL!

  Signal Name             Dec       Hex           Bin
  --------------- ----------- --------- -------------
  \\in_data                 32        20      00100000
  \\in_sel                   4         4           100
  \\trigger                  1         1             1

End of script. Logfile hash: 96c9b7be88, time: 0.01s, user: 0.01s, system: 0.00s
";
        let mut expected = BTreeMap::new();
        expected.insert("in_data".to_string(), "00100000".to_string());
        expected.insert("in_sel".to_string(), "100".to_string());
        expected.insert("trigger".to_string(), "1".to_string());
        assert_eq!(parse_sat_model(LOG), Some(SatOutcome::Model(expected)));
        assert_eq!(
            parse_sat_model("14. Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 4 variables.\nSAT proof finished - no model found: SUCCESS!\n"),
            Some(SatOutcome::NoModel)
        );
        assert_eq!(parse_sat_model(""), None);
        assert_eq!(parse_sat_model("Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 4 variables.\nSAT proof finished - time limit reached\n"), None);
        assert_eq!(parse_sat_model("Executing SAT pass (solving SAT problems in the circuit).\nSAT proof finished - model found: FAIL!\n\n  Signal Name             Dec       Hex           Bin\n\n"), None);
        assert_eq!(parse_sat_model(&format!("{LOG}13. Executing SAT pass (solving SAT problems in the circuit).\nSAT proof finished - no model found: SUCCESS!\n")), Some(SatOutcome::NoModel));
    }

    #[test]
    fn the_version_line_is_read_from_under_the_banner_and_bounded() {
        const LINE: &str =
            "Yosys 0.71 (git sha1 b4c586fd3, Release, Clang /usr/bin/clang++ 22.1.0)";
        let aborted = format!(
            "\n /{rule}\\\n |  yosys -- Yosys Open SYnthesis Suite  |\n \\{rule}/\n {LINE}\n\n\
             -- Executing script file `witness.ys' --\n\n1. Executing Verilog-2005 frontend: gate.v\n",
            rule = "-".repeat(36)
        );
        assert_eq!(parse_version(&aborted), Some(LINE.to_string()));
        let completed = format!("{aborted}End of script. Logfile hash: 3670dd9f7d\n{LINE}\n");
        assert_eq!(parse_version(&completed), Some(LINE.to_string()));
        // A capture that starts after the banner still ends in the line.
        assert_eq!(
            parse_version(&format!(
                "9. Executing SAT pass.\n{LINE}\nTime spent: 1 sec\n"
            )),
            Some(LINE.to_string())
        );
        assert_eq!(
            parse_version("Yosys 0.9+4081 (git sha1 862e84eb)\r\n"),
            Some("Yosys 0.9+4081 (git sha1 862e84eb)".to_string())
        );

        for unversioned in [
            "",
            "7. Executing EQUIV_STATUS pass.\n",
            " |  yosys -- Yosys Open SYnthesis Suite  |\n",
            "Yosys\n",
            "Yosys Open SYnthesis Suite\n",
            "yosys 0.71\n",
            "ERROR: Yosys 0.71 aborted\n",
        ] {
            assert_eq!(parse_version(unversioned), None, "{unversioned:?}");
        }

        let long = format!("Yosys 0.71 (git sha1 b4c586fd3, {})", "x".repeat(600));
        let kept = parse_version(&long).expect("a version");
        assert_eq!(kept.len(), VERSION_BYTES);
        assert!(long.starts_with(&kept));
        // The cut never splits a character.
        let wide = format!("Yosys 0.71 {}", "é".repeat(300));
        let kept = parse_version(&wide).expect("a version");
        assert_eq!(kept.len(), VERSION_BYTES - 1);
        assert!(wide.starts_with(&kept));
    }

    fn model(rows: &[(&str, &str)]) -> BTreeMap<String, String> {
        rows.iter()
            .map(|(signal, digits)| (signal.to_string(), digits.to_string()))
            .collect()
    }

    #[test]
    fn miter_signals_lose_exactly_one_input_prefix() {
        let shown = model(&[("in_data", "00100000"), ("in_sel", "100"), ("trigger", "1")]);
        assert_eq!(
            miter_inputs(&shown),
            Ok([("data", "00100000"), ("sel", "100")].into_iter().collect())
        );

        // Inputs that carry the prefix, or the name of the output, themselves.
        let prefixed = model(&[
            ("in_in_", "10"),
            ("in_in_a", "1"),
            ("in_trigger", "0"),
            ("trigger", "1"),
        ]);
        assert_eq!(
            miter_inputs(&prefixed),
            Ok([("in_", "10"), ("in_a", "1"), ("trigger", "0")]
                .into_iter()
                .collect())
        );

        assert_eq!(
            miter_inputs(&model(&[("trigger", "1")])),
            Ok(BTreeMap::new())
        );
        assert_eq!(miter_inputs(&BTreeMap::new()), Ok(BTreeMap::new()));
        for stray in ["data", "cout", "in", "in_", "IN_a", "gold_y", "\\in_a"] {
            let shown = model(&[("in_a", "1"), (stray, "0"), ("trigger", "1")]);
            assert_eq!(miter_inputs(&shown), Err(stray), "{stray}");
        }
    }

    #[test]
    fn scripts_name_both_modules_once_and_reject_anything_else() {
        let prove = prove_script("mux4_tree", "mux4_decoder", 4).unwrap();
        assert_eq!(
            prove,
            "read_verilog gate.v\n\
             hierarchy -top mux4_decoder\n\
             flatten\n\
             design -stash dut\n\
             read_verilog gold.v\n\
             hierarchy -top mux4_tree\n\
             flatten\n\
             design -stash ref\n\
             design -copy-from ref -as ref mux4_tree\n\
             design -copy-from dut -as dut mux4_decoder\n\
             equiv_make ref dut equiv\n\
             hierarchy -top equiv\n\
             equiv_simple\n\
             equiv_induct -seq 4\n\
             equiv_status\n"
        );
        let witness = witness_script("mux4_tree", "mux4_decoder").unwrap();
        assert_eq!(
            witness,
            "read_verilog gate.v\n\
             hierarchy -top mux4_decoder\n\
             flatten\n\
             design -stash dut\n\
             read_verilog gold.v\n\
             hierarchy -top mux4_tree\n\
             flatten\n\
             design -stash ref\n\
             design -copy-from ref -as ref mux4_tree\n\
             design -copy-from dut -as dut mux4_decoder\n\
             miter -equiv -flatten ref dut miter\n\
             hierarchy -top miter\n\
             sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n"
        );
        assert_eq!(
            witness
                .lines()
                .filter(|line| line.contains("mux4_tree"))
                .count(),
            2
        );
        assert_eq!(
            witness
                .lines()
                .filter(|line| line.contains("mux4_decoder"))
                .count(),
            2
        );
        for odd in ["top; equiv_make", "a b", "", "9bit", "x\nread_verilog"] {
            assert_eq!(
                prove_script(odd, "gate", 4),
                Err(ScriptError::NotAnIdentifier {
                    module: odd.to_string()
                })
            );
            assert_eq!(
                witness_script("gold", odd),
                Err(ScriptError::NotAnIdentifier {
                    module: odd.to_string()
                })
            );
        }
        assert!(prove_script("$_u1", "$_u2", 1).is_ok());
    }

    const PROVED: &str = "12. Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 585 variables and 1505 clauses..\nSAT proof finished - no model found: SUCCESS!\n";
    const REFUTED: &str = "12. Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 901 variables and 2335 clauses..\nSAT proof finished - model found: FAIL!\n\n  Signal Name             Dec       Hex           Bin\n";

    #[test]
    fn the_sequence_script_reads_each_side_with_its_library_and_proves_every_cycle() {
        let script = sequence_script("counter", "counter", 21, Some(("rst_n", false, 1))).unwrap();
        assert_eq!(
            script,
            "read_liberty gold.lib\nread_verilog gold.v\nhierarchy -top counter\nflatten\n\
             async2sync\ndesign -stash gold_side\nread_liberty gate.lib\nread_verilog gate.v\n\
             hierarchy -top counter\nflatten\nasync2sync\ndesign -stash gate_side\n\
             design -copy-from gold_side -as gold counter\n\
             design -copy-from gate_side -as gate counter\n\
             miter -equiv -flatten -make_assert gold gate m\n\
             sat -seq 21 -set-at 1 in_rst_n 0 -prove-asserts m\n"
        );
        let script = sequence_script("a", "b", 1, Some(("rst", true, 2))).unwrap();
        // The second cycle of the reset is past the run.
        assert!(script.ends_with("sat -seq 1 -set-at 1 in_rst 1 -prove-asserts m\n"));
        let script = sequence_script("a", "b", 4, None).unwrap();
        assert!(script.ends_with("sat -seq 4 -prove-asserts m\n"));
        assert!(sequence_script("a", "not a name", 4, None).is_err());
        assert!(sequence_script("a", "b", 4, Some(("in rst", true, 1))).is_err());
    }

    #[test]
    fn the_clocked_sequence_script_fixes_the_clock_at_every_step() {
        let (rising, falling) = (Edge::Rising, Edge::Falling);
        let script = clocked_sequence_script(
            "enable",
            "enable",
            &["gold_cells.lib"],
            &["gate_cells.lib", "clock_gate_cells.lib"],
            5,
            ("clk", rising),
            Some(("rst_n", false, 1)),
        )
        .unwrap();
        assert_eq!(
            script,
            "read_liberty gold_cells.lib\nread_verilog gold.v\nhierarchy -top enable\nflatten\n\
             clk2fflogic\ndesign -stash gold_side\nread_liberty gate_cells.lib\n\
             read_liberty clock_gate_cells.lib\nread_verilog gate.v\nhierarchy -top enable\n\
             flatten\nclk2fflogic\ndesign -stash gate_side\n\
             design -copy-from gold_side -as gold enable\n\
             design -copy-from gate_side -as gate enable\n\
             miter -equiv -flatten -make_assert gold gate m\n\
             sat -seq 5 -set-init-zero -set-at 1 in_clk 0 -set-at 2 in_clk 1 -set-at 3 in_clk 0 \
             -set-at 4 in_clk 1 -set-at 5 in_clk 0 -set-at 1 in_rst_n 0 -set-at 2 in_rst_n 0 \
             -prove-asserts m\n"
        );
        // The mirror for the falling edge, with the reset held for two cycles.
        let script = clocked_sequence_script(
            "a",
            "b",
            &["g.lib"],
            &["t.lib"],
            4,
            ("ck", falling),
            Some(("rst", true, 2)),
        )
        .unwrap();
        assert!(script.ends_with(
            "sat -seq 4 -set-init-zero -set-at 1 in_ck 1 -set-at 2 in_ck 0 -set-at 3 in_ck 1 \
             -set-at 4 in_ck 0 -set-at 1 in_rst 1 -set-at 2 in_rst 1 -set-at 3 in_rst 1 \
             -set-at 4 in_rst 1 -prove-asserts m\n"
        ));
        let script = clocked_sequence_script("a", "b", &[], &[], 1, ("ck", rising), None).unwrap();
        assert!(script.starts_with("read_verilog gold.v\nhierarchy -top a\nflatten\nclk2fflogic\n"));
        assert!(script.ends_with("sat -seq 1 -set-init-zero -set-at 1 in_ck 0 -prove-asserts m\n"));
        assert_ne!(rising.idle(), falling.idle());
        // A reset held past the run is cut at its last step, also when twice
        // its cycles does not fit in a `usize`.
        for cycles in [10_000, usize::MAX / 2 + 1, usize::MAX] {
            let reset = Some(("rst", true, cycles));
            let script =
                clocked_sequence_script("a", "b", &[], &[], 1, ("ck", rising), reset).unwrap();
            assert!(
                script.ends_with(
                    "sat -seq 1 -set-init-zero -set-at 1 in_ck 0 -set-at 1 in_rst 1 \
                     -prove-asserts m\n"
                ),
                "{cycles}: {script}"
            );
        }

        for (gate, clock, reset) in [
            ("not a name", ("ck", rising), None),
            ("b", ("in ck", rising), None),
            ("b", ("ck", rising), Some(("in rst", true, 1))),
        ] {
            assert!(
                clocked_sequence_script("a", gate, &["g.lib"], &["t.lib"], 4, clock, reset)
                    .is_err(),
                "{gate} {clock:?} {reset:?}"
            );
        }
        for odd in ["../g.lib", "/tmp/g.lib", "g lib", "-g.lib", ""] {
            let error = Err(ScriptError::NotAFileName {
                name: odd.to_string(),
            });
            assert_eq!(
                clocked_sequence_script("a", "b", &[odd], &["t.lib"], 4, ("ck", rising), None),
                error,
                "gold {odd:?}"
            );
            assert_eq!(
                clocked_sequence_script("a", "b", &["g.lib"], &[odd], 4, ("ck", rising), None),
                error,
                "gate {odd:?}"
            );
        }
        assert!(plain_file_name("gold_cells.lib").is_ok());
        assert!(plain_file_name("cells-1.2_LIB").is_ok());
        for odd in ["", "-x", "a/b", "a\\b", "a b", "a\tb", "é"] {
            assert_eq!(
                plain_file_name(odd),
                Err(ScriptError::NotAFileName {
                    name: odd.to_string()
                }),
                "{odd:?}"
            );
        }
    }

    #[test]
    fn the_sequence_outcome_is_read_from_the_last_sat_proof_line() {
        assert_eq!(
            parse_sequence_outcome(PROVED),
            Some(SequenceOutcome::NoDifference)
        );
        assert_eq!(
            parse_sequence_outcome(REFUTED),
            Some(SequenceOutcome::Difference)
        );
        assert_eq!(
            parse_sequence_outcome(&format!("{REFUTED}{PROVED}")),
            Some(SequenceOutcome::NoDifference)
        );
        assert_eq!(
            parse_sequence_outcome("SAT proof finished - no model found: SUCCESS!\n"),
            None
        );
        assert_eq!(
            parse_sequence_outcome(&PROVED.replace("no model found: SUCCESS!", "timeout")),
            None
        );
        assert_eq!(parse_sequence_outcome("WARNING: no sat pass ran\n"), None);
    }

    const INDUCTION_PROVED: &str = "\
7. Executing SAT pass (solving SAT problems in the circuit).
** Trying induction with length 1 **
Base case for induction length 1 proven.
Induction step failed. Incrementing induction length.
** Trying induction with length 2 **
Base case for induction length 2 proven.
Induction step proven: SUCCESS!
";
    const INDUCTION_BASE_FAILED: &str = "\
7. Executing SAT pass (solving SAT problems in the circuit).
** Trying induction with length 3 **
[base case 3] Solving problem with 1313 variables and 3496 clauses..
SAT temporal induction proof finished - model found for base case: FAIL!
";
    const INDUCTION_UNFINISHED: &str = "\
7. Executing SAT pass (solving SAT problems in the circuit).
** Trying induction with length 1 **
Base case for induction length 1 proven.
Induction step failed. Incrementing induction length.
Reached maximum number of time steps -> proof failed.
";

    #[test]
    fn the_induction_script_makes_the_same_miter_and_proves_it_by_induction() {
        let script = induction_script("counter", "counter", 40, Some(("rst_n", false, 1))).unwrap();
        assert_eq!(
            script,
            "read_liberty gold.lib\nread_verilog gold.v\nhierarchy -top counter\nflatten\n\
             async2sync\ndesign -stash gold_side\nread_liberty gate.lib\nread_verilog gate.v\n\
             hierarchy -top counter\nflatten\nasync2sync\ndesign -stash gate_side\n\
             design -copy-from gold_side -as gold counter\n\
             design -copy-from gate_side -as gate counter\n\
             miter -equiv -flatten -make_assert gold gate m\n\
             sat -tempinduct -seq 1 -maxsteps 40 -set-at 1 in_rst_n 0 -prove-asserts m\n"
        );
        let script = induction_script("a", "b", 8, Some(("rst", true, 2))).unwrap();
        assert!(script.ends_with(
            "sat -tempinduct -seq 1 -maxsteps 8 -set-at 1 in_rst 1 -set-at 2 in_rst 1 \
             -prove-asserts m\n"
        ));
        let script = induction_script("a", "b", 4, None).unwrap();
        assert!(script.ends_with("sat -tempinduct -seq 1 -maxsteps 4 -prove-asserts m\n"));
        assert!(induction_script("a", "not a name", 4, None).is_err());
        assert!(induction_script("a", "b", 4, Some(("in rst", true, 1))).is_err());
    }

    #[test]
    fn the_clocked_induction_script_fixes_the_clock_in_the_base_case_only() {
        let (rising, falling) = (Edge::Rising, Edge::Falling);
        let libraries = ["gold_cells.lib", "gate_cells.lib", "clock_gate_cells.lib"];
        let script = clocked_induction_script(
            "enable",
            "enable",
            &libraries,
            &libraries,
            3,
            ("clk", rising),
            Some(("rst_n", false, 1)),
        )
        .unwrap();
        assert_eq!(
            script,
            "read_liberty gold_cells.lib\nread_liberty gate_cells.lib\n\
             read_liberty clock_gate_cells.lib\nread_verilog gold.v\nhierarchy -top enable\n\
             flatten\nclk2fflogic\ndesign -stash gold_side\nread_liberty gold_cells.lib\n\
             read_liberty gate_cells.lib\nread_liberty clock_gate_cells.lib\nread_verilog gate.v\n\
             hierarchy -top enable\nflatten\nclk2fflogic\ndesign -stash gate_side\n\
             design -copy-from gold_side -as gold enable\n\
             design -copy-from gate_side -as gate enable\n\
             miter -equiv -flatten -make_assert gold gate m\n\
             sat -tempinduct -seq 1 -maxsteps 3 -set-init-zero -set-at 1 in_clk 0 \
             -set-at 2 in_clk 1 -set-at 3 in_clk 0 -set-at 4 in_clk 1 -set-at 1 in_rst_n 0 \
             -set-at 2 in_rst_n 0 -prove-asserts m\n"
        );
        // The base case of the last length runs one step past the limit, so
        // the clock is fixed one step past it too; the mirror for the
        // falling edge starts at the other level.
        let script =
            clocked_induction_script("a", "b", &["g.lib"], &["t.lib"], 2, ("ck", falling), None)
                .unwrap();
        assert!(script.ends_with(
            "sat -tempinduct -seq 1 -maxsteps 2 -set-init-zero -set-at 1 in_ck 1 \
             -set-at 2 in_ck 0 -set-at 3 in_ck 1 -prove-asserts m\n"
        ));
        let script = clocked_induction_script("a", "b", &[], &[], 1, ("ck", rising), None).unwrap();
        assert!(script.starts_with("read_verilog gold.v\nhierarchy -top a\nflatten\nclk2fflogic\n"));
        assert!(script.ends_with(
            "sat -tempinduct -seq 1 -maxsteps 1 -set-init-zero -set-at 1 in_ck 0 \
             -set-at 2 in_ck 1 -prove-asserts m\n"
        ));
        assert_ne!(rising.idle(), falling.idle());
        for (gate, clock, reset) in [
            ("not a name", ("ck", rising), None),
            ("b", ("in ck", rising), None),
            ("b", ("ck", rising), Some(("in rst", true, 1))),
        ] {
            assert!(
                clocked_induction_script("a", gate, &["g.lib"], &["t.lib"], 4, clock, reset)
                    .is_err(),
                "{gate} {clock:?} {reset:?}"
            );
        }
        assert_eq!(
            clocked_induction_script("a", "b", &["../g.lib"], &[], 4, ("ck", rising), None),
            Err(ScriptError::NotAFileName {
                name: "../g.lib".to_string()
            })
        );
    }

    #[test]
    fn the_induction_outcome_is_read_from_the_last_summary_line() {
        assert_eq!(
            parse_induction_outcome(INDUCTION_PROVED),
            Some(InductionOutcome::Proved)
        );
        assert_eq!(
            parse_induction_outcome(INDUCTION_BASE_FAILED),
            Some(InductionOutcome::BaseCaseFailed)
        );
        assert_eq!(
            parse_induction_outcome(INDUCTION_UNFINISHED),
            Some(InductionOutcome::Unfinished)
        );
        // A failed step before the proof is no answer, and the answer is
        // the last line.
        assert_eq!(
            parse_induction_outcome(&format!("{INDUCTION_UNFINISHED}{INDUCTION_PROVED}")),
            Some(InductionOutcome::Proved)
        );
        assert_eq!(
            parse_induction_outcome("Induction step proven: SUCCESS!\n"),
            None
        );
        assert_eq!(
            parse_induction_outcome(
                &INDUCTION_PROVED.replace("Induction step proven: SUCCESS!", "timeout")
            ),
            None
        );
    }
}
