//! The Yosys and ABC entry points for mapped netlists.
//!
//! [`YosysOracle::check`] and [`AbcOracle::check`] compare the harness's own
//! pairs, whose Rust models replay a witness. A mapped pair has no model:
//! here the netlists are read with their Liberty libraries, and a witness is
//! replayed by the caller's [evaluator](crate::evaluate) through `replay`.
//!
//! The Yosys comparison runs in phases, each its own process:
//!
//! 1. **Proof.** `equiv_make`, `async2sync`, `equiv_simple`, `equiv_induct`
//!    and `equiv_status` on the two designs. Every `$equiv` cell proven is
//!    an explicit proof.
//! 2. **Witness.** Only for a combinational pair the proof leaves unproven:
//!    `miter -equiv -flatten` and `sat -prove trigger 0`. A model is a
//!    witness; no model is a proof of the whole miter. A sequential pair is
//!    not searched: the miter holds the state of each side apart, so a model
//!    may rest on two states that differ, which the checker never compares.
//! 3. **Replay.** When the checker reports a difference, its witness is
//!    given to `eval` on each side: the primary inputs and the state pins
//!    are set, and the wires of the endpoint are shown. The caller compares
//!    the two readings with the values the checker reports.
//!
//! Only an explicit proof or a witness that replays counts; anything else is
//! `unknown` or `failed`.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use super::abc::{is_network, parse_cec, CecReading};
use super::yosys::{self, ScriptError};
use super::{
    exited, is_executable, AbcOracle, AbcOutcome, Bound, Diagnostics, OracleOutcome, Phase, RunDir,
    YosysOracle,
};
use crate::evaluate::Values;
use crate::logic::{Bit, Signal, SignalMap};
use crate::mapped::Side;
use crate::mapped::Side2;
use crate::verdict::Counterexample;

/// What the mapped entry points compare.
#[derive(Clone, Debug)]
pub struct MappedTarget<'a> {
    pub fixture: &'a str,
    pub gold: &'a Side,
    pub gate: &'a Side,
    /// Whether either side holds a state element.
    pub sequential: bool,
    /// The primary inputs the two sides share, by name and width.
    pub inputs: Vec<(String, usize)>,
}

/// An `eval` query on one side: the signals to set, with their values, and
/// the signals to show.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalQuery {
    pub sets: Vec<(String, String)>,
    pub shows: Vec<String>,
}

/// Replays an assignment of the primary inputs on the two sides. `Ok(Some)`
/// is the differing outputs it produces; `Ok(None)` says the sides agree.
pub type Replay<'a> = &'a dyn Fn(&SignalMap) -> Result<Option<Counterexample>, String>;

/// Which passes proved a pair equivalent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofMethod {
    /// Every `$equiv` cell of `equiv_make` was proven.
    Equiv,
    /// Cells were left unproven and `sat` found no model of the miter.
    Sat,
}

/// The reading of the checker's witness on both sides with `eval`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "result", rename_all = "snake_case")]
pub enum EvalReplay {
    Evaluated {
        gold: Values,
        gate: Values,
        diagnostics: Vec<Diagnostics>,
    },
    Failed {
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum MappedOutcome {
    Skipped {
        reason: String,
    },
    /// Every `$equiv` cell was proven, or the miter has no model.
    ProvenEquivalent {
        method: ProofMethod,
        /// The `$equiv` cells the `equiv_*` passes proved.
        proven_cells: usize,
        /// The `$equiv` cells they left unproven, which only a `sat` proof
        /// then covers.
        unproven_cells: usize,
        diagnostics: Vec<Diagnostics>,
    },
    /// The miter has a model, and the caller's evaluator found differing
    /// outputs under it.
    Mismatch {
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

/// The Yosys comparison of a mapped pair.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MappedYosysReport {
    pub fixture: String,
    pub program: String,
    pub version: Option<String>,
    pub outcome: MappedOutcome,
    /// The checker's witness read on both sides with `eval`, when one was
    /// given.
    pub replay: Option<EvalReplay>,
}

/// The ABC `cec` comparison of a mapped pair.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MappedAbcReport {
    pub fixture: String,
    pub program: String,
    pub converter: String,
    pub version: Option<String>,
    pub outcome: AbcOutcome,
}

struct Scripts {
    prove: String,
    witness: Option<String>,
    replay: Vec<(Phase, String)>,
}

impl YosysOracle {
    /// Compares a mapped pair. `witness`, when the checker reports a
    /// difference, holds the `eval` query of its witness on each side.
    pub fn check_mapped(
        &self,
        target: &MappedTarget<'_>,
        witness: Option<(&EvalQuery, &EvalQuery)>,
        replay: Replay,
    ) -> MappedYosysReport {
        let mut version = None;
        let (outcome, evaluated) = self.mapped_outcome(target, witness, replay, &mut version);
        MappedYosysReport {
            fixture: target.fixture.to_owned(),
            program: self.program.display().to_string(),
            version,
            outcome,
            replay: evaluated,
        }
    }

    fn mapped_outcome(
        &self,
        target: &MappedTarget<'_>,
        witness: Option<(&EvalQuery, &EvalQuery)>,
        replay: Replay,
        version: &mut Option<String>,
    ) -> (MappedOutcome, Option<EvalReplay>) {
        let failed = |reason: String| {
            (
                MappedOutcome::Failed {
                    reason,
                    diagnostics: Vec::new(),
                },
                None,
            )
        };
        if !is_executable(&self.program) {
            return (
                MappedOutcome::Skipped {
                    reason: format!("not an executable file: {}", self.program.display()),
                },
                None,
            );
        }
        let scripts = match mapped_scripts(target, self.limits.induction_steps, witness) {
            Ok(scripts) => scripts,
            Err(error) => return failed(format!("cannot script the comparison: {error}")),
        };
        let run_dir = match RunDir::create() {
            Ok(run_dir) => run_dir,
            Err(error) => return failed(format!("could not create a run directory: {error}")),
        };
        let setup = run_dir
            .write("gate.v", &target.gate.source)
            .and_then(|()| run_dir.write("gate.lib", &target.gate.liberty))
            .and_then(|()| run_dir.write("gold.v", &target.gold.source))
            .and_then(|()| run_dir.write("gold.lib", &target.gold.liberty))
            .and_then(|()| run_dir.write("prove.ys", &scripts.prove))
            .and_then(|()| match &scripts.witness {
                Some(witness) => run_dir.write("witness.ys", witness),
                None => Ok(()),
            })
            .and_then(|()| {
                scripts.replay.iter().try_for_each(|(phase, script)| {
                    run_dir.write(&format!("{}.ys", phase.label()), script)
                })
            });
        if let Err(error) = setup {
            return failed(format!(
                "could not write the fixture into {}: {error}",
                run_dir.path.display()
            ));
        }

        let mut diagnostics = Vec::new();
        let proof = match self.invoke(&run_dir, Phase::Prove, "prove", &mut diagnostics, version) {
            Ok(run) => run,
            Err(failed) => return (harness(failed), None),
        };
        if proof.timed_out {
            return (
                harness(self.unknown_timeout(&diagnostics, Phase::Prove)),
                None,
            );
        }
        if proof.exit_code != Some(0) {
            return (
                MappedOutcome::Failed {
                    reason: format!("the proof {}", exited(proof.exit_code)),
                    diagnostics,
                },
                None,
            );
        }
        let Some(status) = yosys::parse_proof_status(&proof.stdout.text) else {
            return (
                MappedOutcome::Failed {
                    reason: "the proof phase printed no equiv_status summary".to_string(),
                    diagnostics,
                },
                None,
            );
        };
        let outcome = if status.total > 0 && status.unproven == 0 {
            MappedOutcome::ProvenEquivalent {
                method: ProofMethod::Equiv,
                proven_cells: status.proven,
                unproven_cells: 0,
                diagnostics,
            }
        } else if target.sequential {
            MappedOutcome::Unknown {
                bound: Bound::Steps {
                    steps: self.limits.induction_steps,
                },
                reason: format!(
                    "{} of {} $equiv cells remain unproven after equiv_simple and equiv_induct, \
                     and no witness is searched for on a sequential pair",
                    status.unproven, status.total
                ),
                diagnostics,
            }
        } else {
            let witness = match self.invoke(
                &run_dir,
                Phase::Witness,
                "witness",
                &mut diagnostics,
                version,
            ) {
                Ok(run) => run,
                Err(failed) => return (harness(failed), None),
            };
            if witness.timed_out {
                return (
                    harness(self.unknown_timeout(&diagnostics, Phase::Witness)),
                    None,
                );
            }
            if witness.exit_code != Some(0) {
                return (
                    MappedOutcome::Failed {
                        reason: format!("the witness {}", exited(witness.exit_code)),
                        diagnostics,
                    },
                    None,
                );
            }
            match yosys::parse_sat_model(&witness.stdout.text) {
                None => MappedOutcome::Failed {
                    reason: "the witness phase printed no SAT result".to_string(),
                    diagnostics,
                },
                Some(yosys::SatOutcome::NoModel) => MappedOutcome::ProvenEquivalent {
                    method: ProofMethod::Sat,
                    proven_cells: status.proven,
                    unproven_cells: status.unproven,
                    diagnostics,
                },
                Some(yosys::SatOutcome::Model(model)) => {
                    sat_witness(target, &model, diagnostics, replay)
                }
            }
        };
        let evaluated = witness.map(|(gold, gate)| self.eval_replay(&run_dir, gold, gate, version));
        (outcome, evaluated)
    }

    /// Reads the wires of `shows` on both sides under the `sets` of each
    /// query, in one `eval` process per side.
    fn eval_replay(
        &self,
        run_dir: &RunDir,
        gold: &EvalQuery,
        gate: &EvalQuery,
        version: &mut Option<String>,
    ) -> EvalReplay {
        let mut diagnostics = Vec::new();
        let mut read = |phase: Phase, query: &EvalQuery| -> Result<Values, String> {
            let run = self
                .invoke(run_dir, phase, phase.label(), &mut diagnostics, version)
                .map_err(|failed| match failed {
                    super::OracleOutcome::Failed { reason, .. } => reason,
                    _ => "the replay phase failed".to_owned(),
                })?;
            if run.timed_out {
                return Err(format!(
                    "the {} phase exceeded its time limit",
                    phase.name()
                ));
            }
            if run.exit_code != Some(0) {
                return Err(format!("the {} {}", phase.name(), exited(run.exit_code)));
            }
            parse_eval(&run.stdout.text, &query.shows)
        };
        let result = read(Phase::ReplayGold, gold)
            .and_then(|gold_values| read(Phase::ReplayGate, gate).map(|gate| (gold_values, gate)));
        match result {
            Ok((gold, gate)) => EvalReplay::Evaluated {
                gold,
                gate,
                diagnostics,
            },
            Err(reason) => EvalReplay::Failed {
                reason,
                diagnostics,
            },
        }
    }
}

/// The outcome of a Yosys process as the mapped report states it: the
/// harness's own outcome of a failed or timed-out process, with the same
/// diagnostics.
fn harness(outcome: OracleOutcome) -> MappedOutcome {
    match outcome {
        OracleOutcome::Failed {
            reason,
            diagnostics,
        } => MappedOutcome::Failed {
            reason,
            diagnostics,
        },
        OracleOutcome::Unknown {
            bound,
            reason,
            diagnostics,
        } => MappedOutcome::Unknown {
            bound,
            reason,
            diagnostics,
        },
        _ => MappedOutcome::Failed {
            reason: "the phase gave no outcome".to_owned(),
            diagnostics: Vec::new(),
        },
    }
}

/// Confirms the model of the miter through the caller's evaluator.
fn sat_witness(
    target: &MappedTarget<'_>,
    model: &BTreeMap<String, String>,
    diagnostics: Vec<Diagnostics>,
    replay: Replay,
) -> MappedOutcome {
    let failed = |reason: String| MappedOutcome::Failed {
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
    let ports: BTreeMap<&str, usize> = target
        .inputs
        .iter()
        .map(|(name, width)| (name.as_str(), *width))
        .collect();
    if let Some(name) = inputs.keys().find(|name| !ports.contains_key(*name)) {
        return failed(format!(
            "the SAT model shows `{}{name}`, but the designs declare no input `{name}`",
            yosys::MITER_INPUT_PREFIX
        ));
    }
    let mut witness = SignalMap::new();
    for (name, width) in &target.inputs {
        let Some(digits) = inputs.get(name.as_str()) else {
            return failed(format!("the SAT model names no value for input `{name}`"));
        };
        if digits.len() != *width || !digits.chars().all(|digit| digit == '0' || digit == '1') {
            return failed(format!(
                "the SAT model gives `{name}` = `{digits}`, not a concrete {width}-bit value"
            ));
        }
        let bits = digits
            .chars()
            .rev()
            .map(|digit| if digit == '1' { Bit::One } else { Bit::Zero })
            .collect();
        witness.insert(name.clone(), Signal::new(bits));
    }
    match replay(&witness) {
        Ok(Some(counterexample)) => MappedOutcome::Mismatch {
            counterexample,
            diagnostics,
        },
        Ok(None) => failed(
            "the SAT witness does not produce a differing output under the independent evaluator"
                .to_string(),
        ),
        Err(reason) => failed(format!(
            "the independent evaluator rejected the SAT witness: {reason}"
        )),
    }
}

impl AbcOracle {
    /// The version line `abc` prints for `-q version`, cut to 200 bytes.
    pub fn version(&self) -> Option<String> {
        if !is_executable(&self.program) {
            return None;
        }
        let run_dir = RunDir::create().ok()?;
        let mut diagnostics = Vec::new();
        let run = self
            .invoke(
                &self.program,
                &["-q", "version"],
                Phase::Version,
                &run_dir,
                &mut diagnostics,
            )
            .ok()?;
        if run.timed_out || run.exit_code != Some(0) {
            return None;
        }
        parse_abc_version(&run.stdout.text).or_else(|| parse_abc_version(&run.stderr.text))
    }

    /// Compares a combinational mapped pair with `cec`, Yosys converting
    /// each side to BLIF with its Liberty library read first.
    pub fn check_mapped(&self, target: &MappedTarget<'_>, replay: Replay) -> MappedAbcReport {
        let version = self.version();
        let outcome = self.mapped_outcome(target, replay);
        MappedAbcReport {
            fixture: target.fixture.to_owned(),
            program: self.program.display().to_string(),
            converter: self.converter.display().to_string(),
            version,
            outcome,
        }
    }

    fn mapped_outcome(&self, target: &MappedTarget<'_>, replay: Replay) -> AbcOutcome {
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
        let (gold, gate) = match (
            mapped_convert_script(
                "gold.v",
                "gold.blif",
                &target.gold.module,
                liberty_of("gold"),
            ),
            mapped_convert_script(
                "gate.v",
                "gate.blif",
                &target.gate.module,
                liberty_of("gate"),
            ),
        ) {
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
            .write("gold.v", &target.gold.source)
            .and_then(|()| run_dir.write("gold.lib", &target.gold.liberty))
            .and_then(|()| run_dir.write("gate.v", &target.gate.source))
            .and_then(|()| run_dir.write("gate.lib", &target.gate.liberty))
            .and_then(|()| run_dir.write("gold.ys", &gold))
            .and_then(|()| run_dir.write("gate.ys", &gate));
        if let Err(error) = setup {
            return failed(format!(
                "could not write the fixture into {}: {error}",
                run_dir.path.display()
            ));
        }
        let mut diagnostics = Vec::new();
        for (phase, netlist) in [(Phase::ConvertGold, "gold"), (Phase::ConvertGate, "gate")] {
            let run = match self.invoke(
                &self.converter,
                &["-s", &format!("{netlist}.ys")],
                phase,
                &run_dir,
                &mut diagnostics,
            ) {
                Ok(run) => run,
                Err(failed) => return failed,
            };
            if let Some(unfinished) = self.unfinished(&run, phase, &diagnostics) {
                return unfinished;
            }
            if !is_network(&run_dir.path.join(format!("{netlist}.blif"))) {
                return AbcOutcome::Failed {
                    reason: format!(
                        "the {} wrote no BLIF network to {netlist}.blif",
                        phase.name()
                    ),
                    diagnostics: diagnostics.clone(),
                };
            }
        }
        let comparison = "cec gold.blif gate.blif";
        let cec = match self.invoke(
            &self.program,
            &["-s", "-c", comparison],
            Phase::Cec,
            &run_dir,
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
            CecReading::Mismatch(pattern) => {
                let ports: Vec<(&str, usize)> = target
                    .inputs
                    .iter()
                    .map(|(name, width)| (name.as_str(), *width))
                    .collect();
                match partial_pattern_witness(&ports, pattern) {
                    Err(reason) => AbcOutcome::Failed {
                        reason,
                        diagnostics,
                    },
                    Ok(witness) => match replay(&witness) {
                        Ok(Some(counterexample)) => AbcOutcome::Mismatch {
                            counterexample,
                            diagnostics,
                        },
                        Ok(None) => AbcOutcome::Failed {
                            reason: "the input pattern does not produce a differing output under \
                                     the independent evaluator"
                                .to_string(),
                            diagnostics,
                        },
                        Err(reason) => AbcOutcome::Failed {
                            reason: format!(
                                "the independent evaluator rejected the input pattern: {reason}"
                            ),
                            diagnostics,
                        },
                    },
                }
            }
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
}

/// The assignment of the primary inputs that an `Input pattern:` line of
/// `cec` names. Unlike the pattern the harness's own pairs give, one of a
/// mapped pair may leave out the bits that do not feed the failing output;
/// each of those is set to 0 here, and the replay through the evaluator
/// decides whether the assignment is a witness. The error is an extra entry
/// or a digit that is not a bit.
fn partial_pattern_witness(
    ports: &[(&str, usize)],
    mut pattern: super::abc::InputPattern,
) -> Result<SignalMap, String> {
    let mut witness = SignalMap::new();
    for &(port, width) in ports {
        let mut bits = Vec::with_capacity(width);
        for index in 0..width {
            let indexed = format!("{port}[{index}]");
            let assignment = if width == 1 {
                pattern
                    .remove_entry(port)
                    .or_else(|| pattern.remove_entry(&indexed))
            } else {
                pattern.remove_entry(&indexed)
            };
            bits.push(match assignment {
                None => Bit::Zero,
                Some((_, '0')) => Bit::Zero,
                Some((_, '1')) => Bit::One,
                Some((name, digit)) => {
                    return Err(format!(
                        "the input pattern gives `{name}` = `{digit}`, not a concrete bit"
                    ))
                }
            });
        }
        witness.insert(port.to_string(), Signal::new(bits));
    }
    if let Some((name, _)) = pattern.first_key_value() {
        return Err(format!(
            "the input pattern contains an extra assignment for `{name}`"
        ));
    }
    Ok(witness)
}

/// The Liberty file each netlist of a run directory was written to.
fn liberty_of(netlist: &str) -> &'static str {
    match netlist {
        "gold" => "gold.lib",
        _ => "gate.lib",
    }
}

/// The longest version line that is kept.
const VERSION_BYTES: usize = 200;

/// Read the version line of an `abc` log: the first line that starts with
/// `UC Berkeley, ABC`, cut to at most [`VERSION_BYTES`] bytes.
pub fn parse_abc_version(log: &str) -> Option<String> {
    let line = log
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with("UC Berkeley, ABC"))?;
    let mut end = line.len().min(VERSION_BYTES);
    while !line.is_char_boundary(end) {
        end -= 1;
    }
    Some(line[..end].to_owned())
}

/// The Yosys script that converts one mapped design to a flattened BLIF
/// network, keeping the names of its primary inputs and outputs: the
/// library is read before the netlist so its cells resolve.
pub fn mapped_convert_script(
    source: &str,
    network: &str,
    module: &str,
    liberty: &str,
) -> Result<String, ScriptError> {
    plain_file(liberty)?;
    let script = super::abc::convert_script(source, network, module)?;
    Ok(format!("read_liberty {liberty}\n{script}"))
}

/// The lines both scripts start with: each design read with its library,
/// flattened and copied into one design as the modules `ref` and `dut`.
fn stashed(gold: &Side, gate: &Side) -> Result<String, ScriptError> {
    for module in [&gold.module, &gate.module] {
        yosys::plain_identifier(module)?;
    }
    let read = |netlist: &str, liberty: &str, module: &str, stash: &str| {
        format!(
            "read_liberty {liberty}\n\
             read_verilog {netlist}\n\
             hierarchy -top {module}\n\
             flatten\n\
             design -stash {stash}\n"
        )
    };
    Ok(format!(
        "{}{}design -copy-from ref -as ref {}\ndesign -copy-from dut -as dut {}\n",
        read("gate.v", "gate.lib", &gate.module, "dut"),
        read("gold.v", "gold.lib", &gold.module, "ref"),
        gold.module,
        gate.module,
    ))
}

/// The scripts of a mapped comparison.
fn mapped_scripts(
    target: &MappedTarget<'_>,
    induction_steps: u32,
    witness: Option<(&EvalQuery, &EvalQuery)>,
) -> Result<Scripts, ScriptError> {
    let start = stashed(target.gold, target.gate)?;
    let prove = format!(
        "{start}\
         equiv_make ref dut equiv\n\
         hierarchy -top equiv\n\
         async2sync\n\
         equiv_simple\n\
         equiv_induct -seq {induction_steps}\n\
         equiv_status\n"
    );
    let witness_script = (!target.sequential).then(|| {
        format!(
            "{start}miter -equiv -flatten ref dut miter\n\
             hierarchy -top miter\n\
             sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n"
        )
    });
    let replay = match witness {
        Some((gold, gate)) => vec![
            (
                Phase::ReplayGold,
                eval_script(Side2::Gold, target.gold, gold)?,
            ),
            (
                Phase::ReplayGate,
                eval_script(Side2::Gate, target.gate, gate)?,
            ),
        ],
        None => Vec::new(),
    };
    Ok(Scripts {
        prove,
        witness: witness_script,
        replay,
    })
}

/// The script that reads one side and evaluates it under a query.
fn eval_script(role: Side2, side: &Side, query: &EvalQuery) -> Result<String, ScriptError> {
    yosys::plain_identifier(&side.module)?;
    let (netlist, liberty) = files(role);
    let mut script = format!(
        "read_liberty {liberty}\nread_verilog {netlist}\nhierarchy -top {}\nflatten\ntechmap\neval",
        side.module
    );
    for (signal, value) in &query.sets {
        script.push_str(" -set ");
        script.push_str(&signal_spec(signal)?);
        script.push(' ');
        plain_value(value)?;
        script.push_str(value);
    }
    for signal in &query.shows {
        script.push_str(" -show ");
        script.push_str(&signal_spec(signal)?);
    }
    script.push_str(&format!(" {}\n", side.module));
    Ok(script)
}

/// The `eval` results of `log`, by signal; every signal of `shows` must
/// have a value. A value is written as the checker writes it, `W'b` and the
/// digits, where Yosys writes `W'` alone.
pub fn parse_eval(log: &str, shows: &[String]) -> Result<Values, String> {
    let mut values = Values::new();
    for line in log.lines() {
        let Some(result) = line.strip_prefix("Eval result: ") else {
            continue;
        };
        let Some((signal, value)) = result.trim_end_matches('.').split_once(" = ") else {
            continue;
        };
        values.insert(
            signal.trim_start_matches('\\').to_owned(),
            sized_binary(value)?,
        );
    }
    for name in shows {
        if !values.contains_key(name) {
            return Err(format!("eval printed no value for `{name}`"));
        }
    }
    Ok(values)
}

/// A Yosys constant of concrete bits, `8'00110000` or `8'b00110000`, as
/// `8'b00110000`. Anything else, including an `x` or a `z` bit, is an error.
fn sized_binary(value: &str) -> Result<String, String> {
    let Some((width, digits)) = value.split_once('\'') else {
        return Err(format!("`{value}` is not a sized constant"));
    };
    let digits = digits.strip_prefix('b').unwrap_or(digits);
    let concrete = width
        .parse::<usize>()
        .is_ok_and(|width| width == digits.len())
        && !digits.is_empty()
        && digits.bytes().all(|byte| byte == b'0' || byte == b'1');
    if !concrete {
        return Err(format!("`{value}` is not a constant of concrete bits"));
    }
    Ok(format!("{width}'b{digits}"))
}

/// The netlist and Liberty file a side was written to.
fn files(role: Side2) -> (&'static str, &'static str) {
    match role {
        Side2::Gold => ("gold.v", "gold.lib"),
        Side2::Gate => ("gate.v", "gate.lib"),
    }
}

/// A signal as Yosys names it, with the leading backslash that makes the
/// rest of the token its literal name.
fn signal_spec(name: &str) -> Result<String, ScriptError> {
    plain_name(name, true)?;
    Ok(format!("\\{name}"))
}

/// Reject anything but a file name that is safe to place on a script line.
fn plain_file(name: &str) -> Result<(), ScriptError> {
    plain_name(name, true)
}

/// Reject anything but a plain name: letters, digits, `_`, `$` and, for a
/// signal, `.` and `[`, `]`, which flattened scopes and bus bits carry.
fn plain_name(name: &str, signal: bool) -> Result<(), ScriptError> {
    let mut chars = name.chars();
    let head_ok = matches!(chars.next(), Some('$' | '_' | 'a'..='z' | 'A'..='Z'));
    let body_ok = chars.all(|ch| {
        matches!(ch, '$' | '_' | 'a'..='z' | 'A'..='Z' | '0'..='9')
            || (signal && matches!(ch, '.' | '[' | ']'))
    });
    if !head_ok || !body_ok {
        return Err(ScriptError::NotAnIdentifier {
            module: name.to_owned(),
        });
    }
    Ok(())
}

/// A sized binary constant, such as `4'b0011`, is the only value placed on
/// a script line.
fn plain_value(value: &str) -> Result<(), ScriptError> {
    let valid = value.split_once("'b").is_some_and(|(size, digits)| {
        !size.is_empty()
            && size.bytes().all(|byte| byte.is_ascii_digit())
            && !digits.is_empty()
            && digits.bytes().all(|byte| byte == b'0' || byte == b'1')
    });
    if !valid {
        return Err(ScriptError::NotAnIdentifier {
            module: value.to_owned(),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mapped::Side;

    fn side(module: &str) -> Side {
        Side {
            module: module.to_owned(),
            source: String::new(),
            liberty: String::new(),
        }
    }

    fn target<'a>(gold: &'a Side, gate: &'a Side, sequential: bool) -> MappedTarget<'a> {
        MappedTarget {
            fixture: "f",
            gold,
            gate,
            sequential,
            inputs: vec![("a".to_owned(), 2), ("en".to_owned(), 1)],
        }
    }

    #[test]
    fn the_scripts_read_each_library_before_its_netlist() {
        let (gold, gate) = (side("top"), side("top"));
        let scripts = mapped_scripts(&target(&gold, &gate, false), 5, None).unwrap();
        assert!(scripts.prove.starts_with(
            "read_liberty gate.lib\nread_verilog gate.v\nhierarchy -top top\nflatten\ndesign -stash dut\n"
        ));
        assert!(scripts
            .prove
            .contains("read_liberty gold.lib\nread_verilog gold.v\n"));
        assert!(scripts
            .prove
            .ends_with("equiv_induct -seq 5\nequiv_status\n"));
        assert!(scripts
            .witness
            .unwrap()
            .contains("sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n"));
        let scripts = mapped_scripts(&target(&gold, &gate, true), 5, None).unwrap();
        assert!(scripts.witness.is_none());
        assert!(scripts.replay.is_empty());
    }

    #[test]
    fn an_eval_query_sets_and_shows_plain_signals_only() {
        let query = EvalQuery {
            sets: vec![
                ("a".to_owned(), "2'b01".to_owned()),
                ("count[1]".to_owned(), "1'b1".to_owned()),
            ],
            shows: vec!["count_reg_1.D".to_owned(), "y".to_owned()],
        };
        let script = eval_script(Side2::Gold, &side("top"), &query).unwrap();
        assert_eq!(
            script,
            "read_liberty gold.lib\nread_verilog gold.v\nhierarchy -top top\nflatten\ntechmap\n\
             eval -set \\a 2'b01 -set \\count[1] 1'b1 -show \\count_reg_1.D -show \\y top\n"
        );
        let bad = EvalQuery {
            sets: vec![("a; rm".to_owned(), "1'b1".to_owned())],
            shows: vec![],
        };
        assert!(eval_script(Side2::Gold, &side("top"), &bad).is_err());
        let bad = EvalQuery {
            sets: vec![("a".to_owned(), "1'b1; exit".to_owned())],
            shows: vec![],
        };
        assert!(eval_script(Side2::Gold, &side("top"), &bad).is_err());
        assert!(mapped_scripts(&target(&side("top; exit"), &side("top"), false), 5, None).is_err());
        assert!(mapped_convert_script("gold.v", "gold.blif", "top", "gold lib.lib").is_err());
        assert!(
            mapped_convert_script("gold.v", "gold.blif", "top", "gold.lib")
                .unwrap()
                .starts_with("read_liberty gold.lib\nread_verilog gold.v\n")
        );
    }

    #[test]
    fn eval_results_are_read_by_name_and_every_shown_signal_is_required() {
        let log = "\
5. Executing EVAL pass (evaluate the circuit given an input).
Eval result: \\count_reg_2.D = 1'1.
Eval result: \\wrap = 1'0.
Eval result: \\count = 4'0001.
";
        let shows = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            parse_eval(log, &shows(&["count_reg_2.D", "wrap", "count"])).unwrap()["count"],
            "4'b0001"
        );
        assert_eq!(parse_eval(log, &shows(&[])).unwrap().len(), 3);
        assert!(matches!(
            parse_eval(log, &shows(&["nxt"])),
            Err(reason) if reason == "eval printed no value for `nxt`"
        ));
        assert_eq!(parse_eval("", &shows(&[])).unwrap().len(), 0);
        assert_eq!(
            parse_eval(
                "Eval result: \\y = 8'00110000.\nEval result: \\z = 1'1.\n",
                &shows(&["y", "z"])
            )
            .unwrap(),
            Values::from([
                ("y".to_owned(), "8'b00110000".to_owned()),
                ("z".to_owned(), "1'b1".to_owned())
            ])
        );
        assert!(parse_eval("Eval result: \\y = 4'00x1.\n", &shows(&["y"])).is_err());
        assert!(parse_eval("Eval result: \\y = 4'001.\n", &shows(&["y"])).is_err());
        assert!(parse_eval("Failed to evaluate signal \\y\n", &shows(&["y"])).is_err());
    }

    #[test]
    fn a_cec_pattern_may_leave_out_the_bits_that_do_not_matter() {
        let ports = [("a", 2), ("en", 1), ("cin", 1)];
        let pattern = [("a[0]".to_owned(), '1'), ("cin".to_owned(), '1')]
            .into_iter()
            .collect();
        let witness = partial_pattern_witness(&ports, pattern).unwrap();
        assert_eq!(witness["a"].to_string(), "2'b01");
        assert_eq!(witness["en"].to_string(), "1'b0");
        assert_eq!(witness["cin"].to_string(), "1'b1");
        let pattern = [("a[0]".to_owned(), 'x')].into_iter().collect();
        assert!(partial_pattern_witness(&ports, pattern).is_err());
        let pattern = [("q".to_owned(), '1')].into_iter().collect();
        assert!(partial_pattern_witness(&ports, pattern).is_err());
    }

    #[test]
    fn the_abc_version_line_is_read_and_bounded() {
        assert_eq!(
            parse_abc_version("UC Berkeley, ABC 1.01 (compiled Nov 23 2026 06:52:42)\n"),
            Some("UC Berkeley, ABC 1.01 (compiled Nov 23 2026 06:52:42)".to_owned())
        );
        assert_eq!(
            parse_abc_version("\n  UC Berkeley, ABC 1.01\n"),
            Some("UC Berkeley, ABC 1.01".to_owned())
        );
        assert_eq!(parse_abc_version("Networks are equivalent\n"), None);
        assert_eq!(
            parse_abc_version(&format!("UC Berkeley, ABC {}", "x".repeat(400)))
                .unwrap()
                .len(),
            VERSION_BYTES
        );
    }

    #[test]
    fn a_side_names_its_files_by_role() {
        assert_eq!(
            (liberty_of("gold"), liberty_of("gate")),
            ("gold.lib", "gate.lib")
        );
        assert_eq!(files(Side2::Gold), ("gold.v", "gold.lib"));
        assert_eq!(files(Side2::Gate), ("gate.v", "gate.lib"));
    }
}
