//! The differential check of the checker against the Yosys and ABC oracles.
//!
//! [`check`] runs `formal_lec::lec` on every mapped pair, then the Yosys
//! oracle on the same input, and classes the two verdicts. For every pair
//! it also seeds faults into the netlist under test
//! ([`mutate`](crate::mutant::mutate)) and compares the tools on each
//! mutant. A third, oracle-free voice is the [evaluator](crate::evaluate):
//! the checker's witness must replay on it before any oracle is run, and
//! the oracle's witness must replay on it before it counts.
//!
//! # Classes
//!
//! - **Agree.** Both tools say equivalent, or both say different, with a
//!   proof or a replayed witness behind the oracle's verdict.
//! - **Scope difference.** The checker reports a difference that Yosys
//!   confirms under the same assignment, and Yosys also proves the pair
//!   equivalent. The checker compares one step from any state, each
//!   expression of a state element on its own; `equiv_induct` proves that
//!   the two designs never diverge from equal matched points, which a clear
//!   that masks a next state, or a state no history reaches, does not
//!   contradict. This class is documented, not a defect.
//! - **Disagree.** One tool says equivalent and the other different, and
//!   the difference stands: the checker's witness replays everywhere, or
//!   Yosys has a witness of its own that replays.
//! - **Oracle inconclusive.** The checker says equivalent and Yosys proves
//!   nothing and finds no witness.
//! - **Checker unknown.** The checker gives no verdict; the mutant tied
//!   two outputs together, closed a loop, or left a net undriven. No oracle
//!   is run.
//! - **Tool failure.** A process failed, a log was not understood, a
//!   witness did not replay, or no oracle was given.
//!
//! A report passes when every pair agrees and no mutant disagrees or fails
//! a tool, and it fails when the oracle is inconclusive on every mutant.

use formal_lec::frontend::liberty::{Cell, Direction, Expr, Reference};
use formal_lec::frontend::verilog::Signal;
use formal_lec::lec::{Endpoint, EndpointKind, Limits, Report, Witness};
use serde::{Deserialize, Serialize};

use crate::evaluate::{self, control, Evaluator, Values};
use crate::logic::{Signal as Value, SignalMap};
use crate::mapped::{MappedPair, Parsed, Side, Side2};
use crate::mutant::{mutate, CellSpec, Mutation};
use crate::oracle::{
    AbcOracle, AbcOutcome, EvalQuery, EvalReplay, MappedAbcReport, MappedOutcome, MappedTarget,
    MappedYosysReport, OracleLimits, ProofMethod, YosysOracle,
};
use crate::verdict::Counterexample;

/// How the check runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LecOptions {
    /// The bounds of the checker's report.
    pub checker: Limits,
    /// The budget of each Yosys process and the depth of `equiv_induct`.
    pub yosys: OracleLimits,
    /// The mutants seeded into each pair, one per seed from 0.
    pub mutants: usize,
}

impl Default for LecOptions {
    /// The default limits of the checker and of the oracle, and no mutants.
    fn default() -> Self {
        LecOptions {
            checker: Limits::default(),
            yosys: OracleLimits::default(),
            mutants: 0,
        }
    }
}

/// What the checker is asked for: the verdict on one pair. The check takes
/// it as a parameter so a test can substitute a stub.
pub type Checker<'a> = &'a dyn Fn(&Parsed, &MappedPair, &Limits) -> Report;

/// The checker itself.
pub fn formal_lec_checker(parsed: &Parsed, _pair: &MappedPair, limits: &Limits) -> Report {
    parsed.check(limits)
}

/// How the two verdicts stand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Class {
    Agree,
    Disagree,
    ScopeDifference,
    OracleInconclusive,
    CheckerUnknown,
    ToolFailure,
}

impl Class {
    /// The name a report and a failure message use.
    pub fn name(self) -> &'static str {
        match self {
            Class::Agree => "agree",
            Class::Disagree => "disagree",
            Class::ScopeDifference => "scope difference",
            Class::OracleInconclusive => "oracle inconclusive",
            Class::CheckerUnknown => "checker unknown",
            Class::ToolFailure => "tool failure",
        }
    }
}

/// The verdict the Yosys oracle reached, and what stands behind it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum OracleVerdict {
    Equivalent { method: ProofMethod, basis: String },
    NonEquivalent { basis: String },
    Undetermined,
}

/// The checker's witness read by `eval` on both sides.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "result", rename_all = "snake_case")]
pub enum WitnessReplay {
    /// Both sides take the values the witness reports, and they differ.
    Confirmed,
    /// A side takes another value, or the two agree.
    Refuted {
        gold: String,
        gate: String,
    },
    Failed {
        reason: String,
    },
    /// No witness was given to the oracle.
    NotRun,
}

/// One comparison: the checker's verdict, the oracles' verdicts and the
/// class of the two.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LecEntry {
    pub fixture: String,
    /// The fault under comparison, or `None` for the pair itself.
    pub mutation: Option<Mutation>,
    /// `None` when a side does not parse.
    pub checker: Option<Report>,
    pub oracle: Option<MappedYosysReport>,
    pub oracle_verdict: Option<OracleVerdict>,
    /// The checker's witness replayed by the evaluator and by `eval`.
    pub witness_replay: Option<WitnessReplay>,
    pub abc: Option<MappedAbcReport>,
    pub class: Class,
    pub reason: String,
}

impl LecEntry {
    /// The name a failure message uses: the fixture, and the seed and the
    /// change of a mutant.
    pub fn identity(&self) -> String {
        match &self.mutation {
            None => self.fixture.clone(),
            Some(mutation) => format!(
                "{} seed {} ({}, {})",
                self.fixture, mutation.seed, mutation.instance, mutation.detail
            ),
        }
    }
}

/// The mutants by class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantCounts {
    pub total: usize,
    pub agree: usize,
    pub disagree: usize,
    pub scope_difference: usize,
    pub oracle_inconclusive: usize,
    pub checker_unknown: usize,
    pub tool_failure: usize,
    /// Mutants equivalent to the original: the checker found no difference.
    pub equivalent: usize,
    /// Mutants on which the Yosys oracle proved or refuted the pair.
    pub decisive: usize,
}

impl MutantCounts {
    fn count(&mut self, entry: &LecEntry) {
        self.total += 1;
        match entry.class {
            Class::Agree => self.agree += 1,
            Class::Disagree => self.disagree += 1,
            Class::ScopeDifference => self.scope_difference += 1,
            Class::OracleInconclusive => self.oracle_inconclusive += 1,
            Class::CheckerUnknown => self.checker_unknown += 1,
            Class::ToolFailure => self.tool_failure += 1,
        }
        self.equivalent += usize::from(matches!(entry.checker, Some(Report::Equivalent { .. })));
        self.decisive += usize::from(matches!(
            entry.oracle_verdict,
            Some(OracleVerdict::Equivalent { .. }) | Some(OracleVerdict::NonEquivalent { .. })
        ));
    }
}

/// The report of a full run, as deterministic JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LecReport {
    pub yosys_version: Option<String>,
    pub abc_version: Option<String>,
    /// Every comparison: the pairs in the order given, then their mutants.
    pub entries: Vec<LecEntry>,
    pub mutants: MutantCounts,
    pub passed: bool,
}

impl LecReport {
    pub fn to_json_string(&self) -> String {
        serde_json::to_string(self).expect("a LEC report always serializes")
    }

    /// Every entry that fails the check, with its identity and reason.
    pub fn failures(&self) -> Vec<String> {
        let mut failures = Vec::new();
        for entry in &self.entries {
            let failed = match &entry.mutation {
                None => entry.class != Class::Agree,
                Some(_) => matches!(entry.class, Class::Disagree | Class::ToolFailure),
            };
            if failed {
                failures.push(format!(
                    "{}: {} ({})",
                    entry.identity(),
                    entry.class.name(),
                    entry.reason
                ));
            }
        }
        if self.mutants.total > 0 && self.mutants.decisive == 0 {
            failures.push(format!(
                "the Yosys oracle is inconclusive on every one of the {} mutants",
                self.mutants.total
            ));
        }
        failures
    }
}

/// Compares the checker with the oracles on `pairs` and on seeded mutants.
pub fn check(
    pairs: &[MappedPair],
    yosys: Option<&YosysOracle>,
    abc: Option<&AbcOracle>,
    options: &LecOptions,
    checker: Checker,
) -> LecReport {
    let abc_version = abc.and_then(AbcOracle::version);
    let mut entries = Vec::new();
    for pair in pairs {
        entries.push(compare(pair, None, yosys, abc, options, checker));
    }
    let mut mutants = Vec::new();
    for pair in pairs {
        for seed in 0..options.mutants as u64 {
            let mutant = match mutant(pair, seed) {
                Ok(mutant) => mutant,
                Err(reason) => {
                    mutants.push(unparsed(pair, None, Class::ToolFailure, reason));
                    continue;
                }
            };
            mutants.push(compare(
                &mutant.0,
                Some(mutant.1),
                yosys,
                abc,
                options,
                checker,
            ));
        }
    }
    let mut counts = MutantCounts::default();
    for entry in &mutants {
        counts.count(entry);
    }
    entries.extend(mutants);
    let yosys_version = entries
        .iter()
        .filter_map(|entry| {
            entry
                .oracle
                .as_ref()
                .and_then(|report| report.version.clone())
        })
        .next();
    let mut report = LecReport {
        yosys_version,
        abc_version,
        entries,
        mutants: counts,
        passed: false,
    };
    report.passed = report.failures().is_empty();
    report
}

/// The mutant `seed` of `pair`: the pair with a fault in its netlist under
/// test, and the mutation that names it.
fn mutant(pair: &MappedPair, seed: u64) -> Result<(MappedPair, Mutation), String> {
    let parsed = pair.parse().map_err(|error| error.to_string())?;
    let cells = cell_specs(&parsed);
    let (source, mutation) =
        mutate(&pair.gate.source, &cells, seed).map_err(|error| error.to_string())?;
    Ok((
        MappedPair {
            name: pair.name.clone(),
            gold: pair.gold.clone(),
            gate: Side {
                source,
                ..pair.gate.clone()
            },
        },
        mutation,
    ))
}

/// The cells of the netlist under test's library, for the mutator.
fn cell_specs(parsed: &Parsed) -> Vec<CellSpec> {
    parsed
        .side(Side2::Gate)
        .1
        .cells()
        .map(|(name, cell)| CellSpec {
            name: name.to_owned(),
            pins: cell.pins().map(|(pin, _)| pin.to_owned()).collect(),
            inputs: cell
                .pins()
                .filter(|(_, pin)| pin.direction() == Some(Direction::Input))
                .map(|(pin, _)| pin.to_owned())
                .collect(),
        })
        .collect()
}

fn unparsed(
    pair: &MappedPair,
    mutation: Option<Mutation>,
    class: Class,
    reason: String,
) -> LecEntry {
    LecEntry {
        fixture: pair.name.clone(),
        mutation,
        checker: None,
        oracle: None,
        oracle_verdict: None,
        witness_replay: None,
        abc: None,
        class,
        reason,
    }
}

fn compare(
    pair: &MappedPair,
    mutation: Option<Mutation>,
    yosys: Option<&YosysOracle>,
    abc: Option<&AbcOracle>,
    options: &LecOptions,
    checker: Checker,
) -> LecEntry {
    let parsed = match pair.parse() {
        Ok(parsed) => parsed,
        Err(error) => {
            return unparsed(
                pair,
                mutation,
                Class::ToolFailure,
                format!("the pair does not parse: {error}"),
            )
        }
    };
    let (gold, gate) = (parsed.evaluator(Side2::Gold), parsed.evaluator(Side2::Gate));
    let sequential = match (gold.sequential(), gate.sequential()) {
        (Ok(gold), Ok(gate)) => gold || gate,
        (Err(error), _) | (_, Err(error)) => {
            return unparsed(
                pair,
                mutation,
                Class::ToolFailure,
                format!("the evaluator cannot read the state elements: {error}"),
            )
        }
    };
    let inputs = gold.inputs();
    if inputs != gate.inputs() {
        return unparsed(
            pair,
            mutation,
            Class::ToolFailure,
            "the two sides do not declare the same inputs".to_owned(),
        );
    }
    let report = checker(&parsed, pair, &options.checker);
    let mut entry = LecEntry {
        fixture: pair.name.clone(),
        mutation,
        checker: Some(report.clone()),
        oracle: None,
        oracle_verdict: None,
        witness_replay: None,
        abc: None,
        class: Class::ToolFailure,
        reason: String::new(),
    };
    let (report, witness) = match &report {
        Report::Unknown {
            diagnostics, total, ..
        } => {
            entry.class = Class::CheckerUnknown;
            let reasons: Vec<String> = diagnostics
                .iter()
                .take(4)
                .map(|diagnostic| {
                    format!(
                        "{:?} `{}`: {}",
                        diagnostic.kind, diagnostic.name, diagnostic.detail
                    )
                })
                .collect();
            entry.reason = format!(
                "the checker gives no verdict: {total} diagnostics, the first being {}",
                reasons.join("; ")
            );
            return entry;
        }
        Report::Equivalent { .. } => (report.clone(), None),
        Report::NonEquivalent { witnesses, .. } => (report.clone(), witnesses.first().cloned()),
    };
    let target = MappedTarget {
        fixture: &pair.name,
        gold: &pair.gold,
        gate: &pair.gate,
        sequential,
        inputs: inputs
            .iter()
            .map(|(name, width)| ((*name).to_owned(), *width))
            .collect(),
    };
    let state = Values::new();
    let replay_outputs = |witness: &SignalMap| -> Result<Option<Counterexample>, String> {
        let values = values_of(witness)?;
        let gold = gold
            .output_values(&values, &state)
            .map_err(|error| format!("the reference side: {error}"))?;
        let gate = gate
            .output_values(&values, &state)
            .map_err(|error| format!("the gate side: {error}"))?;
        Ok(Counterexample::observe(
            witness.clone(),
            signals_of(gold)?,
            signals_of(gate)?,
        ))
    };
    let witness_query = witness.as_ref().map(|witness| {
        evaluate::replay_witness(&gold, &gate, witness)
            .map_err(|error| error.to_string())
            .and_then(|()| {
                Ok((
                    eval_query(&parsed, Side2::Gold, witness)?,
                    eval_query(&parsed, Side2::Gate, witness)?,
                ))
            })
    });
    if !sequential {
        if let Some(abc) = abc {
            entry.abc = Some(abc.check_mapped(&target, &replay_outputs));
        }
    }
    let Some(yosys) = yosys else {
        entry.class = Class::ToolFailure;
        entry.reason = "no Yosys oracle was given".to_owned();
        return entry;
    };
    let queries = match (&report, witness_query) {
        (Report::NonEquivalent { .. }, Some(Err(reason))) => {
            entry.class = Class::Disagree;
            entry.reason = format!("the checker's witness does not replay: {reason}");
            return entry;
        }
        (Report::NonEquivalent { .. }, Some(Ok(queries))) => Some(queries),
        _ => None,
    };
    let oracle = yosys.check_mapped(
        &target,
        queries.as_ref().map(|(gold, gate)| (gold, gate)),
        &replay_outputs,
    );
    let replay = match (&oracle.replay, &witness) {
        (
            Some(EvalReplay::Evaluated {
                gold: values,
                gate: shown,
                ..
            }),
            Some(witness),
        ) => Some({
            let (gate_endpoint, complemented) = witness.revised_endpoint();
            match (
                endpoint_from_eval(&parsed, Side2::Gold, &witness.endpoint, values),
                endpoint_from_eval(&parsed, Side2::Gate, &gate_endpoint, shown).and_then(|value| {
                    if complemented {
                        evaluate::complement(&value).map_err(|error| error.to_string())
                    } else {
                        Ok(value)
                    }
                }),
            ) {
                (Ok(gold), Ok(gate)) if gold == witness.gold && gate == witness.gate => {
                    WitnessReplay::Confirmed
                }
                (Ok(gold), Ok(gate)) => WitnessReplay::Refuted { gold, gate },
                (Err(reason), _) | (_, Err(reason)) => WitnessReplay::Failed { reason },
            }
        }),
        (Some(EvalReplay::Failed { reason, .. }), Some(_)) => Some(WitnessReplay::Failed {
            reason: reason.clone(),
        }),
        (None, Some(_)) => Some(WitnessReplay::NotRun),
        _ => None,
    };
    let verdict = oracle_verdict(&oracle, &replay, &report);
    entry.class = classify(&report, &verdict, &replay);
    entry.reason = reason(&report, &verdict, &replay);
    entry.oracle = Some(oracle);
    entry.oracle_verdict = Some(verdict);
    entry.witness_replay = replay;
    // A decisive `cec` that contradicts the checker is a disagreement
    // whoever else agrees; one that agrees is noted.
    if let Some(abc) = &entry.abc {
        match abc_class(&report, &abc.outcome) {
            Some((Class::Disagree, reason)) => {
                entry.class = Class::Disagree;
                entry.reason = reason;
            }
            Some((_, note)) => entry.reason.push_str(&format!("; {note}")),
            None => {}
        }
    }
    entry
}

fn values_of(witness: &SignalMap) -> Result<Values, String> {
    witness
        .iter()
        .map(|(name, signal)| Ok((name.clone(), signal.to_string())))
        .collect()
}

fn signals_of(values: Values) -> Result<SignalMap, String> {
    values
        .iter()
        .map(|(name, value)| {
            Value::parse(value)
                .map(|signal| (name.clone(), signal))
                .map_err(|error| format!("`{name}`: {error}"))
        })
        .collect()
}

/// The verdict the Yosys oracle reached on a pair.
fn oracle_verdict(
    oracle: &MappedYosysReport,
    replay: &Option<WitnessReplay>,
    report: &Report,
) -> OracleVerdict {
    match &oracle.outcome {
        MappedOutcome::ProvenEquivalent { method, .. } => OracleVerdict::Equivalent {
            method: *method,
            basis: match method {
                ProofMethod::Equiv => {
                    "equiv_make, equiv_simple and equiv_induct proved every $equiv cell".to_owned()
                }
                ProofMethod::Sat => "sat found no model of the miter".to_owned(),
            },
        },
        MappedOutcome::Mismatch { .. } => OracleVerdict::NonEquivalent {
            basis: "a SAT model of the miter replayed with differing outputs".to_owned(),
        },
        _ if matches!(replay, Some(WitnessReplay::Confirmed))
            && matches!(report, Report::NonEquivalent { .. }) =>
        {
            OracleVerdict::NonEquivalent {
                basis: "the checker's witness replayed by eval on both sides".to_owned(),
            }
        }
        _ => OracleVerdict::Undetermined,
    }
}

fn classify(report: &Report, verdict: &OracleVerdict, replay: &Option<WitnessReplay>) -> Class {
    let refuted = matches!(replay, Some(WitnessReplay::Refuted { .. }));
    match (report, verdict) {
        (Report::Unknown { .. }, _) => Class::CheckerUnknown,
        (_, OracleVerdict::Undetermined) => Class::ToolFailure,
        (Report::NonEquivalent { .. }, _) if refuted => Class::Disagree,
        (Report::Equivalent { .. }, OracleVerdict::Equivalent { .. })
        | (Report::NonEquivalent { .. }, OracleVerdict::NonEquivalent { .. }) => Class::Agree,
        (Report::Equivalent { .. }, OracleVerdict::NonEquivalent { .. }) => Class::Disagree,
        (Report::NonEquivalent { .. }, OracleVerdict::Equivalent { .. }) => match replay {
            Some(WitnessReplay::Confirmed) => Class::ScopeDifference,
            Some(WitnessReplay::Failed { .. }) => Class::ToolFailure,
            _ => Class::Disagree,
        },
    }
}

fn reason(report: &Report, verdict: &OracleVerdict, replay: &Option<WitnessReplay>) -> String {
    let checker = match report {
        Report::Equivalent { endpoints, .. } => {
            format!("the checker proves {endpoints} endpoints equal")
        }
        Report::NonEquivalent { differing, .. } => {
            format!("the checker finds {differing} endpoints that differ")
        }
        Report::Unknown { .. } => "the checker gives no verdict".to_owned(),
    };
    let oracle = match verdict {
        OracleVerdict::Equivalent { basis, .. } => {
            format!("Yosys proves the pair equivalent: {basis}")
        }
        OracleVerdict::NonEquivalent { basis } => format!("Yosys finds a difference: {basis}"),
        OracleVerdict::Undetermined => "Yosys reaches no verdict".to_owned(),
    };
    let by_eval =
        matches!(verdict, OracleVerdict::NonEquivalent { basis } if basis.contains("eval"));
    let replay = if by_eval {
        String::new()
    } else {
        match replay {
            Some(WitnessReplay::Confirmed) => {
                "; eval confirms the checker's witness on both sides".to_owned()
            }
            Some(WitnessReplay::Refuted { gold, gate }) => {
                format!("; eval reads {gold} and {gate} at the endpoint, not the checker's values")
            }
            Some(WitnessReplay::Failed { reason }) => format!("; eval failed: {reason}"),
            _ => String::new(),
        }
    };
    format!("{checker}; {oracle}{replay}")
}

/// Whether ABC `cec` contradicts the checker, and the class and reason
/// then. An inconclusive or failed comparison changes nothing.
fn abc_class(report: &Report, outcome: &AbcOutcome) -> Option<(Class, String)> {
    let cec = match outcome {
        AbcOutcome::Equivalent { .. } => "equivalent",
        AbcOutcome::Mismatch { .. } => "not equivalent",
        _ => return None,
    };
    match (report, outcome) {
        (Report::Equivalent { .. }, AbcOutcome::Mismatch { .. })
        | (Report::NonEquivalent { .. }, AbcOutcome::Equivalent { .. }) => Some((
            Class::Disagree,
            format!("ABC cec reports the pair {cec}, against the checker's verdict"),
        )),
        _ => Some((Class::Agree, format!("ABC cec agrees: {cec}"))),
    }
}

/// The `eval` query that replays `witness` on one side: every input and
/// every state pin is set, and the wires of that side's endpoint are shown.
fn eval_query(parsed: &Parsed, side: Side2, witness: &Witness) -> Result<EvalQuery, String> {
    let (module, library) = parsed.side(side);
    let evaluator = Evaluator::new(module, library);
    let mut sets = Vec::new();
    let (state, endpoint) = match side {
        Side2::Gold => (&witness.state, witness.endpoint.clone()),
        Side2::Gate => (witness.revised_state(), witness.revised_endpoint().0),
    };
    for (name, width) in evaluator.inputs() {
        let value = witness
            .inputs
            .get(name)
            .ok_or_else(|| format!("the witness names no value for input `{name}`"))?;
        evaluate::digits(value, width).map_err(|error| error.to_string())?;
        sets.push(((*name).to_owned(), value.clone()));
    }
    for element in evaluator
        .state_elements()
        .map_err(|error| error.to_string())?
    {
        let held = state.get(element.instance).ok_or_else(|| {
            format!(
                "the witness names no value for state element `{}`",
                element.instance
            )
        })?;
        for (pin, function) in element.cell.pins() {
            let Some(function) = function.function() else {
                continue;
            };
            let Some(complement) = state_pin(element.cell, function) else {
                continue;
            };
            let Some(connection) = element.pins.iter().find(|connection| connection.pin == pin)
            else {
                continue;
            };
            // `.QN()` leaves the pin open, as omitting it does.
            if connection.bits.is_empty() {
                continue;
            }
            let [Signal::Net(bit)] = &connection.bits[..] else {
                return Err(format!(
                    "the state pin `{pin}` of `{}` is not one net bit",
                    element.instance
                ));
            };
            let (net, index) = module
                .location(*bit)
                .ok_or("a state pin beyond the module")?;
            let signal = match index {
                Some(index) => format!("{}[{index}]", net.name()),
                None => net.name().to_owned(),
            };
            let value = match (held.as_str(), complement) {
                ("1'b0", false) | ("1'b1", true) => "1'b0",
                ("1'b1", false) | ("1'b0", true) => "1'b1",
                _ => return Err(format!("`{}` is not a state bit", held)),
            };
            sets.push((signal, value.to_owned()));
        }
    }
    let shows = match endpoint.kind {
        EndpointKind::Output => vec![endpoint.name.clone()],
        kind => {
            let element = evaluator
                .state_elements()
                .map_err(|error| error.to_string())?
                .into_iter()
                .find(|element| element.instance == endpoint.name)
                .ok_or_else(|| format!("no state element `{}`", endpoint.name))?;
            // A control the cell lacks reads no wire: it is the constant 0.
            control(element.sequential, kind)
                .map(Expr::supports)
                .unwrap_or_default()
                .into_iter()
                .map(|name| match element.cell.resolve(name) {
                    Some(Reference::Pin(_)) => Ok(format!("{}.{name}", element.instance)),
                    _ => Err(format!("`{name}` of `{}` is not a pin", element.instance)),
                })
                .collect::<Result<Vec<_>, _>>()?
        }
    };
    Ok(EvalQuery { sets, shows })
}

/// Whether a pin of `function` shows the state of its cell, and if so,
/// whether complemented: the function is the state symbol, possibly through
/// complements and references to other pins.
fn state_pin<'a>(cell: &'a Cell, mut function: &'a Expr) -> Option<bool> {
    let mut inverted = false;
    let mut depth = cell.pins().count();
    loop {
        match function {
            Expr::Not(operand) => {
                inverted = !inverted;
                function = operand;
            }
            Expr::Ref(name) => match cell.resolve(name)? {
                Reference::State(element) => {
                    return Some(inverted ^ (element.symbols()[0] != name.as_str()))
                }
                Reference::Pin(pin) => {
                    depth = depth.checked_sub(1)?;
                    function = pin.function()?;
                }
            },
            _ => return None,
        }
    }
}

/// The value of `endpoint` that an `eval` reading shows on one side.
fn endpoint_from_eval(
    parsed: &Parsed,
    side: Side2,
    endpoint: &Endpoint,
    values: &Values,
) -> Result<String, String> {
    let (module, library) = parsed.side(side);
    let evaluator = Evaluator::new(module, library);
    if endpoint.kind == EndpointKind::Output {
        return values
            .get(&endpoint.name)
            .cloned()
            .ok_or_else(|| format!("eval shows no `{}`", endpoint.name));
    }
    let element = evaluator
        .state_elements()
        .map_err(|error| error.to_string())?
        .into_iter()
        .find(|element| element.instance == endpoint.name)
        .ok_or_else(|| format!("no state element `{}`", endpoint.name))?;
    let Some(expr) = control(element.sequential, endpoint.kind) else {
        return Ok("1'b0".to_owned());
    };
    let value = expr.evaluate(|name| {
        values
            .get(&format!("{}.{name}", element.instance))
            .is_some_and(|value| value == "1'b1")
    });
    Ok(format!("1'b{}", u8::from(value)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mutant::MutationKind;
    use formal_lec::lec::{Constraints, Diagnostic, DiagnosticKind};

    fn entry(class: Class) -> LecEntry {
        LecEntry {
            fixture: "adder8".to_owned(),
            mutation: Some(Mutation {
                seed: 4,
                kind: MutationKind::CellType,
                instance: "u_p0".to_owned(),
                detail: "xr2 -> xn2".to_owned(),
            }),
            checker: None,
            oracle: None,
            oracle_verdict: None,
            witness_replay: None,
            abc: None,
            class,
            reason: String::new(),
        }
    }

    #[test]
    fn a_scope_difference_needs_a_confirmed_witness() {
        let equivalent = Report::Equivalent {
            endpoints: 3,
            registers: Default::default(),
            constraints: Constraints::default(),
        };
        let different = Report::NonEquivalent {
            endpoints: 3,
            differing: 1,
            truncated: false,
            witnesses: Vec::new(),
            registers: Default::default(),
            constraints: Constraints::default(),
        };
        let proven = OracleVerdict::Equivalent {
            method: ProofMethod::Equiv,
            basis: String::new(),
        };
        let mismatch = OracleVerdict::NonEquivalent {
            basis: String::new(),
        };
        assert_eq!(classify(&equivalent, &proven, &None), Class::Agree);
        assert_eq!(classify(&different, &mismatch, &None), Class::Agree);
        assert_eq!(classify(&equivalent, &mismatch, &None), Class::Disagree);
        assert_eq!(
            classify(&different, &proven, &Some(WitnessReplay::Confirmed)),
            Class::ScopeDifference
        );
        assert_eq!(classify(&different, &proven, &None), Class::Disagree);
        assert_eq!(
            classify(
                &different,
                &proven,
                &Some(WitnessReplay::Refuted {
                    gold: "1'b0".to_owned(),
                    gate: "1'b0".to_owned()
                })
            ),
            Class::Disagree
        );
        assert_eq!(
            classify(
                &different,
                &proven,
                &Some(WitnessReplay::Failed {
                    reason: String::new()
                })
            ),
            Class::ToolFailure
        );
        assert_eq!(
            classify(&equivalent, &OracleVerdict::Undetermined, &None),
            Class::ToolFailure
        );
        assert_eq!(
            classify(
                &different,
                &mismatch,
                &Some(WitnessReplay::Refuted {
                    gold: "1'b0".to_owned(),
                    gate: "1'b0".to_owned()
                })
            ),
            Class::Disagree
        );
    }

    #[test]
    fn a_report_names_the_entries_that_fail_it() {
        let report = LecReport {
            yosys_version: None,
            abc_version: None,
            entries: vec![
                entry(Class::Agree),
                entry(Class::ScopeDifference),
                entry(Class::Disagree),
            ],
            mutants: MutantCounts::default(),
            passed: false,
        };
        let failures = report.failures();
        assert_eq!(failures.len(), 1);
        assert!(failures[0].starts_with("adder8 seed 4 (u_p0, xr2 -> xn2): disagree"));
        let diagnostic = |kind| Diagnostic {
            kind,
            side: None,
            name: "n".to_owned(),
            detail: String::new(),
        };
        let unknown = Report::Unknown {
            total: 2,
            truncated: false,
            diagnostics: vec![diagnostic(DiagnosticKind::MultipleDrivers)],
            limit: None,
            constraints: Default::default(),
        };
        assert_eq!(
            classify(&unknown, &OracleVerdict::Undetermined, &None),
            Class::CheckerUnknown
        );
        assert_eq!(
            abc_class(
                &Report::Equivalent {
                    registers: Default::default(),
                    endpoints: 1,
                    constraints: Constraints::default()
                },
                &AbcOutcome::Equivalent {
                    diagnostics: vec![]
                }
            ),
            Some((Class::Agree, "ABC cec agrees: equivalent".to_owned()))
        );
        assert!(abc_class(
            &unknown,
            &AbcOutcome::Equivalent {
                diagnostics: vec![]
            }
        )
        .is_some());
        assert!(abc_class(
            &Report::Equivalent {
                registers: Default::default(),
                endpoints: 1,
                constraints: Constraints::default()
            },
            &AbcOutcome::Skipped {
                reason: String::new()
            }
        )
        .is_none());
        let _ = diagnostic(DiagnosticKind::UndrivenNet);
    }

    #[test]
    fn counts_and_identities_name_the_class_of_every_mutant() {
        let mut counts = MutantCounts::default();
        let mut agreed = entry(Class::Agree);
        agreed.checker = Some(Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default(),
        });
        agreed.oracle_verdict = Some(OracleVerdict::Equivalent {
            method: ProofMethod::Sat,
            basis: String::new(),
        });
        counts.count(&agreed);
        counts.count(&entry(Class::CheckerUnknown));
        assert_eq!(
            (
                counts.total,
                counts.agree,
                counts.checker_unknown,
                counts.equivalent,
                counts.decisive
            ),
            (2, 1, 1, 1, 1)
        );
        assert_eq!(
            entry(Class::Agree).identity(),
            "adder8 seed 4 (u_p0, xr2 -> xn2)"
        );
    }
}
