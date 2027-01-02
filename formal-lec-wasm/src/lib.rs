//! Deterministic WASI JSON adapter for the browser formal equivalence workbench.
//!
//! Reads a [`SolveRequest`] containing Golden Verilog, Revised Verilog, and an
//! optional Liberty cell library, runs the `formal-lec` lowering, structural
//! hashing, FRAIG SAT sweeping and CDCL SAT search, and, when `verify_rup` is
//! set, proves the miter before the sweep with `formal_lec::lec::certify`.
//! That call checks its own DRAT refutation with `formal_lec::rup` before it
//! returns a certificate, and the response carries it. The result is a
//! bounded, deterministic [`SolveResponse`] with an SVG-ready miter graph.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use formal_lec::aig::{Aig, Lit as AigLit, Node as AigNode};
use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::{Design, Module};
use formal_lec::lec::sweep;
use formal_lec::lec::{
    certify, check_with, Basis, Diagnostic, Endpoint, EndpointKind, Limits, Miter, Netlist,
    Options, Report, Witness,
};
use formal_lec::sat::{Cnf, Proof, ProofStep};
use serde::{Deserialize, Serialize};

/// Upper bound on internal AIG AND nodes returned in [`MiterGraph`].
pub const MAX_GRAPH_AND_NODES: usize = 72;
/// Upper bound on per-bit miter XOR comparators returned in [`MiterGraph`].
pub const MAX_GRAPH_XOR_PROBES: usize = 12;
/// Upper bound on DRAT proof lines returned in [`RupCertificate`].
pub const MAX_DRAT_PREVIEW_LINES: usize = 32;

const fn default_true() -> bool {
    true
}

/// JSON request read from stdin by `formal-lec-wasm`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SolveRequest {
    pub golden_verilog: String,
    pub revised_verilog: String,
    #[serde(default)]
    pub liberty: String,
    #[serde(default = "default_true")]
    pub verify_rup: bool,
    #[serde(default = "default_true")]
    pub sweep: bool,
}

/// Deterministic JSON response written to stdout by `formal-lec-wasm`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolveResponse {
    /// `"EQUIVALENT"`, `"NON_EQUIVALENT"`, `"INCOMPARABLE"`, or `"PARSE_ERROR"`.
    pub status: String,
    /// `"equivalent"`, `"non_equivalent"`, `"unknown"`, or `"parse_error"`.
    pub verdict: String,
    pub error: Option<ErrorDetail>,
    pub stats: PipelineStats,
    pub inputs: Vec<PortSummary>,
    pub outputs: Vec<OutputStatus>,
    pub rup_certificate: Option<RupCertificate>,
    pub engine_report: Option<Report>,
    pub miter_graph: Option<MiterGraph>,
}

/// Parse or elaboration failure details.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ErrorDetail {
    pub stage: String,
    pub line: Option<usize>,
    pub message: String,
    pub diagnostics: Vec<Diagnostic>,
}

/// Counts collected across the lowering, hashing, sweeping, SAT, and RUP
/// passes. The formula and search counts are `None` when no certificate was
/// built: a pair that differs, or `verify_rup` off.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PipelineStats {
    pub primary_input_ports: usize,
    pub primary_input_bits: usize,
    pub state_key_points: usize,
    pub compared_endpoints: usize,
    pub compared_output_bits: usize,
    pub liberty_cells: usize,
    pub aig_and_before_hashing: usize,
    pub aig_and_after_hashing: usize,
    pub aig_and_after_sweeping: usize,
    pub structurally_identical_bits: usize,
    pub sweep_merged_nodes: usize,
    pub sweep_refuted_candidates: usize,
    pub swept_identical_bits: usize,
    /// Variables of the certified formula, the miter before the sweep.
    pub cnf_variables: Option<usize>,
    /// Clauses of the certified formula.
    pub cnf_clauses: Option<usize>,
    /// Conflicts of the solver that refuted the certified formula.
    pub cdcl_conflicts: Option<u64>,
    /// Decisions of the solver that refuted the certified formula.
    pub cdcl_decisions: Option<u64>,
    /// Propagations of the solver that refuted the certified formula.
    pub cdcl_propagations: Option<u64>,
    /// Steps of the checked DRAT refutation.
    pub rup_proof_clauses: Option<usize>,
    /// `"VERIFIED"`, `"SKIPPED"`, `"NOT_APPLICABLE"`, or `"REJECTED"`.
    pub rup_verdict: String,
}

/// Summary of a matched primary input port or sequential state key point.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PortSummary {
    pub name: String,
    pub kind: String,
    pub width: usize,
}

/// Formatted signal assignment value for counterexample display.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignalValue {
    pub name: String,
    pub width: usize,
    pub binary: String,
    pub hex: String,
    pub bits: String,
}

/// Counterexample stimulus and differing values for one non-equivalent endpoint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OutputCounterexample {
    pub inputs: Vec<SignalValue>,
    pub state: Vec<SignalValue>,
    pub golden_value: SignalValue,
    /// Named after the revised endpoint that was read, in the polarity of
    /// the golden netlist.
    pub revised_value: SignalValue,
    /// The kind of the revised endpoint: clear and preset trade places under
    /// a complemented register pair.
    pub revised_kind: EndpointKind,
    /// Whether `revised_value` is the complement of what the revised netlist
    /// computes there.
    pub revised_complemented: bool,
    /// MSB-first bit mask with `'1'` at every differing bit position.
    pub xor_mask: String,
}

/// Equivalence verdict and witness details for a single compared endpoint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OutputStatus {
    pub name: String,
    pub kind: EndpointKind,
    pub width: usize,
    pub range_label: String,
    pub equivalent: bool,
    pub resolution: String,
    pub differing_bits: Vec<i32>,
    pub counterexample: Option<OutputCounterexample>,
}

/// Summary of the certificate of an `Equivalent` verdict, a
/// [`formal_lec::lec::Certificate`]: the formula and the RUP-checked DRAT
/// refutation that `formal_lec::lec::certify` returned.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RupCertificate {
    pub verdict: String,
    pub proof_basis: Basis,
    pub dimacs_header: String,
    pub cnf_variables: usize,
    pub cnf_clauses: usize,
    pub learned_lemmas: usize,
    pub total_steps: usize,
    pub truncated: bool,
    pub drat_preview: Vec<String>,
}

/// Bounded AIG and Miter DAG suitable for direct SVG schematic rendering.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MiterGraph {
    pub focus_label: String,
    pub total_aig_and_nodes: usize,
    pub shown_aig_and_nodes: usize,
    pub total_output_bits: usize,
    pub shown_output_bits: usize,
    pub truncated: bool,
    pub has_witness_values: bool,
    pub max_layer: usize,
    pub nodes: Vec<GraphNode>,
    pub edges: Vec<GraphEdge>,
}

/// One schematic node in [`MiterGraph`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphNode {
    pub id: String,
    pub aig_node_id: Option<usize>,
    /// `"input"`, `"state"`, `"const0"`, `"cut_cone"`, `"and_gold"`, `"and_shared"`,
    /// `"and_revised"`, `"miter_xor"`, or `"miter_root"`.
    pub kind: String,
    /// `"input"`, `"gold"`, `"shared"`, `"revised"`, or `"miter"`.
    pub lane: String,
    pub label: String,
    pub sublabel: Option<String>,
    pub layer: usize,
    pub value: Option<bool>,
    pub differs: bool,
}

/// One directed edge in [`MiterGraph`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphEdge {
    pub from: String,
    pub to: String,
    pub inverted: bool,
    /// `"fanin"`, `"gold_probe"`, `"revised_probe"`, or `"miter_disjunct"`.
    pub role: String,
    pub value: Option<bool>,
    pub sensitized: bool,
}

/// Parse a JSON request string and serialize the resulting [`SolveResponse`].
pub fn solve_json(input: &str) -> String {
    let response = match serde_json::from_str::<SolveRequest>(input) {
        Ok(request) => solve(&request),
        Err(err) => SolveResponse::parse_error("request_json", Some(err.line()), err.to_string()),
    };
    serde_json::to_string(&response).expect("SolveResponse always serializes")
}

/// Execute the combinational equivalence pipeline on `req`.
pub fn solve(req: &SolveRequest) -> SolveResponse {
    let gold_lib_source = if req.liberty.trim().is_empty() {
        "library ( empty ) {}"
    } else {
        req.liberty.as_str()
    };
    let gold_lib = match Library::parse(gold_lib_source) {
        Ok(lib) => lib,
        Err(err) => {
            return SolveResponse::parse_error("liberty", Some(err.line), err.to_string());
        }
    };
    let liberty_cells = gold_lib.cells().count();

    let gold_design = match Design::parse(&req.golden_verilog) {
        Ok(design) => design,
        Err(err) => {
            return SolveResponse::parse_error("golden_verilog", Some(err.line), err.to_string());
        }
    };
    let revised_design = match Design::parse(&req.revised_verilog) {
        Ok(design) => design,
        Err(err) => {
            return SolveResponse::parse_error("revised_verilog", Some(err.line), err.to_string());
        }
    };

    let gold_netlist = Netlist {
        design: &gold_design,
        library: &gold_lib,
        top: None,
    };
    let gate_netlist = Netlist {
        design: &revised_design,
        library: &gold_lib,
        top: None,
    };

    let miter = match Miter::build(&gold_netlist, &gate_netlist) {
        Ok(miter) => miter,
        Err(diagnostics) => {
            return SolveResponse::incomparable(
                "elaboration",
                diagnostics,
                PipelineStats {
                    liberty_cells,
                    rup_verdict: "NOT_APPLICABLE".to_owned(),
                    ..PipelineStats::default()
                },
            );
        }
    };

    let gold_module = gold_design.modules().first();

    let gold_and = Miter::build(&gold_netlist, &gold_netlist)
        .map(|m| count_ands(m.aig()))
        .unwrap_or(0);
    let gate_and = Miter::build(&gate_netlist, &gate_netlist)
        .map(|m| count_ands(m.aig()))
        .unwrap_or(0);
    let aig_and_before_hashing = gold_and + gate_and;
    let aig_and_after_hashing = count_ands(miter.aig());

    let primary_input_ports = miter.inputs().len();
    let primary_input_bits: usize = miter.inputs().iter().map(|(_, word)| word.len()).sum();
    let state_key_points = miter.states().len();
    let compared_endpoints = miter.probes().len();
    let compared_output_bits: usize = miter.probes().iter().map(|p| p.gold.len()).sum();

    let structurally_identical_bits: usize = miter
        .probes()
        .iter()
        .flat_map(|p| p.gold.iter().zip(&p.gate))
        .filter(|(g, r)| g == r)
        .count();

    let swept_opt = req.sweep.then(|| sweep::sweep(miter.aig(), 0));
    let (
        aig_and_after_sweeping,
        sweep_merged_nodes,
        sweep_refuted_candidates,
        swept_identical_bits,
    ) = match &swept_opt {
        Some(swept) => {
            let identical = miter
                .probes()
                .iter()
                .flat_map(|p| p.gold.iter().zip(&p.gate))
                .filter(|(&g, &r)| swept.image(g) == swept.image(r))
                .count();
            (
                count_ands(&swept.aig),
                swept.stats.merged,
                swept.stats.refuted,
                identical,
            )
        }
        None => (aig_and_after_hashing, 0, 0, structurally_identical_bits),
    };

    let options = Options {
        limits: Limits {
            witnesses: 64,
            diagnostics: 32,
            registers: 64,
        },
        sweep: req.sweep.then_some(0),
        held: &[],
        ignored: &[],
        budget: None,
        match_nets: true,
        black_boxes: &[],
    };
    // `certify` returns `Equivalent` only with a certificate that
    // `rup::check` accepted; without `verify_rup` the checker alone decides.
    let (engine_report, certificate) = if req.verify_rup {
        match certify(&gold_netlist, &gate_netlist, &options) {
            Ok(certificate) => (
                Report::Equivalent {
                    endpoints: certificate.endpoints(),
                    registers: Box::new(certificate.registers().clone()),
                    constraints: certificate.constraints().clone(),
                },
                Some(certificate),
            ),
            Err(Report::Unknown { diagnostics, .. }) => {
                // An error, not a verdict: the checker rejected the proof.
                return SolveResponse::incomparable(
                    "certificate",
                    diagnostics,
                    PipelineStats {
                        liberty_cells,
                        rup_verdict: "REJECTED".to_owned(),
                        ..PipelineStats::default()
                    },
                );
            }
            Err(report) => (report, None),
        }
    } else {
        (check_with(&gold_netlist, &gate_netlist, &options), None)
    };
    let rup_verdict = match &certificate {
        Some(_) => "VERIFIED",
        None if req.verify_rup => "NOT_APPLICABLE",
        None => "SKIPPED",
    };
    let rup_certificate = certificate
        .as_ref()
        .map(|cert| build_rup_certificate(cert.cnf(), cert.proof(), cert.basis()));

    let mut inputs_summary = Vec::with_capacity(primary_input_ports + state_key_points);
    for (name, word) in miter.inputs() {
        inputs_summary.push(PortSummary {
            name: (*name).to_owned(),
            kind: "input".to_owned(),
            width: word.len(),
        });
    }
    for (name, _) in miter.states() {
        inputs_summary.push(PortSummary {
            name: name.clone(),
            kind: "state".to_owned(),
            width: 1,
        });
    }

    let witness_by_endpoint: BTreeMap<&Endpoint, &Witness> = match &engine_report {
        Report::NonEquivalent { witnesses, .. } => {
            witnesses.iter().map(|w| (&w.endpoint, w)).collect()
        }
        _ => BTreeMap::new(),
    };

    let primary_witness = match &engine_report {
        Report::NonEquivalent { witnesses, .. } => witnesses.first(),
        _ => None,
    };

    let simulated_values = primary_witness.map(|w| evaluate_witness(&miter, w));

    let outputs = build_output_statuses(
        &miter,
        gold_module,
        swept_opt.as_ref(),
        &witness_by_endpoint,
        &engine_report,
    );

    let miter_graph = build_miter_graph(&miter, gold_module, simulated_values.as_deref());

    let (status, verdict) = match &engine_report {
        Report::Equivalent { .. } => ("EQUIVALENT".to_owned(), "equivalent".to_owned()),
        Report::NonEquivalent { .. } => ("NON_EQUIVALENT".to_owned(), "non_equivalent".to_owned()),
        Report::Unknown { .. } => ("INCOMPARABLE".to_owned(), "unknown".to_owned()),
    };

    SolveResponse {
        status,
        verdict,
        error: None,
        stats: PipelineStats {
            primary_input_ports,
            primary_input_bits,
            state_key_points,
            compared_endpoints,
            compared_output_bits,
            liberty_cells,
            aig_and_before_hashing,
            aig_and_after_hashing,
            aig_and_after_sweeping,
            structurally_identical_bits,
            sweep_merged_nodes,
            sweep_refuted_candidates,
            swept_identical_bits,
            cnf_variables: certificate.as_ref().map(|cert| cert.cnf().num_vars()),
            cnf_clauses: certificate.as_ref().map(|cert| cert.cnf().clauses().len()),
            cdcl_conflicts: certificate.as_ref().map(|cert| cert.stats().conflicts),
            cdcl_decisions: certificate.as_ref().map(|cert| cert.stats().decisions),
            cdcl_propagations: certificate.as_ref().map(|cert| cert.stats().propagations),
            rup_proof_clauses: certificate.as_ref().map(|cert| cert.proof().steps().len()),
            rup_verdict: rup_verdict.to_owned(),
        },
        inputs: inputs_summary,
        outputs,
        rup_certificate,
        engine_report: Some(engine_report),
        miter_graph: Some(miter_graph),
    }
}

impl SolveResponse {
    fn parse_error(stage: &str, line: Option<usize>, message: String) -> Self {
        Self {
            status: "PARSE_ERROR".to_owned(),
            verdict: "parse_error".to_owned(),
            error: Some(ErrorDetail {
                stage: stage.to_owned(),
                line,
                message,
                diagnostics: Vec::new(),
            }),
            stats: PipelineStats {
                rup_verdict: "NOT_APPLICABLE".to_owned(),
                ..PipelineStats::default()
            },
            inputs: Vec::new(),
            outputs: Vec::new(),
            rup_certificate: None,
            engine_report: None,
            miter_graph: None,
        }
    }

    fn incomparable(stage: &str, diagnostics: Vec<Diagnostic>, stats: PipelineStats) -> Self {
        let total = diagnostics.len();
        let mut bounded = diagnostics;
        bounded.truncate(32);
        let truncated = total > bounded.len();
        let message = bounded
            .first()
            .map(|d| format!("{:?} on `{}`: {}", d.kind, d.name, d.detail))
            .unwrap_or_else(|| "netlists could not be compared".to_owned());
        let report = Report::Unknown {
            total,
            truncated,
            diagnostics: bounded.clone(),
            limit: None,
            constraints: Default::default(),
        };
        Self {
            status: "INCOMPARABLE".to_owned(),
            verdict: "unknown".to_owned(),
            error: Some(ErrorDetail {
                stage: stage.to_owned(),
                line: None,
                message,
                diagnostics: bounded,
            }),
            stats,
            inputs: Vec::new(),
            outputs: Vec::new(),
            rup_certificate: None,
            engine_report: Some(report),
            miter_graph: None,
        }
    }
}

fn count_ands(aig: &Aig) -> usize {
    aig.nodes()
        .iter()
        .filter(|node| matches!(node, AigNode::And(..)))
        .count()
}

fn build_rup_certificate(cnf: &Cnf, proof: &Proof, basis: Basis) -> RupCertificate {
    let steps = proof.steps();
    let total_steps = steps.len();
    let learned_lemmas = steps
        .iter()
        .filter(|s| matches!(s, ProofStep::Add(c) if !c.is_empty()))
        .count();
    let truncated = total_steps > MAX_DRAT_PREVIEW_LINES;
    let mut drat = Vec::new();
    proof
        .write_drat(&mut drat)
        .expect("writing into a Vec cannot fail");
    let drat = String::from_utf8(drat).expect("DRAT is ASCII");
    let lines: Vec<&str> = drat.lines().collect();
    let mut shown = Vec::new();
    if truncated {
        shown.extend_from_slice(&lines[..MAX_DRAT_PREVIEW_LINES - 4]);
        shown.extend_from_slice(&lines[lines.len() - 4..]);
    } else {
        shown.extend_from_slice(&lines);
    }
    RupCertificate {
        verdict: "VERIFIED".to_owned(),
        proof_basis: basis,
        dimacs_header: format!("p cnf {} {}", cnf.num_vars(), cnf.clauses().len()),
        cnf_variables: cnf.num_vars(),
        cnf_clauses: cnf.clauses().len(),
        learned_lemmas,
        total_steps,
        truncated,
        drat_preview: shown.into_iter().map(str::to_owned).collect(),
    }
}

/// Extract raw MSB-first `'0'`/`'1'` bits from a sized binary string such as `"8'b00010110"`.
fn parse_sized_binary_bits(literal: &str) -> &str {
    literal
        .split_once("'b")
        .map_or(literal, |(_, digits)| digits)
}

fn bits_to_hex(bits: &str) -> String {
    if bits.is_empty() {
        return "0x0".to_owned();
    }
    let rem = bits.len() % 4;
    let padded = if rem == 0 {
        bits.to_owned()
    } else {
        format!("{}{bits}", "0".repeat(4 - rem))
    };
    let mut hex = String::from("0x");
    for chunk in padded.as_bytes().chunks(4) {
        let mut nibble = 0_u8;
        for &b in chunk {
            nibble = (nibble << 1) | u8::from(b == b'1');
        }
        hex.push(char::from_digit(u32::from(nibble), 16).unwrap_or('0'));
    }
    hex
}

fn format_signal_value(name: &str, literal: &str) -> SignalValue {
    let bits = parse_sized_binary_bits(literal);
    SignalValue {
        name: name.to_owned(),
        width: bits.len(),
        binary: literal.to_owned(),
        hex: bits_to_hex(bits),
        bits: bits.to_owned(),
    }
}

fn declared_bit_indices(module: Option<&Module>, endpoint: &Endpoint, width: usize) -> Vec<i32> {
    if endpoint.kind == EndpointKind::Output {
        if let Some(net) = module.and_then(|m| m.net(&endpoint.name)) {
            if let Some(range) = net.range() {
                let step = if range.msb() >= range.lsb() { -1 } else { 1 };
                return (0..width as i32).map(|k| range.msb() + step * k).collect();
            }
        }
    }
    (0..width as i32).rev().collect()
}

fn range_label(module: Option<&Module>, endpoint: &Endpoint, width: usize) -> String {
    if endpoint.kind == EndpointKind::Output {
        if let Some(net) = module.and_then(|m| m.net(&endpoint.name)) {
            if let Some(range) = net.range() {
                return format!("{}[{}:{}]", endpoint.name, range.msb(), range.lsb());
            }
        }
    }
    if width > 1 {
        format!("{}[{}:0]", endpoint.name, width - 1)
    } else {
        endpoint.name.clone()
    }
}

fn build_output_statuses(
    miter: &Miter<'_>,
    gold_module: Option<&Module>,
    swept_opt: Option<&sweep::Swept>,
    witness_by_endpoint: &BTreeMap<&Endpoint, &Witness>,
    engine_report: &Report,
) -> Vec<OutputStatus> {
    let overall_equivalent = matches!(engine_report, Report::Equivalent { .. });
    let mut list = Vec::with_capacity(miter.probes().len());
    for probe in miter.probes() {
        let width = probe.gold.len();
        let indices = declared_bit_indices(gold_module, &probe.endpoint, width);
        let label = range_label(gold_module, &probe.endpoint, width);
        let hashed_equal = probe.gold == probe.gate;
        let swept_equal = swept_opt.is_some_and(|swept| {
            probe
                .gold
                .iter()
                .zip(&probe.gate)
                .all(|(&g, &r)| swept.image(g) == swept.image(r))
        });

        if let Some(&witness) = witness_by_endpoint.get(&probe.endpoint) {
            let gold_val = format_signal_value(&probe.endpoint.name, &witness.gold);
            let (revised, revised_complemented) = witness.revised_endpoint();
            let rev_val = format_signal_value(&revised.name, &witness.gate);
            let mut xor_mask = String::with_capacity(width);
            let mut differing_bits = Vec::new();
            for ((g_ch, r_ch), &bit_idx) in gold_val
                .bits
                .chars()
                .zip(rev_val.bits.chars())
                .zip(&indices)
            {
                if g_ch != r_ch {
                    xor_mask.push('1');
                    differing_bits.push(bit_idx);
                } else {
                    xor_mask.push('0');
                }
            }
            let inputs: Vec<SignalValue> = miter
                .inputs()
                .iter()
                .filter_map(|(name, _)| {
                    witness
                        .inputs
                        .get(*name)
                        .map(|lit| format_signal_value(name, lit))
                })
                .collect();
            let state: Vec<SignalValue> = miter
                .states()
                .iter()
                .filter_map(|(name, _)| {
                    witness
                        .state
                        .get(name)
                        .map(|lit| format_signal_value(name, lit))
                })
                .collect();
            list.push(OutputStatus {
                name: probe.endpoint.name.clone(),
                kind: probe.endpoint.kind,
                width,
                range_label: label,
                equivalent: false,
                resolution: "COUNTEREXAMPLE_FOUND".to_owned(),
                differing_bits,
                counterexample: Some(OutputCounterexample {
                    inputs,
                    state,
                    golden_value: gold_val,
                    revised_value: rev_val,
                    revised_kind: revised.kind,
                    revised_complemented,
                    xor_mask,
                }),
            });
        } else {
            let equivalent = overall_equivalent || hashed_equal || swept_equal;
            let resolution = if hashed_equal {
                "STRUCTURAL_HASH"
            } else if swept_equal {
                "SAT_SWEEP_PROVED"
            } else if equivalent {
                "CDCL_UNSAT_PROVED"
            } else {
                "COUNTEREXAMPLE_TRUNCATED"
            };
            list.push(OutputStatus {
                name: probe.endpoint.name.clone(),
                kind: probe.endpoint.kind,
                width,
                range_label: label,
                equivalent,
                resolution: resolution.to_owned(),
                differing_bits: Vec::new(),
                counterexample: None,
            });
        }
    }
    list
}

fn evaluate_witness(miter: &Miter<'_>, witness: &Witness) -> Vec<bool> {
    let mut bit_values = BTreeMap::new();
    for (name, word) in miter.inputs() {
        if let Some(literal) = witness.inputs.get(*name) {
            let digits = parse_sized_binary_bits(literal);
            for (&lit, ch) in word.iter().zip(digits.chars()) {
                bit_values.insert(lit.node_id(), ch == '1');
            }
        }
    }
    for (name, lit) in miter.states() {
        if let Some(literal) = witness.state.get(name) {
            let digits = parse_sized_binary_bits(literal);
            let val = digits.starts_with('1');
            bit_values.insert(lit.node_id(), val);
        }
    }
    miter
        .aig()
        .evaluate(|input| bit_values.get(&input.node_id()).copied().unwrap_or(false))
}

struct ComparatorBit {
    id: String,
    label: String,
    gold_lit: AigLit,
    gate_lit: AigLit,
    gold_val: Option<bool>,
    gate_val: Option<bool>,
    differs: bool,
}

fn build_miter_graph(
    miter: &Miter<'_>,
    gold_module: Option<&Module>,
    values: Option<&[bool]>,
) -> MiterGraph {
    let aig = miter.aig();
    let nodes_slice = aig.nodes();
    let total_aig_and_nodes = count_ands(aig);

    // Map every primary input and state pseudo-input node ID to its bit label.
    let mut input_labels: BTreeMap<usize, (&'static str, String)> = BTreeMap::new();
    for (name, word) in miter.inputs() {
        let width = word.len();
        let indices = if let Some(net) = gold_module.and_then(|m| m.net(name)) {
            if let Some(range) = net.range() {
                let step = if range.msb() >= range.lsb() { -1 } else { 1 };
                (0..width as i32)
                    .map(|k| Some(range.msb() + step * k))
                    .collect::<Vec<_>>()
            } else {
                vec![None; width]
            }
        } else if width > 1 {
            (0..width as i32).rev().map(Some).collect()
        } else {
            vec![None; width]
        };
        for (&lit, idx) in word.iter().zip(indices) {
            let label = match idx {
                Some(bit) => format!("{name}[{bit}]"),
                None => (*name).to_owned(),
            };
            input_labels.insert(lit.node_id(), ("input", label));
        }
    }
    for (name, lit) in miter.states() {
        input_labels.insert(lit.node_id(), ("state", name.clone()));
    }

    // Determine Golden vs Revised cone membership for every AIG node.
    let mut in_gold = vec![false; nodes_slice.len()];
    let mut in_revised = vec![false; nodes_slice.len()];
    for probe in miter.probes() {
        for &lit in &probe.gold {
            for cone_lit in aig.cone_of_influence(lit) {
                in_gold[cone_lit.node_id()] = true;
            }
        }
        for &lit in &probe.gate {
            for cone_lit in aig.cone_of_influence(lit) {
                in_revised[cone_lit.node_id()] = true;
            }
        }
    }

    // Enumerate all per-bit endpoint comparators.
    let mut all_comparators: Vec<ComparatorBit> = Vec::new();
    for (p_idx, probe) in miter.probes().iter().enumerate() {
        let width = probe.gold.len();
        let indices = declared_bit_indices(gold_module, &probe.endpoint, width);
        for (offset, ((&g_lit, &r_lit), &bit_idx)) in
            probe.gold.iter().zip(&probe.gate).zip(&indices).enumerate()
        {
            let label = if width > 1 {
                format!("{}[{bit_idx}]", probe.endpoint.name)
            } else {
                probe.endpoint.name.clone()
            };
            let gold_val = values.map(|v| g_lit.eval(v));
            let gate_val = values.map(|v| r_lit.eval(v));
            let differs = match (gold_val, gate_val) {
                (Some(gv), Some(rv)) => gv != rv,
                _ => false,
            };
            all_comparators.push(ComparatorBit {
                id: format!("xor_{p_idx}_{offset}"),
                label,
                gold_lit: g_lit,
                gate_lit: r_lit,
                gold_val,
                gate_val,
                differs,
            });
        }
    }

    let total_output_bits = all_comparators.len();
    let shown_comparators: Vec<&ComparatorBit> = if total_output_bits <= MAX_GRAPH_XOR_PROBES {
        all_comparators.iter().collect()
    } else {
        // Prioritize differing bits first, then preserve declaration order.
        let mut selected_indices = BTreeSet::new();
        for (idx, comp) in all_comparators.iter().enumerate() {
            if comp.differs && selected_indices.len() < MAX_GRAPH_XOR_PROBES {
                selected_indices.insert(idx);
            }
        }
        for idx in 0..all_comparators.len() {
            if selected_indices.len() >= MAX_GRAPH_XOR_PROBES {
                break;
            }
            selected_indices.insert(idx);
        }
        selected_indices
            .into_iter()
            .map(|idx| &all_comparators[idx])
            .collect()
    };

    // Select internal AIG AND nodes up to MAX_GRAPH_AND_NODES.
    let (selected_ands, focus_label, truncated_ands) = if total_aig_and_nodes <= MAX_GRAPH_AND_NODES
    {
        let mut set = BTreeSet::new();
        for (id, node) in nodes_slice.iter().enumerate() {
            if matches!(node, AigNode::And(..)) && (in_gold[id] || in_revised[id]) {
                set.insert(id);
            }
        }
        let label = format!(
            "Full miter cone ({} endpoints, {} output bits)",
            miter.probes().len(),
            total_output_bits
        );
        (set, label, false)
    } else {
        let focus = shown_comparators
            .iter()
            .copied()
            .find(|c| c.differs)
            .or_else(|| {
                shown_comparators
                    .iter()
                    .copied()
                    .find(|c| c.gold_lit != c.gate_lit)
            })
            .or_else(|| shown_comparators.first().copied());

        let mut set = BTreeSet::new();
        if let Some(target) = focus {
            let mut queue = VecDeque::new();
            queue.push_back(target.gold_lit.node_id());
            queue.push_back(target.gate_lit.node_id());
            let mut extent = "Complete AIG cone";
            while let Some(id) = queue.pop_front() {
                let AigNode::And(lhs, rhs) = nodes_slice[id] else {
                    continue;
                };
                if set.contains(&id) {
                    continue;
                }
                if set.len() >= MAX_GRAPH_AND_NODES {
                    extent = "Bounded AIG slice";
                    break;
                }
                set.insert(id);
                queue.push_back(lhs.node_id());
                queue.push_back(rhs.node_id());
            }
            let label = format!(
                "{extent} of {} ({} of {} total AND nodes)",
                target.label,
                set.len(),
                total_aig_and_nodes
            );
            (set, label, true)
        } else {
            (
                BTreeSet::new(),
                "Miter comparator overview".to_owned(),
                total_aig_and_nodes > 0,
            )
        }
    };

    // Determine which primary inputs, constants, or cut-cone placeholders are referenced.
    let mut selected_leaves = BTreeSet::new();
    let mut cut_sources = BTreeSet::new();
    let mut consider_source = |lit: AigLit| {
        let id = lit.node_id();
        match nodes_slice[id] {
            AigNode::Const0 | AigNode::Input => {
                selected_leaves.insert(id);
            }
            AigNode::And(..) => {
                if !selected_ands.contains(&id) {
                    cut_sources.insert(id);
                }
            }
        }
    };

    for &and_id in &selected_ands {
        if let AigNode::And(lhs, rhs) = nodes_slice[and_id] {
            consider_source(lhs);
            consider_source(rhs);
        }
    }
    for comp in &shown_comparators {
        consider_source(comp.gold_lit);
        consider_source(comp.gate_lit);
    }

    // Trace sensitized nodes on the differing cone when a counterexample witness is active.
    let mut sensitized_nodes = BTreeSet::new();
    if values.is_some() {
        let mut stack: Vec<usize> = shown_comparators
            .iter()
            .filter(|c| c.differs)
            .flat_map(|c| [c.gold_lit.node_id(), c.gate_lit.node_id()])
            .collect();
        while let Some(id) = stack.pop() {
            if !sensitized_nodes.insert(id) {
                continue;
            }
            if selected_ands.contains(&id) {
                if let AigNode::And(lhs, rhs) = nodes_slice[id] {
                    stack.push(lhs.node_id());
                    stack.push(rhs.node_id());
                }
            }
        }
    }

    let mut graph_nodes = Vec::new();
    let mut node_layers: BTreeMap<usize, usize> = BTreeMap::new();

    for &leaf_id in &selected_leaves {
        node_layers.insert(leaf_id, 0);
        let val = values.map(|v| v[leaf_id]);
        let (kind, label) = match nodes_slice[leaf_id] {
            AigNode::Const0 => ("const0", "1'b0".to_owned()),
            AigNode::Input => input_labels
                .get(&leaf_id)
                .map(|(k, l)| (*k, l.clone()))
                .unwrap_or_else(|| ("input", format!("in_{leaf_id}"))),
            AigNode::And(..) => unreachable!(),
        };
        graph_nodes.push(GraphNode {
            id: format!("n_{leaf_id}"),
            aig_node_id: Some(leaf_id),
            kind: kind.to_owned(),
            lane: "input".to_owned(),
            label,
            sublabel: val.map(|b| format!("val={}", u8::from(b))),
            layer: 0,
            value: val,
            differs: false,
        });
    }

    let has_cut_placeholder = !cut_sources.is_empty();
    if has_cut_placeholder {
        graph_nodes.push(GraphNode {
            id: "cut_cone".to_owned(),
            aig_node_id: None,
            kind: "cut_cone".to_owned(),
            lane: "shared".to_owned(),
            label: format!("+{} AIG", total_aig_and_nodes - selected_ands.len()),
            sublabel: Some("omitted cone".to_owned()),
            layer: 0,
            value: None,
            differs: false,
        });
    }

    let mut graph_edges = Vec::new();
    let mut max_and_layer = 0_usize;

    for &and_id in &selected_ands {
        let AigNode::And(lhs, rhs) = nodes_slice[and_id] else {
            continue;
        };
        let lhs_layer = node_layers.get(&lhs.node_id()).copied().unwrap_or(0);
        let rhs_layer = node_layers.get(&rhs.node_id()).copied().unwrap_or(0);
        let layer = 1 + lhs_layer.max(rhs_layer);
        max_and_layer = max_and_layer.max(layer);
        node_layers.insert(and_id, layer);

        let (kind, lane) = match (in_gold[and_id], in_revised[and_id]) {
            (true, true) => ("and_shared", "shared"),
            (true, false) => ("and_gold", "gold"),
            (false, true) => ("and_revised", "revised"),
            (false, false) => ("and_shared", "shared"),
        };
        let val = values.map(|v| v[and_id]);
        graph_nodes.push(GraphNode {
            id: format!("n_{and_id}"),
            aig_node_id: Some(and_id),
            kind: kind.to_owned(),
            lane: lane.to_owned(),
            label: format!("&{and_id}"),
            sublabel: val.map(|b| format!("={}", u8::from(b))),
            layer,
            value: val,
            differs: false,
        });

        for fanin in [lhs, rhs] {
            let src_id = fanin.node_id();
            let from = if node_layers.contains_key(&src_id) {
                format!("n_{src_id}")
            } else {
                "cut_cone".to_owned()
            };
            graph_edges.push(GraphEdge {
                from,
                to: format!("n_{and_id}"),
                inverted: fanin.is_complemented(),
                role: "fanin".to_owned(),
                value: values.map(|v| fanin.eval(v)),
                sensitized: sensitized_nodes.contains(&and_id),
            });
        }
    }

    let xor_layer = max_and_layer + 1;
    let root_layer = xor_layer + 1;
    let mut any_differs = false;

    for comp in &shown_comparators {
        any_differs |= comp.differs;
        let sublabel = match (comp.gold_val, comp.gate_val) {
            (Some(gv), Some(rv)) => Some(format!("G={} R={}", u8::from(gv), u8::from(rv))),
            _ if comp.gold_lit == comp.gate_lit => Some("hashed ==".to_owned()),
            _ => Some("G ^ R".to_owned()),
        };
        graph_nodes.push(GraphNode {
            id: comp.id.clone(),
            aig_node_id: None,
            kind: "miter_xor".to_owned(),
            lane: "miter".to_owned(),
            label: comp.label.clone(),
            sublabel,
            layer: xor_layer,
            value: values.map(|_| comp.differs),
            differs: comp.differs,
        });

        if comp.gold_lit == comp.gate_lit {
            let src = comp.gold_lit.node_id();
            let from = if node_layers.contains_key(&src) {
                format!("n_{src}")
            } else {
                "cut_cone".to_owned()
            };
            graph_edges.push(GraphEdge {
                from,
                to: comp.id.clone(),
                inverted: comp.gold_lit.is_complemented(),
                role: "gold_probe".to_owned(),
                value: comp.gold_val,
                sensitized: comp.differs,
            });
        } else {
            for (lit, role, val) in [
                (comp.gold_lit, "gold_probe", comp.gold_val),
                (comp.gate_lit, "revised_probe", comp.gate_val),
            ] {
                let src = lit.node_id();
                let from = if node_layers.contains_key(&src) {
                    format!("n_{src}")
                } else {
                    "cut_cone".to_owned()
                };
                graph_edges.push(GraphEdge {
                    from,
                    to: comp.id.clone(),
                    inverted: lit.is_complemented(),
                    role: role.to_owned(),
                    value: val,
                    sensitized: comp.differs,
                });
            }
        }

        graph_edges.push(GraphEdge {
            from: comp.id.clone(),
            to: "miter_root".to_owned(),
            inverted: false,
            role: "miter_disjunct".to_owned(),
            value: values.map(|_| comp.differs),
            sensitized: comp.differs,
        });
    }

    let miter_differs =
        values.is_some() && (any_differs || all_comparators.iter().any(|c| c.differs));
    graph_nodes.push(GraphNode {
        id: "miter_root".to_owned(),
        aig_node_id: None,
        kind: "miter_root".to_owned(),
        lane: "miter".to_owned(),
        label: "MITER".to_owned(),
        sublabel: Some(if miter_differs {
            "SAT = 1".to_owned()
        } else {
            "UNSAT = 0".to_owned()
        }),
        layer: root_layer,
        value: values.map(|_| miter_differs),
        differs: miter_differs,
    });

    MiterGraph {
        focus_label,
        total_aig_and_nodes,
        shown_aig_and_nodes: selected_ands.len(),
        total_output_bits,
        shown_output_bits: shown_comparators.len(),
        truncated: truncated_ands || shown_comparators.len() < total_output_bits,
        has_witness_values: values.is_some(),
        max_layer: root_layer,
        nodes: graph_nodes,
        edges: graph_edges,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use formal_lec::sat::Lit;

    const DEMO_LIBERTY: &str = r#"
library ( cmos_stdcells ) {
  cell ( INV ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : "!A"; }
  }
  cell ( NAND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "!(A & B)"; }
  }
  cell ( NOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "!(A | B)"; }
  }
  cell ( AND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A & B"; }
  }
  cell ( OR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A | B"; }
  }
  cell ( XOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A ^ B"; }
  }
  cell ( XNOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "(A ^ B)'"; }
  }
  cell ( AOI21 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B )  { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 A2) + B)'"; }
  }
  cell ( AOI22 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B1 ) { direction : input; }
    pin ( B2 ) { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 A2) + (B1 B2))'"; }
  }
  cell ( OAI21 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B )  { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 + A2) B)'"; }
  }
  cell ( MUX2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( S ) { direction : input; }
    pin ( Y ) { direction : output; function : "S B + S' A"; }
  }
}
"#;

    #[test]
    fn equivalent_ripple_vs_cla_adder_verifies_rup_proof_and_graph() {
        let gold = r#"
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout
);
    wire [4:0] c;
    assign c[0]   = cin;
    assign sum    = a ^ b ^ c[3:0];
    assign c[4:1] = (a & b) | ((a ^ b) & c[3:0]);
    assign cout   = c[4];
endmodule
"#;
        let cla = r#"
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout
);
    wire [3:0] p;
    wire [3:0] g;
    wire c1, c2, c3;

    assign p = a ^ b;
    assign g = a & b;

    assign c1   = g[0] | (p[0] & cin);
    assign c2   = g[1] | (p[1] & g[0]) | (p[1] & p[0] & cin);
    assign c3   = g[2] | (p[2] & g[1]) | (p[2] & p[1] & g[0]) | (p[2] & p[1] & p[0] & cin);
    assign cout = g[3] | (p[3] & g[2]) | (p[3] & p[2] & g[1])
                | (p[3] & p[2] & p[1] & g[0]) | (p[3] & p[2] & p[1] & p[0] & cin);

    assign sum[0] = p[0] ^ cin;
    assign sum[1] = p[1] ^ c1;
    assign sum[2] = p[2] ^ c2;
    assign sum[3] = p[3] ^ c3;
endmodule
"#;
        let req = SolveRequest {
            golden_verilog: gold.to_owned(),
            revised_verilog: cla.to_owned(),
            liberty: DEMO_LIBERTY.to_owned(),
            verify_rup: true,
            sweep: true,
        };
        let raw_json = solve_json(&serde_json::to_string(&req).unwrap());
        let resp: SolveResponse = serde_json::from_str(&raw_json).unwrap();
        assert_eq!(resp.status, "EQUIVALENT");
        assert_eq!(resp.verdict, "equivalent");
        assert_eq!(resp.stats.primary_input_ports, 3);
        assert_eq!(resp.stats.primary_input_bits, 9);
        assert_eq!(resp.stats.compared_endpoints, 2);
        assert_eq!(resp.stats.compared_output_bits, 5);
        assert!(resp.stats.aig_and_after_sweeping < resp.stats.aig_and_after_hashing);
        assert!(resp.stats.sweep_merged_nodes > 0);
        assert_eq!(resp.stats.rup_verdict, "VERIFIED");
        assert!(resp.stats.rup_proof_clauses > Some(1));
        let cert = resp.rup_certificate.expect("RUP certificate present");
        assert_eq!(resp.stats.cnf_variables, Some(cert.cnf_variables));
        assert_eq!(resp.stats.cnf_clauses, Some(cert.cnf_clauses));
        assert_eq!(resp.stats.rup_proof_clauses, Some(cert.total_steps));
        assert!(resp.stats.cdcl_conflicts.is_some());
        assert_eq!(cert.verdict, "VERIFIED");
        assert_eq!(cert.proof_basis, Basis::Solver);
        assert_eq!(cert.drat_preview.last().map(String::as_str), Some("0"));
        assert!(resp.outputs.iter().all(|o| o.equivalent));
        let graph = resp.miter_graph.expect("miter graph present");
        assert!(graph.shown_aig_and_nodes <= MAX_GRAPH_AND_NODES);
        assert!(!graph.nodes.is_empty());
        assert!(!graph.edges.is_empty());
    }

    #[test]
    fn large_adder_proof_covers_the_miter_before_sweeping() {
        fn adder(carry: &str) -> String {
            format!(
                "module adder64(input [63:0] a, input [63:0] b, input cin,
                                output [63:0] sum, output cout);
                    wire [64:0] c;
                    assign c[0] = cin;
                    assign c[64:1] = {carry};
                    assign sum = a ^ b ^ c[63:0];
                    assign cout = c[64];
                endmodule"
            )
        }

        let resp = solve(&SolveRequest {
            golden_verilog: adder("(a & b) | ((a ^ b) & c[63:0])"),
            revised_verilog: adder("(a & b) | (a & c[63:0]) | (b & c[63:0])"),
            liberty: String::new(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(resp.status, "EQUIVALENT");
        assert!(resp.stats.aig_and_after_hashing > 600);
        assert_eq!(
            resp.stats.swept_identical_bits,
            resp.stats.compared_output_bits
        );
        assert_eq!(resp.stats.rup_verdict, "VERIFIED");
        let cert = resp.rup_certificate.unwrap();
        assert_eq!(cert.proof_basis, Basis::Solver);
        assert!(cert.total_steps > 1);

        // The certificate is the one `lec::certify` gives for the same pair,
        // so the badge rests on the library's proof and not a second one.
        let library = Library::parse("library ( empty ) {}").unwrap();
        let gold = Design::parse(&adder("(a & b) | ((a ^ b) & c[63:0])")).unwrap();
        let gate = Design::parse(&adder("(a & b) | (a & c[63:0]) | (b & c[63:0])")).unwrap();
        let side = |design| Netlist {
            design,
            library: &library,
            top: None,
        };
        let options = Options {
            limits: Limits {
                witnesses: 64,
                diagnostics: 32,
                registers: 64,
            },
            sweep: Some(0),
            held: &[],
            ignored: &[],
            budget: None,
            match_nets: true,
            black_boxes: &[],
        };
        let expected = certify(&side(&gold), &side(&gate), &options).unwrap();
        assert_eq!(
            cert.dimacs_header,
            expected.dimacs().lines().next().unwrap()
        );
        assert_eq!(cert.cnf_variables, expected.cnf().num_vars());
        assert_eq!(cert.cnf_clauses, expected.cnf().clauses().len());
        assert_eq!(cert.total_steps, expected.proof().steps().len());
        let stats = expected.stats();
        assert_eq!(resp.stats.cnf_variables, Some(expected.cnf().num_vars()));
        assert_eq!(resp.stats.cnf_clauses, Some(expected.cnf().clauses().len()));
        assert_eq!(resp.stats.cdcl_conflicts, Some(stats.conflicts));
        assert_eq!(resp.stats.cdcl_decisions, Some(stats.decisions));
        assert_eq!(resp.stats.cdcl_propagations, Some(stats.propagations));
        assert_eq!(resp.stats.rup_proof_clauses, Some(cert.total_steps));
        assert!(stats.conflicts > 0);
    }

    #[test]
    fn a_netlist_against_itself_certifies_on_structural_hashing_alone() {
        let verilog = "module m (input a, input b, output y); assign y = a & b; endmodule";
        let resp = solve(&SolveRequest {
            golden_verilog: verilog.to_owned(),
            revised_verilog: verilog.to_owned(),
            liberty: String::new(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(resp.status, "EQUIVALENT");
        assert_eq!(resp.stats.rup_verdict, "VERIFIED");
        let cert = resp.rup_certificate.unwrap();
        assert_eq!(cert.proof_basis, Basis::StructuralHashing);
        assert_eq!(cert.dimacs_header, "p cnf 1 2");
        // The proof adds the unit lemma that the constant is false, then
        // the empty clause.
        assert_eq!(cert.drat_preview, ["-1 0", "0"]);
        assert_eq!(cert.total_steps, 2);
        assert_eq!(cert.learned_lemmas, 1);
        // No bit has two sides, so the solver was asked nothing.
        assert_eq!(resp.stats.cdcl_conflicts, Some(0));
        assert_eq!(resp.stats.cdcl_decisions, Some(0));
        assert_eq!(resp.stats.cdcl_propagations, Some(0));
    }

    #[test]
    fn without_verify_rup_the_checker_decides_and_no_proof_is_counted() {
        let verilog = "module m (input a, input b, input c, output y); assign y = (a & b) | (a & c); endmodule";
        let other =
            "module m (input a, input b, input c, output y); assign y = a & (b | c); endmodule";
        let resp = solve(&SolveRequest {
            golden_verilog: verilog.to_owned(),
            revised_verilog: other.to_owned(),
            liberty: String::new(),
            verify_rup: false,
            sweep: true,
        });
        assert_eq!(resp.status, "EQUIVALENT");
        assert_eq!(resp.stats.rup_verdict, "SKIPPED");
        assert!(resp.rup_certificate.is_none());
        assert_eq!(resp.stats.cnf_variables, None);
        assert_eq!(resp.stats.cnf_clauses, None);
        assert_eq!(resp.stats.cdcl_conflicts, None);
        assert_eq!(resp.stats.cdcl_decisions, None);
        assert_eq!(resp.stats.cdcl_propagations, None);
        assert_eq!(resp.stats.rup_proof_clauses, None);
    }

    #[test]
    fn a_complemented_register_is_named_and_marked_in_the_counterexample() {
        let liberty = r#"library ( l ) { cell ( DFF ) {
            ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
            pin ( D ) { direction : input; } pin ( CK ) { direction : input; }
            pin ( Q ) { direction : output; function : "IQ"; }
            pin ( QN ) { direction : output; function : "IQN"; } } }"#;
        let module = |register: &str| {
            format!("module m (input d, input clk, output q); {register} endmodule")
        };
        let resp = solve(&SolveRequest {
            golden_verilog: module("DFF _1_ (.D(d), .CK(clk), .Q(q));"),
            revised_verilog: module("DFF _7_ (.D(d), .CK(clk), .QN(q));"),
            liberty: liberty.to_owned(),
            verify_rup: true,
            sweep: true,
        });
        let cex = resp
            .outputs
            .iter()
            .find_map(|output| output.counterexample.as_ref())
            .expect("the next states differ");
        assert_eq!(cex.revised_value.name, "_7_");
        assert_eq!(cex.revised_kind, EndpointKind::NextState);
        assert!(cex.revised_complemented);
    }

    #[test]
    fn the_focus_label_tells_a_cone_that_fits_from_one_that_is_cut() {
        let graph = |focus_ands: usize| {
            let chain = |port: &str, ands: usize| {
                let bits: Vec<String> = (0..=ands).map(|n| format!("{port}[{n}]")).collect();
                bits.join(" & ")
            };
            let verilog = format!(
                "module m (input [{focus_ands}:0] a, input [5:0] b, output focus, output other);
                    assign focus = {};
                    assign other = {};
                endmodule",
                chain("a", focus_ands),
                chain("b", 5)
            );
            let resp = solve(&SolveRequest {
                golden_verilog: verilog.clone(),
                revised_verilog: verilog,
                liberty: String::new(),
                verify_rup: false,
                sweep: false,
            });
            resp.miter_graph.expect("miter graph present")
        };

        let fits = graph(MAX_GRAPH_AND_NODES);
        assert_eq!(
            fits.focus_label,
            "Complete AIG cone of focus (72 of 77 total AND nodes)"
        );
        assert_eq!(fits.shown_aig_and_nodes, MAX_GRAPH_AND_NODES);
        // The other output's nodes are still left out of the graph.
        assert!(fits.truncated);

        let cut = graph(MAX_GRAPH_AND_NODES + 1);
        assert_eq!(
            cut.focus_label,
            "Bounded AIG slice of focus (72 of 78 total AND nodes)"
        );
        assert_eq!(cut.shown_aig_and_nodes, MAX_GRAPH_AND_NODES);
        assert!(cut.truncated);
    }

    fn one_literal_proof(len: usize) -> Proof {
        let mut proof = Proof::new();
        for n in 1..=len {
            proof.add(&[Lit::from_dimacs(n as i32).unwrap()]);
        }
        proof
    }

    #[test]
    fn drat_preview_keeps_every_line_of_a_short_proof() {
        let proof = one_literal_proof(MAX_DRAT_PREVIEW_LINES);
        let cert = build_rup_certificate(&Cnf::new(), &proof, Basis::Solver);
        assert_eq!(cert.total_steps, MAX_DRAT_PREVIEW_LINES);
        assert!(!cert.truncated);
        let expected: Vec<String> = (1..=MAX_DRAT_PREVIEW_LINES)
            .map(|n| format!("{n} 0"))
            .collect();
        assert_eq!(cert.drat_preview, expected);
    }

    #[test]
    fn drat_preview_keeps_the_head_and_tail_of_a_long_proof() {
        let len = MAX_DRAT_PREVIEW_LINES + 1;
        let cert = build_rup_certificate(&Cnf::new(), &one_literal_proof(len), Basis::Solver);
        assert_eq!(cert.total_steps, len);
        assert!(cert.truncated);
        let expected: Vec<String> = (1..=MAX_DRAT_PREVIEW_LINES - 4)
            .chain(len - 3..=len)
            .map(|n| format!("{n} 0"))
            .collect();
        assert_eq!(cert.drat_preview, expected);
    }

    #[test]
    fn drat_preview_renders_deletions_and_the_empty_clause() {
        let mut proof = Proof::new();
        let a = Lit::from_dimacs(1).unwrap();
        proof.add(&[a, !a]);
        proof.delete(&[!a]);
        proof.add(&[]);
        let cert = build_rup_certificate(&Cnf::new(), &proof, Basis::Solver);
        assert_eq!(cert.drat_preview, ["1 -1 0", "d -1 0", "0"]);
        assert_eq!(cert.total_steps, 3);
        assert!(!cert.truncated);
        assert_eq!(cert.learned_lemmas, 1);
    }

    #[test]
    fn non_equivalent_eco_bug_returns_concrete_counterexample_and_sensitized_graph() {
        let gold = r#"
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout,
    output wire       low_parity
);
    wire [4:0] c;
    assign c[0]       = cin;
    assign sum        = a ^ b ^ c[3:0];
    assign c[4:1]     = (a & b) | ((a ^ b) & c[3:0]);
    assign cout       = c[4];
    assign low_parity = a[0] ^ b[0];
endmodule
"#;
        // Subtle ECO bug: dropped `(p[2] & p[1] & p[0] & cin)` from `c3`.
        let buggy = r#"
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout,
    output wire       low_parity
);
    wire [3:0] p;
    wire [3:0] g;
    wire c1, c2, c3;

    assign p = a ^ b;
    assign g = a & b;

    assign c1   = g[0] | (p[0] & cin);
    assign c2   = g[1] | (p[1] & g[0]) | (p[1] & p[0] & cin);
    assign c3   = g[2] | (p[2] & g[1]) | (p[2] & p[1] & g[0]);
    assign cout = g[3] | (p[3] & c3);

    assign sum[0] = p[0] ^ cin;
    assign sum[1] = p[1] ^ c1;
    assign sum[2] = p[2] ^ c2;
    assign sum[3] = p[3] ^ c3;
    assign low_parity = a[0] ^ b[0];
endmodule
"#;
        let resp = solve(&SolveRequest {
            golden_verilog: gold.to_owned(),
            revised_verilog: buggy.to_owned(),
            liberty: DEMO_LIBERTY.to_owned(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(resp.status, "NON_EQUIVALENT");
        assert_eq!(resp.verdict, "non_equivalent");
        assert_eq!(resp.stats.rup_verdict, "NOT_APPLICABLE");
        // No certificate, so no formula or search counts to show.
        assert!(resp.rup_certificate.is_none());
        assert_eq!(resp.stats.cnf_variables, None);
        assert_eq!(resp.stats.cnf_clauses, None);
        assert_eq!(resp.stats.cdcl_conflicts, None);
        assert_eq!(resp.stats.cdcl_decisions, None);
        assert_eq!(resp.stats.cdcl_propagations, None);
        assert_eq!(resp.stats.rup_proof_clauses, None);

        let sum_out = resp.outputs.iter().find(|o| o.name == "sum").unwrap();
        assert!(!sum_out.equivalent);
        assert_eq!(sum_out.differing_bits, vec![3]);
        let cex = sum_out.counterexample.as_ref().unwrap();
        assert_ne!(cex.golden_value.bits, cex.revised_value.bits);
        assert_eq!(cex.xor_mask, "1000");

        let parity_out = resp
            .outputs
            .iter()
            .find(|o| o.name == "low_parity")
            .unwrap();
        assert!(parity_out.equivalent);

        let graph = resp.miter_graph.expect("miter graph present");
        assert!(graph.has_witness_values);
        assert!(graph
            .nodes
            .iter()
            .any(|n| n.kind == "miter_xor" && n.differs));
        assert!(graph
            .nodes
            .iter()
            .any(|n| n.kind == "miter_root" && n.differs));
    }

    #[test]
    fn liberty_mapped_aoi_oai_refactor_proves_equivalent() {
        let gold = r#"
module ctrl_unit (
    input  wire [1:0] a,
    input  wire [1:0] b,
    input  wire       sel,
    input  wire       en,
    output wire [1:0] y,
    output wire       eq
);
    assign y[0] = en & ((sel & b[0]) | (~sel & a[0]));
    assign y[1] = en & ((sel & b[1]) | (~sel & a[1]));
    assign eq   = ~(a[0] ^ b[0]) & ~(a[1] ^ b[1]);
endmodule
"#;
        let revised = r#"
module ctrl_unit (
    input  wire [1:0] a,
    input  wire [1:0] b,
    input  wire       sel,
    input  wire       en,
    output wire [1:0] y,
    output wire       eq
);
    wire sel_n, en_n;
    wire m0_n, m1_n;
    wire eq0, eq1;

    INV   u_seln (.A(sel), .Y(sel_n));
    INV   u_enn  (.A(en),  .Y(en_n));

    AOI22 u_m0 (.A1(sel_n), .A2(a[0]), .B1(sel), .B2(b[0]), .Y(m0_n));
    NOR2  u_y0 (.A(m0_n), .B(en_n), .Y(y[0]));

    AOI22 u_m1 (.A1(sel_n), .A2(a[1]), .B1(sel), .B2(b[1]), .Y(m1_n));
    NOR2  u_y1 (.A(m1_n), .B(en_n), .Y(y[1]));

    XNOR2 u_eq0 (.A(a[0]), .B(b[0]), .Y(eq0));
    XNOR2 u_eq1 (.A(a[1]), .B(b[1]), .Y(eq1));
    AND2  u_eq  (.A(eq0),  .B(eq1),  .Y(eq));
endmodule
"#;
        let resp = solve(&SolveRequest {
            golden_verilog: gold.to_owned(),
            revised_verilog: revised.to_owned(),
            liberty: DEMO_LIBERTY.to_owned(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(resp.status, "EQUIVALENT");
        assert_eq!(resp.stats.rup_verdict, "VERIFIED");
        assert_eq!(resp.stats.liberty_cells, 11);
        assert!(!resp.miter_graph.unwrap().truncated);
    }

    #[test]
    fn parse_and_elaboration_errors_report_clean_diagnostics() {
        let bad_v = solve(&SolveRequest {
            golden_verilog: "module broken (input a, output y); assign y = ; endmodule".to_owned(),
            revised_verilog: "module broken (input a, output y); assign y = a; endmodule"
                .to_owned(),
            liberty: String::new(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(bad_v.status, "PARSE_ERROR");
        assert_eq!(bad_v.error.unwrap().stage, "golden_verilog");

        let mismatch = solve(&SolveRequest {
            golden_verilog: "module m (input [1:0] a, output y); assign y = a[0]; endmodule"
                .to_owned(),
            revised_verilog: "module m (input [2:0] a, output y); assign y = a[0]; endmodule"
                .to_owned(),
            liberty: String::new(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(mismatch.status, "INCOMPARABLE");
        assert_eq!(mismatch.stats.rup_verdict, "NOT_APPLICABLE");
        let err = mismatch.error.unwrap();
        assert_eq!(err.stage, "elaboration");
        assert!(!err.diagnostics.is_empty());
    }

    #[test]
    fn barrel_shifter_and_carry_polarity_presets_verify_cleanly() {
        // Preset 3: 6-bit carry-chain polarity ECO bug + repair
        let gold6 = r#"
module adder6_eco (
    input  wire [5:0] a,
    input  wire [5:0] b,
    input  wire       cin,
    output wire [5:0] sum,
    output wire       cout,
    output wire       low_zero
);
    wire [6:0] c;
    assign c[0]     = cin;
    assign sum      = a ^ b ^ c[5:0];
    assign c[6:1]   = (a & b) | ((a ^ b) & c[5:0]);
    assign cout     = c[6];
    assign low_zero = ~(sum[0] | sum[1] | sum[2]);
endmodule
"#;
        let lib_with_nor3 = format!(
            "{}\n",
            DEMO_LIBERTY.replace(
                "  cell ( XOR2 )",
                "  cell ( NOR3 ) {\n    pin ( A ) { direction : input; }\n    pin ( B ) { direction : input; }\n    pin ( C ) { direction : input; }\n    pin ( Y ) { direction : output; function : \"!(A | B | C)\"; }\n  }\n  cell ( XOR2 )"
            )
        );
        let buggy6 = r#"
module adder6_eco (
    input  wire [5:0] a,
    input  wire [5:0] b,
    input  wire       cin,
    output wire [5:0] sum,
    output wire       cout,
    output wire       low_zero
);
    wire [5:0] p;
    wire [5:0] gn;
    wire [5:0] tn;
    wire [6:0] c;
    assign c[0] = cin;
    XOR2  u_p0 (.A(a[0]),  .B(b[0]),  .Y(p[0]));
    NAND2 u_g0 (.A(a[0]),  .B(b[0]),  .Y(gn[0]));
    NAND2 u_t0 (.A(p[0]),  .B(c[0]),  .Y(tn[0]));
    NAND2 u_c0 (.A(gn[0]), .B(tn[0]), .Y(c[1]));
    XOR2  u_s0 (.A(p[0]),  .B(c[0]),  .Y(sum[0]));
    XOR2  u_p1 (.A(a[1]),  .B(b[1]),  .Y(p[1]));
    NAND2 u_g1 (.A(a[1]),  .B(b[1]),  .Y(gn[1]));
    NAND2 u_t1 (.A(p[1]),  .B(c[1]),  .Y(tn[1]));
    NAND2 u_c1 (.A(gn[1]), .B(tn[1]), .Y(c[2]));
    XOR2  u_s1 (.A(p[1]),  .B(c[1]),  .Y(sum[1]));
    XOR2  u_p2 (.A(a[2]),  .B(b[2]),  .Y(p[2]));
    NAND2 u_g2 (.A(a[2]),  .B(b[2]),  .Y(gn[2]));
    NAND2 u_t2 (.A(p[2]),  .B(c[2]),  .Y(tn[2]));
    NAND2 u_c2 (.A(gn[2]), .B(tn[2]), .Y(c[3]));
    XOR2  u_s2 (.A(p[2]),  .B(c[2]),  .Y(sum[2]));
    XOR2  u_p3 (.A(a[3]),  .B(b[3]),  .Y(p[3]));
    NAND2 u_g3 (.A(a[3]),  .B(b[3]),  .Y(gn[3]));
    NAND2 u_t3 (.A(p[3]),  .B(c[3]),  .Y(tn[3]));
    NAND2 u_c3 (.A(gn[3]), .B(p[3]),  .Y(c[4]));
    XOR2  u_s3 (.A(p[3]),  .B(c[3]),  .Y(sum[3]));
    XOR2  u_p4 (.A(a[4]),  .B(b[4]),  .Y(p[4]));
    NAND2 u_g4 (.A(a[4]),  .B(b[4]),  .Y(gn[4]));
    NAND2 u_t4 (.A(p[4]),  .B(c[4]),  .Y(tn[4]));
    NAND2 u_c4 (.A(gn[4]), .B(tn[4]), .Y(c[5]));
    XOR2  u_s4 (.A(p[4]),  .B(c[4]),  .Y(sum[4]));
    XOR2  u_p5 (.A(a[5]),  .B(b[5]),  .Y(p[5]));
    NAND2 u_g5 (.A(a[5]),  .B(b[5]),  .Y(gn[5]));
    NAND2 u_t5 (.A(p[5]),  .B(c[5]),  .Y(tn[5]));
    NAND2 u_c5 (.A(gn[5]), .B(tn[5]), .Y(c[6]));
    XOR2  u_s5 (.A(p[5]),  .B(c[5]),  .Y(sum[5]));
    assign cout = c[6];
    NOR3 u_lz (.A(sum[0]), .B(sum[1]), .C(sum[2]), .Y(low_zero));
endmodule
"#;
        let bug_resp = solve(&SolveRequest {
            golden_verilog: gold6.to_owned(),
            revised_verilog: buggy6.to_owned(),
            liberty: lib_with_nor3.clone(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(bug_resp.status, "NON_EQUIVALENT");
        assert!(
            bug_resp
                .outputs
                .iter()
                .find(|o| o.name == "low_zero")
                .unwrap()
                .equivalent
        );
        assert!(
            !bug_resp
                .outputs
                .iter()
                .find(|o| o.name == "sum")
                .unwrap()
                .equivalent
        );

        let fixed6 = buggy6.replace(".B(p[3]),  .Y(c[4])", ".B(tn[3]), .Y(c[4])");
        let fixed_resp = solve(&SolveRequest {
            golden_verilog: gold6.to_owned(),
            revised_verilog: fixed6,
            liberty: lib_with_nor3.clone(),
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(fixed_resp.status, "EQUIVALENT");
        assert_eq!(fixed_resp.stats.rup_verdict, "VERIFIED");

        // Preset 4: 8-bit barrel shifter bounded graph + RUP proof
        let barrel_gold = include_str!("../../formal-lec/fixtures/lec/rotator_gold.v");
        let barrel_gate = include_str!("../../formal-lec/fixtures/lec/rotator_gate.v");
        let barrel_resp = solve(&SolveRequest {
            golden_verilog: barrel_gold.to_owned(),
            revised_verilog: barrel_gate.to_owned(),
            liberty: lib_with_nor3,
            verify_rup: true,
            sweep: true,
        });
        assert_eq!(barrel_resp.status, "EQUIVALENT");
        assert_eq!(barrel_resp.stats.rup_verdict, "VERIFIED");
        let graph = barrel_resp.miter_graph.unwrap();
        assert!(graph.truncated);
        assert!(graph.shown_aig_and_nodes <= MAX_GRAPH_AND_NODES);
    }
}
