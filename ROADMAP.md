# Roadmap

`formal-lec` is a from-scratch, MIT-licensed Rust logical equivalence checker
(LEC) and bounded SystemVerilog Assertion (SVA) property engine for RTL and
gate-level netlists ([`README.md`](README.md)). It is driving toward the five
steps of [`README.md` §The plan](README.md#the-plan): a licence gate and
differential oracle harness, an AIG with a clean-room CDCL SAT core and checked
UNSAT proofs, a combinational LEC that compares structural Verilog netlists
mapped onto Liberty cells, sequential LEC by `k`-induction and bounded model
checking, and a bounded SVA safety checker that emits VCD counterexample
traces. Every verdict is either a proof or a deterministic JSON counterexample
that replays, and every module is tested on cases with known exact answers and
differentially against Yosys, ABC and external SAT solvers run as black-box
binaries ([`README.md` §Correctness](README.md#correctness)).

Status as of 2026-12-24, `main` @ `1c97e58`. This file orders the work. It is
not the evidence: what has landed is in the code, its tests and
[`WORK_LOG.md`](WORK_LOG.md); the rules are in [`CLAUDE.md`](CLAUDE.md) and
[`CONTRIBUTING.md`](CONTRIBUTING.md). [`WORK_PLAN.md`](WORK_PLAN.md) is a
generated snapshot of tracker labels, not direction.

## Where it stands

The workspace is at version `0.0.0` ([`Cargo.toml`](Cargo.toml)) with two
crates, the `formal-lec` library and `formal-lec-harness`. Plan steps 1 to 3
have landed. The library has a combinational equivalence checker,
`formal_lec::lec`; there is no command-line binary.

Plan step 1, licence gate and differential harness: landed.

- The CI `licence` job runs `cargo deny check licenses sources`, a copyleft
  notice scan, the gate's self-test and the spec-route pull request check
  ([`.github/workflows/ci.yml`](.github/workflows/ci.yml),
  [`scripts/licence-gate.sh`](scripts/licence-gate.sh), [`deny.toml`](deny.toml);
  #7).
- The harness holds six original structural Verilog pairs, three equivalent and
  three not, an independent four-state evaluator, a JSON verdict schema
  (`Equivalent`, `NonEquivalent`, `Unknown`), and optional Yosys and ABC `cec`
  oracles whose witnesses are replayed before they count
  ([`formal-lec-harness/fixtures/README.md`](formal-lec-harness/fixtures/README.md);
  #8, #1, #27). Optional SAT solver and DRAT checker oracles test the crate's
  solver and its proofs.
- Not there: the oracle tests that need external tools skip when the tools are
  absent, and the CI workflow has no step that installs any of them.
  [`docs/specs/`](docs/specs/README.md) holds no specification and
  `docs/sources.md` does not exist; nothing has used the spec route yet.

Plan step 2, AIG and SAT core: landed (tracker #2, closed).

- [`formal-lec/src/aig.rs`](formal-lec/src/aig.rs): structural hashing,
  constant and identity folding, fanout and cone-of-influence queries, and
  seeded simulation candidate classes (#4).
- [`formal-lec/src/sat.rs`](formal-lec/src/sat.rs): incremental CDCL with
  assumptions, DIMACS read and write, and DRAT proof output (#5, #6).
- [`formal-lec/src/tseitin.rs`](formal-lec/src/tseitin.rs): the AIG-to-CNF
  encoder, and [`formal-lec/src/rup.rs`](formal-lec/src/rup.rs): an independent
  RUP proof checker (#6).

Plan step 3, combinational LEC: landed (parent #3, closed).

- [`formal-lec/src/frontend/`](formal-lec/src/frontend): Liberty cell pin
  functions and `ff` / `latch` state models (#10, #20), and structural Verilog
  parsed into bit-resolved netlists (#9).
- [`formal-lec/src/lec.rs`](formal-lec/src/lec.rs): key points matched by name,
  a SAT miter, and replayable JSON witnesses (#11).
- [`formal-lec/src/lec/sweep.rs`](formal-lec/src/lec/sweep.rs): SAT sweeping,
  which merges only solver-proved nodes and changes no verdict (#12).
- The harness checks the checker against the oracles
  ([`formal-lec-harness/src/lec.rs`](formal-lec-harness/src/lec.rs)): on the
  seven mapped pairs of `formal-lec/fixtures/lec/` and on seeded single-cell
  faults in each, Yosys proves or refutes what the checker says, `eval`
  replays each witness on both sides, and ABC `cec` compares the
  combinational pairs (#59;
  [`formal-lec-harness/fixtures/README.md`](formal-lec-harness/fixtures/README.md)).
- Not there: `formal_lec::lec` does not emit or RUP-check a proof for its
  `Equivalent` verdicts. The oracle check covers combinational next-state
  equality from any state; a sequential difference that `eval` confirms and
  `equiv_induct` proves away is a documented class, not a comparison.

Plan steps 4 and 5, sequential LEC and the SVA checker: not started, and no
issue exists for either.

## Now

No issue for a plan step is open.

## Next

Plan steps 4 and 5, described below. Neither can be built until it has an issue
and a scope; see open question 1.

## Later

In the order [`README.md` §The plan](README.md#the-plan) gives them. Neither
has an issue or a written scope beyond the README sentence quoted here.

- **Sequential LEC (step 4).** "Latch/flip-flop state-correspondence unrolling,
  reset initialization, and invariant induction across retimed or clock-gated
  pipelines", by `k`-induction and bounded model checking.
- **Bounded SVA safety property checker (step 5).** Concurrent
  `assert property` / `assume property` sequence compilation (`|->`, `|=>`,
  `##N`, `$past`, `$rose`, `$fell`), producing VCD counterexample traces
  readable by [wavequery](https://github.com/2AMLogic/wavequery).

## Blocked and waiting

- **Steps 4 and 5** wait on a scope being written; see the open questions.
  Step 3, which precedes them in the README's ordering, has landed.

## Not planned

Only what the repository already rules out.

- **No code from another EDA tool.** Nothing is copied or translated: code,
  comments, grammars, lookup tables, error messages or test fixtures. Oracles
  run as external black-box binaries and share no source. Copyleft tool sources
  are read only through the spec route, by a session that writes prose under
  `docs/specs/` and no engine code
  ([`CONTRIBUTING.md`](CONTRIBUTING.md), [`CLAUDE.md`](CLAUDE.md)).
- **No dependency outside the licence allowlist** in [`deny.toml`](deny.toml),
  and no crate from an unknown registry or git source.
- **No unmeasured performance claims.** A speed or accuracy claim cites its
  benchmark, hardware, reference version and reproducing command
  ([`CLAUDE.md`](CLAUDE.md)).
- **No unbounded or non-deterministic report surface.** Query and report output
  is deterministic JSON with explicit pagination or truncation bounds
  ([`CLAUDE.md`](CLAUDE.md)).
- **No duplicate ad-hoc interchange schemas.** Shared formats are coordinated
  with `iapyx`, `chronos`, `wavequery` and `klayout-tools`
  ([`CLAUDE.md`](CLAUDE.md)).
- **Within the current slices:** Liberty timing, power and other non-functional
  groups are skipped rather than modelled (#10), and the structural Verilog
  reader rejects behavioural constructs (#9).

## Open direction questions

1. Sequential LEC and the SVA checker (plan steps 4 and 5) have no issue and
   no scope beyond one README sentence each. Should they be decomposed into
   issues now, and in what order?
2. The README says the engine covers RTL as well as gate-level netlists, while
   the Verilog front end is structural (#9 rejects behavioural constructs). Is
   behavioural RTL ingestion in scope for this repository, and if so at which
   plan step?
3. `CLAUDE.md` sets rules for CLI surfaces, but the checker has landed as a
   library only and no issue plans a binary. Is a `formal-lec` command-line
   tool wanted, and at which milestone?
4. `CLAUDE.md` says to coordinate shared interchange formats with the sibling
   tools. `formal_lec::lec` defines its own JSON report (#11). Is there an
   existing sibling schema it should follow instead?
