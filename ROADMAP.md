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

Status as of 2026-12-21, `main` @ `faaf59d`. This file orders the work. It is
not the evidence: what has landed is in the code, its tests and
[`WORK_LOG.md`](WORK_LOG.md); the rules are in [`CLAUDE.md`](CLAUDE.md) and
[`CONTRIBUTING.md`](CONTRIBUTING.md). [`WORK_PLAN.md`](WORK_PLAN.md) is a
generated snapshot of tracker labels, not direction.

## Where it stands

The workspace is at version `0.0.0` ([`Cargo.toml`](Cargo.toml)) with two
crates, the `formal-lec` library and `formal-lec-harness`. There is no
equivalence checker yet: no `lec` module, no Verilog reader in the library, no
AIG-to-SAT encoder and no command-line binary.

Plan step 1, licence gate and differential harness: landed.

- The CI `licence` job runs `cargo deny check licenses sources`, a copyleft
  notice scan and the spec-route pull request check
  ([`.github/workflows/ci.yml`](.github/workflows/ci.yml),
  [`scripts/licence-gate.sh`](scripts/licence-gate.sh), [`deny.toml`](deny.toml);
  #7).
- The harness holds six original structural Verilog pairs, three equivalent and
  three not, an independent four-state evaluator, a JSON verdict schema
  (`Equivalent`, `NonEquivalent`, `Unknown`), and optional Yosys and ABC `cec`
  oracles whose witnesses are replayed before they count
  ([`formal-lec-harness/fixtures/README.md`](formal-lec-harness/fixtures/README.md);
  #8, #1, #27).
- Not there: no external SAT solver is wired in as an oracle, though the README
  names one. The oracle tests skip when the tools are absent, and the CI
  workflow has no step that installs either tool. [`docs/specs/`](docs/specs/README.md) holds no
  specification and `docs/sources.md` does not exist; nothing has used the
  spec route yet.

Plan step 2, AIG and SAT core: two of three slices landed (tracker #2).

- [`formal-lec/src/aig.rs`](formal-lec/src/aig.rs): structural hashing,
  constant and identity folding, fanout and cone-of-influence queries, and
  seeded simulation candidate classes (#4).
- [`formal-lec/src/sat.rs`](formal-lec/src/sat.rs): incremental CDCL with
  assumptions, DIMACS read and write, and a hook for a proof sink (#5).
- Missing: the Tseitin encoder from the AIG to the solver, DRAT emission and
  the independent RUP checker (#6).

Plan step 3, combinational LEC: one of four slices landed (parent #3).

- [`formal-lec/src/frontend/liberty.rs`](formal-lec/src/frontend/liberty.rs)
  reads cell pin functions and `ff` / `latch` state models (#10, #20).
- Missing: the structural Verilog reader (#9), the miter and witness report
  (#11) and SAT sweeping (#12).

Plan steps 4 and 5, sequential LEC and the SVA checker: not started, and no
issue exists for either.

## Now

Both items are approved for building and have no open pull request. Each has
had several build attempts end without one (see the issue threads).

- **#6, Tseitin AIG encoder, DRAT proof emission and independent RUP checker.**
  The repository's one `loom:very-important` item. It is the last slice of #2
  and makes UNSAT verdicts self-certifying; #11 depends on it.
- **#9, parse structural Verilog into bit-resolved netlists.** `loom:important`.
  It gates #11, and through it #3 and #12.

## Next

- **#11, compare mapped netlists with SAT miters and report replayable JSON
  witnesses.** The first production checker, `formal_lec::lec`: match inputs,
  outputs and state cutpoints by name, prove each endpoint with incremental
  SAT, and return bounded JSON witnesses that replay against both netlists.
- **#12, SAT-proved AIG sweeping in the combinational checker.** Fraiging over
  the simulation classes from #4, with verdicts unchanged with and without it.
- Close #3 when #9, #11 and #12 have landed, and #2 when #6 has.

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

- **#11** waits on #6 and #9 (its third dependency, #10, is closed).
- **#12** waits on #11, which supplies the checker and the witness format.
- **#3** (parent) waits on #9, #11 and #12.
- **Steps 4 and 5** wait on step 3 by the README's ordering, and on a scope
  being written; see the open questions.
- Pull request #30, a tooling version bump, is approved and held for an
  operator merge decision (digest in #14). It is not project direction.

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

1. Sequential LEC and the SVA checker (plan steps 4 and 5) have no issue and no scope beyond one README sentence each. Should they be decomposed into issues now, in parallel with step 3, or only after #3 closes?
2. The README and `CLAUDE.md` name external SAT solvers as black-box oracles, but the harness has only Yosys and ABC and no issue adds a solver. Which solver or solvers should be the oracle, and should that land before or after #6?
3. The README says the engine covers RTL as well as gate-level netlists, while every scoped front end is structural (#9 rejects behavioural constructs). Is behavioural RTL ingestion in scope for this repository, and if so at which plan step?
4. `CLAUDE.md` sets rules for CLI surfaces, but the workspace has no binary and no issue plans one. Is a `formal-lec` command-line tool wanted, and at which milestone (with #11, or later)?
5. `CLAUDE.md` says to coordinate shared interchange formats with the sibling tools. For the JSON witness report in #11, is there an existing sibling schema it must follow, or does this repository define it?
