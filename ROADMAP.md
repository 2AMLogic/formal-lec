# Roadmap

`formal-lec` is a from-scratch, MIT-licensed Rust logical equivalence checker
(LEC) and bounded SystemVerilog Assertion (SVA) property engine for RTL and
gate-level netlists ([`README.md`](README.md)). It is driving toward the five
steps of [`README.md` §The plan](README.md#the-plan): a licence gate and
differential oracle harness, an AIG with a clean-room CDCL SAT core and checked
UNSAT proofs, a combinational LEC that compares structural Verilog netlists
mapped onto Liberty cells, sequential LEC by `k`-induction and bounded model
checking, and a bounded SVA safety checker. Every verdict is either a proof
or a deterministic JSON counterexample that replays, and every module is tested on cases with known exact answers and
differentially against Yosys, ABC and external SAT solvers run as black-box
binaries ([`README.md` §Correctness](README.md#correctness)).

Status as of 2027-01-02, `origin/main` @ `9d305dd`. This file orders the work.
It is not the evidence: what has landed is in the code, its tests and
[`WORK_LOG.md`](WORK_LOG.md); the rules are in [`CLAUDE.md`](CLAUDE.md) and
[`CONTRIBUTING.md`](CONTRIBUTING.md). [`WORK_PLAN.md`](WORK_PLAN.md) is a
generated snapshot of tracker labels, not direction.

## Where it stands

The workspace is at version `0.0.0` ([`Cargo.toml`](Cargo.toml)) with three
crates, the `formal-lec` library, `formal-lec-harness` and `formal-lec-wasm`.
Plan steps 1 to 5 have landed. The library has a combinational equivalence
checker, `formal_lec::lec`, a sequential one, `formal_lec::seq`, and a bounded
checker of concurrent assertions, `formal_lec::sva`. The
[`formal-lec` program](formal-lec/README.md) runs combinational comparisons
with `comb`, bounded sequential comparisons with `seq --depth`, sequential
proofs with `seq --induction`, and bounded assertion checks with `sva`.
Each command prints one JSON object with the verdict and requested files.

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
  absent, and the CI workflow has no step that installs any of them (#78,
  open; see Blocked and waiting).
  [`docs/specs/`](docs/specs/README.md) holds no specification and
  `docs/sources.md` does not exist; nothing has used the spec route yet.

Plan step 2, AIG and SAT core: landed (tracker #2, closed).

- [`formal-lec/src/aig.rs`](formal-lec/src/aig.rs): structural hashing,
  constant and identity folding, cone-of-influence queries, and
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
- Attribute instances, `(* name [= value], ... *)` (IEEE Std 1364-2005, 3.8),
  are metadata that the structural reader parses and discards (#200;
  [`formal-lec/src/frontend/verilog/attribute.rs`](formal-lec/src/frontend/verilog/attribute.rs)).
  Consecutive instances may stand before a module, an ANSI port
  declaration, a module item or a named or positional port connection. Each
  entry is checked for syntax, then its name and value are dropped: no name
  is resolved and no expression evaluated, so the parsed design is the same
  with and without them, and a Yosys `write_verilog` export needs no
  `-noattr`. An instance is at most 65,536 bytes; an unterminated one, a
  malformed entry and an attribute in any other position are errors at
  their line.
- [`formal-lec/src/lec.rs`](formal-lec/src/lec.rs): key points matched by name,
  a SAT miter, and replayable JSON witnesses (#11). Registers are paired by
  the nets they drive through `assign` aliases, each name with its parity,
  so a pair reached as the state on one side and its complement on the
  other is compared complemented; and cells or modules named as black
  boxes are compared by their pins alone, in `comb`, `seq` and the proof by
  induction, with the inputs of every instance compared, the outputs free
  variables the two sides share, and the assumption a verdict rests on in
  the report, the certificate and the docs (#174).
- [`formal-lec/src/lec/sweep.rs`](formal-lec/src/lec/sweep.rs): SAT sweeping,
  which merges only solver-proved nodes and changes no verdict (#12).
- [`formal_lec::lec::certify`](formal-lec/src/lec.rs): a certificate with an
  `Equivalent` verdict, and no such verdict without one (#60). It holds the
  miter of the two netlists before sweeping as DIMACS, a DRAT refutation of
  it that [`formal_lec::rup`](formal-lec/src/rup.rs) checks before the
  certificate is returned, and a JSON map from the variables to the ports
  and state elements. It is built without sweeping, so it rests on no merge.
  The harness hands the certificate of every mapped pair to the
  `DRAT_CHECKER_BIN` oracle.
- The harness checks the checker against the oracles
  ([`formal-lec-harness/src/lec.rs`](formal-lec-harness/src/lec.rs)): on the
  seven mapped pairs of `formal-lec/fixtures/lec/` and on seeded single-cell
  faults in each, Yosys proves or refutes what the checker says, `eval`
  replays each witness on both sides, and ABC `cec` compares the
  combinational pairs (#59;
  [`formal-lec-harness/fixtures/README.md`](formal-lec-harness/fixtures/README.md)).
- Not there: `check` still reports the solver's word alone, and a
  `NonEquivalent` verdict rests on a witness that replays rather than on a
  checked proof. A certificate covers the lowered graph, not the parsers and
  the lowering. The oracle check covers combinational next-state equality
  from any state; a sequential difference that `eval` confirms and
  `equiv_induct` proves away is a documented class, not a comparison.

Plan step 4, sequential LEC: landed (#61, #62).

- [`formal-lec/src/seq.rs`](formal-lec/src/seq.rs): each netlist lowered to a
  transition system, with inputs and outputs matched by name and registers
  not matched at all; bounded model checking from reset on one incremental
  solver; verdicts `BoundedEquivalent { depth }`, `NonEquivalent` with a
  witness that replays, and `Unknown` with diagnostics.
- [`formal-lec/src/seq/induction.rs`](formal-lec/src/seq/induction.rs): the
  unbounded proof by `k`-induction, `formal_lec::seq::induction`. It returns
  `Equivalent { k, equalities }` with a certificate, `NonEquivalent` with the
  witness of the bounded check, or `Unknown { k, base_cycles, unproved }` at
  the limit: the cycles from reset the base case covered, and the registers
  no equality at `k` was proved for. `formal-lec seq --induction <k>` runs it
  from the command line, and writes its certificate with `--drat` and
  `--dimacs`, one file per refutation.
- Flip-flops clocked through a clock gate are lowered as registers with a
  load enable, the gate recognised by its cells' functions (#121): one
  latch transparent while the clock is idle before the edge, and the clock
  ANDed with the latch output, as one cell or as separate cells, and the
  mirror for the other edge. Every other clock gate is a diagnostic that
  names the failed condition. The fixtures `enable_gold.v`,
  `enable_gate.v`, `enable_icg.v`, `enable_bug.v` and `enable_fall_*.v` of
  `formal-lec/fixtures/lec/` hold the pairs, with the cells of
  `clock_gate_cells.lib`.
- Both halves sweep the formulas they unroll, and the proof proposes first
  the registers of one name on the two sides (#181), so `seq` gives a verdict
  on the full block of the SKY130 HD probe: `BoundedEquivalent` from
  `--depth`, which is no proof, and `Equivalent` from `--induction` (under
  Unbounded proof by `k`-induction below).
- The scope below covers single-clock designs, including the supported
  clock gates, ordinary single-clock latches (#180) and retiming proved by
  register-to-net equalities (#132).

Plan step 5, the SVA checker: landed (#81, #82, #83). A pass applies up to
the requested depth. The writer of the VCD counterexample traces has landed,
over the witness of the sequential checker (#84), and the `sva` command
checks properties from the command line and traces a violated assertion
(#114). Sequences accept delay ranges with `disable iff` (#105) and
consecutive repetition with constant bounds (#134), goto, non-consecutive
and zero-lower-bound repetition (#159), delay ranges and repetitions
without an upper bound (#182), and `cover property` is
searched for to the same depth (#146). The properties may be written in the
modules of the netlist, and are checked once per instance of their module,
bound through what the instance joins the ports to (#161). The scope below
adds composition (#168), containment and conditions (#173), inline
declarations and defaults (#190), repeated sequences (#193), bound checker
modules (#194) and nested implications (#210). A proof for
every cycle by induction is not there: #120 is open and its PR #122 is held
(see Blocked and waiting), so `sva` on `main` checks to a depth.

- [`formal-lec/src/sva.rs`](formal-lec/src/sva.rs): a reader for the subset in
  the section below, and an evaluator that judges a property on one finite
  trace of net values, with no solver and no netlist. It fixes the meaning
  that compiled properties are to be tested against.
- [`formal-lec/src/seq/safety.rs`](formal-lec/src/seq/safety.rs): a bounded
  safety check of one netlist from reset, by the lowering, reset and clock
  rules of `formal_lec::seq`. It takes net bits that must hold and net bits
  assumed to hold in every cycle, and answers `BoundedPass { depth }`, which
  is no proof, `Violated` with a witness, `ContradictoryAssumptions`, or
  `Unknown` with diagnostics. `formal-lec-harness/tests/safety_oracle.rs`
  compares it with Yosys, and skips when Yosys is absent.
- [`formal-lec/src/sva/bounded.rs`](formal-lec/src/sva/bounded.rs): the
  compiler of properties onto that search, `formal_lec::sva::bounded::check`.
  Each property becomes logic over the unrolled cycles, with the evaluator's
  rules: an attempt that the bound cuts short is pending, a net read before
  the first cycle is unknown, and `$rose` and `$fell` take the unknown value
  as a change, as `$changed` does while `$stable` takes an unknown as equal
  to an unknown. It returns `Checked` with a result per assertion, subject to
  the report limit. A result can be a `BoundedPass` with antecedent reachability,
  a `Violated` with the start of the failing attempt and a witness, or `Unknown`
  with binding diagnostics. `ContradictoryAssumptions` gives the first
  unreachable cycle and retains earlier violations and binding diagnostics.
  On three netlists every verdict at every
  depth up to 4 is compared with an exhaustive search judged by the trace
  evaluator, every witness is replayed on the cycle simulator and judged by
  the evaluator, and `formal-lec-harness/tests/sva_oracle.rs` compares the
  verdicts with Yosys through hand-written observer circuits, for repeated
  properties among them (#134) and open ranges (#182). The observers are
  needed because `read_verilog -sv -formal` of Yosys 0.67+post (git
  b8e7da6f) reports a syntax error at the `@` of a clocked
  `assert property`.
- [`formal-lec/src/vcd.rs`](formal-lec/src/vcd.rs) and
  [`formal-lec/src/seq/trace.rs`](formal-lec/src/seq/trace.rs): a writer for
  VCD files (IEEE Std 1364), and `formal_lec::seq::trace::vcd`, which
  replays the witness of a `NonEquivalent` report of `formal_lec::seq` on
  both netlists and writes every named net and register of each, from the
  first cycle to the one that differs, one cycle every 10 time units. The
  replay is checked against the report before the file is returned; a
  witness cut at its limit, or one that does not replay to the reported
  difference, is refused with a typed error (#84).
- [`formal-lec/src/sva/bounded/trace.rs`](formal-lec/src/sva/bounded/trace.rs)
  and the `sva` command of the program
  ([`formal-lec/src/bin/formal-lec.rs`](formal-lec/src/bin/formal-lec.rs)):
  `formal_lec::sva::bounded::trace::vcd` replays the witness of a violated
  assertion on its netlist and writes every named net and register, from the
  first cycle to the failing one, as the sequential trace does; the replay
  is judged by the trace evaluator before the file is given. `formal-lec sva
  --netlist F --lib L --properties P --depth N` checks the properties with
  the reset options of `seq`, prints the report of the library with the
  depth, the assumptions and the assertions that never triggered, and
  writes the trace of the first violated assertion with `--vcd`. Its exit
  codes are those of `seq`, and 4 when every assertion holds up to the depth
  but one is vacuous (#114).

## Sequential LEC scope

Step 4 is "Latch/flip-flop state-correspondence unrolling, reset
initialization, and invariant induction across retimed or clock-gated
pipelines", by `k`-induction and bounded model checking. It is built in two
halves.

**Bounded model checking from reset** (#61, landed as `formal_lec::seq`).

- **What is compared.** The primary outputs of the two netlists in every
  cycle from the first, up to a depth the caller gives. Inputs and outputs
  are matched by name and width; registers are not matched, so two designs
  with different registers can be compared.
- **Cycles.** Cycles are numbered from 0. Cycle numbers and the depth count
  the cycles in which the reset is held, and a difference is reported at the
  first cycle in which an output differs.
- **Reset.** The caller names a one-bit reset input, its active level and
  the number of cycles it is held. A register whose `clear` or `preset` the
  reset makes active starts at the value that control gives it. Every other
  register starts free, separately on the two sides, so a design with such
  a register that reaches an output differs from a copy of itself.
- **Flip-flops.** An asynchronous `clear` or `preset` acts on the value a
  register shows in the cycle in which it is active, for everything that
  reads it, as `async2sync` models it in Yosys. A register whose `clear` and
  `preset` can be active together is a diagnostic, since its value is then
  undefined.
- **Clock gates** (#121). One pattern, recognised by the functions of its
  cells and never by their names, as one library cell or as separate cells:
  a latch with neither a `clear` nor a `preset` whose enable is the clock
  bit or its complement, and the flip-flop's clock the AND of the clock bit
  and the latch output. With the latch transparent while the clock is low
  the gate is for the rising edge; with the AND on the inverted clock bit
  and the latch transparent while the clock is high, it is the mirror for
  the falling edge. The structure is the one low-power synthesis inserts,
  after Benini, Siegel and De Micheli, *Automatic Synthesis of Gated Clocks
  for Power Reduction in Sequential Circuits* (IEEE Design & Test of
  Computers, 1994). In the cycle model the latch is no register: it holds
  the enable at the edge, so the flip-flop is a register with a load enable,
  `next = E ? D : Q`, and its controls act as on any other. Every other
  gate is a diagnostic that names the failed condition, distinct from the
  others: an enable that no latch holds or a gate of another function is
  `GatedClock` on the flip-flop; a latch with a `clear` or a `preset`, one
  transparent on the other phase for the gate it feeds, one whose value is
  also read as data is `ClockGate`
  on the latch; a gated clock read as data is `ClockAsData` on its reader;
  and a latch enabled by an input no flip-flop is clocked by is `Latch`.
  A cell described by a `statetable` and a `state_function` (#179), as the
  gating cells of SKY130 HD are, is read into the same latch model, so the
  same rule recognises it; `enable_gold.v` against `enable_statetable.v` is
  proved and against `enable_statetable_bug.v` refuted. Yosys reads no such
  cell, so its oracle is given a hand-written `latch` model of it, and the
  reading of the tables has its own tests.
  The fixtures are `enable_gold.v` against `enable_gate.v` and
  `enable_icg.v`, and `enable_fall_gold.v` against `enable_fall_gate.v` and
  `enable_fall_icg.v`, each proved `Equivalent` by induction at `k = 1` with
  the certificate checked, and `enable_bug.v`, whose wrong enable term
  parts from the reference in the second cycle after the reset with a
  witness that replays on a simulator that models the latch and the gated
  clock. The VCD trace of such a witness shows the latch output and the
  gated clock. The oracle of the sequence suites cannot check these pairs:
  `async2sync` gives every flip-flop an edge at each step, whatever its
  clock, so a gated clock has no effect there, and the miter of
  `enable_gold.v` and `enable_gate.v` gives `sat -seq 5 -set-at 1 in_rst_n 0
  -prove-asserts m` a false model. So
  `formal-lec-harness/tests/clock_gate_oracle.rs` compares them with
  `clk2fflogic`, which makes the clock an ordinary input, fixed at every
  step so that two steps of `sat -seq` are one cycle of the checker. On
  Yosys 0.67+post (git b8e7da6f) the verdicts agree on these seven pairs (no
  agreement is claimed for every pair) at
  each depth from 0 to 8 and at 20, `enable_bug.v` first differs at the even
  step of the cycle the checker names, and a gate with its latch on the wrong
  phase or with no latch, which the checker refuses, is refuted. The script,
  the mapping of steps to cycles and the results are in
  `formal-lec-harness/fixtures/README.md`.
- **Ordinary latches** (#180). A latch enabled by the single one-bit
  clock or its complement follows data at its transparent level and holds
  while closed. A flip-flop on either side supplies the reference edge.
  Cycle inputs apply through the active and idle levels. Outputs are
  compared after the idle phase settles, just before flip-flops sample.
  Asynchronous clear and preset act at both levels. Reset-forced latches
  start at the forced value and each other latch starts independently free.
  The `lockup_*` and `master_slave_*` fixtures exercise both phases in BMC,
  induction and the Yosys oracle described in
  [the harness](formal-lec-harness/fixtures/README.md#ordinary-latch-oracle).
- **Supported designs.** Flip-flops share one active edge. A different
  clock domain, data-dependent latch enable, feedback through simultaneously
  transparent latches, an unsupported clock gate, a clock read as data, or
  an invalid reset port gives a diagnostic.
- **Verdicts.** `BoundedEquivalent { depth }` is not `Equivalent`, and its
  JSON says so. `NonEquivalent` carries the inputs of every cycle, the free
  initial values and the first cycle and output that differ, cut at a stated
  limit.
- **Oracle.** `formal-lec-harness/tests/sequence_oracle.rs` compares the
  verdicts with Yosys (`miter -equiv`, `async2sync`, `sat -seq`) on every
  fixture pair at every depth, and skips when Yosys is absent. The
  clock-gated pairs, which `async2sync` cannot check, are compared by
  `formal-lec-harness/tests/clock_gate_oracle.rs` (see Clock gates above).

**Unbounded proof by `k`-induction** (#62, landed as
`formal_lec::seq::induction`).

- **The proof.** The base case is the bounded check from reset to depth
  `k - 1`, or `k + r - 1` when the step is strengthened and the reset is held
  for `r` cycles. The step starts from any state, reachable or not, and asks
  whether the outputs can agree in cycles `0` to `k - 1` and differ in
  cycle `k`. `k` runs from 1 to a limit, 16 by default, and the first `k`
  at which both hold is reported.
- **Reset.** The rule of the bounded half: held for its cycles, then a free
  input, in the base case, in the step and in the simulation below.
- **Strengthening.** Plain induction fails on a state no trace reaches. The
  step assumes that its `k + 1` states are all different, the registers of
  both sides taken together (sound only after the reset hold, hence the
  longer base case), and a set of equalities between the two sides (#132).
  An equality pairs a register of each side, or a register with a named
  net of the other side, equal or complemented; the second is what a
  retimed netlist needs, after Leiserson and Saxe, *Retiming Synchronous
  Circuitry* (Journal of Algorithms, 1991), since a register that faces the
  AND of two registers holds what no register of the other side does. The
  method is that of van Eijk, *Sequential Equivalence Checking without
  State Space Traversal* (DATE 1998): correspondences are assumed of one
  another and proved together. Simulation from reset proposes candidates,
  over 16 cycles on 64 pseudorandom traces, among the registers and then
  among the named nets of each side but its input ports. A net is eligible
  if its cone lowers without depending on the clock port or a clock-gate
  latch. Simulation skips constants and nets that never move on the simulated
  traces. A net that is the same function of the inputs and state elements as
  a register or an earlier net, up to complementation, is left out too; nets
  that only agree in the simulated cycles are all kept. At each `k` only the
  candidates that hold from reset and that their own step proves under the
  whole set are kept. A candidate that a reachable trace refutes, or that
  no step proves, is dropped and counted. At most 1024 candidates are kept,
  the register equalities before the nets and, ahead of them, the pairs of
  registers of one name on the two sides (#181), which a limit must not cut:
  when the limit cut the list, each `k` tries those pairs alone first and
  takes them when the outputs follow, and otherwise goes on with the whole
  list. The report's `candidates_cut` says when the limit cut some. With
  strengthening off, the check is plain induction and reports no equality.
- **Retiming fixtures** (#132). `retime_fwd_gold.v` against
  `retime_fwd_gate.v`, two enabled registers with the AND after them
  against one register holding the AND, and `retime_bwd_gold.v` against
  `retime_bwd_gate.v`, a register holding `s1 & y` against two registers
  with the AND after them. Each is `Unknown` at `k = 16` without the net
  equalities and `Equivalent` at `k = 1` with them, by one equality of a
  register with a net, with the certificate checked. `retime_fwd_bug.v`
  and `retime_bwd_bug.v` lost the enable of a register the retiming
  created, and are `NonEquivalent` at cycle 3 and at cycle 5 with a witness
  that replays.
- **Sweeping** (#181). Each formula is swept as it grows, as `comb` is
  ([`formal-lec/src/lec/sweep.rs`](formal-lec/src/lec/sweep.rs)):
  simulation proposes pairs of nodes, the solver proves them, and what is
  proved in one cycle stays for the queries and the cycles that follow. A
  step is swept under what it assumes, and built again when that set
  shrinks. The lemmas of a sweep open the refutations of the certificate,
  which takes from them those each part rests on; `formal_lec::rup` still
  checks every part. The bounded search sweeps a depth only when the query
  of its outputs is not answered within 1,000 conflicts, so an easy depth
  does not pay for reading the whole graph. A sweep changes no verdict.
- **The full SKY130 probe block** (#181). Before the sweep, `seq` gave no
  verdict within 600 s on the full block of
  [`formal-lec-harness/probes/sky130`](formal-lec-harness/probes/sky130/README.md#seq-on-the-full-block-after-181),
  mapping A against mapping B. Now `seq --depth 4` reports
  `BoundedEquivalent` to depth 4, which is no proof, and `seq --induction 2`
  proves `Equivalent` at `k = 1` with the certificate checked; both finish
  within the limit of the probe, `scripts/sky130-probe.sh`. A mutant of the
  full block is `NonEquivalent` at cycle 3 from `--depth 4`, and `Unknown`
  from `--induction 2`: the difference first shows at cycle 3, past the
  base case of that limit, so the bounded half refutes what the proof by
  induction does not reach. The README gives the times as one run of
  sources `42f41dd` on a shared Xeon 8488C host; they are not benchmarks.
- **Verdicts.** `Equivalent` names `k` and the proved equalities, cut at a
  stated limit, each term with its kind, `register` or `net`. `NonEquivalent`
  carries the witness of the bounded check, which replays. `Unknown` names
  the limit reached and the registers no proved equality names; an equality
  with a net names its register alone, and the registers behind the net
  stay listed. A failed step is never a difference.
- **Certificate.** Every `Equivalent` report carries, for the outputs and
  for each reported equality, a base formula and a step formula, each with
  a DRAT refutation that `formal_lec::rup` checked before the report was
  returned. Every step assumes the same things, so each equality the proof
  assumes is itself proved. A rejected refutation is an error, not a
  verdict.
- **Oracle.** `formal-lec-harness/tests/induction_oracle.rs` compares the
  verdicts with Yosys `sat -tempinduct -seq 1 -maxsteps 40` on every fixture
  pair, and skips when Yosys is absent. On Yosys 0.67+post (git b8e7da6f)
  the verdicts agree on all twelve pairs. Two pairs have only one tool
  finish. Run as plain induction with the checker's limit of 10, the toggle
  pair is `Unknown` for the checker and proved by Yosys at induction length
  16. The backward-retimed pair is proved by the checker at `k = 1` and
  left unfinished by Yosys at 40 steps, since its induction assumes nothing
  of the state; Yosys proves the forward-retimed pair at length 33, one past
  the period of its counter. Yosys needs two lengths for a pair the checker
  proves at `k = 1`, since `async2sync` registers the controlled outputs;
  the two lengths are not comparable.
  The clock-gated pairs, which `async2sync` cannot model, are compared by
  `formal-lec-harness/tests/clock_gate_induction_oracle.rs` under
  `clk2fflogic`, with the clock pattern of the bounded clock-gate oracle
  fixed in the base case and free in the step, so that a proof covers every
  run from reset under the checker's clock and the step holds for every
  clock behaviour. On Yosys 0.67+post (git b8e7da6f) the four pairs are
  proved at induction length 1, `enable_bug.v` fails the base case at the
  step of the cycle the checker names, and the two refused gates fail it
  too; the refusal and the refutation are asserted as such, not as two
  equal verdicts. Both files skip when Yosys is absent.
- **State pairs.** The solver is given a pair of cycles to hold distinct
  only once a model of a step has repeated their state. There are still up
  to `k (k + 1) / 2` such pairs, and a step whose models keep repeating
  states is solved again for each round of them.
- **Not there.** The candidates come from
  64 random traces, so a signal that only a long run of specific inputs
  moves is proposed against every signal as quiet as it, and dropped at a
  cost; the retimed fixtures pair a pipeline of a few registers, and
  retiming across a reset boundary or a fan-out of several gates has no
  fixture.

## SVA checker scope

Step 5 is concurrent `assert property` / `assume property` checking. Its
first part, the meaning of an accepted property (#81), is `formal_lec::sva`;
the module documentation states each rule with its IEEE 1800 clause. The
compilation of properties onto the bounded search (#83) is
`formal_lec::sva::bounded`, and its module documentation states the rules
below.

**What the checker answers** (#83, landed as `formal_lec::sva::bounded`).

- **Verdicts.** Each violated assertion has its own first failing cycle,
  earliest failing start and replayable witness. If the assumptions become
  contradictory, the report keeps those violations and gives the first
  unreachable cycle for the remaining bound assertions. If a trace reaches
  the requested depth, those assertions pass to that depth. An assertion
  that cannot be bound has an unknown result. `Options::max_results` limits
  the results in item order to 100 by default. The report says whether it
  was truncated and counts all assertions, violations and unknowns.
- **Assumptions.** An assumption removes the traces on which one of its
  attempts has failed, in the cycle of the failure and every later one. An
  attempt still pending removes no trace.
- **Covers** (#146). A `cover property` is reached at the earliest cycle at
  which the trace evaluator says an attempt holds: a completed match, or for
  an implication a matched antecedent and a successful consequent. The result
  is `reached` with a witness that meets the assumptions through that cycle,
  `not_reached` to the depth, or cut short by contradictory assumptions.
  Covers change no assertion verdict or vacuity.
- **Vacuity.** A bounded pass says whether an attempt can be nonvacuous
  on a trace meeting the assumptions through the full depth. For an
  implication, some antecedent match must start a nonvacuous consequent.
  In `req |=> gnt |=> done`, this requires `req` followed by `gnt` one
  tick later. Only then is `done` required at the next tick.
- **First cycle.** Before the first tick, nets are unknown and constants
  retain their values. In cycle 0, `$past(a)` is unknown for a one-bit
  net `a`, and `$past(1'b1)` is true. At that tick `$rose(a)` is true
  when `a` is 1 and `$fell(a)` when `a` is 0; `$stable(a)` is false and
  `$changed(a)` true, while `$stable($past(a))` is true, since two unknown
  values are equal. `$countones` counts no unknown bit, so
  `$countones($past(a))` is 0, `$onehot($past(a))` false and
  `$onehot0($past(a))` true.
- **Alternatives and disable.** A delay range `##[m:n]` (#105) and a range
  repetition `[*m:n]` (#134) give an attempt one alternative per choice,
  as do `[*0:n]`, `[->m:n]` and `[=m:n]` (#159).
  An attempt fails at the cycle its last alternative dies, and every
  match of an antecedent, one per end a repetition can have, is an
  obligation. `disable iff (d)` aborts an attempt while it is pending and
  leaves a decided verdict; a disabled assumption removes no trace, and
  a pass whose every attempt is disabled is vacuous.
- **Open ranges** (#182). A wait that has not ended leaves an attempt
  pending. A `bounded_pass` of a property with such a range says whether an
  attempt can still be pending at the last cycle. Matching takes a bounded
  number of steps per item, and what needs more is `unknown` with an
  `open_range_limit` diagnostic. The `formal_lec::sva::bounded` module
  documentation says what a step is.
- **Clock.** On a sequential netlist, the property must name the one-bit
  primary input and edge that clock the flip-flops. On a combinational
  netlist the first item supplies the sampling
  clock and edge. All items must agree, and each cycle is one tick of that
  clock. A name absent from the module denotes an external clock. A declared
  sampling clock must be a one-bit primary input. Reading it as data or
  using it as reset gives the same diagnostic as for a flip-flop clock.
- **Diagnostics.** An invalid clock or expression in an assertion gives an
  `Unknown` result for that assertion. An invalid assumption or an error
  in the shared netlist, sampling clock or reset gives `Unknown` for the batch.

**Accepted.**

- `[label :] assert property (@(posedge clk) body);`, the same with `assume`,
  `cover` (#146) and `negedge`, with an optional `disable iff (boolean)` after the clock.
- The same statements written in the body of a module of the netlist
  (#161), read over the subset above and checked for the top module and
  once per instance under it, each bound through the instance: a port reads
  what the instance joins it to, a net of another name, a part select, a
  concatenation or a constant included. A name the module lacks is a
  diagnostic, never a net of a module above. `comb` and `seq` skip the
  statements, a closed one outside the subset too.
- A body that is a sequence or an implication of the form
  `sequence |-> property` or `sequence |=> property`.
- Sequence and property composition (#168): parenthesized sequences and
  properties, sequence `intersect`, `and` and `or` (IEEE Std 1800-2017,
  16.9.5 to 16.9.7), and property `not`, `and` and `or` (16.12). `##` binds
  tightest, then `intersect`, `not`, `and`, `or`, and the implications. A
  failure is at the tick the attempt is decided false, and vacuity passes
  through the property operators (16.14.8). The `formal_lec::sva` module
  documentation states each rule.
- Containment and conditions (#173): sequence `throughout`, `within` and
  `first_match` (without match items), property `if`-`else`, `implies` and
  `iff`, and followed-by `#-#` and `#=#` (IEEE Std 1800-2017, 16.9 and
  16.12, with the precedence of Table 16-3). The left operand of
  `throughout` and the condition of `if` are Boolean expressions. The
  `formal_lec::sva` module documentation states the finite-trace verdicts,
  match ends and vacuity.
- Nested implications and followed-by (#210). The consequent of `|->`,
  `|=>`, `#-#` or `#=#` can be any accepted property, including a named
  one. These operators group to the right, so `a |-> b #=# c` means
  `a |-> (b #=# c)`. Their left operands remain sequences.
- `##[m:$]`, `##[*]`, `##[+]`, `[*m:$]`, `[*]`, `[+]`, `[->m:$]` and
  `[=m:$]` (#182), wherever the forms with constant bounds below are
  accepted. Goto and non-consecutive repetition keep a lower bound of at
  least 1.
- A sequence of Boolean expressions joined by `##N` with a constant `N` or
  by `##[m:n]`, which may begin with either. A
  Boolean term carries an optional repetition: a
  consecutive `[*n]` or `[*m:n]` (#134), read at each of `n` (or `m` to `n`)
  ticks in a row, a goto `[->m:n]` or a non-consecutive `[=m:n]` (#159),
  which wait any number of ticks for the next true one. The suffix applies
  to the whole Boolean term, so `a && b[*2]` reads `a && b` twice. A range
  of either is one alternative per choice (#105).
- A consecutive repetition may have `m = 0`, so it can match no tick. Where
  a whole sequence does so, it is accepted as the antecedent of `|=>` or,
  beside a longer match, of `|->`, and refused as a consequent or as the
  body of an item (#159).
- Net names, constant bit and part selects, sized constants, `!`, `~`, `&&`,
  `||`, `&`, `|`, `^`, `==`, `!=`, `<`, `<=`, `>`, `>=`, parentheses, `$past(e)`, `$past(e, n)`,
  `$rose(e)`, `$fell(e)`, `$stable(e)` and `$changed(e)`, and `$onehot(e)`,
  `$onehot0(e)` and `$countones(e)`, each with one argument. `$countones`
  gives the 32 bits of an `int`. Operands of different widths are zero
  extended with the width context-determined, and a comparison of two signed
  operands (both from `$countones`) is signed (IEEE Std 1800-2017, 11.6.1,
  11.8.1, 11.8.2). Constants need a size and a base.

**Repeated sequences** (#193): `[*n]`, `[*m:n]`, `[*0:n]`, `[*m:$]`,
`[*]` and `[+]` on parenthesized sequences and named instances (IEEE Std
1800-2017, 16.9.2), each copy starting one tick after the one before it ends.
Goto and non-consecutive suffixes stay Boolean-only. The copies are at most
1024, a range without an upper bound needs an operand that cannot match
empty, and under `intersect` or as the outer sequence of `within` it needs
one whose match lengths leave no gap for enough copies.

**Named sequences and properties** (#155): `sequence ... endsequence` and
`property ... endproperty` with untyped formal arguments are expanded as the
property file is read, so the checker sees only the written-out property. The
`formal_lec::sva` module documentation says where a name may stand.

**In module bodies and as defaults** (#190): a module body holds its own
`sequence` and `property` declarations, and a module body or a properties
file one `default clocking [name] @(edge net); endclocking` and one `default
disable iff boolean;` (IEEE Std 1800-2017, 14.12 and 16.15), with or without
parentheses. Each holds in its module, for every instance, or in its file,
and nowhere else. A statement takes a default where it says no clock or
`disable iff` of its own. An unlabelled `assert property (a);` also reads as
a positional cell instance, and is an assertion where its module holds one of
these items. Clocking blocks with signal items and `default clocking name;`
are refused.

**Bound checker modules** (#194, IEEE Std 1800-2017, 23.11). A file-scope
`bind fifo checks chk (.*);` attaches a checker under every `fifo`.
A dotted path selects one instance, and `bind fifo : top.u0, top.u1`
selects the listed instances of that module. Paths start at the selected
top and may include its name. Named input connections accept target-scope
nets, selects, concatenations, replications, sized constants and the
continuous-assignment expression subset. Explicit connections override
`.*`. Each connection must match the port width. Checker output ports may
be left open. The bounds on hierarchy expansion apply to the checker logic.
Parameter overrides and binds inside module bodies are outside this subset.

**Left out**, each a typed error at its line: a goto or non-consecutive repetition with a
zero lower bound (a choice of this subset) or of more than one Boolean, a
repetition inside an expression, a named sequence that can begin
with an empty match where writing it out would change its meaning, local
variables, typed or defaulted formal arguments, recursive sequences and
properties, `cover sequence`, `restrict`, strong and liveness operators,
`case`, match items, action blocks and other system functions.
The product of the widths of every `##[m:n]`, `[*m:n]`, `[->m:n]` and
`[=m:n]` of a property is at most 1024, a range up to `$` counting 1; in a
composed property the
alternatives of `or` operands are added. VCD output and reading properties
from inside a Verilog module are not part of #81 or of #83; VCD output
landed separately (#114), inline properties with #161, and inline
declarations and the two defaults with #190. Immediate assertions and
action blocks are left out.

## Now

Plan steps 1 to 5 have landed. Two issues that extend the plan are open, and
neither is scheduled: #78, the oracle tests in CI, behind draft PR #85, and
#120, a proof of an assertion by induction, behind PR #122, which is held;
both are under Blocked and waiting. #215, the test that
[wavequery](https://github.com/2AMLogic/wavequery) reads the counterexample
traces, is open and being built, with no pull request yet. The work that
remains is under Later and under the open direction questions below.

## Next

Nothing is scheduled. A draft, a review or a hold does not make an item
scheduled, so #78 and #120 stay under Blocked and waiting until their pull
requests are ready for review. The candidates are under Later.

## Later

In the order [`README.md` §The plan](README.md#the-plan) gives them.

- **Sequential LEC (step 4).** "Latch/flip-flop state-correspondence
  unrolling, reset initialization, and invariant induction across retimed or
  clock-gated pipelines", by `k`-induction and bounded model checking, has
  landed as `formal_lec::seq` (#61) and `formal_lec::seq::induction` (#62),
  both closed, and the scope above covers it: clock gates (#121), retiming
  (#132), ordinary latches (#180) and the full SKY130 probe block (#181).
  Nothing is queued, and no issue is open for what the scope lists as not
  there: the equalities of the induction come from 64 random traces, and
  retiming across a reset boundary or past a fan-out of several gates has
  no fixture.
- **Bounded SVA safety property checker (step 5).** The checker is
  `formal_lec::sva::bounded` (#83), with VCD counterexample traces and the
  `sva` command (#114); the scope above is what it accepts, including
  composition (#168), containment and conditions (#173), inline
  declarations and defaults (#190), repeated sequences (#193), bound
  checkers (#194) and nested implications and followed-by (#210). Three
  items remain:
  - that [wavequery](https://github.com/2AMLogic/wavequery) reads the SVA
    and sequential counterexample traces: #215, open and being built, an
    opt-in test of the sibling `wq` binary, with no pull request yet;
  - a proof of a property by induction: #120, whose PR #122 is held (see
    Blocked and waiting); until it merges, `formal-lec sva` checks to a
    depth and proves nothing;
  - strong and liveness operators: outside the current subset, with neither
    an issue nor a scope.

## Blocked and waiting

Checked against the tracker on 2027-01-02.

- #120 waits behind PR #122, the proof of an assertion by induction. The PR
  carries `loom:changes-requested` and `loom:blocked`, and conflicts with
  `main`. The critical-file hold on it waits for whoever owns the hold to
  release it for a conflict fix and a re-review of the last head ([triage
  note](https://github.com/2AMLogic/formal-lec/pull/122#issuecomment-8299133104)).
- #78 waits behind PR #85, the oracle tests in CI. The PR is a draft,
  carries no `loom:` label, and conflicts with `main`. What is left before
  review is in [its triage
  note](https://github.com/2AMLogic/formal-lec/pull/85#issuecomment-8288329231):
  drop the head commit `14ee4a9`, which breaks a verdict on purpose as the
  CI negative control; resolve the conflicts with `main`; and mark it ready.
  Until it merges, the `test` job of
  [`.github/workflows/ci.yml`](.github/workflows/ci.yml) installs no oracle
  tool, so the oracle tests skip in CI.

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
  groups are skipped rather than modelled (#10), the structural Verilog
  reader rejects behavioural constructs (#9), and the sequential checker
  reports unsupported latch enables, clock gates of other forms and
  separate clock domains (#61, #121, #180).

## Open direction questions

1. The README says the engine covers RTL as well as gate-level netlists, while
   the Verilog front end is structural (#9 rejects behavioural constructs). Is
   behavioural RTL ingestion in scope for this repository, and if so at which
   plan step?
2. The `formal-lec` program has `comb`, `seq` (bounded and induction), and
   `sva`. Which other library checks should it expose, and in which order?
3. `CLAUDE.md` says to coordinate shared interchange formats with the sibling
   tools. `formal_lec::lec` defines its own JSON report (#11). Is there an
   existing sibling schema it should follow instead?
