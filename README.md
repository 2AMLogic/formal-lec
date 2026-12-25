# formal-lec

A from-scratch, MIT-licensed Rust logical equivalence checker (LEC) and bounded SystemVerilog Assertion (SVA) property-checking engine for RTL and gate-level netlists.

**Status: foundational work in progress.** The clean-room MIT licence gate,
structurally hashed AIG, incremental CDCL SAT solver, Tseitin AIG-to-SAT
encoder, RUP-checked DRAT proofs, Liberty cell-function parser, structural
Verilog parser, combinational miter checker with replayable JSON witnesses,
SAT sweeping of the miter, bounded sequential checker that unrolls two
netlists from reset, and differential harness with optional Yosys, ABC, SAT
solver, and DRAT checker oracles are in place. A browser (WebAssembly)
workbench for combinational checks is in [`formal-lec-wasm/`](formal-lec-wasm/)
and [`site/`](site/).

See [ROADMAP.md](ROADMAP.md) for direction, [WORK_PLAN.md](WORK_PLAN.md) for
the backlog snapshot and
[WORK_LOG.md](WORK_LOG.md) for completed work.

## Why build this

Synthesis transformations, buffer trees, ECO netlist repairs, and multi-PDK retargets need mathematical equivalence proofs rather than simulation sampling alone. Today [klayout-tools](https://github.com/2AMLogic/klayout-tools) shells out to external subprocesses for equivalence checks while [iapyx](https://github.com/2AMLogic/iapyx) and [chronos](https://github.com/2AMLogic/chronos) already process structural Verilog and SystemVerilog in Rust. `formal-lec` provides a clean-room MIT Rust miter, AIG/fraig, CDCL SAT, and `k`-induction engine with deterministic JSON counterexamples.

## The plan

1. **Licence gate and black-box differential miter harness.** Enforce `cargo-deny`, copyleft notice checks, and spec-route PR isolation alongside differential tests against external black-box Yosys (`equiv_simple`/`equiv_induct`) and ABC (`cec`).
2. **And-Inverter Graph (AIG) and clean-room CDCL SAT core.** Structural hashing, constant propagation, Tseitin CNF encoding, watched-literal CDCL solver, and UNSAT DRAT proof emission.
3. **Combinational LEC miter builder.** Structural Verilog + Liberty cell Boolean function ingestion, key-point matching (ports and state elements), fraiging/sweeping, and minimal counterexample vector extraction.
4. **Sequential LEC (`k`-induction and bounded model checking).** Latch/flip-flop state-correspondence unrolling, reset initialization, and invariant induction across retimed or clock-gated pipelines. The first half, bounded model checking from reset over single-clock flip-flop netlists, has landed as `formal_lec::seq` ([`ROADMAP.md`](ROADMAP.md) §Sequential LEC scope).
5. **Bounded SVA safety property checker.** Concurrent `assert property` / `assume property` sequence compilation (`|->`, `|=>`, `##N`, `$past`, `$rose`, `$fell`) producing VCD counterexample traces readable by [wavequery](https://github.com/2AMLogic/wavequery).

## Correctness

Every module is tested against analytical / synthetic cases with known exact
answers and differentially checked against Yosys, ABC, and external SAT solvers run as black-box oracle binaries — sharing zero
oracle source code. The `oracle` job of the CI workflow runs those live checks with pinned, checksum-verified versions of the tools, where a missing tool fails the job rather than skipping a test ([`CONTRIBUTING.md`](CONTRIBUTING.md) §Oracle tools).

## Licence

MIT. See [`LICENSE`](LICENSE) and [`CONTRIBUTING.md`](CONTRIBUTING.md).
