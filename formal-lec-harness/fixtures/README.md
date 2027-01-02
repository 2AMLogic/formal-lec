# Fixture corpus

Six original structural Verilog pairs, written for this repository. Every
directory holds `gold.v`, the reference design, and `gate.v`, the design under
test. The Rust model of each module lives in `src/corpus/` and is bound to the
Verilog text by the module header: `tests/corpus.rs` checks that the port list
the model claims is the one the header declares.

| Fixture | `gold.v` | `gate.v` | Expected |
|---|---|---|---|
| `adder8` | 8-bit ripple-carry adder from gate primitives | 8-bit adder with two 4-bit carry-lookahead blocks | equivalent |
| `demorgan` | AND, OR and NOR forms | the same functions as De Morgan rewrites in NAND and NOR gates | equivalent |
| `mux4` | 4:1 multiplexer as a tree of 2:1 multiplexers | 2-to-4 decoder with an AND-OR output | equivalent |
| `carry_polarity` | 1-bit full adder | the same adder with its carry output inverted | not equivalent |
| `shift_tap` | 8:1 tap selecting `data[sel]` | a tap off by one, selecting `data[sel + 1]` | not equivalent |
| `corner_minterm` | 2-bit equality comparator from XNOR gates | minterm sum without the `11 == 11` corner | not equivalent |

## Four-state behavior

The models evaluate `0`, `1`, `x` and `z` with the primitive gate tables of
IEEE Std 1364. Logic gates, including `buf`, read `z` as `x`. The conditional
operator forwards the selected data bit, including `z`, and keeps matching
data bits under an unknown select. The 2:1 multiplexer leaf of `mux4` is the
only behavioral module in the corpus (`assign y = s ? b : a;`). Every other
design uses only gate primitives.

Two-state equivalent designs need not agree in four-state logic, so each
vector in `src/corpus/` records the expected output of each design separately:

- with `sel = x1` and `d = 1010`, the multiplexer tree returns `1` because both
  candidate inputs are `1`, while the decoder returns `x` because its gate
  logic has lost that information;
- with `sel = 10` and `d = 0z00`, the tree returns `z` and the decoder `x`.

## Yosys oracle

With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), `tests/oracle.rs`
compares each pair with the `equiv_make`, `equiv_simple`, `equiv_induct` and
`equiv_status` passes. A pair that is not proven is searched with
`miter -equiv -flatten` and `sat` for a concrete input assignment on which an
output differs. The miter names each input of the designs `in_<name>`. The
harness takes exactly that one prefix off, so an input that is itself called
`in_a` is read from `in_in_a`. The model must assign every declared input and
show nothing else but the miter's `trigger` output. The assignment is then
replayed through the Rust models before it counts. Without Yosys those tests
skip.

### Sequence oracle

With Yosys installed, `tests/sequence_oracle.rs` also checks the bounded
sequential checker (`formal_lec::seq`) of the library against Yosys. For
every pair of the library's fixtures, each side is read with its own Liberty
library, flattened and passed through `async2sync`; `miter -equiv -flatten
-make_assert` then asserts that the outputs of the two agree, and `sat -seq`
proves the assertion cycle by cycle from one cycle of reset. The checker's
depth `d` is the oracle's `d + 1` cycles: the oracle finds no difference
over `d + 1` cycles exactly when the checker reports `bounded_equivalent`
at depth `d`, and finds one over `N + 1` cycles but not over `N` exactly
when the checker reports a difference at cycle `N`. A pair that needs its
reset must differ in the first cycle for both without the reset. Run it with:

    cargo test -p formal-lec-harness --test sequence_oracle -- --nocapture

The version line Yosys printed is shown with `--nocapture`. Without Yosys
the live checks print `skipping: ...` and pass.

Each `OracleReport` carries the version line Yosys printed in `version`, cut
to 200 bytes. The line is read from the first 8 KiB of a process's stdout,
where Yosys prints it under its banner, and failing that from the last 1 MiB.
It is `null` when no process ran or neither part shows one. A phase that exits
non-zero is reported as `failed` together with that version, however much it
printed first, so a break that only one release shows can be told apart in the
report.

### Clock-gate oracle

With Yosys installed, `tests/clock_gate_oracle.rs` checks the same checker on
the pairs of `formal-lec/fixtures/lec/` whose flip-flops are clocked through a
clock gate: `enable_gold.v` against `enable_gate.v`, `enable_icg.v` and
`enable_bug.v`, and `enable_fall_gold.v` against `enable_fall_gate.v` and
`enable_fall_icg.v`, and `enable_gold.v` against `enable_statetable.v` and
`enable_statetable_bug.v`. The sequence oracle above cannot: `async2sync` gives
every flip-flop an edge at each step, whatever its clock, so a gated clock
has no effect and the miter of `enable_gold.v` and `enable_gate.v` finds a
false difference (`sat -seq 5 -set-at 1 in_rst_n 0 -prove-asserts m` finds a
model, on Yosys 0.67+post). Here each side is read with the four libraries
of the fixtures, `gold_cells.lib`, `gate_cells.lib` and
`clock_gate_cells.lib` and `clock_gate_statetable_model.lib`, since a
clock-gated netlist takes its cells from all of them, and passed through
`clk2fflogic`. That pass makes the clock an ordinary input: a flip-flop takes at a step the data of the step before when
its clock made its edge between the two, or its reset value when the reset
was active at the step before, and a latch loads at each step at which it is
transparent.

Yosys does not read a `statetable` cell: with 0.67+post, `read_liberty`
stops at `Missing function on output` for its internal pin, and
`-ignore_miss_func` drops the cell. The last library is therefore a
hand-written `latch` model of the cells of `clock_gate_statetable.lib`, which
the checker reads instead. On those two pairs the oracle judges the netlists,
not the checker's reading of the tables, which `formal-lec/tests/liberty.rs`
tests.

`clocked_sequence_script` in `src/oracle/yosys.rs` writes the script. After
the miter, `sat -seq <steps> -set-init-zero` fixes the clock at every step
with `-set-at`: `in_clk` at the level before the edge at each odd step and
at the other at each even step, so that the edge comes between each odd step
and the even step after it (low then high for a rising-edge design, high then
low for a falling-edge one). Every register starts at 0. The reset is held
for both steps of its cycle, as far as the run goes, and every other input
is free at every step.

Two steps are one cycle of the checker: the registers first show the values
of cycle `k` at the even step `2k` and keep them through the odd step
`2k + 1`, whose inputs are those of the cycle, and cycle 0 is step 1, where
the registers start. So a check to depth `d` is `sat -seq 2d+1`. On the seven
pairs above, the oracle finds no difference over `2d + 1` steps when the
checker reports `bounded_equivalent` at depth `d`, and finds one over
`2N + 1` steps but not over `2N - 1` when the checker reports a difference at
cycle `N`; a difference in a register is first shown at the even step `2N`.

The agreement is measured on these fixtures and is not claimed for every
pair. The checker has one value of each input in a cycle, while the script
lets an input change between the two steps. So an asynchronous clear or
preset can pulse at an even step alone, a run the checker does not have, and
a pair it reports bounded equivalent can then differ in the oracle. The
checker
starts a register with neither a `clear` nor a `preset` free, where the
script starts it at 0, so the two compare such a pair alike only when the
reset gives every register its value, as the flip-flops of these fixtures
all have a `clear`. Run it with:

    cargo test -p formal-lec-harness --test clock_gate_oracle -- --nocapture

Measured with Yosys 0.67+post (git sha1 b8e7da6f40ae8f552c116bf6c359b07c6533e159)
on the AWS dispatch worker (`yosys` on `PATH`, `YOSYS_BIN` unset), with that
command: the five equivalent pairs find no model at each depth from 0 to 8
and at depth 20 (`sat -seq 41`, under a second a run); `enable_gold.v`
against `enable_bug.v` finds none over 3 steps and one over 4 and 5, where
the checker reports cycle 2, and the checker's cycle for
`enable_statetable_bug.v` is 2 as well, with no model over 3 steps and one
over 5. Two gates the checker refuses are refuted by the
oracle alone, with no model over 3 steps and one over 5: `enable_gate.v` with
each latch enabled by the clock itself, transparent on the wrong phase (a
`ClockGate` diagnostic for the checker), and with each latch replaced by a
wire (a `GatedClock` diagnostic). The file takes 5 to 7 seconds. Without
Yosys the live checks print `skipping: ...` and pass.

### Clock-gate induction oracle

With Yosys installed, `tests/clock_gate_induction_oracle.rs` checks the
induction checker (`formal_lec::seq::induction`) on the same seven pairs by
an unbounded method. The miter is the clock-gate oracle's, with the clock
an input, and `sat -tempinduct -seq 1 -maxsteps 40` proves it by induction
or fails its base case. A `-set-at` option reaches only the base case of
that pass, and the base case of a length `k` runs the steps `1` to `k + 1`.
So the script fixes the clock, with a `-set-at` for each of the steps `1`
to `41`, in the base case only, and the base case and the step cover
different clock behaviours:

- **Base case.** The clock makes the pattern of the clock-gate oracle, two
  steps to a cycle, and the base case is that oracle's run, as long as the
  induction needs. It covers the cycle model of the checker, with the same
  caveat as the clock-gate oracle: an input may change between the two
  steps of a cycle, a run the checker does not have.
- **Step.** The state at the first step and every input at every step are
  free, the clock included. A proven step holds for every clock behaviour:
  a clock that stays at a level for several steps, glitches or never ticks,
  besides the pattern.

A proof therefore covers every run from reset under the clock pattern, and
a base-case failure is a difference in such a run. The induction length
Yosys reports is its own and is not compared with the `k` of the checker.
Run it with:

    cargo test -p formal-lec-harness --test clock_gate_induction_oracle -- --nocapture

Measured with Yosys 0.67+post (git sha1 b8e7da6f40ae8f552c116bf6c359b07c6533e159)
on the AWS dispatch worker (`yosys` on `PATH`, `YOSYS_BIN` unset), with that
command: the five equivalent pairs are proved at induction length 1, where
the checker proves them at `k = 1`; `enable_gold.v` against `enable_bug.v`
fails the base case at length 3, the steps `1` to `4`, where the checker
reports a difference at cycle 2, and `enable_statetable_bug.v` does the same;
and the two gates the checker refuses,
with the latch on the wrong phase and with no latch, fail the base case at
length 3 too, the refusal and the refutation asserted as such and not as
two equal verdicts. A limit reached or a log without a result fails the
test. The file takes under a second. Without Yosys the live checks print
`skipping: ...` and pass.

## ABC oracle

With both an ABC executable and Yosys, `tests/abc_oracle.rs` adds a second,
independent comparison. When set, `ABC_BIN` and `YOSYS_BIN` must each name an
executable file. An invalid override skips the check. For each unset variable,
the harness searches `PATH` for the corresponding tool, trying `abc` then
`yosys-abc` in each directory for ABC, and `yosys` for the converter.

For each side of a fixture Yosys runs `read_verilog`, `hierarchy -top` with the
module the fixture metadata declares, `flatten`, `synth -noabc` and
`write_blif`, so the BLIF networks keep the names of their primary inputs and
outputs (`cin`, `data[3]`), and `abc` compares the two networks with `cec`,
which matches them by name. The result goes into its own `AbcReport`, separate
from the Yosys `OracleReport`:

- `equivalent`: the `cec` output states `Networks are equivalent`, with or
  without `after structural hashing`;
- `mismatch`: it states `Networks are NOT EQUIVALENT` and prints one
  `Input pattern:` line. The pattern is mapped back onto the fixture's named
  inputs and replayed through the Rust models, and the mismatch counts only
  when an output differs there;
- `failed`, `unknown` or `skipped` for anything else: a conversion that exits
  non-zero or writes no network, a process that exceeds its time limit, an
  unrecognized or self-contradictory log, or a missing, incomplete or
  non-concrete pattern.

`abc` exits with status 0 whether the networks are equal, unequal or
unreadable, so the exit status alone never establishes a result. Every report
keeps the tail of each process log, bounded as for the Yosys oracle. If the
comparison prints more than 1 MiB to stdout, the report records a failure
with undetermined agreement because earlier verdicts may be missing.

Run the ABC corpus check with both executables installed:

    cargo test -p formal-lec-harness --test abc_oracle -- --nocapture

`ABC_BIN` and `YOSYS_BIN` select executables that are not on `PATH`. Without
the tools the live check prints `skipping: ...` and passes.

## The checker against Yosys, ABC and seeded faults

`tests/lec.rs` turns the oracles on the checker itself, `formal_lec::lec`.
Its corpus is the seven mapped pairs of `formal-lec/fixtures/lec/`, each a
netlist pair with its Liberty libraries, plus seeded faults in the netlist
under test of every pair. The library code is in `src/lec.rs` (the check
and its report), `src/mapped.rs` (the pairs), `src/mutant.rs` (the faults),
`src/evaluate.rs` (an evaluator that reads the parsed netlist and library
directly, with no graph and no solver) and `src/oracle/mapped.rs` (the
Yosys and ABC entry points for mapped netlists).

For every pair the check runs the checker, then Yosys on the same input:

- **Proof.** `read_liberty`, `read_verilog`, `hierarchy -top`, `flatten`
  for each side; then `equiv_make`, `async2sync`, `equiv_simple`,
  `equiv_induct -seq 4` and `equiv_status`. Every `$equiv` cell proven is an
  explicit proof.
- **Witness.** For a combinational pair the proof leaves unproven:
  `miter -equiv -flatten` and `sat -set-def-inputs -prove trigger 0`. A
  model counts only after the evaluator finds differing outputs under it;
  no model is a proof of the whole miter. This is how `rotator` is proved,
  whose `r1` and `r2` nets share names across the sides. A sequential pair
  is not searched: the miter holds the state of each side apart, so a model
  may rest on two states that differ, which the checker never compares.
- **Replay.** When the checker reports a difference, its first witness is
  replayed by the evaluator, then read by `eval` on each side with the
  primary inputs and the state pins set and the wires of the endpoint
  shown (`techmap` first, so that continuous assignments evaluate). Both
  sides must read the values the checker reports. For a sequential pair
  that Yosys leaves unproven, this reading is what makes the oracle's
  verdict decisive: `counter_bug` is refuted this way.
- **`cec`.** Combinational pairs are also converted with `read_liberty`
  and `synth -noabc` to BLIF and compared by ABC `cec`. An `Input pattern:`
  line of a mapped pair may leave out the bits that do not feed the failing
  output; those are set to 0 and the evaluator decides whether the
  assignment is a witness.

Each comparison is classed `agree`, `disagree`, `scope_difference`,
`oracle_inconclusive`, `checker_unknown` or `tool_failure`. A *scope
difference* is a difference the checker reports from any state, which
`eval` confirms under the same assignment, in a pair that `equiv_induct`
proves equivalent: the checker compares each expression of a state element
on its own, where a clear that masks a next state, or a state no history
reaches, does not contradict the induction. It is documented, not a
defect. A mutant that ties two drivers or closes a loop is `checker_unknown`
and runs no oracle.

**Faults.** For seed `s` and pair `p`, `mutate(p.gate, cells, s)` changes
one instance of the netlist under test: it replaces the cell by another
cell of the same library with the same pins (`cell_type`), or exchanges the
nets on two input pins of the instance (`connection_swap`). The same seed
always gives the same mutant. A swap on a commutative cell is equivalent to
the original, and those mutants are counted.

The report is deterministic JSON: each entry names the fixture, the seed
and the mutation of a mutant, the checker's report, the Yosys outcome with
its version, the `eval` reading, the ABC outcome, the class and its reason;
`mutants` counts every class. The check passes when every pair agrees and
no mutant disagrees or fails a tool, and fails when the oracle is
inconclusive on every mutant. A stub checker that reports the wrong verdict
for one pair fails the check, and the failure names the pair.

Run the live checks with the tools installed:

    cargo test -p formal-lec-harness --test lec -- --nocapture

Measured with Yosys 0.67+post (git sha1 b8e7da6f40ae8f552c116bf6c359b07c6533e159)
and `yosys-abc` UC Berkeley ABC 1.01 (compiled Nov 23 2026 06:52:42), on
the AWS dispatch worker (`yosys` on `PATH`, `YOSYS_BIN` unset): the seven
pairs agree (four by `equiv_*`, `rotator` by `sat`, `counter_bug` by the
`eval` replay), and 112 mutants, 16 per pair, all agree with 30 equivalent
to their original; that test takes about 19 seconds and the whole file 21.
The ABC comparison of the five combinational pairs agrees with the checker
on each. Without the tools the live tests print `skipping: ...` and pass;
the stand-in `yosys` of the test file covers every outcome and class.

## Ordinary latch oracle

[`tests/latch_oracle.rs`](../tests/latch_oracle.rs) reads the same Liberty
cells and Verilog fixtures as the checker. Its Yosys miter wraps both sides
in a two-step input driver, flattens the design and runs `clk2fflogic`.
Step `2n + 1` is the high phase of checker cycle `n`, with fresh data and
reset inputs. The driver saves both for the low phase at step `2n + 2` and
compares `q` only at that step. Reset is asserted throughout cycle 0 and
free in every later cycle, including reassertion. The lock-up latch's free
initial value is overwritten in the first low phase before either flip-flop
samples it.

The bounded run uses `sat -seq STEPS -prove mismatch 0 m` at depths 0
through 4, where `STEPS = 2 * (depth + 1)`. The unbounded run uses
`sat -tempinduct -seq 1 -maxsteps 20 -prove mismatch 0 m`. The driver
enforces alternating levels, stable inputs and low-phase comparison in
the induction step as well as the base.

| Pair | First differing checker cycle | First differing Yosys sample | Induction |
| --- | --- | --- | --- |
| Two flip-flops with a lock-up latch | None through 4 | None through step 10 | Proved |
| Lock-up latch fed from the pipeline input | 2 | Step 6 | Base case refuted |
| Flip-flop versus master–slave latches | None through 4 | None through step 10 | Proved |
| Both latches transparent low | 1 | Step 4 | Base case refuted |

Measured with Yosys 0.67+post (git `b8e7da6f`). Reproduce with
`cargo test -p formal-lec-harness --test latch_oracle -- --nocapture`
and `yosys` on `PATH` or `YOSYS_BIN` set.

## SAT solver and DRAT checker oracles

`tests/sat_oracle.rs` turns the same differential check on the checker's own
SAT solver, `formal_lec::sat`. Its corpus is generated, not stored: random
3-SAT near the satisfiability threshold (4.26 clauses per variable, 30 to 50
variables, three seeds each), the pigeonhole principle with as many pigeons as
holes and with one more, and Tseitin encodings built on the AIG API of a
ripple-carry adder against a majority-carry adder that is sound or drops one
term of its carry. Each formula is first solved by a fresh instance of the
crate's solver. For SAT, the harness checks the assignment length against the
DIMACS header and evaluates every original clause. For UNSAT, it keeps the
lemmas of that solve as the DRAT proof.

Each external program then answers for the same formula:

- With `SAT_SOLVER_BIN` naming a solver that follows the SAT Competition
  conventions, the oracle writes the formula in DIMACS, runs the solver on
  that one file argument and reads its exit status together with its `s`
  line. For `s SATISFIABLE`, the `v` lines must give a model that assigns
  every variable of the header exactly once and satisfies every original
  clause. The model may span multiple `v` lines. An optional `0` ends the
  whole assignment. The two solvers may choose different valid assignments.
- With `DRAT_CHECKER_BIN` naming a `drat-trim`-compatible checker, the oracle
  writes the formula and the crate's proof as two files, runs the checker on
  them and reads `s VERIFIED` or `s NOT VERIFIED` together with the exit
  status. An additional or unrecognized `s` line fails the check. The proof of
  every unsatisfiable formula must be verified. On every case that needs a
  lemma, the checker must reject the same proof with every lemma dropped.
  A satisfiable formula has no refutation, so the checker is not run on it:
  the report is `skipped` and its agreement undetermined.

The certificates of the checker go through the same oracle. For every mapped
pair of `formal-lec/fixtures/lec/` that `formal_lec::lec::certify` proves
equivalent, the test hands the checker the formula and the proof of the
certificate as two files and requires `s VERIFIED` with exit status 0: five
pairs, and the reference adder against itself, whose certificate rests on
structural hashing alone and whose formula holds only the constant and the
clause that says a compared bit differs. A pair that differs gives no
certificate and is not run. Where the crate's own checker refuses the
certificate's proof with every lemma dropped, the external checker must
refuse it too.

Each report goes into its own `SatReport` or `DratReport`:

- `satisfiable`: `s SATISFIABLE`, exit status 10 and a complete, valid model;
- `unsatisfiable`: `s UNSATISFIABLE` with exit status 20 and no `v` line;
- `unknown`: `s UNKNOWN` with exit status 0, or a solver that ran out of time;
- `verified` and `rejected`: the checker's stated result, with exit status 0
  and a nonzero status respectively;
- `failed`: anything else — an exit status that contradicts the `s` line, no
  `s` line or two of them, a missing, partial, inconsistent or falsifying
  model, any other exit status, a process killed by a signal, a checker that
  timed out or printed no result, or more than 1 MiB of stdout, since an
  earlier verdict may then be missing from the capture;
- `skipped`: the executable is missing, or a proof check was asked for a
  satisfiable formula.

A disagreement fails the test with the case identifier, its seed where it has
one and the bounded diagnostics of each process, as for the other oracles.
Nothing is searched for on `PATH`: with a variable unset that tool's test
prints `skipping: ...` and passes, while a variable that names no executable
file, or a program that cannot be run, fails it. Without both tools the
stand-in executables in the test file still cover every outcome. Run the
corpus with both configured:

    cargo test -p formal-lec-harness --test sat_oracle -- --nocapture

Only the conventions matter, not the program: the solver must take one DIMACS
file argument, exit with 10 or 20, and print `s SATISFIABLE` or
`s UNSATISFIABLE` with `v` lines for a model; the checker must take the
formula and the proof as file arguments and print `s VERIFIED` or
`s NOT VERIFIED`. A program that does not, such as a solver that prints its
verdict without the `s` prefix or omits the model, is reported as `failed`,
never as agreement.

## wavequery reader check

`formal-lec/tests/wavequery.rs` reads the VCD counterexamples of the program
with `wq`, the command-line tool of the sibling
[wavequery](https://github.com/2AMLogic/wavequery), run as an external process.
It writes two fresh traces from the fixtures of `formal-lec/fixtures/lec/`: a
violated assertion on `counter_gate.v`, and `regbank_gold.v` against
`regbank_scan_bug.v` with the scan chain held off. For each, `wq signals` must
list the expected qualified names and widths, and `wq slice` must give, at tick
0 and at the settled sample `10 * n + 5` of every cycle `n` through the
failure, the inputs the JSON witness of the same run prints. In the sequential
trace the inputs are checked under both `gold` and `gate`, the four-bit `d`
among them, and `q` of each side must be the value the report gives for that
side at the failing cycle. The `sva` witness prints inputs alone, so the
four-bit `count` is checked against the reset value and the value the assertion
forbids.

Two environment variables configure it:

- `WQ_BIN` is the absolute path of the `wq` executable. Nothing is searched for
  on `PATH`. Unset or empty, the two live checks print `SKIPPED ...` and pass.
  Set, a path that is not absolute, any failure to run it, a nonzero exit
  status, a malformed or truncated document, a window other than the one asked
  for, an initial value that the events at tick 0 contradict, a missing signal
  or sample and a wrong value fail the test.
- `WQ_REQUIRE`, set to anything but the empty string or `0`, makes an unset
  `WQ_BIN` a failure too.

The check was run with wavequery at commit
`b6fb5578fb1e06ee64b49f0f629a73aa075d37df`. To build that revision, in a
directory outside this repository:

    git clone https://github.com/2AMLogic/wavequery
    cd wavequery
    git checkout b6fb5578fb1e06ee64b49f0f629a73aa075d37df
    cargo build --release --locked -p wavequery

Then, in this repository, the skip, the failure for a missing executable and
the successful run are:

    env -u WQ_BIN -u WQ_REQUIRE cargo test -p formal-lec --test wavequery -- --nocapture
    env -u WQ_BIN WQ_REQUIRE=1 cargo test -p formal-lec --test wavequery -- --nocapture
    WQ_BIN=/path/to/wavequery/target/release/wq WQ_REQUIRE=1 \
        cargo test -p formal-lec --test wavequery -- --nocapture

CI sets neither variable and runs only the tests of the reading itself, which
need no executable.
