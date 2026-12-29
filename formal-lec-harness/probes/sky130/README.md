# SKY130 HD probe

An opt-in probe that maps a block with the SKY130 HD typical Liberty library,
compares the netlists with `formal-lec`, and has Yosys judge the same pairs.
Neither `cargo test` nor CI runs it.

```bash
scripts/sky130-probe.sh
```

It needs the pinned Yosys (below), `curl`, `bc`, `sha256sum`, `timeout` and
`cargo`. The library is fetched once, into `target/sky130-probe/`, and checked
against its SHA-256 before any tool reads it. No library file and no netlist is
committed. `SKY130_PROBE_DIR` moves the work directory, `SKY130_PROBE_LIMIT`
sets the time limit of each stage (600 s by default) and `YOSYS_BIN` names the
Yosys to use. Exit status 0 means that the reduced block gave the expected
result in both tools, for the pair and for the mutant; 1 that it did not; 2
that the probe could not run. A run with the default limit took about 15
minutes [after #181](#seq-on-the-full-block-after-181), 10 of them in the one
stage that reaches the limit, Yosys on the full block.

## The block

[`probe_block.v`](probe_block.v) was written for this probe: a register file, a
16-bit ALU, a multiply-accumulate unit, a CRC-16 and an event counter. It has
two sizes:

- **full**: eight words, shifts, an 8x8 multiplier and a CRC-16 step;
- **reduced** (`PROBE_REDUCED`): four words, no shifts, no multiplier, and the
  CRC register takes the ALU result as it is.

`formal-lec` finishes every comparison of the full block that the script makes:
`comb` ([measured](#comb-on-the-full-block-after-152) after issue #152) and
`seq` ([measured](#seq-on-the-full-block-after-181) after issue #181). Yosys
`equiv_*` does not finish on it within 600 s.

## Recipes

Each netlist is mapped with `synth -flatten -top probe_block -nofsm`,
`dfflibmap`, `abc -liberty` and `hilomap`, with these differences:

| Mapping | `synth` options | Before `abc -liberty` |
|---|---|---|
| A | `-noalumacc` | |
| B | `-noalumacc -noshare` | `abc -g AND,NAND,OR,NOR,XOR,XNOR,MUX` |
| alumacc | none | |

The flip-flop instances are then named after the nets they drive
(`rename -wire -suffix _reg t:sky130_fd_sc_hd__df*`, after
`read_liberty -lib`), because `formal-lec` matches registers by instance name.

The Yosys judge reads each side with the library, flattens it, applies
`async2sync` and hides the automatic names (`rename -hide w:_*`), then runs
`equiv_make`, `equiv_simple`, `equiv_induct` and `equiv_status` for a pair, or
`miter` and `sat -seq 4` from reset for a counterexample.

## Measured

- Date: 2026-12-28.
- `formal-lec`: the sources of commit `da50337`, release build,
  rustc 1.101.0.
- Yosys: 0.67+post (git sha1 `b8e7da6f40ae8f552c116bf6c359b07c6533e159`).
- Liberty: `sky130_fd_sc_hd__tt_025C_1v80.lib` of
  `The-OpenROAD-Project/OpenROAD-flow-scripts` at
  `b5dceb3c08fd30c9a1c5c0587bc6a57e0392080a`, SHA-256
  `ec0e1067a35c8bf20b11e58d1e8ac53326067e4dac84a125cc1b917a3518d0d9`.
- Host: Intel Xeon Platinum 8488C, 16 vCPUs, 61 GiB, Ubuntu 24.04, Linux
  6.17.0 x86_64. **The host was shared with other work** (one-minute load
  average between about 12 and 25), so each time is one observation under load,
  not a benchmark.
- Command: `scripts/sky130-probe.sh`, default limit.

| Netlist | Cells | Flip-flops |
|---|---|---|
| reduced, A | 970 | 143 |
| reduced, B | 975 | 143 |
| reduced, alumacc | 961 | 143 |
| full, A | 1816 | 207 |
| full, B | 1809 | 207 |

### Reduced block, A against B

| Stage | Result | Time |
|---|---|---|
| `formal-lec comb` | `equivalent`, 436 endpoints, certificate from the solver (4,520 variables) | 13.8 s |
| Yosys `equiv_*` | 1,001 `$equiv` cells proven, 0 unproven | 91.1 s |
| `formal-lec seq --depth 2` | `bounded_equivalent` to depth 2 (not a proof) | 0.2 s |
| `formal-lec seq --induction 2` | `equivalent`, `k` = 1 | 376.4 s |
| `comb` without the renaming | `unknown`, `unmatched_state` | 0.1 s |

### Mutant: the first `nand2_1` of mapping B made a `nor2_1`

| Stage | Result | Time |
|---|---|---|
| `formal-lec comb` | `non_equivalent`, 1 differing endpoint (next state of `regs[3][11]_reg`) | 0.3 s |
| `formal-lec seq --depth 3` | `non_equivalent` at cycle 3, output `result` | 0.1 s |
| Yosys `sat -seq 4` | counterexample found | 2.0 s |

### Reduced block, alumacc mapping against B

| Stage | Result | Time |
|---|---|---|
| `formal-lec seq --depth 3` | `non_equivalent` at cycle 2, output `result` | 0.1 s |
| Yosys `sat -seq 4` | counterexample found | 2.5 s |

### Full block, A against B

| Stage | Result | Time |
|---|---|---|
| `formal-lec comb` | **did not finish** | 600 s |
| Yosys `equiv_*` | **did not finish** | 600 s |
| `formal-lec seq --depth 2` | `bounded_equivalent` to depth 2 (not a proof) | 0.4 s |
| `formal-lec seq --depth 4` | **did not finish** | 600 s |
| `formal-lec seq --induction 2` | **did not finish** | 600 s |

This first measurement compared no mutant of the full block.

### `comb` on the full block after #152

The tables above are the first measurement. This one repeats the `comb` rows
after `certify` began to reuse the equalities of the sweep in its certificate.

- Date: 2026-12-28.
- `formal-lec`: the sources of commit `3b6f77a`, release build,
  rustc 1.100.1. "Before" is commit `534da08`, built the same way.
- Yosys and Liberty: as above.
- Host: AMD Ryzen AI Max+ 395, 32 logical CPUs, 124 GiB, Ubuntu 24.04.5,
  Linux 7.0.0 x86_64. **The host was shared with other work** (one-minute load
  average between about 11 and 30).
- Command: `scripts/sky130-probe.sh` with `SKY130_PROBE_LIMIT=60`, which gave
  the netlists; then `formal-lec comb` on them, as under [Blockers](#blockers).

| Pair | Before | After |
|---|---|---|
| reduced, A against B (7 alternating runs each) | 6.9 to 8.5 s, median 7.6 s | 0.50 to 0.58 s, median 0.54 s |
| full, A against B | did not finish in 600 s (1 run) | `equivalent`, 628 endpoints, 1.92 to 1.93 s (3 runs) |

Where the time on the full pair goes, from one run with temporary timers in
`formal-lec/src/lec.rs` (not committed):

| Stage | Before | After |
|---|---|---|
| reading and lowering (`comb` of `full_a.v` against itself) | 0.04 s | 0.04 s |
| sweeping, which merges the nodes | 0.75 s | 0.80 s |
| solving the swept miter (the verdict) | under 1 ms | under 0.01 s |
| solving the unswept miter (the certificate) | **did not finish** | 1.33 s |
| checking the proof | not reached | 0.12 s |

The slow logic was the next state of the multiply-accumulate register `acc`.
With the old certificate solve, its bits 5 to 14 took 4 to 85 s each (bits 9
and 10 the longest). The solve had those bits of two multiplier structures to
compare with no equality between their inner nodes.

Outside `formal-lec`, ABC's `cec` (the `yosys-abc` of the pinned Yosys) also
reports the full pair equivalent. It was given both netlists with every
flip-flop cut by instance name (`Q` an input, every other pin an output), and
it reports the same netlist B with one `nand2_1` made a `nor2_1` as not
equivalent. That cut is not part of the probe script.

### `seq` on the full block after #181

`seq` now sweeps the formulas it unrolls (see the documentation of
`formal_lec::seq::induction`), and proposes the registers of one name first.
The figures below are of commit `42f41dd`. Since then the bounded search
(`--depth`) sweeps only at a depth whose query of the outputs is not answered
within 1,000 conflicts, so its times and conflict counts differ.

- Date: 2026-12-29.
- `formal-lec`: the sources of commit `42f41dd`, release build,
  rustc 1.100.0.
- Yosys and Liberty: as above.
- Host: Intel Xeon Platinum 8488C, 16 vCPUs, 30 GiB, Ubuntu 24.04.4, Linux
  7.0.0 x86_64. **The host was shared with other work** (one-minute load
  average between about 40 and 80), so each time is one observation under
  load, not a benchmark.
- Command: `scripts/sky130-probe.sh`, default limit.

| Stage | Result | Time |
|---|---|---|
| reduced, `seq --induction 2` | `equivalent`, `k` = 1 | 10.5 s |
| reduced mutant, `seq --depth 3` | `non_equivalent` at cycle 3 | 2.0 s |
| alumacc pair, `seq --depth 3` | `non_equivalent` at cycle 2 | 0.4 s |
| full, `seq --depth 2` | `bounded_equivalent` to depth 2 (not a proof) | 0.4 s |
| full, `seq --depth 4` | `bounded_equivalent` to depth 4 (not a proof) | 10.3 s |
| full, `seq --induction 2` | `equivalent`, `k` = 1 | 36.0 s |
| full mutant, `seq --depth 4` | `non_equivalent` at cycle 3, output `result` | 21.6 s |
| full, Yosys `equiv_*` | **did not finish** | 600 s |

Peak memory, from a separate run of the two full-block commands under
`/usr/bin/time` on the same host: 452 MB for `--induction 2` (54.9 s) and 29 MB
for `--depth 4` (12.2 s). The commands, run in `target/sky130-probe/run/`:

```bash
/usr/bin/time -f "%es %MkB" ../../release/formal-lec seq \
  --gold full_a.v --gate full_b.v --gold-lib lib.lib --gate-lib lib.lib \
  --reset rst_n --reset-polarity active-low --induction 2   # or --depth 4
```

Where the time of `--induction 2` goes, from one more run of the same sources
with temporary timers and conflict counters (not committed), 50.6 s in all:

| Part | Time | Conflicts |
|---|---|---|
| reading and lowering | 0.67 s | 0 |
| unrolling 16 cycles from reset and simulating | 0.13 s | 0 |
| base case: sweep and queries | 0.12 s | 0 |
| candidate proof of the 207 registers of one name: sweep and queries | 2.04 s | 3,279 |
| query of the outputs in the step | under 0.01 s | 0 |
| certificate: the shared sweep of the base case | 0.01 s | 0 |
| certificate: the shared sweep of the step (13,315 lemmas) | 5.16 s | 3,371 |
| certificate: 207 base parts | 0.01 s | 0 |
| certificate: 207 step parts, with their proof checks | 41.00 s | 0 |
| certificate: the outputs | 0.42 s | 0 |

The certificate is most of the run: each step part takes its lemmas from the
shared sweep and is checked on its own. In a run of `--depth 4` the same way,
the conflicts drawn before depths 0 to 4 were 0, 0, 0, 397 and 3,255.

## Integrated clock gating cells

`dlclkp_{1,2,4}` and `sdlclkp_{1,2,4}` are described by a `statetable` and a
`state_function` (#179). `formal-lec` reads each as a latch transparent while
`CLK` is low, with data `GATE` and `GATE` or `SCE`. Yosys does not read them,
so the probe's Yosys judgements have no part in this check, and the block of
the probe holds none of them.

- Date: 2026-12-29.
- `formal-lec`: the sources of the commit that added this section, release
  build.
- Liberty: the pinned file above, `lib.lib` below.
- Command, after `cargo build --release -p formal-lec`, with the two modules
  below as `gold.v` and `gate.v`:

```bash
formal-lec seq --gold gold.v --gate gate.v --gold-lib lib.lib --gate-lib lib.lib \
  --induction 2 --reset rst_n --reset-polarity active-low
```

```verilog
module top(input clk, input rst_n, input en, input sce, input d, output q, output p);
    wire a, b, load;
    sky130_fd_sc_hd__mux2_1 m0 (.A0(q), .A1(d), .S(en), .X(a));
    sky130_fd_sc_hd__or2_1 o (.A(en), .B(sce), .X(load));
    sky130_fd_sc_hd__mux2_1 m1 (.A0(p), .A1(d), .S(load), .X(b));
    sky130_fd_sc_hd__dfrtp_1 r0 (.CLK(clk), .D(a), .RESET_B(rst_n), .Q(q));
    sky130_fd_sc_hd__dfrtp_1 r1 (.CLK(clk), .D(b), .RESET_B(rst_n), .Q(p));
endmodule
```

```verilog
module top(input clk, input rst_n, input en, input sce, input d, output q, output p);
    wire g, h;
    sky130_fd_sc_hd__dlclkp_1 u_g (.CLK(clk), .GATE(en), .GCLK(g));
    sky130_fd_sc_hd__sdlclkp_1 u_h (.CLK(clk), .GATE(en), .SCE(sce), .GCLK(h));
    sky130_fd_sc_hd__dfrtp_1 r0 (.CLK(g), .D(d), .RESET_B(rst_n), .Q(q));
    sky130_fd_sc_hd__dfrtp_1 r1 (.CLK(h), .D(d), .RESET_B(rst_n), .Q(p));
endmodule
```

Result: the library is read and the verdict is `equivalent`, `k` = 1. With
`.SCE(sce)` made `.SCE(1'b0)` in `gate.v` it is `non_equivalent` at cycle 2,
output `p`. Only the `_1` cells are instantiated; reading the library covers
all six.

## Blockers

Each is written to be filed as its own issue. None is fixed here. The netlists
are under `target/sky130-probe/run/` after a run. The commands below are run
there, with `L="--gold-lib lib.lib --gate-lib lib.lib"` and
`R="--reset rst_n --reset-polarity active-low"`.

### 1. `comb` does not finish on the full block (fixed, #152)

See [the measurement after the fix](#comb-on-the-full-block-after-152).

### 2. `seq` does not finish on the full block (fixed, #181)

See [the measurement after the fix](#seq-on-the-full-block-after-181). What was
filed:

- Commands: `formal-lec seq --gold full_a.v --gate full_b.v $L --depth 4 $R`,
  and the same with `--induction 2` in place of `--depth 4`.
- Observed: no output within 600 s for either; `--depth 2` answers in 0.4 s.
  There is no diagnostic.
- Expected: a verdict, or a bounded `unknown` that says how far it got. The
  bounded `unknown` came first, with `--timeout` and `--max-conflicts` (#153).

### 3. Registers were matched by instance name only (fixed)

The measured `comb` without the renaming was `unknown`: Yosys gives
flip-flop instances automatic names that differ between two mappings of the
same RTL. `comb` now also matches registers by the nets they drive, and on the
reduced pair without renaming it reports the verdict it gives for the renamed
pair, `equivalent` with 436 endpoints. The `rename -wire` step above remains
for the recorded measurements.

## Found in the other tool: the `alumacc` mapping differs from the source

This is not a `formal-lec` blocker. With the pinned Yosys, `synth` with its
default `alumacc` pass gives a netlist that differs from this module:

```verilog
module m(input [1:0] op, input [15:0] a, input [15:0] b, output reg [16:0] y);
  always @* case (op)
    2'd0: y = {1'b0, a} + {1'b0, b};
    2'd1: y = {1'b0, a} - {1'b0, b};
    2'd2: y = {16'd0, a < b};
    default: y = {16'd0, $signed(a) < $signed(b)};
  endcase
endmodule
```

```bash
yosys -p "read_verilog m.v; hierarchy -top m; proc; design -save r;
  synth -flatten -top m; design -stash g; design -load r; design -stash a;
  design -copy-from a -as gold m; design -copy-from g -as gate m;
  miter -equiv -flatten -make_assert gold gate x; techmap;
  sat -prove-asserts -show-inputs x"
```

`sat` finds a model (`op` = 3, `a` = `16'h9fff`, `b` = `16'h1101`). With
`synth -flatten -top m -noalumacc` it finds none. This is why mappings A and B
pass `-noalumacc`. The alumacc stages keep the default, as a pair that differs
without a hand-made mutant.

## Not covered

None of them has a concatenation on either side of an `assign`, so the probe
says nothing about that part of the Verilog reader.
