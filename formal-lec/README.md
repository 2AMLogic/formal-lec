# formal-lec

From-scratch, MIT-licensed Rust building blocks for logic equivalence checking: a combinational checker (LEC) and a bounded sequential checker, with structural Verilog and Liberty readers, structurally hashed And-Inverter Graphs (AIGs), Tseitin CNF encoding, an incremental CDCL SAT solver with DRAT proof output, and an independent RUP proof checker.

The combinational checker (`formal_lec::lec::check`) compares mapped netlists using their Liberty cell models. If all endpoint literals match after structural hashing, it reports equivalence immediately. Otherwise, a SAT sweeping pass (`formal_lec::lec::sweep`) merges internal nodes that the solver proves equal before the checker queries the endpoints. Its JSON report contains a proof result, replayable witnesses for differences, or diagnostics explaining why the comparison could not be completed.

The bounded sequential checker (`formal_lec::seq::check`) unrolls two netlists from a reset, cycle by cycle up to a depth, and searches for an input sequence on which a primary output differs. It matches inputs and outputs by name and no registers, so designs with different registers can be compared. It reports `bounded_equivalent` with the depth (not a proof), a replayable witness naming the first cycle and output that differ, or diagnostics. Only single-clock flip-flop netlists are supported; latches, gated or multiple clocks, and flip-flops whose clear and preset can be active together are diagnostics.

A reader and a trace evaluator for a subset of SystemVerilog concurrent assertions (`formal_lec::sva`) judge an `assert property` or `assume property` on one finite trace of net values. The bounded property checker (`formal_lec::sva::bounded::check`) compiles the same properties onto the bounded search over one netlist. It returns `checked` with a result for each assertion in item order. A `bounded_pass` gives the depth and whether the antecedent could match under the full assumptions. A `violated` gives the first failing cycle, the start of that attempt and a replayable witness. An assertion that cannot be bound has an `unknown` result with its diagnostics. An invalid assumption or a shared netlist error gives `unknown` for the batch. The report includes up to `Options::max_results` results (100 by default). Its `total`, `violated` and `unknown` counts include assertions outside that limit. If assumptions become contradictory, the report keeps earlier violations and binding diagnostics and gives the first unreachable cycle for the other assertions. The witness of a violated assertion is written as a VCD trace of the netlist by `formal_lec::sva::bounded::trace::vcd`, which judges the replay with the trace evaluator before it gives the file. The accepted subset is listed in [`ROADMAP.md`](../ROADMAP.md) §SVA checker scope.

## The command-line program

The `formal-lec` program compares two structural Verilog netlists, or checks SystemVerilog assertions on one, and prints one JSON object with the verdict, so a flow script or an agent needs no Rust. It is built with the crate (`cargo run -p formal-lec -- …`, or `cargo install --path formal-lec`) and adds no dependency to the library.

```text
formal-lec comb --gold adder8_gold.v --gate adder8_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib
formal-lec seq --gold counter_gold.v --gate counter_bug.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib \
         --depth 20 --reset rst_n --reset-polarity active-low --vcd counter.vcd
formal-lec sva --netlist counter_gate.v --lib gate_cells.lib --properties counter.sva \
         --depth 20 --reset rst_n --reset-polarity active-low --vcd counter.vcd
```

- **`comb`** is the combinational checker, `formal_lec::lec::certify`. Every output, and the next state of every register, is compared under all inputs and register values. An `equivalent` verdict comes with a certificate that `formal_lec::rup` checked before it was printed.
- **`seq`** is the bounded sequential checker, `formal_lec::seq::check`. The outputs are compared on every trace from reset, up to and including cycle `--depth`. A pass is `bounded_equivalent` with its depth, never `equivalent`: a longer trace may still differ. The proof by induction is in the library (`formal_lec::seq::induction`), not in the program.
- **`sva`** is the bounded property checker, `formal_lec::sva::bounded::check`. Every `assert property` of `--properties` is checked on every trace of `--netlist` from reset that meets its `assume property` items, up to and including cycle `--depth`. Each assertion gets its own result; a pass is `bounded_pass` with its depth, never a proof: a longer trace may still fail an attempt.

Each option takes its value as the next argument. `comb` and `seq` take `--gold`, `--gate`, `--gold-lib` and `--gate-lib`: the reference netlist, the netlist under test, and the Liberty library of the cells each one instantiates. A netlist takes one library. `sva` takes `--netlist`, `--lib` and `--properties`: the netlist to check, the Liberty library of its cells, and a file of `assert property` and `assume property` statements in the accepted subset. `--top <module>` names the module to check or compare; without it, each design's one module that no other module instantiates is used, and a design that does not single one out is `unknown`.

| Option | Command | Meaning |
|---|---|---|
| `--netlist <file>` | `sva` | The netlist to check, structural Verilog. Required. |
| `--lib <file>` | `sva` | The Liberty library of the cells the netlist instantiates. Required. |
| `--properties <file>` | `sva` | The properties to check. Required, and not empty. |
| `--depth <n>` | `seq`, `sva` | The last cycle compared or checked. Required. |
| `--reset <port>` | `seq`, `sva` | The one-bit input that resets the netlists. Without it every register starts free. |
| `--reset-polarity <level>` | `seq`, `sva` | The level that asserts the reset: `active-high`, the default, or `active-low`. |
| `--reset-cycles <n>` | `seq`, `sva` | The cycles from the first in which the reset is held. The default is 1. |
| `--max-witnesses <n>` | `comb` | The most witnesses printed. The default is 8. |
| `--max-cycles <n>` | `seq`, `sva` | The most cycles of input values a printed witness lists. The default is 16. |
| `--max-results <n>` | `sva` | The most assertion results printed, in item order. The default is 100. |
| `--max-diagnostics <n>` | `comb`, `seq`, `sva` | The most diagnostics printed. The default is 32. |
| `--drat <file>` | `comb` | The DRAT refutation behind an `equivalent` verdict. |
| `--dimacs <file>` | `comb` | The formula it refutes, the miter, in DIMACS. |
| `--vcd <file>` | `seq`, `sva` | The witness of a `non_equivalent` verdict, as a VCD trace of both netlists; or of a `violated` result, as a VCD trace of the netlist. |

### Output

Standard output holds exactly one JSON object. It starts with the report of the library, unchanged, so `verdict` comes first with the bound, the witness or the diagnostics behind it. For `comb` and `seq`, `compared` follows with the files and the top module. Then come `certificate`, for `equivalent` only, with what the proof rests on (`structural_hashing` or `solver`) and the sizes of its formula and its refutation, and `files`, with one entry per requested file: its `path`, whether it was `written`, and the `reason` when it was not.

```text
$ formal-lec comb --gold adder8_gold.v --gate adder8_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --drat proof.drat --dimacs miter.cnf
{"verdict":"equivalent","endpoints":2,"compared":{"gold":"adder8_gold.v","gate":"adder8_gate.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null},"certificate":{"basis":"solver","variables":163,"clauses":439,"steps":116},"files":{"drat":{"path":"proof.drat","written":true},"dimacs":{"path":"miter.cnf","written":true}}}

$ formal-lec seq --gold counter_gold.v --gate counter_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --depth 3 --reset rst_n --reset-polarity active-low
{"verdict":"bounded_equivalent","depth":3,"compared":{"gold":"counter_gold.v","gate":"counter_gate.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null}}
```

Every list the check finds is bounded and says when it was cut: the `witnesses` of a `comb` report at `--max-witnesses`, the `cycles` of a `seq` witness at `--max-cycles`, and the `diagnostics` of an `unknown` report at `--max-diagnostics`. The report's `truncated` says the list leaves some out, and `differing` or `total` gives the full count. The `inputs`, `state` and `initial_gold`/`initial_gate` objects of a witness hold one entry per port or register of the netlists, like the netlists themselves, and are not cut.

For `sva`, the report is the one of `formal_lec::sva::bounded`: `checked` with one `result` per assertion, `contradictory_assumptions`, or `unknown` with diagnostics. The command adds `depth`, the depth asked for; `assumptions`, every `assume` item with its index `property` in the file, its `line`, its `label` and its `source`; `never_triggered`, every assertion whose `bounded_pass` is vacuous, with its index, `label` and whether its antecedent `never_matches` or every attempt of it is `disabled`; `checked`, with the three files and the top module; `trace`, when `--vcd` was given and a listed result is violated, with the assertion the trace is of; and `files`.

```text
$ formal-lec sva --netlist counter_gate.v --lib gate_cells.lib --properties counter.sva --depth 3 --reset rst_n --reset-polarity active-low --vcd counter.vcd
{"verdict":"checked","total":2,"violated":1,"unknown":0,"truncated":false,"results":[{"verdict":"violated","cycle":2,"property":0,"label":"p_hold","start":2,"initial":{},"initial_truncated":false,"cycles":[{"en":"1'b0","rst_n":"1'b0"},{"en":"1'b1","rst_n":"1'b1"},{"en":"1'b0","rst_n":"1'b1"}],"truncated":false},{"verdict":"bounded_pass","property":1,"label":"h","depth":3,"antecedent":"matches"}],"depth":3,"assumptions":[],"never_triggered":[],"checked":{"netlist":"counter_gate.v","library":"gate_cells.lib","properties":"counter.sva","top":null},"trace":{"property":0,"label":"p_hold","cycle":2,"start":2},"files":{"vcd":{"path":"counter.vcd","written":true}}}
```

The `results` are cut at `--max-results`, and the report's `truncated` says so; its `total`, `violated` and `unknown` count every assertion. The exit code and `never_triggered` miss nothing past that limit: when the results were cut, the program judges the run on a second check that lists every result, whose search is the same. `assumptions` and `never_triggered` hold one entry per item of the property file and are not cut.

### Files

A requested file is written only when the verdict gives it: `--drat` and `--dimacs` need `equivalent`, and `--vcd` needs `non_equivalent` for `seq` or a `violated` result for `sva`. Otherwise nothing is written and a file of that name is left as it is; the verdict and its exit code stand, and the entry under `files` says `written: false` with the `reason`. When a file cannot be written, the JSON is printed with the reason and the exit code is 3.

The DRAT file is the refutation of the DIMACS formula, and an independent DRAT checker reads the two together. The VCD trace of `seq` holds every cycle from the first to the one that differs. When the printed witness was cut at `--max-cycles` before that cycle, the program checks the pair again with enough cycles to reach it and traces that witness: the printed witness stays cut, and its `truncated` says so. Raise `--max-cycles` to print the whole witness as well.

The VCD trace of `sva` is of the first `violated` result in item order, and `trace` names it: the assertion's index, label, the `cycle` in which the attempt fails and the `start` of that attempt. It holds every cycle from the first to that one, every named net of the netlist and every register, as the trace of `seq` does for one netlist. The library judges the replay with `formal_lec::sva` before it gives the file: the attempt fails where the result says, no attempt of the assertion fails earlier, and no assumption fails through that cycle. When the printed witness was cut, at `--max-cycles` before the cycle (`truncated`) or at the registers limit (`initial_truncated`), the program checks again with limits that reach the cycle and list every register, and traces that witness. A violation past `--max-results` has no listed result, so no trace; the entry under `files` says why.

### Exit codes

| Code | Meaning |
|---|---|
| 0 | No difference: `equivalent`, or `bounded_equivalent` up to the depth; for `sva`, every assertion holds up to the depth and none is vacuous. |
| 1 | `non_equivalent`, or a `violated` assertion. |
| 2 | `unknown`: the netlists could not be compared; for `sva` also an assertion that could not be bound, or assumptions that are contradictory. |
| 3 | A usage error, a file that could not be read, or an output file that could not be written. |
| 4 | (`sva`) Every assertion holds up to the depth, and at least one is vacuous: its antecedent never matched within the depth, or every attempt of it was disabled. |

A bounded pass exits with 0, like a proof: the check found no difference up to the depth it was asked for, and the exit code does not say whether the verdict is a proof. The `verdict` in the JSON does; read it where the difference matters.

A property file that mixes outcomes exits with the first that applies of: 1, any assertion is violated; 2, anything could not be decided, which is an `unknown` result, a `contradictory_assumptions` result or report, or an `unknown` report; 4, an assertion is vacuous; 0. A vacuous assertion past `--max-results` still gives 4, and `never_triggered` lists it.

For a usage or read error, standard output holds a JSON object whose `error` is `usage` or `read`, with the `message`; for a property file outside the accepted subset, `line` is the line of the first statement the reader refuses; for a usage error, the usage follows on standard error. `--help`, `-h` and `help` print the usage and exit with 0. Two runs on the same inputs give byte-identical standard output and output files: neither names the time, the host or the run.

See the [workspace README](../README.md) for the architecture and plan.
