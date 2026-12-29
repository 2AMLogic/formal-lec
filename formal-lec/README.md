# formal-lec

From-scratch, MIT-licensed Rust building blocks for logic equivalence checking: a combinational checker (LEC) and a bounded sequential checker, with structural Verilog and Liberty readers, structurally hashed And-Inverter Graphs (AIGs), Tseitin CNF encoding, an incremental CDCL SAT solver with DRAT proof output, and an independent RUP proof checker.

The combinational checker (`formal_lec::lec::check`) compares mapped netlists using their Liberty cell models. If all endpoint literals match after structural hashing, it reports equivalence immediately. Otherwise, a SAT sweeping pass (`formal_lec::lec::sweep`) merges internal nodes that the solver proves equal before the checker queries the endpoints. Its JSON report contains a proof result, replayable witnesses for differences, or diagnostics explaining why the comparison could not be completed.

The bounded sequential checker (`formal_lec::seq::check`) unrolls two netlists from a reset, cycle by cycle up to a depth, and searches for an input sequence on which a primary output differs. It matches inputs and outputs by name and no registers, so designs with different registers can be compared. It reports `bounded_equivalent` with the depth (not a proof), a replayable witness naming the first cycle and output that differ, or diagnostics. The proof by `k`-induction (`formal_lec::seq::induction::check`) proves the same equivalence for all time, or reports the same witness, or `unknown` with how far its base case holds and which registers it could not prove equal. Its step is strengthened with equalities the proof finds and proves itself, between a register of each side or between a register and a named net of the other side, which is what a retimed netlist needs: a register that faces the AND of two registers, before or after them. Only single-clock flip-flop netlists are supported, with flip-flops clocked through a clock gate of the one recognised pattern lowered as registers with a load enable; any other gate, latches, multiple clocks, and flip-flops whose clear and preset can be active together are diagnostics that name the failed condition.

A reader and a trace evaluator for a subset of SystemVerilog concurrent assertions (`formal_lec::sva`: delay ranges, consecutive repetition with constant bounds, sequence `and` / `or` / `intersect`, property `not` / `and` / `or` and `disable iff` included) judge an `assert property`, `assume property` or `cover property` on one finite trace of net values. The bounded property checker (`formal_lec::sva::bounded::check`) compiles the same properties onto the bounded search over one netlist. It returns `checked` with a result for each assertion in item order. A `bounded_pass` gives the depth and whether the antecedent could match under the full assumptions. A `violated` gives the first failing cycle, the start of that attempt and a replayable witness. An assertion that cannot be bound has an `unknown` result with its diagnostics. An invalid assumption or a shared netlist error gives `unknown` for the batch. The report includes up to `Options::max_results` results (100 by default). Its `total`, `violated` and `unknown` counts include assertions outside that limit. If assumptions become contradictory, the report keeps earlier violations and binding diagnostics and gives the first unreachable cycle for the other assertions. The witness of a violated assertion is written as a VCD trace of the netlist by `formal_lec::sva::bounded::trace::vcd`, which judges the replay with the trace evaluator before it gives the file. The accepted subset is listed in [`ROADMAP.md`](../ROADMAP.md) §SVA checker scope.

The proof by `k`-induction (`formal_lec::sva::induction::check`) proves each `assert property` of the same subset for all time: it holds in every cycle of every trace from reset that meets the `assume` properties, or an attempt fails from reset with the witness of the bounded check, or the proof is `unknown` at its limit. Each assertion is proved on its own, under every assumption, with a base case that is the bounded check and a step that starts from any state. A step whose assertion or an assumption reads earlier cycles, keeps an attempt pending or judges `disable iff` over several cycles holds a history of as many cycles before its premise, so the attempt is judged exactly as from reset; where every item is decided within one cycle, the step also assumes that its states are distinct, as the sequential proof does. Every proof carries a certificate of two DRAT refutations, the base case and the step, that `formal_lec::rup` checked before the result was returned.

## The command-line program

The `formal-lec` program compares two structural Verilog netlists, or checks SystemVerilog assertions on one, and prints one JSON object with the verdict, so a flow script or an agent needs no Rust. It is built with the crate (`cargo run -p formal-lec -- …`, or `cargo install --path formal-lec`).

```text
formal-lec comb --gold adder8_gold.v --gate adder8_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib
formal-lec seq --gold counter_gold.v --gate counter_bug.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib \
         --depth 20 --reset rst_n --reset-polarity active-low --vcd counter.vcd
formal-lec seq --gold counter_gold.v --gate counter_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib \
         --induction 16 --reset rst_n --reset-polarity active-low --drat proof.drat --dimacs miter.cnf
formal-lec seq --gold retime_fwd_gold.v --gate retime_fwd_gate.v --gold-lib gold_cells.lib --gate-lib gold_cells.lib \
         --induction 16 --reset rst_n --reset-polarity active-low
formal-lec sva --netlist counter_gate.v --lib gate_cells.lib --properties counter.sva \
         --depth 20 --reset rst_n --reset-polarity active-low --vcd counter.vcd
formal-lec seq --gold regbank_gold.v --gate regbank_scan.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib \
         --depth 20 --reset rst_n --reset-polarity active-low \
         --hold scan_en=1'b0 --hold scan_in=1'b0 --ignore scan_out
formal-lec sva --netlist hold_gate.v --lib gate_cells.lib --properties hold.sva \
         --induction 16 --reset rst_n --reset-polarity active-low --drat proof.drat --dimacs proof.cnf
```

- **`comb`** is the combinational checker, `formal_lec::lec::certify`. Every output, and the next state of every register, is compared under all inputs and register values. An `equivalent` verdict comes with a certificate that `formal_lec::rup` checked before it was printed.
- **`seq`** is the sequential checker. With `--depth <n>` it is the bounded checker, `formal_lec::seq::check`: the outputs are compared on every trace from reset, up to and including cycle `--depth`, and a pass is `bounded_equivalent` with its depth, never `equivalent`: a longer trace may still differ. With `--induction <k>` it is the proof by `k`-induction, `formal_lec::seq::induction::check`: `k` runs from 1 up to `--induction`, and a pass is `equivalent`, a proof for all time whose certificate `formal_lec::rup` checked before it was printed.
- **`sva`** is the property checker. With `--depth <n>` it is the bounded check, `formal_lec::sva::bounded::check`: every `assert property` of `--properties` is checked on every trace of `--netlist` from reset that meets its `assume property` items, up to and including cycle `--depth`. Each assertion gets its own result; a pass is `bounded_pass` with its depth, never a proof: a longer trace may still fail an attempt. Each `cover property` is searched for under the same assumptions ([Covers](#covers)). With `--induction <k>` it is the proof by `k`-induction, `formal_lec::sva::induction::check`: each assertion is proved for all time under the assumptions, `k` runs from 1 up to `--induction` for each, and a pass is `proved`, with the checked DRAT refutations of its certificate that `--drat` and `--dimacs` write, one file per formula. Induction accepts neither `--max-conflicts` nor `--timeout`. The base checks all bound assertions under all bound assumptions. The step needs a fixed attempt window for the assertion and each assumption. The compiler currently computes no such window for empty matches, unbounded delays or repetitions, goto and non-consecutive repetitions, or composed properties. Use `--depth` to search a cover.

Each option takes its value as the next argument. `comb` and `seq` take `--gold`, `--gate`, `--gold-lib` and `--gate-lib`: the reference netlist, the netlist under test, and the Liberty library of the cells each one instantiates. A netlist takes one library. `sva` takes `--netlist`, `--lib` and `--properties`: the netlist to check, the Liberty library of its cells, and a file of `assert property`, `assume property` and `cover property` statements in the accepted subset. `--top <module>` names the module to check or compare; without it, each design's one module that no other module instantiates is used, and a design that does not single one out is `unknown`.

| Option | Command | Meaning |
|---|---|---|
| `--netlist <file>` | `sva` | The netlist to check, structural Verilog. Required. |
| `--lib <file>` | `sva` | The Liberty library of the cells the netlist instantiates. Required. |
| `--properties <file>` | `sva` | The properties to check. Required, and not empty. |
| `--depth <n>` | `seq`, `sva` | The last cycle of the bounded check. For `sva`, give either `--depth` or `--induction`; for `seq`, the same. |
| `--induction <k>` | `seq`, `sva` | Prove by `k`-induction instead of the bounded check, trying `k = 1` up to `<k>`: the pair for `seq`, each assertion for `sva`. `0` tries no depth. Not with `--depth`. |
| `--reset <port>` | `seq`, `sva` | The one-bit input that resets the netlists. Without it every register starts free. |
| `--reset-polarity <level>` | `seq`, `sva` | The level that asserts the reset: `active-high`, the default, or `active-low`. |
| `--reset-cycles <n>` | `seq`, `sva` | The cycles from the first in which the reset is held. The default is 1. |
| `--hold <input>=<value>` | `comb`, `seq` | Hold an input at a constant for the whole comparison: `scan_en=1'b0` the port, `d[2]=1'b1` one bit by its declared index. The value is a sized binary constant as wide as the port or the bit. Repeatable. The input may exist on one netlist alone. |
| `--ignore <port>` | `comb`, `seq` | Leave a port out of the comparison: an output is not compared, and an input is read by each netlist that has it as a free input of its own. For a port one netlist has alone, as `scan_out`. Repeatable. |
| `--max-witnesses <n>` | `comb` | The most witnesses printed. The default is 8. |
| `--match-registers net\|name` | `comb` | How registers are matched ([below](#how-comb-matches-registers)). `net`, the default, uses the nets they drive where instance names do not identify them; `name` uses instance names alone. |
| `--max-registers <n>` | `comb` | The most register pairs printed. The default is 64. |
| `--max-cycles <n>` | `seq`, `sva` | The most cycles of input values a printed witness lists. The default is 16. |
| `--max-results <n>` | `sva` | Maximum entries in each of `results`, `covers.results`, `assumptions` and `never_triggered`, in item order. The default is 100. |
| `--max-diagnostics <n>` | `comb`, `seq`, `sva` | The most diagnostics printed. The default is 32. |
| `--max-conflicts <n>` | `comb`, `seq`, `sva` | Stop once the solvers of the whole run have resolved `n` conflicts and meet another. See [Limits](#limits). |
| `--timeout <seconds>` | `comb`, `seq`, `sva` | Stop after this long, wherever the run is. See [Limits](#limits). |
| `--drat <file>` | `comb`, `seq --induction`, `sva --induction` | The DRAT refutation behind an `equivalent` verdict or a `proved` result. With `--induction`, one file per refutation of the certificate. |
| `--dimacs <file>` | `comb`, `seq --induction`, `sva --induction` | The formula it refutes, in DIMACS: the miter, or with `--induction` one file per refutation. |
| `--vcd <file>` | `seq`, `sva` | The witness of a `non_equivalent` verdict, as a VCD trace of both netlists; or of a `violated` result, or with none that of a `reached` cover, as a VCD trace of the netlist. |

### Output

### How `comb` matches registers

Registers are matched one to one, in three steps, each over those left by the steps before:

1. By instance name, unless the name is automatic: a last dot-separated part `_<digits>_`, or a part beginning with `$`, as Yosys makes them. A name of your own is trusted over the nets.
2. By the name of the net on the output pin, when exactly one register on each side shares it. Automatic net names do not count, and `assign` aliases are not followed. The inverted output's net is used only when the true output has no usable one; if one side is matched through its inverted output and the other is not, the pair is **complemented**: the next state is compared inverted, and `clear` of one side with `preset` of the other. Registers that share a net name without a one-to-one match are reported as `ambiguous_match`, with their candidates.
3. By automatic instance name, for two registers that share no net name with any other, unless both have net names of their own that differ.

`--match-registers name` turns steps 2 and 3 off and matches every instance name. Netlists straight from a synthesis script therefore need no renaming step when their flip-flop outputs keep the names of the source.

A wrong pairing can cause a false mismatch, and never a false `equivalent`. `equivalent` says that if the states of each pair correspond (equal, or complemented), the outputs agree and the next states correspond again, so by induction states that correspond at the start do so for ever. That holds for any one-to-one pairing that leaves no register out, whether or not it is the intended one. The correspondence of the initial states is assumed, not checked, and the value of a register whose clear and preset are both active is not compared.

A report of a netlist with registers lists the pairing under `registers`: `total`, `by_net_name`, `complemented`, `truncated` and `pairs`, each with its `gold`, `gate`, `matched_by` (`instance_name` or `net_name`), `net` for a match by net, and `complemented`. A witness gives `state` by the `gold` names; when a pair has two names or is complemented, `gate_state` gives the values of the `gate` registers by their own names. A witness at a register also carries `gate_endpoint` (`kind`, `name`, `complemented`) when `gate` is not read at `endpoint` itself; it is there however few pairs `--max-registers` lists. With `complemented` true, the `gate` value is the inverse of what that expression computes.

Standard output holds exactly one JSON object. It starts with the report of the library, unchanged, so `verdict` comes first with the bound, the witness or the diagnostics behind it. For `comb` and `seq`, `compared` follows with the files and the top module. Then come `certificate`, for `equivalent` only, with what the proof rests on (`basis`, `structural_hashing` or `solver`, for `comb`) and the sizes of its formulas and refutations, and `files`, with one entry per requested file: its `path`, whether it was `written`, and the `reason` when it was not.

```text
$ formal-lec comb --gold adder8_gold.v --gate adder8_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --drat proof.drat --dimacs miter.cnf
{"verdict":"equivalent","endpoints":2,"compared":{"gold":"adder8_gold.v","gate":"adder8_gate.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null},"certificate":{"basis":"solver","variables":163,"clauses":439,"steps":134},"files":{"drat":{"path":"proof.drat","written":true},"dimacs":{"path":"miter.cnf","written":true}}}

$ formal-lec seq --gold counter_gold.v --gate counter_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --depth 3 --reset rst_n --reset-polarity active-low
{"verdict":"bounded_equivalent","depth":3,"compared":{"gold":"counter_gold.v","gate":"counter_gate.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null}}

$ formal-lec seq --gold regbank_gold.v --gate regbank_scan.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --depth 8 --reset rst_n --reset-polarity active-low --hold scan_en=1'b0 --hold scan_in=1'b0 --ignore scan_out
{"verdict":"bounded_equivalent","depth":8,"constraints":{"held":[{"input":"scan_en","value":"1'b0"},{"input":"scan_in","value":"1'b0"}],"ignored":["scan_out"]},"compared":{"gold":"regbank_gold.v","gate":"regbank_scan.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null}}

$ formal-lec seq --gold counter_gold.v --gate counter_gate.v --gold-lib gold_cells.lib --gate-lib gate_cells.lib --induction 2 --reset rst_n --reset-polarity active-low
{"verdict":"equivalent","k":1,"equalities":[{"gold":"count_reg_0","gate":"count_reg_0","complemented":false,"gold_kind":"register","gate_kind":"register"}, ...],"truncated":false,"dropped":0,"candidates_cut":false,"compared":{"gold":"counter_gold.v","gate":"counter_gate.v","gold_library":"gold_cells.lib","gate_library":"gate_cells.lib","top":null},"certificate":{"base_cycles":2,"base":{"variables":1,"clauses":2,"steps":1},"step":{"variables":155,"clauses":436,"steps":27},"equalities":[{"equality":{"gold":"count_reg_0","gate":"count_reg_0","complemented":false},"base":{"variables":1,"clauses":2,"steps":1},"step":{"variables":121,"clauses":340,"steps":5}}, ...]}}
```

A proof by induction names its depth `k` and lists the `equalities` it assumes and proves, each between a `gold` and a `gate` term, equal or `complemented`. A term is a register or a named net of its side, and `gold_kind` and `gate_kind` say which, `register` or `net`: a register is named as the reports name registers, a net by its declared name, and a net that is no input port. For a bit of a bus, `gold_bit` or `gate_bit` gives its declared index; the field is absent otherwise, so bit 0 of a bus `a` differs from a net declared with the escaped name `\a[0] `. `dropped` counts the candidates the proof did not keep, and `candidates_cut` says whether the limit on candidates, 1024, left some out before the proof saw them; the first in a fixed order are kept, the register equalities first. Its `certificate` gives `base_cycles`, the cycles from reset the base case covers (cycles `0` to `base_cycles - 1`), and for the outputs (`base` and `step`) and each listed equality the variables and clauses of its two formulas and the lemmas of their refutations. A `non_equivalent` report carries the witness of the bounded checker, with `candidates_cut` set to `true` beside it when the limit left candidates out, and no such field otherwise. An `unknown` report names the limit `k` reached, `base_cycles`: the outputs agree from reset in every cycle before it, and `unproved`: the registers of either `side` that no equality at `k` was proved for without assuming that the outputs agree, which a larger `k` may still prove. An equality with a net names the register it pairs and no register behind the net, so those stay in `unproved`. With `k` 0 and diagnostics, the netlists could not be compared.

Every list the check finds is bounded and says when it was cut: the `witnesses` of a `comb` report at `--max-witnesses`, the `cycles` of a `seq` witness at `--max-cycles`, the `diagnostics` of an `unknown` report at `--max-diagnostics`, and the `equalities` of a proof and the `unproved` registers of an inconclusive one at 64. The candidates a proof by induction considers are bounded too, at 1024, and the report's `candidates_cut` says when that limit cut them. The report's `truncated` (or `unproved_truncated`) says the list leaves some out, and `differing` or `total` gives the full count. The `inputs`, `state` and `initial_gold`/`initial_gate` objects of a witness hold one entry per port or register of the netlists, like the netlists themselves, and are not cut.

A netlist after scan insertion equals the one it came from only while the scan enable is off, and has ports the other lacks. `--hold` holds an input at a constant and `--ignore` leaves a port out, so that such a pair can be compared: `--hold scan_en=1'b0 --hold scan_in=1'b0 --ignore scan_out` compares the register bank `regbank_gold.v` with its scan-inserted form `regbank_scan.v`. A held input is a constant on every netlist that has the port, so the verdict holds under the hold alone; an ignored output is not compared, and an ignored input is a free input of each netlist that has it. Every report that gives a verdict under a hold or an ignore says so in a `constraints` object, `{"held":[{"input":"scan_en","value":"1'b0"}],"ignored":["scan_out"]}`, on `equivalent`, `non_equivalent` and `bounded_equivalent` alike, so that a constrained pass is never read as an unconditional one; the object is left out when nothing is held or ignored, and the JSON of such a run is unchanged. A port one netlist has alone is named in a witness by its side and its name, `gate.scan_en`, and a held input is at its constant in every witness and every cycle of a `seq` witness; the VCD trace of `--vcd` shows the same. A hold that names no input, whose value is not a sized constant of the port's width, that holds a bit twice (also through its whole input), or that names the reset or the clock of `seq`, and an ignore that names no port, is repeated, or names a held port, is an `unknown` report whose `held_input` or `ignored_port` diagnostic names it. An input or output one netlist has alone that is neither held nor ignored stays an `unmatched_input` or `unmatched_output` diagnostic.

For `sva`, the library verdict is `checked`, `contradictory_assumptions` or `unknown`; a run stopped by a [limit](#limits) is written as `unknown`. With `--depth`, the command adds the requested `depth` and a `checked` object naming the files and top module. Each entry in `assumptions` gives the item index (`property`), line, label and source. Each entry in `never_triggered` gives the index and label of a vacuous pass and its reason (`never_matches` or `disabled`). With `--vcd`, `files` reports the file status and `trace` identifies the selected violation or cover, if any.

```text
$ formal-lec sva --netlist counter_gate.v --lib gate_cells.lib --properties counter.sva --depth 3 --reset rst_n --reset-polarity active-low --vcd counter.vcd
{"verdict":"checked","total":2,"violated":1,"unknown":0,"truncated":false,"results":[{"verdict":"violated","cycle":2,"property":0,"label":"p_hold","start":2,"initial":{},"initial_truncated":false,"cycles":[{"en":"1'b0","rst_n":"1'b0"},{"en":"1'b1","rst_n":"1'b1"},{"en":"1'b0","rst_n":"1'b1"}],"truncated":false},{"verdict":"bounded_pass","property":1,"label":"h","depth":3,"antecedent":"matches"}],"depth":3,"assumptions_total":0,"assumptions_truncated":false,"assumptions":[],"never_triggered_total":0,"never_triggered_truncated":false,"never_triggered":[],"checked":{"netlist":"counter_gate.v","library":"gate_cells.lib","properties":"counter.sva","top":null},"trace":{"property":0,"label":"p_hold","cycle":2,"start":2},"files":{"vcd":{"path":"counter.vcd","written":true}}}
```

`--max-results` bounds each list independently. For `results`, `total` counts all assertions and `truncated` indicates omitted entries. For `assumptions` and `never_triggered`, the corresponding fields are `assumptions_total`, `assumptions_truncated`, `never_triggered_total` and `never_triggered_truncated`. The checker determines the exit code and the first violation across all items, even at a limit of zero.

#### Covers

`cover property` asks whether something can happen. It takes the clock, reset, expression, sequence, `disable iff` and input-limit rules of the other statements, with or without a label, alone or in a file with assertions and assumptions. An attempt reaches it at the first cycle in which the trace evaluator says the attempt holds. A sequence needs a completed match. An implication (`|->` or `|=>`) needs a match of its antecedent, every alternative of the antecedent decided, and a matched consequent for every match; a vacuous attempt, and one with a failed or pending consequent, reaches nothing. A `disable iff` condition that is true before the attempt completes aborts it.

A report has a `covers` object only when the items hold a cover: `total`, `reached`, `unknown` (those that could not be bound), `truncated` and `results`, the first `--max-results` in item order. The counts include omitted results. The assertion counts `total`, `violated` and `unknown`, and `never_triggered`, do not count covers. Each result has `property` (the item index), `label` and `verdict`:

| `verdict` | Other fields |
|---|---|
| `reached` | `cycle`, the earliest cycle in `0..=depth` at which an attempt completes; `start`, the earliest start that completes there; and a witness, `initial`, `initial_truncated`, `cycles` and `truncated`, with the limits of a `violated` result. The witness meets every assumption through `cycle`, that cycle included. |
| `not_reached` | `depth`. The assumptions can be met through it; a longer trace may reach the cover. |
| `contradictory_assumptions` | `cycle`, the first one no trace reaches. A cover reached before it stays `reached`. The report as a whole is `contradictory_assumptions`, as for assertions. |
| `unknown` | `total`, `truncated` and `diagnostics` of the binding errors. |

A cover that is reached or not reached is a successful survey result: it changes no assertion result and no exit code. A cover that cannot be bound gives exit code 2, unless an assertion is violated.

```text
$ echo 'seen: cover property (@(posedge clk) count == 4'"'"'d1);' > cover.sva
$ formal-lec sva --netlist counter_gate.v --lib gate_cells.lib --properties cover.sva --depth 3 --reset rst_n --reset-polarity active-low
{"verdict":"checked","total":0,"violated":0,"unknown":0,"truncated":false,"results":[],"covers":{"total":1,"reached":1,"unknown":0,"truncated":false,"results":[{"verdict":"reached","cycle":2,"property":0,"label":"seen","start":2,"initial":{},"initial_truncated":false,"cycles":[{"en":"1'b0","rst_n":"1'b0"},{"en":"1'b1","rst_n":"1'b1"},{"en":"1'b0","rst_n":"1'b1"}],"truncated":false}]},"depth":3,"assumptions_total":0,"assumptions_truncated":false,"assumptions":[],"never_triggered_total":0,"never_triggered_truncated":false,"never_triggered":[],"checked":{"netlist":"counter_gate.v","library":"gate_cells.lib","properties":"cover.sva","top":null}}
```

### Limits

Without `--max-conflicts` or `--timeout` a run works until it has its verdict. A run that reaches either limit prints a complete report with verdict `unknown`, exits with 2 and writes no certificate. It never reports `equivalent`, `bounded_equivalent`, `bounded_pass`, a vacuous pass, `not_reached` or `contradictory_assumptions` for work it did not finish.

- `--max-conflicts <n>` counts the conflicts of every solver the run uses together: sweeping, querying, the second solve for a certificate, the base case and the step. The same inputs and `n` give byte-identical output. Reading, lowering, simulation and proof checking cost no conflicts; a control query made while lowering does, including while a `--vcd` witness is replayed. A replay stopped that way keeps the verdict and reports the trace unwritten.
- `--timeout <seconds>` (a number, fractions allowed) covers all of the run up to its verdict, including reading, simulation and proof checking. How far a run gets in that time varies from run to run. A run that has its verdict in time goes on to write its files, for up to 5 seconds past the limit. A file not finished by then, such as a FIFO nobody reads, is reported with `written: false` (it may be missing or incomplete), and the command exits with 3.

The report's `limit` object says which limit was hit (`hit`: `conflicts` or `timeout`) and how far the run got:

| Command | Progress |
|---|---|
| `comb` | `limit.phase` (`read`, `build`, `sweep`, `solve`, `certificate`), `limit.endpoints`, `limit.decided` (endpoints proved equal or shown to differ) and `limit.differing`. In the `certificate` phase every endpoint is decided and the verdict is not yet certified. |
| `seq --depth` | `limit.phase`, `limit.depth` (the depth asked for) and `limit.equivalent_through`: the outputs agree in every cycle up to this one, or `null` when not even cycle 0 was settled. |
| `seq --induction` | `limit.phase` (`read`, `build`, `base`, `step`, `unproved`, `certificate`), with `k` the depth the proof had reached and `base_cycles` the cycles from reset in which the outputs agree. `unproved` is empty and `unproved_truncated` is `true`: the list was not worked out. |
| `sva` | Each assertion and cover not yet judged is `unknown` and has its own `limit`, whose `checked_through` is the last cycle searched for it (or `null`); the report's `limit` says the same for the run. Results found before the limit stand, so a violation still exits with 1. The library's variant for such a report is still `Checked`, with `limit` set. |

With `--hold` or `--ignore`, a stopped `comb` or `seq` report lists them under `constraints`, because its progress was made under them.

After a `--timeout`, a requested file is not written, a `--vcd` trace of a violation already found included.

In the library, each command's `Options` takes a `formal_lec::limit::Budget` of conflicts. Time limits are the program's.

With `--induction`, the command adds the requested `max_k` instead of `depth`, the assumptions, `checked` and `trace`, and `certificate`: the sizes of the base formula and refutation and of the step formula and refutation of every `proved` assertion whose result the report lists, in its order. A `proved` result names `k` and `base_cycles`, the cycles from reset its base case covered. An `unknown` result names the limit `k` reached, the `base_cycles` the base case covered for the assertion, and the diagnostics of an assertion that could not be bound or whose proof the checker rejected. The base case is the bounded check: a `violated` result is the witness of that check, and a contradiction of the assumptions reports `contradictory_assumptions` as there, with no proof from that cycle on.

The base searches up to `max_k` cycles plus the greatest known history required by an assertion or assumption. When distinct states are enabled and the known histories for an assertion and its assumptions are zero, its base includes the reset hold. A plan whose span is unavailable contributes no extra history. It can still constrain a trace or yield a violation. An assertion whose step is unavailable reports `unknown` with `k: 0` and the number of base cycles actually searched, unless a violation or contradiction decided it first. The optional `unsupported` field lists shared diagnostics for assumptions that prevent a step and covers that induction cannot search. These diagnostics give exit code 2 unless an assertion was violated.

```text
$ formal-lec sva --netlist hold_gate.v --lib gate_cells.lib --properties hold.sva --induction 16 --reset rst_n --reset-polarity active-low --drat proof.drat --dimacs proof.cnf
{"verdict":"checked","total":1,"violated":0,"unknown":0,"truncated":false,"results":[{"verdict":"proved","property":0,"label":"h","k":2,"base_cycles":3}],"max_k":16,"assumptions_total":0,"assumptions_truncated":false,"assumptions":[],"checked":{"netlist":"hold_gate.v","library":"gate_cells.lib","properties":"hold.sva","top":null},"certificate":[{"property":0,"base":{"variables":1,"clauses":2,"steps":1},"step":{"variables":37,"clauses":102,"steps":1}}],"files":{"drat":{"path":"proof.drat","written":true,"total":2,"parts":[{"part":"property-0.base","path":"proof.property-0.base.drat","written":true},{"part":"property-0.step","path":"proof.property-0.step.drat","written":true}]},"dimacs":{"path":"proof.cnf","written":true,"total":2,"parts":[{"part":"property-0.base","path":"proof.property-0.base.cnf","written":true},{"part":"property-0.step","path":"proof.property-0.step.cnf","written":true}]}}}
```

With `--induction`, a proof says nothing about whether the antecedent of an assertion can match, and the exit code is never 4: `--depth` reports a vacuous pass up to its depth.

### Files

A requested file is written only when the verdict gives it: `--drat` and `--dimacs` need `equivalent`, or a `proved` result for `sva --induction`, and `--vcd` needs `non_equivalent` for `seq`, or a `violated` result or a `reached` cover for `sva`. Otherwise nothing is written and a file of that name is left as it is; the verdict and its exit code stand, and the entry under `files` says `written: false` with the `reason`. When a file cannot be written, the JSON is printed with the reason and the exit code is 3.

The DRAT file is the refutation of the DIMACS formula, and an independent DRAT checker reads the two together. With `--induction` the certificate holds a formula and a refutation for the base case and one for the step, of the outputs and of each proved equality, so `--drat` and `--dimacs` write one file per refutation: the part is inserted before the extension of the path asked for, so `--drat proof.drat` writes `proof.base.drat`, `proof.step.drat`, `proof.equality-0.base.drat`, `proof.equality-0.step.drat`, and so on, where `equality-<i>` is the `i`-th equality of the report. The entry under `files` lists them as `parts`, each with its `part`, `path` and `written`; the list stops at the equalities the report lists and its `truncated` says so, while every file is written; its `total` counts every file, so the parts to check are `base`, `step` and the `equality-<i>` pairs for `i` below `(total - 2) / 2`, and any later file of the same name is left from an earlier run. When a file of `--drat` and one of `--dimacs` would be the same file, neither family is written, each entry says why and the exit code is 3. Each DIMACS file ends with the negation of what its DRAT file refutes, and its unit clauses are what the step assumes.

For `sva --induction`, the parts are `property-<i>.base` and `property-<i>.step` for each proved assertion, where `<i>` is the item index of the assertion in the property file, the `property` of its result, so `--drat proof.drat` writes `proof.property-0.base.drat`, `proof.property-0.step.drat` and so on. Every proved assertion has its two files, and the list under `files` stops at the proved assertions whose results the report lists, with its `truncated` set and `total` counting every file. The base formula assumes nothing: apart from the pin of the constant node, should the formula reach it, its one unit clause is the claim, which says that the assertion fails in some cycle of the base case on a trace that meets the assumptions through that cycle. The step formula's unit clauses are what the step assumes: no failure from the history of the assertion on, every assumption from its history on, and, where sound, distinct states; its last clause says that the assertion fails in the last cycle of the window.

In SVA induction mode the command checks the VCD destination together with every requested proof part, including parts omitted by the report limit. If two destinations name the same file, including through a hard link, the command exits with code 3 before writing any of them.

The VCD trace of `seq` holds every cycle from the first to the one that differs. When the printed witness was cut at `--max-cycles` before that cycle, the program checks the pair again with enough cycles to reach it and traces that witness: the printed witness stays cut, and its `truncated` says so. Raise `--max-cycles` to print the whole witness as well.

For `sva`, the VCD follows the first violated assertion in item order. The `trace` object gives its index, label, failing cycle and attempt start. The file shows each named net and register from cycle 0 through the failure. Replay binds that assertion and all assumptions to the netlist and sampling clock, then checks the sampled values with the trace evaluator. The selected attempt must fail at the reported cycle, with no earlier failure of the assertion and no assumption failure through that cycle. The checker retains the selected witness in full even when `--max-results` omits the assertion or the printed witness reaches its cycle or register limit.

With no violated assertion, the VCD follows the first `reached` cover in item order instead, under the same rules, and `trace` also has `"directive": "cover"`. The file runs from cycle 0 through the hit. Its replay checks that the named attempt holds on those cycles, that no attempt of the cover holds on a shorter prefix, and that no assumption fails through the hit. The library function is `formal_lec::sva::bounded::trace::cover_vcd`.

### Exit codes

| Code | Meaning |
|---|---|
| 0 | No difference: `equivalent`, or `bounded_equivalent` up to the depth; for `sva`, every assertion holds up to the depth and none is vacuous, whether or not any cover is reached, or every assertion is proved. |
| 1 | `non_equivalent`, or a `violated` assertion. |
| 2 | `unknown`, including a run stopped by a limit, an inconclusive induction check, or an assertion or cover that could not be bound or proved. Contradictory assumptions also give 2. |
| 3 | A usage error, a file that could not be read, or an output file that could not be written. |
| 4 | (`sva`) Every assertion holds up to the depth, and at least one is vacuous: its antecedent never matched within the depth, or every attempt of it was disabled. |

For `seq`, a bounded pass exits with 0, like a proof: the check found no difference up to the depth it was asked for, and the exit code does not say whether the verdict is a proof. The `verdict` in the JSON does; read it where the difference matters.

A property file that mixes outcomes exits with the first that applies of: 1, any assertion is violated; 2, anything could not be decided, which is an `unknown` result, a `contradictory_assumptions` result or report, or an `unknown` report; 4, an assertion is vacuous; 0. A vacuous assertion counts toward exit code 4 even when omitted from the printed lists. With `--induction` no result is vacuous, since a proof says nothing about the antecedent.

For a usage or read error, standard output holds a JSON object whose `error` is `usage` or `read`, with the `message`; for a property file outside the accepted subset, `line` is the line of the first statement the reader refuses; for a usage error, the usage follows on standard error. `--help`, `-h` and `help` print the usage and exit with 0. Two runs on the same inputs, without `--timeout`, give byte-identical standard output and output files: neither names the time, the host or the run.

See the [workspace README](../README.md) for the architecture and plan.
