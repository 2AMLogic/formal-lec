# Work Log

Chronological record of completed work in this repository, maintained by the Guide role.

Entries are grouped by date, newest first. Each entry references the merged PR or closed issue.

<!-- Maintained automatically by the Guide triage agent. Manual edits are fine but may be overwritten. -->

## Archives

## Entries

### 2027-01-01

- **PR #212**: Support nested implication and followed-by in SVA properties
- **Issue #210** (closed): Support nested implication and followed-by operators (|->, |=>, #-#, #=#) in SVA properties

### 2026-12-31

- **PR #207**: test(sva): share the trace-evaluator helpers between the composed and temporal suites
- **PR #208**: refactor(seq): reuse lec::black_box_values for sequential counterexamples
- **PR #206**: test: share inline JSON field removal across CLI and bounded SVA tests
- **PR #203**: fix(site): stop sending raw JSON alongside parsed workbench results
- **PR #204**: refactor(harness): reuse AbcOracle::compare for mapped BLIF networks
- **PR #205**: test: share bounded-check helpers between the open-range and group-repetition SVA suites
- **PR #201**: feat(verilog): read attribute instances in structural netlists
- **Issue #185** (closed): Share the trace-evaluator helpers between the composed and temporal SVA suites
- **Issue #191** (closed): Reuse lec::black_box_values for sequential counterexamples
- **Issue #184** (closed): Share inline JSON field removal across CLI and bounded SVA tests
- **Issue #196** (closed): Stop sending raw JSON alongside parsed workbench results
- **Issue #189** (closed): Reuse AbcOracle::compare for mapped BLIF networks
- **Issue #199** (closed): Share the bounded-check test helpers between the open-range and group-repetition SVA suites
- **Issue #200** (closed): Read Verilog attribute instances (* ... *) in the structural netlist reader

### 2026-12-30

- **PR #127**: Bump Repo Skills 0.29.29 -> 0.31.19

### 2026-12-29

- **PR #197**: feat: elaborate bound checker modules in SVA hierarchies
- **PR #195**: sva: consecutive repetition of parenthesized and named sequences (#193)
- **PR #192**: sva: module-inline declarations, default clocking and default disable iff
- **PR #188**: seq: finish on the full SKY130 probe block by sweeping the unrollings
- **PR #187**: Accept open-ended delays and repetitions in the SVA checker (#182)
- **PR #186**: Support single-clock latches in sequential equivalence checks
- **PR #183**: Read statetable clock gating cells in Liberty
- **PR #165**: feat(sva): read inline concurrent assertions from Verilog modules
- **PR #178**: Share the simulator bit digit helper across VCD trace tests
- **PR #177**: Share the clock-gate fixtures between the two oracle suites
- **PR #176**: Follow assign aliases in register matching and support black-box cut-points in lec and seq
- **PR #175**: feat(sva): containment, first_match and conditional properties
- **PR #170**: Accept replications, expression concatenation items and ?: in continuous assigns
- **PR #171**: Support SVA sequence and property composition (and, or, intersect, not)
- **PR #163**: feat(sva): accept zero-lower-bound, goto and non-consecutive repetitions
- **PR #156**: Add --max-conflicts and --timeout so long runs return a bounded unknown
- **Issue #194** (closed): Support SystemVerilog bind directives to attach SVA checker modules to netlist modules and instances
- **Issue #193** (closed): Support consecutive repetition on parenthesized sequences in SVA ((seq)[*m:n] and open bounds)
- **Issue #190** (closed): Support module-inline sequence/property declarations, default clocking, and default disable iff in formal_lec::sva::inline
- **Issue #181** (closed): Make the sequential checker finish on the full SKY130 probe block
- **Issue #182** (closed): Accept open-ended delays and repetitions (##[m:$], [*m:$]) in the SVA checker
- **Issue #180** (closed): Support latches as state elements in the sequential checker
- **Issue #179** (closed): Read SKY130 integrated clock gating cells: statetable and state_function in Liberty
- **Issue #161** (closed): Read inline concurrent SVA assertions, assumptions and covers from Verilog/SystemVerilog modules
- **Issue #172** (closed): Share the simulator bit digit helper across VCD trace tests
- **Issue #167** (closed): Share the clock-gate fixtures and helpers between the two clock-gate oracle suites
- **Issue #174** (closed): Follow continuous-assign aliases in register key-point matching and support black-box macro cut-points in formal_lec::lec and formal_lec::seq
- **Issue #173** (closed): Support SVA sequence containment (throughout, within, first_match) and conditional properties (if-else, implies, iff) with Yosys oracle checks
- **Issue #169** (closed): Accept replications, expression items in concatenations, ~^, and conditional ?: in continuous assign statements of formal_lec::frontend::verilog
- **Issue #168** (closed): Support SVA sequence and property composition operators (and, or, intersect, not) with parenthesized sequences and Yosys oracle checks
- **Issue #159** (closed): Accept zero-lower-bound, goto and non-consecutive SVA repetitions ([*0:n], [->m:n], [=m:n])
- **Issue #153** (closed): Add solver limits so long runs return a bounded `unknown` in JSON
- **PR #162**: feat(sva): relational operators and unsigned width extension
- **PR #164**: fix(lec): make comb finish on the full SKY130 probe block
- **Issue #160** (closed): Support IEEE 1800 unsigned width extension and relational comparisons (<, <=, >, >=) in SVA expressions
- **Issue #152** (closed): Make `comb` finish on the full SKY130 probe block

### 2026-12-28

- **PR #158**: feat(sva): accept named sequences and named properties
- **PR #157**: feat(lec): match registers by the net they drive when instance names differ
- **PR #151**: test(harness): add an opt-in SKY130 HD probe judged by Yosys
- **PR #150**: Add the state-distinctness constraints of k-induction only when needed
- **PR #149**: test: check the clock-gated pairs proved by induction with Yosys
- **PR #138**: feat: prove retimed netlists by an equality of a register with a net
- **PR #147**: feat(verilog): read concatenations on both sides of a continuous assignment
- **PR #148**: feat(sva): accept cover property in the SVA checker
- **PR #141**: Hold named inputs at a constant and ignore ports in a comparison
- **PR #140**: feat(sva): accept consecutive repetition with constant bounds
- **PR #139**: feat(sva): accept $stable, $changed, $onehot, $onehot0 and $countones
- **PR #137**: test: check the clock-gated fixture pairs with Yosys over an explicit clock
- **PR #131**: refactor: build the workbench RUP certificate with lec::certify
- **PR #126**: feat: flatten modules of the design in the combinational and sequential checkers
- **PR #128**: refactor: share the netlist pair fixture in sequential and induction tests
- **PR #129**: refactor: share VCD scope and sample writing across traces
- **PR #123**: Accept flip-flops clocked through a gated clock in the sequential checker
- **Issue #155** (closed): Accept named sequences and named properties in the SVA checker
- **Issue #154** (closed): Match registers by the net they drive when instance names differ
- **Issue #142** (closed): Check a real SKY130 HD block with an opt-in probe and compare the verdict with Yosys
- **Issue #145** (closed): Add the state-distinctness constraints of k-induction only when they are needed
- **Issue #144** (closed): Check clock-gated pairs proved by induction against an external oracle
- **Issue #132** (closed): Prove retimed designs by k-induction: use equalities between internal nets, not only registers
- **Issue #143** (closed): Read concatenations on both sides of a continuous assignment
- **Issue #146** (closed): Accept cover property in the SVA checker
- **Issue #136** (closed): Hold named inputs at a constant during a comparison (for scan and test pins)
- **Issue #134** (closed): Accept consecutive repetition ([*n] and [*m:n]) in SVA sequences
- **Issue #135** (closed): Accept $stable, $changed, $onehot, $onehot0 and $countones in SVA expressions
- **Issue #133** (closed): Check the clock-gated fixture pairs against Yosys with an explicit clock model
- **Issue #130** (closed): Build the workbench RUP certificate with lec::certify instead of a second miter proof
- **Issue #119** (closed): Flatten modules of the design in the combinational and sequential checkers
- **Issue #124** (closed): Share the two-netlist test fixture between the sequential and induction suites
- **Issue #125** (closed): Share VCD variable declarations and sample writing between sequential and SVA traces
- **Issue #121** (closed): Accept flip-flops clocked through a gated clock in the sequential checker

### 2026-12-27

- **PR #117**: feat: add the sva command and a VCD trace of a violated assertion
- **Issue #114** (closed): Add an `sva` command that checks properties from the command line
- **PR #116**: feat: offer k-induction from the command line
- **PR #112**: refactor: share diagnostic ordering and truncation across checker reports
- **PR #111**: test: share the Yosys stand-in log formatters between the two equivalence suites
- **PR #108**: feat: accept disable iff and constant delay ranges in the SVA checker
- **PR #107**: feat: add the formal-lec command-line program
- **Issue #115** (closed): Offer k-induction from the command line for sequential equivalence
- **Issue #110** (closed): Share diagnostic ordering and truncation across checker reports
- **Issue #109** (closed): Share Yosys stand-in log formatters across the two equivalence suites
- **Issue #105** (closed): Accept `disable iff` and constant delay ranges in the SVA checker
- **Issue #106** (closed): Add a command-line program that compares two netlists and prints a JSON verdict

### 2026-12-26

- **PR #104**: test: share the bounded Yosys runner with safety and SVA
- **PR #102**: test: share one Yosys runner between the sequence and induction suites
- **Issue #103** (closed): Reuse the Yosys runner in the safety and SVA oracle suites
- **Issue #101** (closed): Share the Yosys subprocess runner for sequence and induction tests
- **PR #99**: fix: create live Yosys scratch directories exclusively
- **PR #97**: feat: compile SVA properties onto the bounded check of one netlist
- **PR #96**: Write a sequential counterexample as a VCD trace of both netlists
- **Issue #98** (closed): Share scratch-directory ownership across live Yosys tests
- **Issue #83** (closed): Compile the SVA property subset onto the bounded check of one netlist
- **Issue #84** (closed): Write a sequential counterexample as a VCD trace of both netlists

### 2026-12-25

- **PR #95**: Prove sequential equivalence by k-induction
- **PR #94**: fix: verify workbench proofs against the unswept miter at every size
- **Issue #62** (closed): Prove sequential equivalence by k-induction
- **Issue #63** (closed): Remove the workbench's swept-graph proof path, which reports VERIFIED for an unchecked proof
- **PR #92**: Check named nets of one netlist in every cycle up to a bound
- **PR #91**: Read a bounded SVA property subset and evaluate it on a finite trace
- **PR #90**: Share the adder test circuits between the Tseitin and sweep unit tests
- **Issue #82** (closed): Check that named nets of one netlist hold in every cycle up to a bound
- **Issue #81** (closed): Read a bounded SVA property subset and evaluate it on a finite trace
- **Issue #88** (closed): Share the adder test circuits between the Tseitin and sweep unit tests
- **PR #87**: Remove the unused AIG fanout index and Aig::fanouts
- **PR #86**: Build the workbench DRAT preview with Proof::write_drat instead of a second formatter
- **Issue #67** (closed): Remove the unused AIG fanout index and Aig::fanouts
- **Issue #79** (closed): Build the workbench DRAT preview with Proof::write_drat instead of a second formatter

### 2026-12-24

- **PR #77**: Define literal and constant once for lec and seq
- **PR #75**: Define OR and XOR once on Aig
- **Issue #76** (closed): Define the literal and sized-constant helpers once for lec and seq
- **Issue #73** (closed): Define OR and XOR once on Aig instead of copying them per module
- **PR #72**: Remove the unused revised_liberty and top_module options from the workbench request
- **PR #71**: Remove the unused per-fixture report module from the harness
- **PR #69**: Return a checked DRAT certificate with an Equivalent verdict
- **PR #65**: feat: unroll two netlists from reset for a sequential difference
- **PR #66**: Check formal_lec::lec against Yosys and ABC on mapped netlists and seeded faults
- **Issue #68** (closed): Remove the unused revised_liberty and top_module options from the workbench request
- **Issue #70** (closed): Remove the unused per-fixture report module from the harness
- **Issue #60** (closed): Return a checked DRAT certificate with every Equivalent verdict
- **Issue #61** (closed): Unroll two designs from reset and search for a sequential difference
- **Issue #59** (closed): Check formal_lec::lec against Yosys and ABC on mapped netlists and seeded faults

### 2026-12-23

- **PR #31**: docs: write the roadmap
- **Issue #3** (closed): Add combinational LEC miter builder for structural Verilog and Liberty cell Boolean functions with JSON counterexamples

### 2026-12-22

- **PR #57**: feat: sweep the miter with SAT-proved merges before endpoint queries
- **PR #56**: docs: list the checker in the manifest and SAT sweeping as planned
- **Issue #12** (closed): Add SAT-proved AIG sweeping to the combinational checker
- **Issue #54** (closed): Document the available combinational checker in package metadata and SAT sweeping in crate docs
- **PR #47**: feat: check mapped netlists with a SAT miter and JSON witnesses
- **PR #53**: docs: list implemented building blocks in crate README and Rustdoc
- **Issue #51** (closed): lec: clocked_on_also and x_function are skipped, and the checker still says equivalent
- **Issue #11** (closed): Compare mapped netlists with SAT miters and report replayable JSON witnesses
- **Issue #50** (closed): Align the package README and crate-level Rustdoc with implemented capabilities
- **PR #49**: docs: describe the implemented building blocks in the crate manifest
- **PR #46**: test: share one stub executable fixture across the oracle suites
- **PR #42**: feat: parse structural Verilog into bit-resolved netlists
- **Issue #48** (closed): Crate description still says "no functionality yet"
- **Issue #43** (closed): Share executable stub setup across the three oracle test suites
- **Issue #45** (closed): Return a parser diagnostic when structural Verilog nesting exceeds the supported depth
- **Issue #9** (closed): Parse structural Verilog into bit-resolved netlists
- **PR #41**: fix: build the Yosys witness miter with miter -equiv
- **PR #35**: feat: add SAT solver and DRAT checker oracles to the LEC harness
- **Issue #40** (closed): Yosys oracle cannot produce a counterexample with Yosys 0.71: `equiv_miter -trigger` aborts
- **Issue #34** (closed): Check the SAT solver and its DRAT proofs against external programs
- **PR #38**: refactor: share phase diagnostics between the Yosys and ABC oracles
- **Issue #36** (closed): Share Yosys and ABC phase diagnostics in the oracle runner
- **PR #30**: Bump Repo Skills 0.29.27 -> 0.29.29

### 2026-12-21

- **PR #32**: feat: add Tseitin AIG encoding and RUP-checked DRAT proofs
- **Issue #2** (closed): Implement structural And-Inverter Graph (AIG) with hashing/sweeping and clean-room CDCL SAT solver with DRAT proofs
- **Issue #6** (closed): Add Tseitin AIG encoder, DRAT proof emission and independent RUP checker

### 2026-12-20

- **PR #29**: refactor: share executable discovery between the oracles
- **Issue #27** (closed): Share executable discovery between the ABC and Yosys oracles
- **PR #26**: feat: add an optional ABC cec oracle to the LEC harness
- **Issue #1** (closed): Add an optional ABC cec oracle to the differential LEC harness
- **PR #15**: feat: add differential LEC benchmark harness with Yosys oracle
- **PR #23**: feat: add structurally hashed AIGs and seeded simulation
- **PR #21**: feat: read a blank between Liberty function operands as AND
- **PR #19**: feat: read Liberty cell functions and sequential state models
- **Issue #8** (closed): Add the differential LEC benchmark harness and optional Yosys oracle
- **Issue #4** (closed): Add structural And-Inverter Graph (AIG) with hashing, folding and simulation classes
- **Issue #20** (closed): Liberty function expressions: read a blank space between operands as AND
- **Issue #10** (closed): Parse Liberty pin functions and sequential cell models
- **PR #17**: feat: add incremental CDCL SAT solving and DIMACS I/O
- **Issue #5** (closed): Add clean-room CDCL SAT solver with incremental assumptions and DIMACS I/O

### 2026-12-19

- **PR #13**: feat: add cargo-deny, copyleft notice scan and spec-route PR check
- **Issue #7** (closed): Enforce the clean-room licence gate in CI
