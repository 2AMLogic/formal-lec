# Work Plan

Backlog snapshot from current GitHub label state, maintained by the Guide role.

The body below is a snapshot of GitHub label state as of the last merged docs-maintenance PR — it may lag live labels until the next one merges. The `_Generated:` stamp at the top of the generated region dates the snapshot; `git log -1 -- WORK_PLAN.md` finds the merge that wrote it.

<!-- Maintained automatically by the Guide triage agent. Manual edits are fine but may be overwritten. -->

<!-- guide:plan-body:start -->
_Generated: 2026-12-19T23:28:37Z (snapshot; compare against live labels)_
## Operator Attention: Merge-Risk-Hold Pileup

Judge-approved PRs under a hold (`loom:blocked` or `loom:operator`) — a human merge decision, or the prerequisite shown, is missing.

- **#15**: feat: add differential LEC benchmark harness with Yosys oracle *(held: champion critical-file hold)*

## Very Important

`loom:very-important` (one counts per workspace); every stage takes these first.

- **#4**: Add structural And-Inverter Graph (AIG) with hashing, folding and simulation classes

## Important

`loom:important`; taken before unlabelled work.

- **#5**: Add clean-room CDCL SAT solver with incremental assumptions and DIMACS I/O

## Ready

Human-approved issues (`loom:issue`) ready for implementation — excluding held (`loom:blocked`/`loom:operator`/`loom:frozen`), `loom:building`, and issues with an open linked PR (native admission `OPEN_PR`; listed under Issues with Open PRs).

- **#4**: Add structural And-Inverter Graph (AIG) with hashing, folding and simulation classes
- **#5**: Add clean-room CDCL SAT solver with incremental assumptions and DIMACS I/O
- **#9**: Parse structural Verilog into bit-resolved netlists

## Issues with Open PRs (Not Dispatchable)

`loom:issue` issues an open linked PR already holds — native admission would refuse them (`OPEN_PR`); listed with the PR and its stage, not counted above.

_None._

## In Progress

Issues currently being built (`loom:building`).

- **#8**: Add the differential LEC benchmark harness and optional Yosys oracle
- **#10**: Parse Liberty pin functions and sequential cell models

## PRs Awaiting Review

PRs waiting on Judge (`loom:review-requested`).

_None._

## Approved (Awaiting Merge)

PRs that passed review (`loom:pr`); unmarked PRs are queued for Champion auto-merge, PRs marked `*(held …)*` are not (the hold decides).

- **#15**: feat: add differential LEC benchmark harness with Yosys oracle — closes #8 *(held: champion critical-file hold)*

## Proposed

Issues carrying `loom:curated`.

- **#4**: Add structural And-Inverter Graph (AIG) with hashing, folding and simulation classes *(curated)*
- **#5**: Add clean-room CDCL SAT solver with incremental assumptions and DIMACS I/O *(curated)*
- **#8**: Add the differential LEC benchmark harness and optional Yosys oracle *(curated)*
- **#9**: Parse structural Verilog into bit-resolved netlists *(curated)*
- **#10**: Parse Liberty pin functions and sequential cell models *(curated)*

## Proposed (Architect / Hermit)

_None._

## Epics

_None._

## Backlog Balance

| Bucket | Count |
|------|-------|
| Operator merge-risk holds | 1 |
| Very important | 1 |
| Important | 1 |
| Ready (`loom:issue`, net of holds/building/open-linked-PRs) | 3 |
| In Progress (`loom:building`) | 2 |
| Held, no other bucket | 6 |
| PRs awaiting review | 0 |
| Approved PRs awaiting merge | 1 |
| Curated | 5 |
| Architect / Hermit proposals | 0 |
| Active epics | 0 |
<!-- guide:plan-body:end -->
