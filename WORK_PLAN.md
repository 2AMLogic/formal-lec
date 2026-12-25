# Work Plan

Backlog snapshot from current GitHub label state, maintained by the Guide role.

The body below is a snapshot of GitHub label state as of the last merged docs-maintenance PR — it may lag live labels until the next one merges. The `_Generated:` stamp at the top of the generated region dates the snapshot; `git log -1 -- WORK_PLAN.md` finds the merge that wrote it.

<!-- Maintained automatically by the Guide triage agent. Manual edits are fine but may be overwritten. -->

<!-- guide:plan-body:start -->
_Generated: 2026-12-25T06:01:00Z (snapshot; compare against live labels)_
## Operator Attention: Merge-Risk-Hold Pileup

Judge-approved PRs under a hold (`loom:blocked` or `loom:operator`) — a human merge decision, or the prerequisite shown, is missing.

_None._

## Very Important

`loom:very-important` (one counts per workspace); every stage takes these first.

- **#62**: Prove sequential equivalence by k-induction

## Important

`loom:important`; taken before unlabelled work.

- **#63**: Remove the workbench's swept-graph proof path, which reports VERIFIED for an unchecked proof
- **#81**: Read a bounded SVA property subset and evaluate it on a finite trace
- **#84**: Write a sequential counterexample as a VCD trace of both netlists

## Ready

Human-approved issues (`loom:issue`) ready for implementation — excluding held (`loom:blocked`/`loom:operator`/`loom:frozen`), `loom:building`, and issues with an open linked PR (native admission `OPEN_PR`; listed under Issues with Open PRs).

- **#62**: Prove sequential equivalence by k-induction
- **#63**: Remove the workbench's swept-graph proof path, which reports VERIFIED for an unchecked proof
- **#81**: Read a bounded SVA property subset and evaluate it on a finite trace
- **#82**: Check that named nets of one netlist hold in every cycle up to a bound
- **#84**: Write a sequential counterexample as a VCD trace of both netlists

## Issues with Open PRs (Not Dispatchable)

`loom:issue` issues an open linked PR already holds — native admission would refuse them (`OPEN_PR`); listed with the PR and its stage, not counted above.

_None._

## In Progress

Issues currently being built (`loom:building`).

- **#78**: Run the Yosys, ABC, SAT and DRAT oracle tests in CI

## PRs Awaiting Review

PRs waiting on Judge (`loom:review-requested`).

_None._

## Approved (Awaiting Merge)

PRs that passed review (`loom:pr`); unmarked PRs are queued for Champion auto-merge, PRs marked `*(held …)*` are not (the hold decides).

_None._

## Proposed

Issues carrying `loom:curated`.

- **#62**: Prove sequential equivalence by k-induction *(curated)*
- **#78**: Run the Yosys, ABC, SAT and DRAT oracle tests in CI *(curated)*
- **#81**: Read a bounded SVA property subset and evaluate it on a finite trace *(curated)*
- **#82**: Check that named nets of one netlist hold in every cycle up to a bound *(curated)*
- **#83**: Compile the SVA property subset onto the bounded check of one netlist *(curated)* *(held)*
- **#84**: Write a sequential counterexample as a VCD trace of both netlists *(curated)*

## Proposed (Architect / Hermit)

- **#88**: Share the adder test circuits between the Tseitin and sweep unit tests *(hermit)*

## Epics

_None._

## Backlog Balance

| Bucket | Count |
|------|-------|
| Operator merge-risk holds | 0 |
| Very important | 1 |
| Important | 3 |
| Ready (`loom:issue`, net of holds/building/open-linked-PRs) | 5 |
| In Progress (`loom:building`) | 1 |
| Held, no other bucket | 1 |
| PRs awaiting review | 0 |
| Approved PRs awaiting merge | 0 |
| Curated | 6 |
| Architect / Hermit proposals | 1 |
| Active epics | 0 |
<!-- guide:plan-body:end -->
