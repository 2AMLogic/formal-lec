# Work Plan

Backlog snapshot from current GitHub label state, maintained by the Guide role.

The body below is a snapshot of GitHub label state as of the last merged docs-maintenance PR — it may lag live labels until the next one merges. The `_Generated:` stamp at the top of the generated region dates the snapshot; `git log -1 -- WORK_PLAN.md` finds the merge that wrote it.

<!-- Maintained automatically by the Guide triage agent. Manual edits are fine but may be overwritten. -->

<!-- guide:plan-body:start -->
_Generated: 2026-12-22T10:52:32Z (snapshot; compare against live labels)_
## Operator Attention: Merge-Risk-Hold Pileup

Judge-approved PRs under a hold (`loom:blocked` or `loom:operator`) — a human merge decision, or the prerequisite shown, is missing.

- **#31**: docs: write the roadmap *(held: champion merge-risk hold)*
- **#35**: feat: add SAT solver and DRAT checker oracles to the LEC harness *(held: champion critical-file hold)*

## Very Important

`loom:very-important` (one counts per workspace); every stage takes these first.

- **#9**: Parse structural Verilog into bit-resolved netlists

## Important

`loom:important`; taken before unlabelled work.

- **#11**: Compare mapped netlists with SAT miters and report replayable JSON witnesses *(held)*

## Ready

Human-approved issues (`loom:issue`) ready for implementation — excluding held (`loom:blocked`/`loom:operator`/`loom:frozen`), `loom:building`, and issues with an open linked PR (native admission `OPEN_PR`; listed under Issues with Open PRs).

- **#9**: Parse structural Verilog into bit-resolved netlists

## Issues with Open PRs (Not Dispatchable)

`loom:issue` issues an open linked PR already holds — native admission would refuse them (`OPEN_PR`); listed with the PR and its stage, not counted above.

_None._

## In Progress

Issues currently being built (`loom:building`).

- **#34**: Check the SAT solver and its DRAT proofs against external programs

## PRs Awaiting Review

PRs waiting on Judge (`loom:review-requested`).

_None._

## Approved (Awaiting Merge)

PRs that passed review (`loom:pr`); unmarked PRs are queued for Champion auto-merge, PRs marked `*(held …)*` are not (the hold decides).

- **#31**: docs: write the roadmap — closes #3 *(held: champion merge-risk hold)*
- **#35**: feat: add SAT solver and DRAT checker oracles to the LEC harness — closes #34 *(held: champion critical-file hold)*

## Proposed

Issues carrying `loom:curated`.

- **#9**: Parse structural Verilog into bit-resolved netlists *(curated)*
- **#34**: Check the SAT solver and its DRAT proofs against external programs *(curated)*

## Proposed (Architect / Hermit)

- **#36**: Share Yosys and ABC phase diagnostics in the oracle runner *(hermit)*

## Epics

_None._

## Backlog Balance

| Bucket | Count |
|------|-------|
| Operator merge-risk holds | 2 |
| Very important | 1 |
| Important | 1 |
| Ready (`loom:issue`, net of holds/building/open-linked-PRs) | 1 |
| In Progress (`loom:building`) | 1 |
| Held, no other bucket | 3 |
| PRs awaiting review | 0 |
| Approved PRs awaiting merge | 2 |
| Curated | 2 |
| Architect / Hermit proposals | 1 |
| Active epics | 0 |
<!-- guide:plan-body:end -->
