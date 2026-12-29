# Work Plan

Backlog snapshot from current GitHub label state, maintained by the Guide role.

The body below is a snapshot of GitHub label state as of the last merged docs-maintenance PR — it may lag live labels until the next one merges. The `_Generated:` stamp at the top of the generated region dates the snapshot; `git log -1 -- WORK_PLAN.md` finds the merge that wrote it.

<!-- Maintained automatically by the Guide triage agent. Manual edits are fine but may be overwritten. -->

<!-- guide:plan-body:start -->
_Generated: 2026-12-29T00:59:06Z (snapshot; compare against live labels)_
## Operator Attention: Merge-Risk-Hold Pileup

Judge-approved PRs under a hold (`loom:blocked` or `loom:operator`) — a human merge decision, or the prerequisite shown, is missing.

_None._

## Very Important

`loom:very-important` (one counts per workspace); every stage takes these first.

_None._

## Important

`loom:important`; taken before unlabelled work.

- **#153**: Add solver limits so long runs return a bounded `unknown` in JSON

## Ready

Human-approved issues (`loom:issue`) ready for implementation — excluding held (`loom:blocked`/`loom:operator`/`loom:frozen`), `loom:building`, and issues with an open linked PR (native admission `OPEN_PR`; listed under Issues with Open PRs).

_None._

## Issues with Open PRs (Not Dispatchable)

`loom:issue` issues an open linked PR already holds — native admission would refuse them (`OPEN_PR`); listed with the PR and its stage, not counted above.

_None._

## In Progress

Issues currently being built (`loom:building`).

- **#78**: Run the Yosys, ABC, SAT and DRAT oracle tests in CI
- **#120**: Prove a SystemVerilog assertion for every cycle by k-induction, with a checked certificate
- **#153**: Add solver limits so long runs return a bounded `unknown` in JSON
- **#159**: Accept zero-lower-bound, goto and non-consecutive SVA repetitions ([*0:n], [->m:n], [=m:n])
- **#161**: Read inline concurrent SVA assertions, assumptions and covers from Verilog/SystemVerilog modules

## PRs Awaiting Review

PRs waiting on Judge (`loom:review-requested`).

- **#156**: Add --max-conflicts and --timeout so long runs return a bounded unknown
- **#163**: feat(sva): accept zero-lower-bound, goto and non-consecutive repetitions
- **#165**: feat(sva): read inline concurrent assertions from Verilog modules

## Approved (Awaiting Merge)

PRs that passed review (`loom:pr`); unmarked PRs are queued for Champion auto-merge, PRs marked `*(held …)*` are not (the hold decides), and PRs marked `*(draft: not queued)*` are drafts the Champion queue skips.

_None._

## Proposed

Issues carrying `loom:curated`.

- **#78**: Run the Yosys, ABC, SAT and DRAT oracle tests in CI *(curated)*
- **#120**: Prove a SystemVerilog assertion for every cycle by k-induction, with a checked certificate *(curated)*
- **#153**: Add solver limits so long runs return a bounded `unknown` in JSON *(curated)*
- **#159**: Accept zero-lower-bound, goto and non-consecutive SVA repetitions ([*0:n], [->m:n], [=m:n]) *(curated)*
- **#161**: Read inline concurrent SVA assertions, assumptions and covers from Verilog/SystemVerilog modules *(curated)*

## Proposed (Architect / Hermit)

_None._

## Epics

_None._

## Backlog Balance

| Bucket | Count |
|------|-------|
| Operator merge-risk holds | 0 |
| Very important | 0 |
| Important | 1 |
| Ready (`loom:issue`, net of holds/building/open-linked-PRs) | 0 |
| In Progress (`loom:building`) | 5 |
| Held, no other bucket | 1 |
| PRs awaiting review | 3 |
| Approved PRs awaiting merge | 0 |
| Curated | 5 |
| Architect / Hermit proposals | 0 |
| Active epics | 0 |
<!-- guide:plan-body:end -->
