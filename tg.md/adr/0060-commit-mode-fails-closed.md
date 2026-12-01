---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Commit-mode External predicates fail closed, with fuel counted per obligation

A commit-mode checking predicate that runs out of fuel rejects the commit. Fuel is counted per obligation, never by wall clock, so the outcome is replayable.

## Context and Problem Statement

A refinement predicate `External(rule_id, commit(budget))` runs a checking predicate (a user typing rule) on lean-elpi while a commit waits, and may not finish within its budget.

The predicate is outside the decidable fragment, and the outcome of the out-of-budget case decides whether a commit can depend on machine speed or on the order in which checks run.

lean-elpi meters work in fuel steps with resumable slices (`tg.md/constraints.md`), and the store's violation set is the differential oracle ([ADR 0033](0033-violation-model-and-post-delta-view.md)), so the outcome must be a function of the data.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="reject" outcome="chosen">

Fuel exhaustion rejects the commit with an `external-budget` violation, and a deterministic reasoning error with `external-error` (infrastructure faults abort the commit instead, per [ADR 0084](0084-check-errors-deterministic-vs-infrastructure.md)). Each obligation gets its own budget, taken from its refinement, so the outcome does not depend on the other obligations, their order or parallelism. No wall-clock timeout decides an outcome. A checking predicate that may need more fuel is declared `offline`, which is the accept-now, judge-later choice.

</option>

<option id="accept-and-flag" outcome="rejected">

Accept the commit and queue the obligation for the offline checker. The same refinement would then sometimes guard writes and sometimes not, depending on how close the data comes to the budget, and a client could not tell from the refinement which it gets. Mode `offline` already offers this behaviour explicitly.

</option>

<option id="configurable" outcome="rejected">

A per-store setting choosing between the two. The same history would give different stores under different settings, which breaks replay and the differential oracle, and adds a setting every reader of a refinement must look up.

</option>

<option id="shared-commit-budget" outcome="rejected">

One fuel budget for the whole commit, shared by its obligations. The outcome would depend on the order in which obligations run, which the Rust checker would have to copy from Lean, and parallel judging would be impossible.

</option>

## Decision Outcome

Chosen option: "reject". The budget of a commit-mode refinement is at most 10,000,000 steps, a fixed constant of the spec, which bounds the work of one obligation.

A commit's work is bounded by the aggregate cap of 50,000,000 steps over its commit-mode obligations, and commit-path checks run on a reserved Lean worker, so offline solves cannot make a commit wait ([ADR 0088](0088-lean-pool-ownership-and-priority.md)). Store configuration never changes a commit-mode outcome.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A commit-mode refinement is a guarantee: every graph reachable through `metastrudel-tx` satisfies every live commit-mode obligation, because a commit also re-judges the obligations whose judging view it changes ([ADR 0083](0083-commit-mode-guarantee-covers-changed-frames.md)). Outcomes are replayable and testable against `metastrudel-ref`.

</consequence>

<consequence kind="bad">

A checking predicate close to its budget rejects writes when the data grows. Its author must raise the budget or move the refinement to `offline`.

</consequence>

<consequence kind="risk">

Fuel counts are a property of the lean-elpi version. An upgrade that changes step counts can turn an accepted history into one that a replay rejects. Verdicts record the engine version, and a lean-elpi upgrade is a reviewed change.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0071](0071-of-is-fail-closed-after-m6.md): the typing predicate `of` does not see commit-mode guarantees. Amended by [ADR 0083](0083-commit-mode-guarantee-covers-changed-frames.md): the guarantee is a store invariant. Amended by [ADR 0084](0084-check-errors-deterministic-vs-infrastructure.md): only deterministic errors become `external-error`. Amended by [ADR 0088](0088-lean-pool-ownership-and-priority.md): the aggregate cap per commit and the reserved commit-path worker; the earlier sentence "so a schema cannot make every commit wait indefinitely" was wrong without them.

- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: primary, note: "fuel slices are the only budget lean-elpi offers"}
- motivated_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {weight: secondary, note: "the violation set is the differential oracle"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: secondary, note: "anything stronger than the decidable fragment is opt-in with a budget"}
