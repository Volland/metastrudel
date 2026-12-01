---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Only deterministic reasoning errors are check outcomes; infrastructure faults abort

A checking predicate's deterministic errors become outcome `error`. Storage, host, runtime and deployment faults abort the commit, or leave the obligation pending.

## Context and Problem Statement

M6 mapped every reasoning error to the outcome `error`. That mixes errors that are a function of the data and the predicate with faults of the machine.

The first kind are `unknown-predicate` and `arity`; the second are a storage read failing, a host predicate panicking, the Lean runtime and a missing compiled object.

At commit, a fault became a violation that a replay cannot reproduce, which breaks the differential oracle of [ADR 0033](0033-violation-model-and-post-delta-view.md). Offline, an `error` Verdict for a transient fault stayed current for ever, since currency depends only on the judging view.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="split-errors" outcome="chosen">

Only `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound` and `engine` map to the outcome `error`. The reasoning errors `host` and `runtime`, M4's solve outcome `failed(StoreError)` with no answer (how M4 reports a store fault), a `cancelled` or `truncated` solve with no answer, and a missing compiled object are infrastructure faults. In commit mode the composed Checker returns an error and the commit fails with it, with no violation set, writing nothing. Offline, no Verdict is recorded and the obligation stays pending.

</option>

<option id="all-errors-are-outcomes" outcome="rejected">

Keep every error as outcome `error`. Simple, but violations and Verdicts would depend on the machine, and a transient fault would leave a current `error` Verdict until the data changed.

</option>

<option id="retry-then-error" outcome="rejected">

Retry an infrastructure fault a fixed number of times, then record `error`. The recorded outcome would still depend on the machine, only less often.

</option>

## Decision Outcome

Chosen option: "split-errors", because every violation and Verdict must be replayable.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every violation and Verdict is a function of the data, the checking predicate and its budget, so replay and the differential oracle stay exact.

</consequence>

<consequence kind="bad">

A store whose engine package lacks the compiled Lean objects, or whose disk keeps failing, cannot commit anything that raises a commit-mode obligation, and its offline obligations stay pending with no record of why beyond the logs.

</consequence>

<consequence kind="risk">

`engine` is treated as deterministic. If a lean-elpi engine error turns out to depend on the machine, it must move to the infrastructure list in a later amendment.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {since: "2026-12-01", note: "a Checker may fail a commit with an infrastructure error"}
- amends:: [[tg.md/adr/0060-commit-mode-fails-closed]] {since: "2026-12-01", note: "only deterministic errors become external-error"}
- amends:: [[tg.md/adr/0061-offline-verdicts-are-data]] {since: "2026-12-01", note: "no Verdict for an infrastructure fault"}
- motivated_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {since: "2026-12-01", weight: primary, note: "storage faults are errors, not data"}
- motivated_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {since: "2026-12-01", weight: secondary, note: "the violation set is the differential oracle"}
