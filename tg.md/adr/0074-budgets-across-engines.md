---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One Budget across engines, with per-engine step units and nested work charged to its parent

A Budget is a step limit, a deadline, an answer limit and a version limit; each engine names its step unit, the last slice is clamped, and nested Datalog work draws from the enclosing solve.

## Context and Problem Statement

"Budget" and "exhausted" meant different things in M3 (a version limit), M4 (steps, slice, deadline and cancel token) and M6 (per-obligation fuel), and nothing said how a run's limits combine with a solve inside a Call.

Three defects followed. Checking the lean-elpi budget only between slices let the last slice overrun, so a limit of 10,000 gave `complete` with slices of 6,000 and `exhausted` with slices of 1,000. Work done by `metastrudel.call` and `of` from lean-elpi had no budget, so one fuel step could do unbounded work; budgeted like a separate solve, it returned zero rows on exhaustion and `not (reach X Y)` then succeeded. On Datalog a step was a derived tuple only, so scans, empty joins and `Typer` calls were free and neither the step limit nor cancellation bounded work.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="one-budget-per-engine-units" outcome="chosen">

One Budget concept: a step limit, a deadline, an answer limit and a version limit. The cancel token is passed beside the Budget and is not part of it, and the lean-elpi slice size is reasoner configuration, not part of it.

Step units: on lean-elpi one fuel unit; on Datalog one derived tuple, one version received from the view, or one `Typer` call. Datalog step counts are not replayable across versions of the engine and never decide an M6 outcome, because M6 judges on lean-elpi only.

The last lean-elpi slice runs `min(slice, limit − used)` steps, so slice size changes neither the answers nor the outcome.

Nested `metastrudel.call` and `of` work draws from the enclosing solve's budget. If the inner work runs out, the host predicate raises an error instead of returning zero rows; the lean-elpi solve then ends `exhausted` and keeps only the answers it emitted before. Nothing derived through the failed call is an answer.

Cancellation and the deadline are checked at least every 1,024 versions received and every 4,096 steps.

</option>

<option id="per-engine-budgets" outcome="rejected">

Keep a separate budget type per engine and per milestone, and budget nested calls as fresh solves. The meaning of `exhausted` would still differ between a query, a solve and a check, and an inner exhaustion would still look like an empty relation to a `not` above it.

</option>

<option id="unbudgeted-nested" outcome="rejected">

Leave nested Datalog work unbudgeted and count only lean-elpi fuel. One fuel step could then do unbounded work, and the per-obligation cap of [ADR 0060](0060-commit-mode-fails-closed.md) would bound nothing.

</option>

## Decision Outcome

Chosen option: "one-budget-per-engine-units". The `reasoning` spec states the units, the clamped last slice and the nested-call rule; the `query` delta of `add-reasoning` states that a Call draws from the run's budget.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The outcome of a lean-elpi solve depends only on the goal, the view and the step limit, never on the slice size, and an inner exhaustion can no longer turn into a negated success.

</consequence>

<consequence kind="bad">

Datalog step counts depend on the engine's evaluation order and are not replayable, so a Datalog `exhausted` outcome may change between engine versions for the same data.

</consequence>

<consequence kind="risk">

Charging scans and `Typer` calls makes a goal that was within budget under the old counting exhaust under the new one; the default limits are re-measured by the M4 benchmark task.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0015-two-reasoning-engines]] {since: "2026-12-01", note: "one Budget across engines; step units on Datalog"}
- amends:: [[tg.md/adr/0014-rely-on-lean-elpi]] {since: "2026-12-01", note: "one Budget across engines; fuel units on lean-elpi"}
- motivated_by:: [[tg.md/adr/0060-commit-mode-fails-closed]] {weight: primary, since: "2026-12-01", note: "per-obligation step caps must bound all work"}
- motivated_by:: [[tg.md/adr/0052-host-predicates-in-sliced-runs]] {weight: secondary, since: "2026-12-01", note: "slice-size independence of runSliceIO"}
- motivated_by:: [[tg.md/adr/0045-query-answers-are-sets]] {weight: secondary, since: "2026-12-01", note: "run outcomes truncated, exhausted, cancelled"}
