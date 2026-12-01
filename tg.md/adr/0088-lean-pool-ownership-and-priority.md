---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# metastrudel-lean-sys owns the Lean pool, one worker serves the commit path, and commit checks have an aggregate cap

The Lean worker pool belongs to `metastrudel-lean-sys`, keeps one worker for commit-path checks and codec calls, counts waiting toward the deadline, and caps a commit's External work in total.

## Context and Problem Statement

[ADR 0053](0053-lean-runtime-on-a-dedicated-pool.md) gives the pool to `metastrudel-reason-elpi` and says Datalog solves do not use it, while M2 has `metastrudel-lean-sys` own the Lean runtime and M4 decodes every rule base through the Lean ABI, so Datalog solves do use it.

Nothing reserved workers for the commit path: offline solves of up to 10⁹ steps could occupy every worker while a commit holding the writer waited, and "or waits" had no bound and was not covered by the deadline. A commit with many commit-mode obligations had no total bound either: obligations × 10M steps.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="lean-sys-pool-reserved-worker" outcome="chosen">

`metastrudel-lean-sys` owns the Lean worker pool, default `min(4, cores)` workers. One worker is reserved for commit-path checks and codec calls (decoding, encoding and `clausesOf`); solves and offline judgments use the others, and the reserved one when it is idle.

Rule-base decoding runs on the pool, for both routes. The deadline and the cancellation token cover the wait for a worker as well as the work.

A commit's commit-mode obligations are capped in aggregate: if Σ N over them exceeds 50,000,000 steps, the commit is rejected with `external-budget`. The cap is checked before any obligation runs, so it does not depend on order.

</option>

<option id="pool-per-crate" outcome="rejected">

Keep one pool in `metastrudel-reason-elpi` and a second in the codec. Two pools register threads with one Lean runtime twice, and nothing arbitrates between them, so the commit path can still starve.

</option>

<option id="priority-queue-no-reserve" outcome="rejected">

One shared pool with a priority queue for commit-path work and no reserved worker. A commit still waits for a running offline slice to end, and a slice of 100,000 steps has no bounded duration.

</option>

## Decision Outcome

Chosen option: "lean-sys-pool-reserved-worker". The `reasoning` spec states pool ownership, the reserved worker and the deadline; the `query-codec` and `certified-checking` specs state the codec's use of the reserved worker and the aggregate cap.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A commit waits for at most one slice of commit-path work, and a deadline bounds every solve including its queueing.

</consequence>

<consequence kind="bad">

With the default of four workers, at most three long offline solves run at once, and on a two-core machine only one does.

</consequence>

<consequence kind="risk">

A Schema whose commit-mode obligations sum past 50,000,000 steps makes affected commits fail with `external-budget`; the limit is a constant, so raising it is a format-visible change.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]] {since: "2026-12-01", note: "pool owned by lean-sys; reserved worker; deadline covers the wait"}
- amends:: [[tg.md/adr/0060-commit-mode-fails-closed]] {since: "2026-12-01", note: "aggregate per-commit cap"}
- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: secondary, since: "2026-12-01", note: "one Lean runtime per process"}
