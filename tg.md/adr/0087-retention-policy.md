---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A retention policy compacts a durable store in the background, robust to clock jumps

A durable store opened with a retention policy compacts itself in bounded batches through `compact`. Its target is measured from the last commit, and a writer waits for a run instead of failing.

## Context and Problem Statement

[ADR 0055](0055-compaction-horizon.md) settles what compaction removes. Something must also decide when it runs and to which horizon, or every deployment needs its own scheduler and a database without one grows without bound.

A duration rule measured from the store clock is dangerous: one forward jump of the clock (NTP, a restored virtual machine) makes the target the last commit, and all closed history is removed irreversibly. A background run also shares the one writer of [ADR 0026](0026-store-isolation.md), which says a second writer fails with `WriteBusy`; a background task that made application commits fail at random would be worse.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="clock-robust-background-policy" outcome="chosen">

A durable store is opened with a retention policy: keep history for a duration d, keep the last N commits, or both, plus a check interval and a maximum clock skew (default 1 h). The default keeps everything and starts no task. A background task runs the policy after each commit and once per check interval, measured in elapsed wall-clock time by a timer the store is opened with, never by the store clock. The duration rule's target is `min(now, lastTx) − d`, the commit-count rule's is the N-th newest commit time, the run takes the earlier of the rules set, and never passes the last commit. When `now − lastTx` exceeds the maximum skew, the run is skipped with outcome `ClockAhead` and removes nothing. A run never starts while a write transaction is open; a writer that asks while a run holds the writer slot waits instead of failing with `WriteBusy`. A run compacts in batches to rising horizons, each removing at most a fixed number of versions (10,000 by default), and between batches yields the slot to a waiting writer, so a writer waits for at most one batch. By `compact_compose`, the batches together equal one compaction to the run's target. `compact(h)` stays public and is the only primitive that removes versions.

</option>

<option id="store-clock-duration" outcome="rejected">

Measure the duration rule from the store clock (`now − d`) with no bound. It is the plain reading of "keep 30 days", but a single clock jump removes all closed history, and the removal cannot be undone.

</option>

<option id="keep-commits-floor" outcome="rejected">

Require a commit-count rule beside every duration rule, as a floor. It bounds the damage of a clock jump, but it forces every operator to pick a commit count that has no meaning for their data, and a jump still removes everything older than that count.

</option>

<option id="policy-fails-writers" outcome="rejected">

Let a policy run hold the writer as an explicit compaction does, so writers fail with `WriteBusy`. It keeps ADR 0026's semantics unchanged, but application commits would fail at moments the application did not choose.

</option>

## Decision Outcome

Chosen option: "clock-robust-background-policy". The duration rule keeps history relative to the last commit, so a clock jump moves nothing, and a writer waits for at most one batch of a run.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A database stops growing without an operator scheduling anything, a forward clock jump never removes history that the duration rule keeps relative to the last commit, and the target stays a pure function stated and proved in Lean (`retention_target_le_last`, `retention_keeps_window`, `retention_clock_bounded`).

</consequence>

<consequence kind="bad">

"Keep 30 days" means 30 days before the last commit, not before now: a database with no commits keeps its history however much time passes. The writer slot gains a third state, held by a policy run, in which a writer waits, which changes ADR 0026's writer semantics.

</consequence>

<consequence kind="risk">

The policy is configuration, not database state, so reopening with the default policy silently stops background compaction. The retention status reports the policy in force and the last run.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0055-compaction-horizon]] {since: "2026-12-01", note: "the retention policy moves here; 0055 keeps the horizon"}
- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "a writer waits for a policy run instead of failing with WriteBusy"}
- motivated_by:: [[tg.md/adr/0055-compaction-horizon]] {since: "2026-12-01", weight: primary}
- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", weight: secondary, note: "transaction time never goes back, but the clock may jump forward"}
