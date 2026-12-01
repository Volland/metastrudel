---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Lean runs on a dedicated thread pool, and a solve stays on one worker

All calls into the Lean runtime run on a fixed pool of OS threads registered with Lean. Each lean-elpi solve is pinned to one worker, and host predicates call back into Rust synchronously on that worker.

## Context and Problem Statement

Predesign open question 3: the Lean runtime needs registered threads and its own task manager, while Rust callers may be async tasks on any thread.

lean-elpi's host callbacks run synchronously on the calling thread. A suspended lean-elpi query between fuel slices is a Lean object, and Lean objects must not cross the C ABI ([ADR 0014](0014-rely-on-lean-elpi.md), predesign §9.1).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="pinned-pool" outcome="chosen">

`metastrudel-reason-elpi` owns a pool of N OS threads (default `min(4, available cores)`), each registered with the Lean runtime once. A solve is assigned to one worker and keeps its suspended query in a Lean-side handle table on that worker; Rust holds only a `u64` handle. The caller sends "run one slice" over a channel and blocks until the slice returns, then checks its cancellation flag and deadline before sending the next. During a slice, host predicates call the caller's `ReadView`, which is borrowed for the solve and must be `Sync`. Async callers wrap `solve` in their runtime's blocking section.

</option>

<option id="any-thread" outcome="rejected">

Register any calling thread with Lean on first use. Async executors move tasks across threads, so a suspended query would move between threads, and registration would leak on short-lived threads.

</option>

<option id="callback-via-caller" outcome="rejected">

Forward every host predicate call back to the caller's thread over a channel, so the `ReadView` need not be `Sync`. Each EDB access would pay two channel hops, which dominates queries that scan many small sets.

</option>

## Decision Outcome

Chosen option: "pinned-pool". It answers open question 3. The pool size and slice size are configuration, and the M4 benchmark task measures them.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

No Lean object crosses the ABI or changes thread, and a cancelled solve is dropped by not resuming it.

</consequence>

<consequence kind="bad">

At most N lean-elpi solves run at once; more wait for a worker. *Corrected by [ADR 0088](0088-lean-pool-ownership-and-priority.md):* Datalog solves do use the pool, because their rule bases are decoded through the Lean ABI.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: primary, note: "in-process, fuel slices, no internals"}
- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: secondary, note: "callbacks are synchronous on the calling thread"}

Amended by [ADR 0088](0088-lean-pool-ownership-and-priority.md): `metastrudel-lean-sys`, not `metastrudel-reason-elpi`, owns the pool; one worker is reserved for commit-path checks and codec calls; the deadline and cancellation cover the wait for a worker; a commit's commit-mode obligations are capped in aggregate.
