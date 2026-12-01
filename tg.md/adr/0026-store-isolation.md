---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Store isolation: one writer, views bounded by the last commit

A store has one writer at a time, and views never go past the last commit.

## Context and Problem Statement

The store contract required atomic commits but said nothing about isolation: whether a write transaction sees its own writes, what two writers see, and which state the commit checks run against.

A view at a future transaction time could also observe a commit in progress. Future stores cannot be held to a level that is not written down.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="single-writer" outcome="chosen">

A store has at most one open write transaction; a second is refused. Reads through a write transaction see the last commit, not pending writes. Checks run against the last commit plus the delta. Read views are pinned to a transaction time no later than the last commit. Commit order is owned by the kernel: a store can apply only a delta the kernel has checked.

</option>

<option id="optimistic" outcome="rejected">

Many writers with conflict detection at commit. It needs a read-set and a definition of conflict over scans, for a v1 that has no distributed storage and whose first backends are single-writer anyway.

</option>

<option id="read-your-writes" outcome="rejected">

Let a write transaction read its pending writes. Every index would need an overlay, and the kernel checks already judge the delta as a whole.

</option>

## Decision Outcome

Chosen option: "single-writer". Commits are trivially serializable in transaction-time order.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every store has the same, simple contract, and the conformance suite can test it without timing assumptions.

</consequence>

<consequence kind="bad">

Write throughput is one transaction at a time, and a client that needs to read what it just staged must keep it itself.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Refined by [ADR 0033](0033-violation-model-and-post-delta-view.md): reads through a write transaction see the last commit, but kernel checks and the Checker read one read-only post-delta view. A dropped write transaction releases the store and writes nothing.

Amended by [ADR 0055](0055-compaction-horizon.md): compaction takes the writer and is clamped by the view registry, with register-then-recheck. Amended by [ADR 0057](0057-one-process-per-database.md): the single writer is enforced across processes by a lock on the main database file. Amended by [ADR 0087](0087-retention-policy.md): a writer waits for one batch of a policy run. Amended by [ADR 0058](0058-store-reads-are-fallible.md): faults with `applied: Unknown` poison the store. Amended by [ADR 0075](0075-outcomes-compose-and-faults-end-runs.md): reads are fallible from M3. Amended by [ADR 0080](0080-checker-lifetime-per-store.md): the store records each commit's checker.

- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
