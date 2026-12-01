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

- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
