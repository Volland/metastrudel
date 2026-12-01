---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# History scans read a transaction-time index of asserts and retracts

A store keeps a seventh logical index, keyed by transaction time, with one entry when a version is asserted and one when it is retracted. A history scan returns those events in a transaction-time range, and it is a store operation, not a query goal.

## Context and Problem Statement

M0 deferred the `time` index and time-range scans to M3 (`docs/predesign.md` §5.4). As-of views answer "what was recorded at t", but not "what changed between t1 and t2", which audit, change feeds and incremental reasoning (M4) need.

A version gets its transaction start when it is asserted and its transaction end when it is retracted, possibly many commits later. An index on starts alone finds asserts but not retracts. Membership and the `sub_of` closure can change inside a range, so a pattern that depends on them has no single meaning over a range.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="event-index" outcome="chosen">

The index holds an assert entry at each version's transaction start and a retract entry at its transaction end. A history scan takes a half-open transaction-time range, which may not end after the last commit plus one microsecond, and a pattern restricted to shape, home, exact declared type, subject and object. It returns the matching events in order of time, then retracts before asserts, then id. Member-of constraints and subtype closure are refused.

</option>

<option id="start-only" outcome="rejected">

Index transaction starts only, as the predesign's `time` index did. Retracts in a range could then be found only by reading every version.

</option>

<option id="history-goals" outcome="deferred">

A query goal over events, so history can be joined with other goals. It needs a stored vocabulary (M2) and a semantics for events in scopes. Deferred; the store operation comes first and the goal can be built on it.

</option>

<option id="valid-time-index" outcome="deferred">

An interval index on valid time, for "valid at some point during a range". Nothing in M3 needs it.

</option>

## Decision Outcome

Chosen option: "event-index". A history scan reads at most twice the number of events in the range, plus 64, whatever its pattern.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

"What changed since t" costs time proportional to the changes, and its order is fixed, so a client can resume a change feed from the last time it saw.

</consequence>

<consequence kind="bad">

Retracting a version writes one more index entry, so every store keeps one more index, and a durable store (M5) has to keep it crash-consistent.

</consequence>

<consequence kind="risk">

A pattern that filters most events away still reads every event in the range; the bound is on events, not on matches.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {weight: primary, note: "transaction intervals are assigned by commits"}
- motivated_by:: [[tg.md/adr/0026-store-isolation]] {weight: secondary, note: "no read goes past the last commit"}
- motivated_by:: [[tg.md/adr/0024-retraction-policy]] {weight: secondary, note: "a retract closes an interval and deletes nothing"}

*Amended 2026-12-01 (streamed history):* a history scan is a stream, not a materialised list. It takes a limit (default 10,000 events) and an optional resume cursor, yields at most that many events, and returns a cursor naming the last event it yielded; resuming from each cursor in turn yields exactly the events of one unlimited scan. While a scan or its cursor is held, its current start is registered in the registry of open views, so compaction ([ADR 0055](0055-compaction-horizon.md)) never passes it; a range that starts below the horizon fails with the compacted-view error. M5 implements the registry and proves `history_compact`. Like every read, a history stream yields events, then at most one store error ([ADR 0075](0075-outcomes-compose-and-faults-end-runs.md)).
