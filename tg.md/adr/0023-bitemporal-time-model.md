---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Bitemporal time: store-assigned transaction time, and "live" means recorded

Transaction time is assigned by the store, valid time by the client, and live means recorded.

## Context and Problem Statement

Every element has a valid interval and a transaction interval, but the time model existed only in a change's design notes.

"Live" was used by four kernel rules and defined nowhere, it was unclear whether transaction time is wall-clock time, and views as of a transaction time ignored valid time without saying so.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="recorded-live" outcome="chosen">

Time is a signed 64-bit count of microseconds since the Unix epoch; intervals are half-open. Transaction time is `max(clock, previous + 1)`, one per non-empty commit, from a clock the store is given; clients never set it. Valid time is the client's, defaults to the commit time onward, and is fixed per version. An element is live when a version has an open transaction interval; valid time plays no part in kernel rules beyond containment. A transaction-time view shows all valid times, a bitemporal view filters both, and "now" is the bitemporal view at the last commit's transaction time and at the store clock's valid time (or the last commit's time, if later), so valid time follows the clock between commits. Views after the last commit are refused. Content-addressed elements are timeless ([ADR 0029](0029-content-addressed-elements-are-timeless.md)). Time values are microseconds since the Unix epoch, UTC, and Duration values are microseconds.

</option>

<option id="valid-live" outcome="rejected">

Live means recorded and valid now. Kernel checks would then depend on the wall clock at check time, so the same graph could be well-formed today and ill-formed tomorrow with no write.

</option>

<option id="logical-tx" outcome="rejected">

A pure commit counter for transaction time. It is simpler, but "as of yesterday" would need a second mapping from wall time to counter.

</option>

## Decision Outcome

Chosen option: "recorded-live". Retract takes no time argument, because the end of a transaction interval is the commit time.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Well-formedness is a property of the graph alone, so it can be proved once and tested differentially with a scripted clock.

</consequence>

<consequence kind="risk">

Cardinality and membership checks count elements at every valid time. A person valid only last year still counts as a member until retracted. Checks "as of a valid time" are a signature-level feature for a later milestone.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0055](0055-compaction-horizon.md): views below the compaction horizon are refused. Amended by [ADR 0072](0072-base-version-on-disk.md): a base-upgrade commit makes the Elements it seeds invisible to views below it.

- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
- motivated_by:: [[tg.md/adr/0008-immutable-elements]] {weight: secondary}
