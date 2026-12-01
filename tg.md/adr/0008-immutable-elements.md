---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Immutable elements; assert and retract are the only writes

Elements are immutable. Assert and retract are the only writes.

## Context and Problem Statement

The predesign makes retraction non-destructive, but it does not say whether an element's fields can be edited.

Allowing edits would add a third write verb, make bitemporal history depend on field-level versioning, and complicate the invalidation of compiled signatures.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="immutable" outcome="chosen">

id, home, declared type, subject and object are fixed at assert time. Only the time intervals close. Changes are retract plus assert. A real identity change uses a new atom with a `succeeds` link.

</option>

<option id="mutable-fields" outcome="rejected">

In-place updates with field-level history. This gives fewer rows for high-churn attributes, but it adds a second history mechanism and an update verb.

</option>

## Decision Outcome

Chosen option: "immutable". As-of queries become interval filters, and `retract_monotone_time` follows almost directly.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="bad">

High-churn attributes produce many link rows. Compaction must handle this.

</consequence>

## More Information

Amended by [ADR 0018](0018-versions-and-reassertion.md): an id may have several versions, and a valid-time correction keeps the id. See also [ADR 0023](0023-bitemporal-time-model.md) and [ADR 0024](0024-retraction-policy.md).

See also [ADR 0056](0056-kernel-judges-retained-history.md): after compaction, the kernel judges only retained versions.

- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
