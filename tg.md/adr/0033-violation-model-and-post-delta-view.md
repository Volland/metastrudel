---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Violations carry their source, and checks read one post-delta view

A violation names its source (kernel or a checker) with a fixed granularity, and kernel checks and checkers judge one read-only view of the last commit plus the delta.

## Context and Problem Statement

`Violation` was closed over the kernel rule ids, but commit also has to report a checker's rejection, such as a `card` violation.

The exact violation set is the differential oracle, yet its granularity was left to future Lean code. Every kernel rule and every checker also judges "the last commit plus the delta", while the Checker received only the last-commit view (review round 2, N-11, N-12, N-16).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="sourced-violations-post-delta-view" outcome="chosen">

A violation is `(source, rule, elements, context?)`, where `source` is `kernel` or `checker(name)`, and a kernel rule id comes from `tg.md/kernel-invariants.md`. There is one kernel violation per rule and primary element, with the granularity table in the kernel invariants. The kernel builds one read-only `PostDeltaView` (the last commit, the normalised delta and its cascade) and passes it to its own checks and to the Checker.

</option>

<option id="checker-errors-separate" outcome="rejected">

Checker rejections as a separate error type. Callers would handle two failure shapes, and a delta that breaks a kernel rule and a signature rule could not be reported together in a later milestone.

</option>

<option id="each-checker-overlays" outcome="rejected">

Each checker rebuilds the post-delta state from the last-commit view and the delta. Every checker would repeat the cascade and the overlay, and they could disagree.

</option>

## Decision Outcome

Chosen option: "sourced-violations-post-delta-view". This refines [ADR 0026](0026-store-isolation.md): reads through a *write transaction* still see only the last commit, but checks see the post-delta view, which is read-only and lives only for one commit.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The violation set is determined by the text, so Rust can match it without copying Lean's iteration order. A checker cannot see a state different from the kernel's.

</consequence>

<consequence kind="bad">

Stores must answer lookups through the post-delta overlay during commit, a second read path beside plain views.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0080](0080-checker-lifetime-per-store.md): `PostDeltaView` gains `store_id`, `last_commit` and `last_checker`, `Checker` gains `committed(&CommitNotice)`, and `CommitResult` gains `checker`. Amended by [ADR 0084](0084-check-errors-deterministic-vs-infrastructure.md): a Checker may fail a commit with an infrastructure error and no violation set.

- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "checks read a post-delta view"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
