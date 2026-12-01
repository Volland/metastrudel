---
type: Requirement
---
# Kernel invariants

Rules every store and checker must uphold, whatever the implementation. They are stated in the Lean kernel spec and tested differentially in Rust.

## Lifetime containment

A link never outlives what it touches: its valid and tx intervals lie within those of its subject and of its object, when the object is an element.

<rule id="containment" strength="must">

`link.valid ⊆ subject.valid ∩ object.valid`, and the same holds for `tx`. Value objects have no lifetime and do not constrain the link.

</rule>

<rule id="cascade" strength="must">

Retracting an element also retracts every live link whose subject or object is that element, transitively (links on links). The cascade is added to the delta before checking, so the FastChecker judges the full consequence.

</rule>

<rule id="type-in-use" strength="must">

Retracting a type is rejected while it is the declared type of a live element or is mentioned by a live signature rule.

</rule>

<example>

<input>

Retract `alice`, who is the owner player of `owns#7` in the closed context Team-42 (`owner card 1..1`).

</input>

<output>

The cascade retracts alice's `name` link, the `owner` link and Team-42's membership link to her. The commit is rejected with a `card` Violation naming Team-42, unless the same transaction also retracts `owns#7` or asserts a new owner.

</output>

</example>

- refines:: [[kernel-invariants#Immutability]]

## Content identity

A content-addressed element's id is a pure function of its home, its type and its key links, and it stays valid for the element's whole life.

<rule id="key-hash" strength="must">

`id = hash(home, type, sort(key links as (type, object)))`, and a key link's id is `hash(subject, type, object)`. The atom and its key links are asserted in the same transaction.

</rule>

<rule id="key-stable" strength="must">

Retracting a key link is rejected unless its subject is retracted in the same transaction.

</rule>

- refines:: [[kernel-invariants#Immutability]]

## Immutability

An element's id, home, declared type, subject and object never change after assert. Only its time intervals close, and assert and retract are the only writes.

<rule id="no-update" strength="must">

The store API offers no operation that changes an existing element's fields other than closing its intervals.

</rule>
