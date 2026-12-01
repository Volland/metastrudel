---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Retraction policy: links cascade, structure blocks

Retracting an element cascades to its links. Types, homes, rule targets and key links block instead.

## Context and Problem Statement

A retract can leave other elements pointing at something that is gone.

The kernel invariants answered this case by case, and two answers conflicted: a signature rule that mentions a type was said to block the type's retraction, but it is also a link touching the type, which the cascade removes before any check runs. Retracting the object of a key link was not covered at all.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="cascade-links-block-structure" outcome="chosen">

Ordinary links cascade: retracting an element retracts every live link that touches it, transitively. Structure blocks: a retract is rejected while the element is a declared type in use, the object of a live `domain` or `range` link, the home of a live element, or would take a key link away from its subject. Each block lifts when the delta, including its cascade, retracts the dependent. The `domain` / `range` block applies to the rule's object only; rules on a retracted link type cascade with it.

</option>

<option id="cascade-everything" outcome="rejected">

Cascade through types, homes and rules too. Retracting one type could silently delete its instances and loosen every signature that names it.

</option>

<option id="block-everything" outcome="rejected">

Reject any retract of an element that a live link touches. Removing one atom would need a hand-written list of every link on it, including links other contexts added.

</option>

## Decision Outcome

Chosen option: "cascade-links-block-structure". The cascade is computed by the kernel and added to the delta before checks, so every checker sees the full consequence.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A retract never removes an element the client did not name, other than links, and never weakens a signature as a side effect.

</consequence>

<consequence kind="bad">

An atom that is the object of a key link, such as a currency used by Money values, cannot be retracted until those values are retracted in the same transaction.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0055](0055-compaction-horizon.md): only compaction removes versions.

- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
- motivated_by:: [[tg.md/adr/0008-immutable-elements]] {weight: secondary}
