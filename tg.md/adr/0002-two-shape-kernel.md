---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Two-shape kernel: Atom and Link; everything else is a type

The kernel stores two shapes, Atom and Link. Node, Edge, Context, Type and the rest are bootstrap types.

## Context and Problem Statement

The predesign fixed six kernel kinds (`node | edge | inc | assert | ctx | ty`).

Four of them have the same physical shape and differ only in classification. Every new "kind of thing" (hyperedge, event, rule) would need a change to the kernel, to Lean and to storage, and users would have to learn six structural concepts before they could write any data. We optimise the concept model for cognitive load and extensibility.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="two-shapes" outcome="chosen">

Two shapes. An **Atom** is pure identity. A **Link** is subject → object (an element or a value), and the link's type is its predicate. Node, Edge, Context, Type, Role, Attribute and Membership are bootstrap types in a prelude. Users learn one way to connect things, and they extend the model by subtyping.

</option>

<option id="three-shapes" outcome="rejected">

Three shapes (Atom, Inc, Assert). This keeps role links and attribute links physically apart. It was rejected because the difference is fully captured by the link's type (whether the object is a value or an element), and two link concepts double what a user must learn.

</option>

<option id="six-kinds" outcome="rejected">

Six closed kinds, as in the predesign. This mixes shape with classification, and the kernel must change whenever the model is extended.

</option>

## Decision Outcome

Chosen option: "two-shapes", because it gives the smallest model that still makes every relationship, including role-player and attribute ownership, a first-class element with identity.

A row is `id, home, type, subject?, object?, time`, and a row is a link exactly when `subject` is present.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The indexes become uniform: by subject (s,p,o), by object (o,p,s) and by predicate–value (p,o,s). Together they replace the separate inc and assert indexes.

</consequence>

<consequence kind="good">

Signature constraints collapse into "declare atom types and declare link types with domain, range and cardinality".

</consequence>

<consequence kind="risk">

"Kind" filters (all edges, all contexts) become type-extent scans over a subtype closure. If profiling shows a need, a store may cache a shape/kind tag.

</consequence>

## More Information

Glossary: `CONTEXT.md`. Concepts: [[concept-model#Concept model]].

- motivated_by:: [[concept-model#Concept model#Link]] {weight: primary}
- motivated_by:: [[concept-model#Concept model#Element]] {weight: secondary}
