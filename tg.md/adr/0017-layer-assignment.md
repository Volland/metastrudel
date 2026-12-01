---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# The layer of an element is one fixed, ordered function

The layer of an element is given by five ordered cases, and strictness holds outside Meta.

## Context and Problem Statement

[ADR 0006](0006-three-named-layers.md) names three layers and says the layer is derived, but the derivation was given as separate sentences that overlap.

An atom of type `Context` came out as Schema, a Membership link from a Data context came out as both Schema and Data, and prelude elements had declared types with nothing above them. The Lean `layer` function must be total and deterministic, so the cases need an order.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="ordered-cases" outcome="chosen">

Five cases, first match wins: a prelude element is Meta; a Link has its subject's layer; an Atom typed by Type, LinkType, Role, Attribute, Signature or Parameter is Schema; an Atom typed by Node, Edge or Context is Data; an Atom typed by a Schema element is Data. Anything else has no layer and is rejected. Strictness (`universe_strict`) is stated for elements outside Meta.

</option>

<option id="stored-layer" outcome="rejected">

Store the layer in the row. It removes the derivation, but it adds a field that can disagree with the declared type and that every assert must supply.

</option>

<option id="type-of-type-only" outcome="rejected">

Derive the layer only from the layer of the declared type, as the first draft did. It cannot tell `Person : Type` (Schema) from `team42 : Context` (Data), because both types are Meta.

</option>

## Decision Outcome

Chosen option: "ordered-cases".

The table of Meta types that make Schema instances is part of the prelude, so it is closed like the rest of Meta. Lean uses `inductive Layer | data | schema | meta` with a derived order, not `level : Fin 3`, which matches the glossary. Every prelude element has a declared type and home Root for uniformity; `Type` is its own declared type, which is harmless because Meta is exempt from strictness and closed to clients.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`layer` is a total function to `Option Layer`, and the layer rule has inputs that can actually fail it: a Schema link type on a Schema subject, a Data element used as a type, a link type used as an atom's type.

</consequence>

<consequence kind="bad">

Users cannot attach their own attribute links to schema elements, because such a link would be a Schema element with a Schema type. Annotating types needs a Meta link type, and Meta is closed in v1.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0006-three-named-layers]] {since: "2026-12-01", note: "ordered layer function; Layer enum instead of level : Fin 3"}
- motivated_by:: [[concept-model#Concept model#Layers]] {weight: primary}
