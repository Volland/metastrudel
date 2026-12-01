---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Three named layers with a closed Meta layer

Three named layers: Data, Schema and Meta. Meta is a fixed prelude that users cannot extend.

## Context and Problem Statement

The predesign uses an open tower of numbered universes (`Ty₀ : Ty₁ : Ty₂ …`) and leaves universe polymorphism open.

Numbered universes are a known source of confusion ("at level 0" vs "of level 0"). Signatures-as-contexts ([ADR 0004](0004-signatures-are-contexts.md)) and parameters ([ADR 0005](0005-parameterised-signatures.md)) need exactly three tiers.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="three-named" outcome="chosen">

Data, Schema and Meta, named rather than numbered. A Schema type classifies only Data. A Meta type may classify any lower layer, so one prelude `Membership` or `sub_of` serves both data and signatures. Meta is the fixed prelude, and the checker implements it axiomatically, which ends the tower without `Type : Type`.

</option>

<option id="open-tower" outcome="deferred">

An open numbered tower with universe polymorphism. It would allow user meta-modelling, but it costs every user a concept that almost none of them need in v1.

</option>

## Decision Outcome

Chosen option: "three-named".

Parameters range over Schema types only. *Amended 2026-11-30:* the rule was first "one layer below", and was relaxed for Meta while the prelude was being written, because prelude link types must classify links at both the Data and Schema layers. User types stay strictly stratified, so this is still paradox-free. Lean keeps `level : Fin 3`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="bad">

Users cannot extend Meta in v1: no custom link-type rule attributes and no "kinds of signatures".

</consequence>

<consequence kind="good">

Meta can later be opened into a numbered tower without changing the Data or Schema layers.

</consequence>

## More Information

Amended by [ADR 0017](0017-layer-assignment.md): the layer is one ordered function, and Lean uses a `Layer` enum instead of `level : Fin 3`. Amended by [ADR 0031](0031-meta-link-shapes-and-frozen-families.md): the kernel checks the subject and object of every Meta link.

- motivated_by:: [[concept-model#Concept model#Layers]] {weight: primary}
