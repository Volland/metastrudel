---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Signatures are contexts; constraints are links on types

A signature is a context whose members are types, and rules are links on link types.

## Context and Problem Statement

The predesign stores a signature as a Lean `Sig` structure: a list of `Constraint` variants, which amounts to a second schema language next to the data.

With a two-shape kernel ([ADR 0002](0002-two-shape-kernel.md)), schema can be expressed in the same model as data. That means one thing to learn, and one way to query, version and scope.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="sig-as-context" outcome="chosen">

A Signature is a Context of type `Signature` (level 1) whose members are types. A link type declares `domain`, `range` and `card` as attribute links on itself. Types relate through `sub_of` and `refines` links. A context is closed by a `conforms_to` link.

</option>

<option id="sig-as-struct" outcome="rejected">

A Signature is a dedicated structure, as in the predesign. It is simpler for the checker, but schema becomes unqueryable, unversioned data, and users must learn a second language.

</option>

## Decision Outcome

Chosen option: "sig-as-context". The Lean `Sig`/`Constraint` types remain as the *decoded* view that `Conforms` is defined over. `decode : SignatureContext → Sig` is part of the spec.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Schema is queryable ("which signatures allow `owns`?"), bitemporal and scoped by home and membership, exactly like data.

</consequence>

<consequence kind="risk">

The FastChecker must compile signature contexts into an in-memory rule table, and invalidate that table when any member type or rule link changes. A bad schema write can now be caught only by checking the schema itself against the level-2 meta-signature.

</consequence>

## More Information

Amended by [ADR 0013](0013-rules-scoped-by-home.md): rules are scoped to the signature that is their home.

Terminology: "level 1" and "the level-2 meta-signature" above predate [ADR 0006](0006-three-named-layers.md) and [ADR 0017](0017-layer-assignment.md). Read them as the Schema and Meta layers. Meta is not described by a signature: the kernel implements it and checks the shape of its links ([ADR 0031](0031-meta-link-shapes-and-frozen-families.md)).

- motivated_by:: [[concept-model#Concept model#Signature]] {weight: primary}
- motivated_by:: [[tg.md/adr/0002-two-shape-kernel]] {weight: secondary}
