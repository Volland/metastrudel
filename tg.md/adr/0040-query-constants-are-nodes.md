---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Every term of a stored query is a node, and a constant is a q:Const atom

A term in a stored query is a Value or a reference to a `q:` node; a reference to an outside element goes through a content-addressed `q:Const` atom.

## Context and Problem Statement

The predesign (§7.3) puts a constant directly in the object of a slot or argument link, as `Ref(id)`. Variables, compound terms and λ-terms are also atoms of the query, so their links also hold `Ref(id)`.

A decoder then cannot tell "the constant x" from "the variable whose atom is x". The two meet when a query names an element of a stored query (a query over queries, which the DSL allows), and with content addressing a variable's id is the same in every query of one home ([ADR 0012](0012-content-addressed-ids.md)). `decode (encode q) = q` would then hold only under a side condition that the encoder cannot check. Stored queries are persisted and their ids are permanent, so the choice cannot be changed later without re-encoding every query.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="const-node" outcome="chosen">

Every term-carrying link (`q:arg`, the Match slots, `q:scope`, `q:term`) has as its object either a Value or a reference to a node of the query: `q:Var`, `q:Const`, `q:App` or `q:Lam`. A constant is a `q:Const` atom, content-addressed by one key link `q:target` to the referenced element, so it exists once per home. The decoder reads a term from the declared type of the node, with no ambiguity and no side condition.

</option>

<option id="direct-ref" outcome="rejected">

A constant as a direct `Ref(id)` (predesign §7.3). A query that names a `q:Var`, `q:App` or `q:Lam` element of its own home decodes to a different query, so the round-trip law needs a hypothesis about the store, and a query over queries can silently change meaning.

</option>

<option id="split-link-types" outcome="rejected">

Separate link types for constant and node objects (`q:arg` and `q:argConst`, and so on for each slot). It doubles the term-carrying link types and every key mark on them, and a Match would need two marks per slot with a "one of" rule the kernel cannot express.

</option>

## Decision Outcome

Chosen option: "const-node". `decode_encode` holds for every query in α-normal form, with no hypothesis.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The round-trip law has no side condition, and a query over queries means what it says. "Which stored queries refer to `owns`" is one lookup: the `q:target` links whose object is `owns`, of which there is at most one per home.

</consequence>

<consequence kind="bad">

A query that touches a type is two hops from it (slot link, then `q:Const`, then `q:target`), not one as the predesign promised, and each distinct constant adds two elements per home.

</consequence>

<consequence kind="bad">

`q:target` is a key Link, so an element named by a live stored query is pinned: retracting it fails with `key-stable` until every program that names it is retracted. Recorded by [ADR 0077](0077-query-references-pin-their-targets.md).

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0077](0077-query-references-pin-their-targets.md): `q:target` stays a key Link, so an element that a live stored query names cannot be retracted (`key-stable`) until the programs that name it are retracted, and the codec's `retractProgram` computes the Delta that retracts a stored query.

- amends:: [[tg.md/adr/0011-match-and-call]] {since: "2026-12-01", note: "constants in slots and arguments are q:Const nodes"}
- motivated_by:: [[tg.md/adr/0012-content-addressed-ids]] {weight: primary}
- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: secondary}
