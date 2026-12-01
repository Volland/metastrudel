---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Scopes do not accumulate: a goal is judged in its innermost scope

A goal is judged in the scope of the innermost `M |- G` around it, or in the query's scope when there is none. Nested scopes replace each other; they do not add up.

## Context and Problem Statement

`docs/predesign.md` §7.2 calls `M |- G` sugar for `facts_of M => G`. In λProlog, nested hypothetical implications add up: inside `M1 |- (M2 |- G)`, G could be proved from the facts of M1 and M2 together.

CONTEXT.md defines a Scope as *the* Context a goal is judged in, and [ADR 0010](0010-negation-is-scoped-absence.md) defines `not G` as absence among *the scope's* members. Under accumulation, a negation inside two scopes would mean absence from the union of both, and the scope All would swallow every inner scope. The executor of M3 is the first code that has to choose.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="innermost" outcome="chosen">

Every goal has exactly one scope: that of the innermost `M |- G` around it, otherwise the query's scope, which is All by default. A Match in scope M matches only members of M; a negation is judged in the scope where it is written. A scope term may be a variable bound by earlier goals.

</option>

<option id="accumulate" outcome="rejected">

Nested scopes add their members, as `=>` adds assumptions. The meaning of `M |- G` would depend on where it is nested, and a negation inside it could not be read without the whole enclosing query.

</option>

<option id="intersect" outcome="rejected">

Nested scopes intersect. It has the same non-local reading, and no query in the predesign needs it; `M1 |- A, M2 |- A` already expresses "in both".

</option>

## Decision Outcome

Chosen option: "innermost". Scoping is a property of each Match.

The Lean semantics pushes every scope down onto the Matches it covers (`scope_flatten`), and the executor passes it to the store as the member-of constraint of the scan. This amends the reading of `M |- G` in `docs/predesign.md` §7.2: lean-elpi (M4) implements `|-` by replacing the current scope passed to `metastrudel.scan`, not by adding assumptions.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Each goal can be read alone: its scope is written next to it. Scoped conjunctions flatten, so the planner can interleave their Matches with the rest of the query.

</consequence>

<consequence kind="bad">

A union of two contexts is written as two scoped goals (or as a rule in M4), not by nesting.

</consequence>

<consequence kind="risk">

The lean-elpi encoding of `|-` (M4) must not use plain `=>` accumulation. The agreement tests of M4 check this.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: primary, note: "absence among the scope's members"}
- motivated_by:: [[tg.md/adr/0028-global-view-is-a-scope]] {weight: secondary, note: "the default scope is All"}
- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: primary}

*Amended by [ADR 0076](0076-safety-is-order-free-and-equality-binds.md):* a scope term that is a variable must be bound in the enclosing conjunction by goals other than the scoped conjunction itself.

*Amended by [ADR 0079](0079-lean-elpi-program-encoding.md):* on lean-elpi the scope is an explicit first argument, and `|-` replaces it. *Amended by [ADR 0090](0090-front-end-reference-semantics-by-projection.md) (M7, parked):* `GRAPH c` translates as `el c _ _, c |- P`.
