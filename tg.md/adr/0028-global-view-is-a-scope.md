---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# The global view is a scope, not a context

The global view is the scope All, which shows every visible element. It is not a Context, and Root is only the top of the home tree.

## Context and Problem Statement

[ADR 0010](0010-negation-is-scoped-absence.md) speaks of "the global view", and [ADR 0021](0021-root-context-and-home-integrity.md) said Root is that view.

But the members of a context M are the elements homed in M plus the objects of Membership links from M, and no client link may have a prelude element as its subject. Root's members are therefore only what is homed directly in Root. A query scoped to Root would not see team42's data (review round 2, N-02).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="scope-all" outcome="chosen">

A scope is either a Context M (its members) or **All** (every element visible in the view). `member` stays one uniform definition, and Root stays an ordinary open context at the top of the home tree.

</option>

<option id="root-special" outcome="rejected">

Define Root's members as every element. Membership would then have a special case, and the Lean `member` relation would no longer follow from home and Membership links alone.

</option>

<option id="transitive-home" outcome="rejected">

Make membership transitive along the home tree, so every context sees what its sub-contexts hold. This changes the meaning of every scoped query and every closed-context check, not only the global one.

</option>

## Decision Outcome

Chosen option: "scope-all". A scan with no member-of constraint is a scan over All. Negation over All means absence among every visible element.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`member` has no special case, and "Root" means one thing: the context that is its own home and the home of the prelude.

</consequence>

<consequence kind="bad">

Scopes are not all contexts, so a query's scope is a sum type (`Scope := ctx Id | all`) rather than an id.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0090](0090-front-end-reference-semantics-by-projection.md) (M7, parked): a front-end's typing triples and `GRAPH` reach only members of the request scope. Amended by [ADR 0091](0091-typing-in-scope-all-is-typing-in-root.md): in scope All, `of` judges typing in Root.

- amends:: [[tg.md/adr/0021-root-context-and-home-integrity]] {since: "2026-12-01", note: "Root is not the global view"}
- amends:: [[tg.md/adr/0010-negation-is-scoped-absence]] {since: "2026-12-01", note: "the global view is the scope All"}
- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: primary}
