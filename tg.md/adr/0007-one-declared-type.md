---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# One global declared type; every other classification is derived per context

Every element has one global declared type. Any other classification is derived inside a context.

## Context and Problem Statement

The predesign says that an element's type is judged inside a context, but its row has a single `type` column. We must decide whether elements carry several types, a type per context, or one type plus contextual derivations.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="declared-plus-derived" outcome="chosen">

One declared type, which is global, stored and indexed. Derived types (`M ⊢ x : T`) come from subtyping, parameter bindings, refinements and user rules, and they hold only inside M.

</option>

<option id="multi-declared" outcome="rejected">

A set of declared types, in RDF style. "What is this?" no longer has one answer, the type column becomes a set, and every index widens.

</option>

<option id="per-context-declared" outcome="rejected">

One declared type per context. The same element becomes a different thing in different places, which is hard to reason about and to index.

</option>

## Decision Outcome

Chosen option: "declared-plus-derived".

Multi-classification becomes contextual classification. A link in M may point outside M, and M types such an endpoint by its declared type plus subtyping and bindings. Refinements are evaluated only over M's members.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The `by_type` index stays a single column. Derived typing is exactly what scoped queries compute.

</consequence>

<consequence kind="risk">

Users coming from RDF will expect `alice a Person, Employee`. Documentation must teach "Employee *at* Acme".

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0090](0090-front-end-reference-semantics-by-projection.md) (M7, parked): a front-end's typing triples and `GRAPH` reach only members of the request scope.

- motivated_by:: [[concept-model#Concept model#Declared and derived types]] {weight: primary}
