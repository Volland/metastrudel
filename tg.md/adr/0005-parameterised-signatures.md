---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Dependency means parameterised signatures; value dependency only via refinement

Signatures take type parameters, bound per conforming context. A type depends on a value only through refinement.

## Context and Problem Statement

"Dependently typed" could mean any of three things.

(A) Types depend on the enclosing context, as in the predesign's `in_ctx`. (B) Signatures take type parameters. (C) Types depend on stored values. C is undecidable in general and conflicts with the requirement that write-time checking be decidable. We want one dependency concept that users already know from generics.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="params" outcome="chosen">

Signatures declare type **parameters**. Each `conforms_to` link carries **bindings**: links whose subject is the `conforms_to` link itself. A and B both reduce to this, and resolution is a finite lookup. C is allowed only as a refinement `{x : T // P x}` with P decidable. Anything stronger is an opt-in Elpi rule.

</option>

<option id="in-ctx-functions" outcome="rejected">

Context-indexed type functions (`TyRef.inCtx : CtxVar → TyId`), as in the predesign. These are opaque to queries, and they only express A, not reusable generic signatures.

</option>

<option id="full-dependent" outcome="rejected">

Full value-dependent types. These are undecidable at write time, and they break the predictable-cost requirement.

</option>

## Decision Outcome

Chosen option: "params". Bindings hang off the `conforms_to` link, so one context can conform to several signatures with different bindings, and each binding is timed and retractable.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

There is one new user concept (Parameter), the same idea as generics. `M ⊢ x : P` resolves by binding lookup, so FastChecker stays decidable.

</consequence>

<consequence kind="risk">

Rebinding a parameter (a bitemporal change to a binding) re-checks every link in that context whose rule names the parameter. That is a large invalidation unit.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0064](0064-external-predicates-are-prelude-links.md): Refines may carry an undecidable External predicate, and a type may refine an atom type.

- motivated_by:: [[concept-model#Concept model#Parameters and bindings]] {weight: primary}
- motivated_by:: [[tg.md/adr/0004-signatures-are-contexts]] {weight: secondary}
