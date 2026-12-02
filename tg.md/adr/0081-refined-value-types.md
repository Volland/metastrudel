---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A refined type classifies Values only, and subtyping cannot bypass its predicates

A type with a base primitive classifies Values only: no Element may have it as declared type, and a `sub_of` Link into it needs a subject that refines it.

## Context and Problem Statement

[ADR 0037](0037-value-refinement-link-types.md) says a Value has a refined type R "when it has every type R refines and meets R's predicates". Two paths let a Term have R without meeting them (review round 3, TY-07).

First, `sub_of` bypasses the predicates. With Teen `refines` Int (`max_value` 19) and Teen `sub_of` Age, where Age has `min_value` 18, Int 10 gets Age through Teen. Second, an Atom can have a refined type such as Age as its declared type. It then passes `range Age` without being a Value, while an Atom typed Int is rejected.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="values-only-no-bypass" outcome="chosen">

A refined type classifies Values only. An Element whose declared type has a base primitive is rejected, under the new typing rule id `refined-instance` (no Context, naming the Element and then its declared type). A `sub_of` Link whose object is a refined type is rejected under the typing rule `refinement` unless its subject refines that type. M1 proves `refined_sound`: on a graph with neither violation, every Term with a refined type R is a Value that meets the predicates of R and of every type R refines.

</option>

<option id="iff-semantics-only" outcome="rejected">

Read "when" as "if and only if" in `Typed` and keep `sub_of` and declared types free. The judgment would then have to re-check predicates after every `sub_of` step, which `Typed` as an inductive closure cannot say, and an Atom of a refined type would still have no meaning.

</option>

<option id="refinement-of-atoms-now" outcome="rejected">

Allow Elements of refined types and judge the predicates on their attribute Links. That is refinement of atom types, which needs undecidable predicates and belongs to M6.

</option>

## Decision Outcome

Chosen option: "values-only-no-bypass", with its `sub_of` condition covering a Primitive object as well as a refined one (amended below). M6's [ADR 0064](0064-external-predicates-are-prelude-links.md) amends this for atom-type refinements through External predicates.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A refined type means what its predicates say: `refined_sound` holds, and the FastChecker and queries (M4's `of`) cannot type a Term by a refined type it fails.

</consequence>

<consequence kind="bad">

Typing rule ids grow to ten, and refining a type that already has instances is rejected until those instances are retracted or retyped.

</consequence>

<consequence kind="risk">

M6 must amend this rule for atom-type refinements without weakening `refined_sound` for Value refinements; a careless amendment would reopen the `sub_of` bypass.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended (2026-12-01, M1 implementation): the `sub_of` condition also covers a Primitive object. A `sub_of` Link into a Primitive needs a subject that refines it, so `Person sub_of Str` is a `refinement` violation naming Person. Without it, Teen `refines` Str with Teen `sub_of` Int gives Int Values the type Str through Teen, and `refined_sound` fails; proving it found the gap ([[typing-rules#^refinement]], task 5.2 of add-typing).

- amends:: [[tg.md/adr/0037-value-refinement-link-types]] {since: "2026-12-01", note: "refined types classify Values only; sub_of into a refined type needs a refining subject"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: primary}
- motivated_by:: [[tg.md/adr/0007-one-declared-type]] {weight: secondary}
