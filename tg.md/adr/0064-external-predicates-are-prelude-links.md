---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# An External predicate is a prelude external Link with a mode, and may refine an atom type

The External predicate is a Link of the prelude link type `external` (id 34) from the refined type to a checking predicate, with one `chk:mode` Link. Only External predicates may refine a type that is not a Primitive.

## Context and Problem Statement

[ADR 0037](0037-value-refinement-link-types.md) stores the decidable refinement forms as prelude Link types, leaves id 34 for the External predicate, and requires every `refines` chain to end at a Primitive in M1.

The predesign's `External(rule_id, mode)` needs a stored form, and user typing rules are mostly about Elements, not Values.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="prelude-link-and-mode" outcome="chosen">

`external` (prelude id 34), subject an atom type, object the checking predicate, kernel-checked by a `meta-shape` row. The mode is one `chk:mode` attribute Link on it, Str `commit N` with N in 1..10,000,000 or `offline N` with N in 1..1,000,000,000 (amended in round 3: the offline budget joined the mode), which `metastrudel-tx` checks (`external-shape`). A refined type whose chain ends at a non-Primitive atom type may carry only External predicates; the five decidable forms keep their Primitive chain.

</option>

<option id="two-prelude-links" outcome="rejected">

A second prelude Link type for the mode. The kernel would check the mode too, but the prelude would grow again for a value only the checkers read, and id 35 was not reserved.

</option>

<option id="mode-in-object" outcome="rejected">

One Link whose object is a Str holding both the predicate id and the mode. The predicate would be named by text, not referenced, so retracting it would not touch the refinement, and queries could not join on it.

</option>

<option id="values-only" outcome="rejected">

Keep External predicates on Primitive chains only. User typing rules over Elements, the main reason for the ElpiChecker, would have no place to attach.

</option>

## Decision Outcome

Chosen option: "prelude-link-and-mode". The prelude grows by one Element, `external`. `refines` on atom types was already allowed by the kernel's `meta-shape` table, so only the typing rule `refinement` relaxes.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

External predicates are queryable data, versioned like any rule Link, and the checking predicate is referenced by id, not named by text.

</consequence>

<consequence kind="bad">

The mode is checked by `metastrudel-tx`, not by the kernel, so a store used without `metastrudel-tx` can hold a malformed mode. Such a predicate is deferred with mode `commit 0` (`modeOf`), and the ElpiChecker reports every obligation on it as `external-budget` without running the predicate; `#guard`s on `modeOf` and `refJudge` pin this, and the requirement "Budget exhaustion rejects the commit" has the scenario.

</consequence>

<consequence kind="risk">

Retracting the checking predicate cascades to the `external` Link, which removes the check from the refined type. It is a schema change like retracting a `range` Link, visible in history, and it makes every Verdict on that predicate's obligations orphaned and retracted at the next drain.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amends [ADR 0005](0005-parameterised-signatures.md), which limits Refines to decidable predicates: an External predicate is undecidable and attaches through `refines`. Amends [ADR 0081](0081-refined-value-types.md): a refined atom type classifies Elements, an Element of such a type has the type only when its External predicates hold, and `sub_of` into a refined atom type stays rejected unless its subject refines it. The offline budget is part of the mode (`offline N`), so raising it changes the obligation and no store setting reaches an offline outcome.

- amends:: [[tg.md/adr/0037-value-refinement-link-types]] {since: "2026-12-01", note: "adds `external` at id 34 and allows External refinements of atom types"}
- amends:: [[tg.md/adr/0005-parameterised-signatures]] {since: "2026-12-01", note: "Refines may carry an undecidable External predicate"}
- amends:: [[tg.md/adr/0081-refined-value-types]] {since: "2026-12-01", note: "refined atom types classify Elements through External predicates"}
- motivated_by:: [[tg.md/adr/0039-external-refinements-fail-closed]] {weight: primary, note: "the deferral M6 must store"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: secondary, note: "anything stronger than the decidable fragment is opt-in"}
