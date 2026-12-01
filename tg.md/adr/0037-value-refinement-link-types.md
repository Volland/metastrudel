---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Value refinements are five prelude Link types on the refined type

A refinement's predicate is a set of Links from the refined type, one prelude Link type per predicate form: `min_value`, `max_value`, `one_of`, `length` and `pattern`.

## Context and Problem Statement

[ADR 0031](0031-meta-link-shapes-and-frozen-families.md) shapes `refines` as type → type and says that the predicate attaches at M1 through a prelude Link type added then. [ADR 0005](0005-parameterised-signatures.md) allows a type to depend on a Value only through refinement by a decidable predicate.

M1 must fix how a predicate is stored. It is Meta data, so the kernel checks its shape, and the prelude can only grow at a milestone. The predesign lists four forms: range, enum, length and regex.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="one-link-type-per-form" outcome="chosen">

Five prelude Link types, ids 29–33: `min_value` and `max_value` (object: a Value), `one_of` (object: a Value; several `one_of` Links form one set), `length` (object: a Str `min..max`, the `card` syntax) and `pattern` (object: a Str in the M1 pattern syntax). The subject of each is an atom type. A Value has a refined type R when it has every type R `refines` and meets every predicate Link on R. In M1, every `refines` chain must end at one Primitive.

</option>

<option id="one-predicate-string" outcome="rejected">

One prelude Link type whose object is a Str in a small predicate language (`"range 1..10"`). Bounds and enum members would be written as text and parsed again, so an Int bound could not be compared with an Int Value without a second literal syntax.

</option>

<option id="predicate-atoms" outcome="rejected">

A predicate is an Atom (`Pred`) with Links for its parts, linked from the refined type. It is more general, but each predicate needs a home and an identity, and the kernel would have to check a structure instead of a Link.

</option>

## Decision Outcome

Chosen option: "one-link-type-per-form".

The kernel's `meta-shape` table gains a row for each new Link type, and an unparsable `length` or `pattern` object is rejected by the kernel, as a malformed `card` already is. Whether a bound's Primitive matches the refined type's base Primitive needs the `refines` chain, so the FastChecker judges it under the typing rule `refinement`. Id 34 is left free for the External predicate Link type of M6.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Refinements are queryable data with typed bounds ("which types allow Values above 100?"), and the kernel never stores an unparsable predicate.

</consequence>

<consequence kind="bad">

The prelude grows from 32 to 37 Elements, so the prelude vector, `prelude_wf` and the Rust prelude table change.

</consequence>

<consequence kind="risk">

A predicate form beyond these five (for example, a Dec scale) needs another prelude Link type, and therefore another prelude change.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0081](0081-refined-value-types.md): a refined type classifies Values only, and `sub_of` into a refined type needs a subject that refines it. Amended by [ADR 0064](0064-external-predicates-are-prelude-links.md): id 34 is `external`, and a type may refine an atom type with External predicates only.

- amends:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {since: "2026-12-01", note: "the predicate Link types that refine a type"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: primary}
- motivated_by:: [[tg.md/adr/0009-closed-primitives]] {weight: secondary}
