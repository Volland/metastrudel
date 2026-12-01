---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Every rule Link must hold, and rule conflicts are found wherever rules meet

Each `domain`, `range` and `card` Link is a separate requirement that must hold. A set of rules that no type can meet is a rule conflict, judged for each Signature and each closed Context the delta affects.

## Context and Problem Statement

[ADR 0013](0013-rules-scoped-by-home.md) says that rules from several Signatures combine by intersection, and that an empty intersection is an error raised when an `extends` or `conforms_to` Link is asserted.

It does not say how two rule Links of one Signature combine, what makes an intersection of types empty, or what happens when the intersection becomes empty later: through a new rule Link, a retracted `sub_of` Link or a new Binding. A rule that is checked only on `extends` and `conforms_to` can be broken by any of those, and the FastChecker would then judge Contexts against rules no Element can meet.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="all-hold-conflicts-everywhere" outcome="chosen">

Every rule Link is a requirement of its own, inside one Signature as across several: a Link in a closed Context must meet every `domain` and `range` rule that applies, and every `card` interval. Types are ordered by the reflexive, transitive closure of `sub_of` and `refines`. A set of `domain` (or `range`) types conflicts when no live type lies below all of them. A set of `card` intervals conflicts when their intersection is empty (amended by [ADR 0082](0082-card-on-exact-subject-and-domain-narrowing.md): only the intervals of rules whose subject is exactly the same link type are intersected). Conflicts are judged for every Signature the delta affects (its own rules and those of the Signatures it extends, leaving out rule sets that name a Parameter) and for every closed Context the delta affects (with Parameters resolved through its Bindings), under the typing rule `rule-conflict`.

</option>

<option id="union-within-signature" outcome="rejected">

Rule Links of one Signature combine by union, and only Signatures intersect. Adding a `domain` Link would then loosen a Signature, so a rule edit could make data valid that a client meant to reject, and "extending can only tighten" would hold across Signatures but not inside one.

</option>

<option id="check-on-extends-only" outcome="rejected">

Check intersections only when an `extends` or `conforms_to` Link is asserted, as ADR 0013 states. A later `sub_of` retract or rule Link could empty an intersection unnoticed.

</option>

<option id="extension-emptiness" outcome="rejected">

Call an intersection empty when no live Element is typed by all of its types. That depends on Data, so a rule conflict would appear or vanish with every Data write.

</option>

## Decision Outcome

Chosen option: "all-hold-conflicts-everywhere".

It keeps ADR 0013's raising points (an `extends` or `conforms_to` Link puts its Signature or Context in the affected set) and adds the others. A conflict judged on a Signature names that Signature as its Context, and one judged on a closed Context names the Context.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Adding a `range` or `card` rule Link, or an `extends` or `conforms_to` Link that brings no new `domain` rule, can only add violations (the law `conforms_antitone`, as restated by [ADR 0082](0082-card-on-exact-subject-and-domain-narrowing.md)), and a closed Context is never judged against rules that no type can meet. An added `domain` rule can narrow the subjects a `card` rule checks, so it can remove a violation (ADR 0082).

</consequence>

<consequence kind="bad">

A `sub_of` or `refines` change re-judges every Signature and closed Context whose rules name a type above it, which can be many.

</consequence>

<consequence kind="risk">

"No common lower type" is a statement about the type order, not about instances. Two types with no common subtype conflict even if a client intends to add one later; the client must add the subtype first.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0013-rules-scoped-by-home]] {since: "2026-12-01", note: "rule Links all hold; conflicts judged on every affected Signature and closed Context"}
- motivated_by:: [[concept-model#Concept model#Signature]] {weight: primary}
