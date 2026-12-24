---
type: Requirement
openspec: [typing]
---
# Checker rule ids

The single list of checker rule ids: a rule id here is the rule id a Checker's Violation carries. Category `fast` holds the typing rule ids of the FastChecker; category `tx` is filled at M6.

No checker rule id equals a kernel rule id from [[kernel-invariants]] or an id of another category, so the JSON format carries both as plain strings. This file ranks with the kernel invariants: a spec requirement that cites a rule adds scenarios, never conditions, and a condition missing here is a defect in this file ([[tg.md/adr/0027-proof-first-and-source-precedence]]).

- decided_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {aspect: "one list of checker rule ids, grouped by category"}

## Category fast

The typing rule ids: the ten rules the FastChecker (`checker("fast")`) judges at commit over the live set S after the delta. A "typing rule id" is a checker rule id of this category.

Terms used below. The type order `≤` is the reflexive, transitive closure of live `sub_of` and `refines` Links. A rule Link binds only the Signature that is its home; a rule homed in a Context that is not a Signature binds nothing. The rules of a closed Context M are its **rule table**: the union, over M's `conforms_to` Links c to s, of the rules and member cardinalities of the extension closure of s, with each Parameter read through its Binding on c. A rule of link type L is **applicable** to L and to every link type that descends from L by `sub_of`. "Typed in M" is derived typing (`typedB`), with the **carrier** named in each rule.

Two consequences are deliberate. Rule conflicts judge the type order, not instances, and every link type a rule applies to is judged, so a conflict between rules on `owner` is also reported for each subtype of `owner`: two types with no common lower type conflict even when a client means to add one later ([[tg.md/adr/0036-rule-intersection-and-conflicts]]). And adding a `domain` rule can narrow the checked set of a `card` rule and so remove a `card` violation; every other added rule only adds violations ([[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]]).

<rule id="allowed-type" strength="must">

In a closed Context M, every Member x of M whose declared type t is neither a prelude Element nor an element of declared type Parameter has, for each `conforms_to` Link c of M to s, some A with `t ≤ A`, where A is a type that is a Member of a Signature in the extension closure of s, or a Binding object on c. The prelude exemption is wide on purpose: Atoms of declared type Node, Edge, Context or Type enter any closed Context unchecked.

</rule>

<rule id="domain" strength="must">

In a closed Context M, for each Member Link l of M and each `domain` rule Link d of M's rule table applicable to l's declared type, the subject of l is typed in M by d's resolved type, with carrier l. The subject may lie outside M; it is typed by its declared type, `sub_of` and Bindings.

</rule>

<rule id="range" strength="must">

In a closed Context M, for each Member Link l of M and each `range` rule Link r of M's rule table applicable to l's declared type, the object of l (an Element or a Value) is typed in M by r's resolved type, with carrier l.

</rule>

<rule id="card" strength="must">

In a closed Context M, for each `card` rule Link k on a link type L in M's rule table, with interval `[lo, hi]`, and each x in the checked set, the number of Member Links of M whose declared type is at or below L and whose subject is x lies in `[lo, hi]`. The checked set is the subjects of Member Links of M whose type is at or below L, plus, when L has an applicable `domain` rule, every Member of M typed in M by all of them (carrier x). Links that are not Members of M are not counted.

</rule>

<rule id="member-card" strength="must">

In a closed Context M, for each member cardinality k of M's rule table (a `card` Link homed in a Signature on a Membership Link from that Signature to a type T, with a Parameter T read through its Binding), the number of Members x of M typed in M by T (carrier x) lies in k's interval.

</rule>

<rule id="binding" strength="must">

In a closed Context M, for each `conforms_to` Link c of M to s: each Parameter of the extension closure of s has exactly one Binding on c; every Binding on c has as its type such a Parameter and as its object a type that is not a Parameter; and no two `conforms_to` Links of M bind one Parameter to different objects. A rule naming a Parameter with no single Binding on c is not evaluated for c.

</rule>

<rule id="rule-conflict" strength="must">

For each Signature s and each closed Context M: for every live link type L with at least one applicable rule, the applicable `domain` types have a common lower type, the applicable `range` types have one, and the `card` intervals of the rules whose subject is exactly L intersect; and for every type T, the member cardinalities on T intersect. A lower type of a set is a live type at or below each of its members. A `card` rule on a supertype counts different Links, so it is not intersected with L's own. For a Signature, the rules are those of its own extension closure, and a set that names a Parameter is skipped.

</rule>

<rule id="foreign-parameter" strength="must">

For each Signature s, every `domain` or `range` rule Link homed in s, and every member cardinality of s, that names a Parameter names a Parameter of the extension closure of s.

</rule>

<rule id="refinement" strength="must">

Every type r that is the subject of a live `refines` Link or refinement predicate Link is not itself a Primitive, has at least one `refines` Link, does not reach itself through `refines`, and every type reached from r through `refines` that refines nothing is one Primitive p (its base primitive). Every `min_value`, `max_value` and `one_of` object on r is a Value of p; r has `length` Links only if p is Str, Iri or Bytes, and `pattern` Links only if p is Str or Iri. For every live `sub_of` Link from a to a type r that is a Primitive or has a base primitive, a reaches r through `refines`: a type enters a Value type (a Primitive or a refined type) by `sub_of` only if it refines it. Without the Primitive case, Teen `refines` Str with Teen `sub_of` Int would give Str Values the type Int, and Person `sub_of` Str would give Elements the type Str.

</rule>

<rule id="refined-instance" strength="must">

No live Element has as its declared type a Value type: a Primitive or a refined type (a type with a base primitive). A refined type classifies Values only. For a Primitive the kernel's `layer` rule already rejects such an Element; the typing rule repeats it so that `refined_sound` needs no kernel hypothesis.

</rule>

- decided_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {aspect: "rules bind by home"}
- decided_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {aspect: "typing rule ids and granularity"}
- decided_by:: [[tg.md/adr/0036-rule-intersection-and-conflicts]] {aspect: "rule-conflict and the type order"}
- decided_by:: [[tg.md/adr/0037-value-refinement-link-types]] {aspect: "refinement predicates and refinement"}
- decided_by:: [[tg.md/adr/0081-refined-value-types]] {aspect: "refined-instance and sub_of into a refined type"}
- decided_by:: [[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]] {aspect: "card intervals intersect on the exact link type; domain narrows card"}

## Granularity

Every typing violation has source `checker("fast")`, names its primary Element, then the related Elements sorted by id, and its Context when the rule has one. There is one violation per row instance.

For `domain`, `range` and `card` a row instance is one failing rule Link. `allowed-type`, `binding`, `member-card`, `refinement` and `refined-instance` have no rule Link of their own, so their row instance is the primary Element below. The FastChecker runs only when the kernel reports no violation.

| Rule | Primary element | Related elements | Context |
|---|---|---|---|
| `binding` | the `conforms_to` Link, when a Parameter lacks exactly one Binding on it | the Parameter and its Bindings on that Link | M |
| `binding` | the Binding, when its type is not a Parameter of the closure or its object is a Parameter | its object | M |
| `binding` | the Parameter, when two `conforms_to` Links of M bind it differently | its Bindings on M's `conforms_to` Links | M |
| `foreign-parameter` | the rule Link | the Parameter it names | the Signature |
| `rule-conflict` | the link type L (or the type T of member cardinalities) | the applicable rule Links of the conflicting kind | the Signature or M |
| `allowed-type` | the Member | its declared type | M |
| `domain`, `range` | the Member Link | the rule Link it fails | M |
| `card` | the subject | the `card` rule Link | M |
| `member-card` | the `card` Link of the member cardinality | — | M |
| `refinement` | the type (for a `sub_of` breach, the Link's subject) | — | — |
| `refined-instance` | the Element | its declared type | — |

- decided_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {aspect: "one violation per failing rule Link, else per primary Element"}

## Category tx

The checker rule ids of `metastrudel-tx`'s composed checker and its guards (M6, ADR 0035 amendment); the ElpiChecker's three and the guards' five are all produced by `metastrudel-tx` (add-certified-checking 7.1).

`TxRuleId` in `lean/Metastrudel/Graph.lean` names all eight (`external-shape`, `external-predicate`, `external-fails`, `external-budget`, `external-error`, `external-unavailable`, `ledger-write`, `ledger-scope`), and `RuleRef.tx` carries one in a Violation, after the kernel and typing rules in the key order.

| Rule id | Primary element | Related elements | Context |
|---|---|---|---|
| `external-shape` | the `external` Link, when it has not exactly one valid `mode` Link | — | — |
| `external-predicate` | the `external` Link whose checking predicate does not load | the predicate | — |
| `external-unavailable` | the `external` Link (guard, no reasoner), or the obligation's carrier (commit-mode, no reasoner) | the predicate; for a carrier, its refined type and the predicate, sorted | none; the obligation's Context |
| `external-fails`, `external-budget`, `external-error` | the obligation's carrier | its refined type and its checking predicate, sorted | the obligation's Context |
| `ledger-write` | the Element a client commit asserts or retracts against the Ledger | — | — |
| `ledger-scope` | the Element a Ledger commit asserts or retracts outside `chk:Ledger`, or asserts in it without being a Verdict Atom or a Verdict's own Link | — | — |

Source `checker "elpi"`. One violation per commit-mode obligation, and over the aggregate cap of 50,000,000 steps every commit-mode obligation is `external-budget` and none is judged, so the set does not depend on the order of the obligations.
