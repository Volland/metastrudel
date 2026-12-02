---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Hypothetical clauses have their own atom type and are never rules of a predicate

A clause assumed by `=>` is a `q:HypClause` atom, not a `q:Clause`; the clauses of a predicate are the live `q:Clause` atoms of its home whose head Calls it, read through the codec's `clausesOf`.

## Context and Problem Statement

M2 encoded `Hs => G` as a `q:Hyp` whose `q:assume` Links point at ordinary `q:Clause` atoms of home h, with a `q:Pred` head.

[ADR 0051](0051-predicate-clauses-are-homed-with-their-predicate.md) makes the clauses of p the visible `q:Clause` atoms whose head Calls p and whose home is p's home. So the clause assumed in `p X :- (q X :- r X) => s X.` became a global rule of q, and every Call of q answered as if it held everywhere.

M4 also needs to decode single clauses, while M2 decoded only from a `q:Program` root, and M4's Rust side would have scanned `q:` Elements, which [ADR 0043](0043-one-lean-decoder-and-a-canonical-query-ast.md) forbids.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="hyp-clause-type" outcome="chosen">

Hypothetical clauses get their own atom type `q:HypClause`, a new id (32788) from the free part of the shipped `q:` range, with the same key marks as `q:Clause` (`q:head`, and `q:body` `0..*`) and a `sub_of` Link to Context. `q:assume` points to `q:HypClause` atoms only; decode reports a `q:Clause` there, or a `q:HypClause` anywhere else, as `malformed-node`. The clauses of p are the live `q:Clause` atoms (never `q:HypClause`) whose head Calls p and whose home is p's home. The codec gains `decodeClause H h c g` and `clausesOf H h p g`, with the law that `clausesOf` returns exactly the decoded `q:Clause` atoms of g homed in h whose head pred is p, and M4 builds its rule base from `clausesOf` instead of scanning `q:` Elements.

</option>

<option id="program-membership" outcome="rejected">

Keep one clause type and define a rule of p as a `q:clause` member of a live `q:Program`. Every rule-base read would first find the live programs of the home and walk their clause Links, and a clause shared by two programs would need both to be retracted before it stops being a rule. It also leaves a hypothetical clause indistinguishable from a rule by its type.

</option>

<option id="hyp-flag" outcome="rejected">

Mark hypothetical clauses with a Bool key Link on `q:Clause`. A missing flag and a false flag would be two encodings of one clause, which breaks canonical encoding, as in [ADR 0044](0044-match-type-slot-exact-or-with-subtypes.md).

</option>

## Decision Outcome

Chosen option: "hyp-clause-type". The type of a clause atom says whether it is a rule, so a scan by type finds every rule, and nothing assumed under `=>` leaks into a predicate's definition.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The rule base of a predicate is a pure function of the live `q:Clause` atoms of its home, decoded by the one Lean decoder, and a hypothetical clause can never change a Call outside its `=>`.

</consequence>

<consequence kind="bad">

The vocabulary grows by five Elements (the type, its `sub_of` Link, two key marks and a `card` Link), so the shipped table, the base version of [ADR 0072](0072-base-version-on-disk.md) and every test corpus change. The same clause text has two ids, one as a rule and one as an assumption.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]] {since: "2026-12-01", note: "the clauses of a predicate are its live q:Clause atoms, never q:HypClause"}
- amends:: [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]] {since: "2026-12-01", note: "rule bases come from the codec's clausesOf"}
- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: primary, since: "2026-12-01"}
