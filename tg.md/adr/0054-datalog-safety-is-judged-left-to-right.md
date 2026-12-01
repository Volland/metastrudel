---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Datalog-fragment safety is judged in stored order

A clause is in the Datalog fragment only if every variable of a negated goal or a comparison is bound by an earlier positive goal in the clause's stored order, and every head variable is bound by some positive goal.

## Context and Problem Statement

[ADR 0015](0015-two-reasoning-engines.md) requires the Datalog engine and lean-elpi to return the same answer set on the Datalog fragment wherever lean-elpi terminates.

Bottom-up Datalog ignores goal order, so the classic safety condition is order-free. lean-elpi runs a body left to right, and `not G` with an unbound variable flounders: it answers a different question. A clause such as `p X :- not (q X), r X.` is safe for Datalog and wrong on lean-elpi, so the agreement law would be false on it.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="ordered-safety" outcome="chosen">

Judge safety in the stored conjunction order (the `q:pos` order on `q:body`). A clause that is safe only after reordering is outside the fragment, so its SCC routes to lean-elpi, and the router reports a `floundering-risk` note naming the clause and variable. The surface printer shows the order, so the fix is visible to the user.

</option>

<option id="reorder-for-elpi" outcome="rejected">

Keep order-free safety and have the lean-elpi reasoner reorder fragment clauses before loading them. The stored order is semantic outside the fragment (cuts), so a reordering pass would have to prove it only touches cut-free clauses, and the program lean-elpi runs would differ from the one the user wrote.

</option>

<option id="order-free-accept-gap" outcome="rejected">

Keep order-free safety and exclude unsafe-on-elpi programs from the agreement law. The law would then have an exception users cannot see.

</option>

## Decision Outcome

Chosen option: "ordered-safety". The fragment check is a Bool function in `Datalog.lean` with a `check_iff` theorem, so both engines and the router judge the same clauses.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The agreement law holds on the whole fragment, with no hidden exception.

</consequence>

<consequence kind="bad">

Some clauses that textbook Datalog accepts run on lean-elpi until the user reorders their goals.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: primary, note: "the agreement law"}
- motivated_by:: [[tg.md/adr/0011-match-and-call]] {weight: secondary, note: "conjunction order is stored"}

Amended by [ADR 0076](0076-safety-is-order-free-and-equality-binds.md): `X = t` binds X when exactly one side is unbound and counts as a binder; `!=`, `<` and `=<` still need both sides bound, and the scope of `M |- G` must be bound earlier in the enclosing conjunction. Stored-order judgment is unchanged for rule clauses.
