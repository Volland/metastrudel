---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Derived facts are answers, not stored elements

A derived fact is an answer tuple computed for one solve from one view. It is never asserted, has no id, home or time, and is not cached across views.

## Context and Problem Statement

M4 adds rule-defined predicates, so a query can derive facts (for example, every pair in the transitive closure of `depends_on`) that no element states.

Storing them would make them Elements, with an id, a home, a declared type and a transaction interval, which a retract of any premise must then invalidate. Not storing them means every query recomputes them. The choice fixes what a derived fact is in the data model, and it is hard to undo once clients rely on either.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="answers-only" outcome="chosen">

A derived fact exists only as an answer of one solve: a tuple of Terms for a predicate, in a scope, computed from the elements visible in one view. The reasoners never call a write transaction, and a derived fact never enters a kernel check, a scan or a content id. A reasoner may keep derived facts in memory for the length of one solve, and nowhere else.

</option>

<option id="materialise-in-store" outcome="rejected">

Assert derived facts as Links homed in the rule set's context, maintained incrementally at each commit. Every commit would have to run every rule set, a retract would cascade through derivations the kernel does not know about, and a derived Link would need a declared type and a home that no user chose.

</option>

<option id="cache-per-view" outcome="deferred">

Cache the relations of a rule set per (rule set, scope, view) across solves. It is sound, because answers depend only on the view, but invalidation and memory bounds need their own design. Deferred until a benchmark shows the need; it then needs its own ADR.

</option>

## Decision Outcome

Chosen option: "answers-only". Because a derived fact depends only on the view, the as-of model of the store carries over unchanged: a query as of t derives from what was visible at t, and nothing a later commit writes changes it.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The kernel, the store and the commit path do not change at M4. Time travel over derived facts is free: run the same query against an older view.

</consequence>

<consequence kind="bad">

Recursive rule sets over large graphs are recomputed by every query. The semi-naive Datalog engine keeps that cost proportional to the new tuples per round, but there is no reuse across queries.

</consequence>

<consequence kind="risk">

Users may expect `p X Y` to be scannable like a stored Link. Documentation must say that a derived predicate is only reachable through a Call.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0016-one-language-one-stored-form]] {weight: primary, note: "rule sets are stored; their answers are not"}
- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: secondary, note: "answers are judged in a snapshot"}
