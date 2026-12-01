---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Query time is a run parameter: one view per run

A query is evaluated against exactly one read view, whose time the caller gives when the run starts. A stored query carries no time.

## Context and Problem Statement

M3 must make queries bitemporal (`docs/predesign.md` §11). The store already offers views as of a transaction time, bitemporal views and the view as of now ([ADR 0023](0023-bitemporal-time-model.md)).

A time could live in three places: in the stored query, in each goal, or in the request that runs the query. Stored queries are content-addressed and timeless ([ADR 0029](0029-content-addressed-elements-are-timeless.md)), so a time written into one changes its id. Goals at different times would join versions from several views in one answer.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="run-parameter" outcome="chosen">

A run takes one `AsOf` (a transaction time, a bitemporal time, or now). The executor opens one view for it, resolving now once, and every goal reads that view. The same stored query asked at two times is two runs.

</option>

<option id="stored-time" outcome="rejected">

The time is part of the stored query. "The same question at another time" would be a different stored element with a different id, and caching by id would stop working.

</option>

<option id="temporal-goals" outcome="deferred">

A goal form `at T |- G` that judges G in another view, so one query can compare two times ("in team42 last year but not now"). It needs joins across views and a semantics for time variables. Deferred until the language needs it; M3 answers such a question with two runs.

</option>

## Decision Outcome

Chosen option: "run-parameter". `eval` takes the graph, one `AsOf` and the query, and `eval_commit_past` shows that a run as of a past time gives the same answers after later commits.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A run sees one consistent snapshot, even while other transactions commit, and a stored query keeps one id whatever time it is asked at.

</consequence>

<consequence kind="bad">

Questions across two times need two runs and client-side comparison until temporal goals exist.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {weight: primary, note: "the three view kinds"}
- motivated_by:: [[tg.md/adr/0026-store-isolation]] {weight: secondary, note: "views are pinned and bounded by the last commit"}
- motivated_by:: [[tg.md/adr/0029-content-addressed-elements-are-timeless]] {weight: secondary, note: "stored queries are timeless"}
