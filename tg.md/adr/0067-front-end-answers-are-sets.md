---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Front-end answers are sets; ordering and slicing are request modifiers; no aggregation

SPARQL and Cypher queries return answer sets, ordering and slicing are applied to the answer set by the request, and aggregation is rejected.

## Context and Problem Statement

SPARQL and Cypher have bag semantics: `SELECT` and `RETURN` keep duplicate rows, and `COUNT` counts them. Metastrudel query answers are sets with no order ([ADR 0045](0045-query-answers-are-sets.md)), and the Datalog agreement law is stated over answer sets ([ADR 0015](0015-two-reasoning-engines.md)).

`ORDER BY`, `LIMIT` and `OFFSET` (`SKIP`) act on a sequence, which a `q:` program does not encode.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="sets-and-request-modifiers" outcome="chosen">

Every front-end query has set semantics: a plain `SELECT` or `RETURN` gives the same rows as `SELECT DISTINCT` or `RETURN DISTINCT`, and `UNION ALL` gives the same rows as `UNION`. SPARQL already allows this for `REDUCED`. Ordering, offset and limit form a request modifier, applied by the front-end to the answer set with a total order; they are not part of the stored query. Aggregates, `GROUP BY`, `HAVING`, `count(*)` and `collect` are rejected with `unsupported`.

</option>

<option id="reject-plain-select" outcome="rejected">

Accept only `SELECT DISTINCT` and `RETURN DISTINCT`. The semantics would be exact, but nearly every real query would be rejected for a keyword.

</option>

<option id="bag-semantics" outcome="rejected">

Add multiplicities to the query semantics. Every engine, the Datalog agreement law and the codec would change for the sake of two optional front-ends.

</option>

<option id="modifiers-in-q" outcome="rejected">

Add ordering and slicing types to the `q:` vocabulary. Order is meaningless inside a rule set, the vocabulary would grow types that only the top of a query may use, and M2's reserved ids would change.

</option>

## Decision Outcome

Chosen option: "sets-and-request-modifiers". The semantic-preservation law compares the translated query with the duplicate-free reference result.

With `ORDER BY`, the front-end orders the whole answer set before it slices, so it does not use the run's answer limit, whose choice of answers is unspecified (ADR 0045). Without `ORDER BY`, `LIMIT` k with `OFFSET` o may pass o + k as the run's answer limit and then drop the first o rows, since SPARQL and Cypher leave that choice open too; passing k alone would return only max(0, k − o) rows. A sort key must be a projected column (`order-by-unprojected`), because a key that is not projected has no single value per row once rows are projected and made distinct.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Translated queries run unchanged on both engines. Ordering with `LIMIT` is deterministic, because ties are broken on the whole row.

</consequence>

<consequence kind="bad">

A stored front-end query keeps its pattern but not its `ORDER BY` or `LIMIT`, which belong to the request. Counting needs the DSL or client code.

</consequence>

<consequence kind="risk">

A user who expects duplicate rows gets one. Each front-end lists this as a deviation, and conformance tests whose expected rows repeat are classified as such.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0045-query-answers-are-sets]] {weight: primary, note: "query answers are sets"}
- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: secondary, note: "the agreement law is over answer sets"}
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: secondary}
