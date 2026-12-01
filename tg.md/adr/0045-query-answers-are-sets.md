---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Query answers are sets, with no order and no duplicates

The result of a query is a set of answers. The executor returns each answer once, in no fixed order, and a limit returns some subset of that size, marked as truncated.

## Context and Problem Statement

M3 adds the planner and executor (`docs/predesign.md` §8.2). Before any engine runs a query, the result has to be defined so that two plans, two stores and the Lean reference can be compared.

Join order and access paths change the order in which answers appear, and a projection onto the answer variables can produce the same answer from several witnesses. The two reasoning engines are already required to agree on answer sets ([ADR 0015](0015-two-reasoning-engines.md)), so the Match-only engine of M3 must fit the same notion.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="sets" outcome="chosen">

An answer assigns a Term to each answer variable, and the result is the set of answers. The executor removes duplicates as it streams, in no specified order. A run with an answer limit k returns min(k, n) distinct answers of the n in the set and marks the run as truncated when it stopped early. Which answers a limit returns is not part of the contract.

</option>

<option id="bags" outcome="rejected">

Bag semantics, with one answer per witness, as SQL and Cypher do. Multiplicities depend on how many witnesses each existential variable has, which differs between the Datalog engine and lean-elpi, so the agreement law of ADR 0015 could not be stated on the same results.

</option>

<option id="canonical-order" outcome="rejected">

Always return answers in a canonical order (by answer variable, then by Term order). Limits would then be deterministic, but every run would have to materialise and sort all answers before returning the first, so no run could stream.

</option>

## Decision Outcome

Chosen option: "sets". The Lean `eval` returns a sorted list without duplicates, read as a set, and every comparison between Rust and `metastrudel-ref` compares sets. A truncated run is checked by inclusion and size, never by equality.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every plan for a query has the same result, so the planner may reorder joins freely, and one law (`plan_preserves_answers`) covers every plan.

</consequence>

<consequence kind="bad">

Duplicate removal keeps every answer returned so far in memory, so a run's memory grows with the number of distinct answers it has returned.

</consequence>

<consequence kind="risk">

A front-end with bag or ordered semantics (SPARQL or Cypher subsets, M7) must express counting and ordering explicitly. Pagination by limit is not stable between runs.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: primary, note: "the agreement law is on answer sets"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: secondary, note: "a differential oracle needs a result independent of iteration order"}

*Amended by [ADR 0075](0075-outcomes-compose-and-faults-end-runs.md):* a run is truncated as soon as it has returned as many answers as its limit, whether or not more exist ("stopped early" above means this). A store fault ends a run `failed`, and the answers returned before it are answers of the query. When several outcomes apply, failed wins over cancelled, exhausted, truncated and complete, in that order.
