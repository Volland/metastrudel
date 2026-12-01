---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One language, one stored form; engines are backends

Users write one language, every query is stored as the q: metagraph, and engines are backends below it.

## Context and Problem Statement

Metastrudel has its own DSL whose queries and rules are stored as metagraphs ([ADR 0011](0011-match-and-call.md), [ADR 0012](0012-content-addressed-ids.md)).

ADR 0014 (lean-elpi) and ADR 0015 (native Datalog) then added two reasoning engines. Without an explicit rule, each engine could pull in its own syntax or storage, and the homoiconic DSL would erode.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="one-language" outcome="chosen">

There is one surface language, the Metastrudel DSL (Elpi syntax plus Metastrudel vocabulary), and one canonical stored form, the `q:` metagraph. Engines are interchangeable backends below it, chosen per rule SCC. Datalog has no syntax of its own: it consumes decoded `q:` rules, and the Datalog fragment is a subset of the DSL.

</option>

<option id="datalog-surface" outcome="rejected">

A separate Datalog surface language. Users would learn two languages for one database, and the same rule would have two spellings.

</option>

<option id="engine-specific-storage" outcome="rejected">

Engine-specific stored forms, or stored raw Elpi text. Stored queries would no longer be queryable, typed or content-addressed data.

</option>

## Decision Outcome

Chosen option: "one-language". `Datalog.lean` defines the Datalog semantics over decoded `q:Clause`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A new engine or front-end (SPARQL/Cypher at M7) never changes the stored form. Queries stay queryable, versioned and content-addressed regardless of who runs them.

</consequence>

<consequence kind="bad">

Both engines need a decoder from the `q:` metagraph: `Codec.lean` for lean-elpi, and a Rust decoder for Datalog. The Rust decoder must agree with Lean's on the Datalog fragment, which is checked differentially.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0065](0065-query-front-ends-are-translators.md) and, through it, [ADR 0089](0089-front-end-queries-run-unstored.md): front-end queries run unstored, and storing one is an explicit request.

- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: primary}
