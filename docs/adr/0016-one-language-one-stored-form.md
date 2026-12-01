---
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One language, one stored form; engines are backends

## Context and Problem Statement

Nestor has its own DSL whose queries and rules are stored as metagraphs ([ADR 0011](0011-match-and-call.md), [ADR 0012](0012-content-addressed-ids.md)). ADR 0014 (lean-elpi) and ADR 0015 (native Datalog) then added two reasoning engines. Without an explicit rule, each engine could pull in its own syntax or storage, and the homoiconic DSL would erode.

## Considered Options

<option id="one-language" outcome="chosen">

There is one surface language, the Nestor DSL (Elpi syntax plus Nestor vocabulary), and one canonical stored form, the `q:` metagraph. Engines are interchangeable backends below it, chosen per rule SCC. Datalog has no syntax of its own: it consumes decoded `q:` rules, and the Datalog fragment is a subset of the DSL.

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

<consequence kind="good">

A new engine or front-end (SPARQL/Cypher at M7) never changes the stored form. Queries stay queryable, versioned and content-addressed regardless of who runs them.

</consequence>

<consequence kind="bad">

Both engines need a decoder from the `q:` metagraph: `Codec.lean` for lean-elpi, and a Rust decoder for Datalog. The Rust decoder must agree with Lean's on the Datalog fragment, which is checked differentially.

</consequence>

## More Information

- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: primary}
