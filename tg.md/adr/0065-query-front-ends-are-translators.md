---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Query front-ends are read-only translators into the Metastrudel DSL

SPARQL and Cypher front-ends translate a query into a Metastrudel DSL program, which the M2 codec stores as the `q:` metagraph. They add no stored form, no semantics and no write path.

## Context and Problem Statement

[ADR 0016](0016-one-language-one-stored-form.md) says users write only the Metastrudel DSL, and its consequence promises that SPARQL and Cypher front-ends (M7) never change the stored form. Read literally, the first sentence forbids the front-ends that the second one plans for.

Milestone M7 needs SPARQL and Cypher subsets that compile to `QueryGraph`. We must decide what a front-end produces, which language defines its meaning, and whether it may write.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="translate-to-dsl" outcome="chosen">

A front-end is a pure function from its source text to a Metastrudel DSL program (the lean-elpi AST that the DSL parser also produces), followed by the one M2 encoder. The meaning of a front-end query is the meaning of its translation, and the stored form is the `q:` metagraph of that translation. Front-ends accept queries only: no SPARQL Update, no Cypher `CREATE`, `MERGE`, `SET`, `DELETE` or `REMOVE`, and no rules or signatures. The translation can always be shown as DSL text, so a user can see what a foreign query means.

</option>

<option id="compile-direct-to-q" outcome="rejected">

Each front-end emits `q:` elements directly. It would be a second encoder beside `Codec.lean`, with its own content-id and round-trip obligations, and the two could disagree on the id of the same query.

</option>

<option id="store-source-text" outcome="rejected">

Store the SPARQL or Cypher text and translate it at run time. Stored queries would stop being queryable, typed and content-addressed data, which is what ADR 0016 rejects as engine-specific storage.

</option>

<option id="front-end-engines" outcome="rejected">

Run SPARQL and Cypher on engines of their own. Engines never define syntax ([ADR 0015](0015-two-reasoning-engines.md), ADR 0016), and a third engine is excluded.

</option>

## Decision Outcome

Chosen option: "translate-to-dsl". ADR 0016 is amended: "one language" means one stored form and one semantics, the DSL's.

SPARQL and Cypher are read-only input notations translated into the DSL. Users still write rules, signatures and writes only in the DSL.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A front-end query runs on the same planner and engines as any DSL query. A front-end query that the caller asks to store is a stored query like any other: content-addressed, queryable and versioned, and the codec's round-trip theorem covers it with no new encoder. Running does not store it ([ADR 0089](0089-front-end-queries-run-unstored.md)).

</consequence>

<consequence kind="bad">

A front-end can express only what the DSL expresses. SPARQL and Cypher features with no DSL counterpart (aggregation, bag results, unbounded paths) are rejected rather than emulated.

</consequence>

<consequence kind="risk">

Users may read SPARQL or Cypher results with W3C or openCypher expectations. Each front-end publishes its deviations, and the translated DSL text is always available.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0089](0089-front-end-queries-run-unstored.md) (2026-12-01): a run takes the translated program as a supplied rule base that is not stored, storing is a separate explicit request, and auxiliary predicates are named by a hash of their own clauses.

- amends:: [[tg.md/adr/0016-one-language-one-stored-form]] {since: "2026-12-01", note: "SPARQL and Cypher are read-only notations translated into the DSL; one stored form and one semantics"}
- motivated_by:: [[tg.md/adr/0016-one-language-one-stored-form]] {weight: primary}
- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: secondary}
