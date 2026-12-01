# Proposal

> **Status: parked (2026-12-01).** The user decided to drop M7 for now. This change stays as a record and is not scheduled; its ADRs 0065–0069, 0089 and 0090 stay `proposed`. Revisit after M3 and M4 land. Round-3 review findings FE-01 to FE-18 are applied. Un-parking needs two interfaces that M3 and M4 do not offer yet (design.md, A9 and A10).

## Why

Milestone **M7 Front-ends** (`docs/predesign.md` §11): optional SPARQL and Cypher subsets that compile to `QueryGraph`. Users who know RDF or property-graph databases can ask Metastrudel questions in a language they already read, and tools that emit SPARQL or Cypher can talk to it, without a second stored form or a third engine.

[[tg.md/adr/0016-one-language-one-stored-form]] says users write only the Metastrudel DSL, while its own consequence plans these front-ends. This change settles that tension: a front-end is a read-only translator into a DSL program, which runs without being stored and is stored only on request, so the stored form and the semantics stay the DSL's. It also fixes how RDF and property-graph concepts land on Elements, what happens to bag semantics, nulls, numeric promotion and solution modifiers, and how each front-end is checked against a reference semantics.

## What Changes

- **ADRs 0065–0069, 0089 and 0090** (`tg.md/adr/`, status `proposed`):
  - [[tg.md/adr/0065-query-front-ends-are-translators]]: front-ends are pure, read-only translators into the DSL; one stored form, one semantics.
  - [[tg.md/adr/0066-foreign-graph-concepts-map-onto-elements]]: triples and relationships are Links, classes and node labels are derived typing, properties are Attribute links, `GRAPH` is a Context scope, IRIs name Elements.
  - [[tg.md/adr/0067-front-end-answers-are-sets]]: set semantics, ordering and slicing as request modifiers, no aggregation.
  - [[tg.md/adr/0068-front-end-values-follow-closed-primitives]]: literals map to the eight Primitives, no numeric promotion, no floats.
  - [[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]]: optional patterns compile to presence masks (bound flags) and scoped absence; only well-designed patterns are accepted, by the formal definition of Pérez et al. with safe filters.
  - [[tg.md/adr/0089-front-end-queries-run-unstored]]: a run takes the translated program as an unstored rule base; storing is an explicit request; auxiliary predicates are named by a hash of their own clauses (amends 0065).
  - [[tg.md/adr/0090-front-end-reference-semantics-by-projection]]: one triple per Link with its declared type, typing only for members, `GRAPH` within the request scope, names in the home library (amends 0066).
  - ADRs 0067, 0068 and 0069 carry round-3 amendment notes (paging with o + k and projected sort keys; the `!=` deviation and the Cypher literal table; the formal well-designedness definition).
- **Lean** (`lean/Metastrudel/Frontend/`, spec modules: total, no `partial`):
  - `Common.lean`: `FrontendError`, `Compiled` (DSL program, result shape, request modifiers), `ResultRow`, `auxName`, the result order, Kleene translation of filters, well-designedness.
  - `Proj.lean`: the RDF projection and the property-graph projection of a view and a scope.
  - `Sparql/{Ast,Lex,Parse,Print,Translate,Lift,Ref}.lean` and `Cypher/{Ast,Lex,Parse,Print,Translate,Lift,Ref}.lean`: the subset grammars, translation into the DSL AST, lifting back, and the reference evaluators.
  - `Export.lean` gains `metastrudel_frontend_compile`, `metastrudel_frontend_render` and `metastrudel_frontend_assemble` (byte buffers only; `assemble` works on one Answer at a time).
  - `metastrudel-ref` gains `frontend-eval` requests, which run `Sparql.Ref.eval` and `Cypher.Ref.eval` on a projection.
- **Rust**: a new crate `metastrudel-frontends` with `SparqlFrontend` and `CypherFrontend` (the M2 `Frontend` trait plus `compile_request` and `store_compiled`), unstored runs, streaming row assembly from bound flags, request modifiers, run outcomes and limits, and the result serialisers. It depends on `metastrudel-core`, `metastrudel-codec` and `metastrudel-lean-sys` only. `metastrudel-engine` gains `[frontend] impl = "sparql" | "cypher"` and the CLI gains `--lang`.
- **Test corpora**: `testvectors/frontends/sparql/` (W3C SPARQL 1.1 manifest and classification) and `testvectors/frontends/cypher/` (openCypher TCK manifest and classification), with test-only loaders for RDF data and TCK setup `CREATE` statements.
- Out of scope: writes of any kind, aggregation, `CONSTRUCT` / `DESCRIBE`, `BIND` / `VALUES` / sub-queries / `SERVICE`, recursive property paths and variable-length relationships, `WITH` / `UNWIND` / `CALL`, functions other than `BOUND`, arithmetic, query parameters, and SPARQL-star.

**Milestone and ADRs realised:** M7. It realises [[tg.md/adr/0016-one-language-one-stored-form]] (as amended here), [[tg.md/adr/0007-one-declared-type]] (labels are derived typing), [[tg.md/adr/0009-closed-primitives]] (no promotion), [[tg.md/adr/0010-negation-is-scoped-absence]] (`NOT EXISTS`, `MINUS`, the unmatched branch of an optional), [[tg.md/adr/0011-match-and-call]] (the translation emits only Match and Call), [[tg.md/adr/0028-global-view-is-a-scope]] (the default graph is the request scope), and the M3/M4 records it builds on: [[tg.md/adr/0045-query-answers-are-sets]], [[tg.md/adr/0046-scopes-do-not-accumulate]], [[tg.md/adr/0047-query-time-is-a-run-parameter]], [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]] and [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]].

**Departures from accepted ADRs**, each with its amending ADR in this change:

| Accepted ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0016-one-language-one-stored-form]] | users may also write read-only SPARQL and Cypher queries; they are translated into the DSL, so the stored form and the semantics are unchanged | [[tg.md/adr/0065-query-front-ends-are-translators]] |

**Lean theorems this change states.** All are to be proved in this change. The two soundness theorems may land as tracked `sorry`s (see tasks 5.4 and 5.5); while one stands, the requirements that cite it are verified at level `differential` only. The repository `sorry` count is reported:

| Theorem | Law |
|---|---|
| `compile_eq_encode` | compiling is the M2 encoder applied to the translation |
| `firstError_min` | the reported error is the first fault in source order within the first phase that finds a fault |
| `auxName_private` | two predicates share a hashed name only when they have the same clauses |
| `translate_guarded` | every Match or Call that a possibly unbound variable reaches is guarded by its flag |
| `resolveIri_literalId` | a `urn:metastrudel:id:` IRI is never passed to the resolver |
| `literal_total` | every accepted literal is a well-formed Value |
| `wellDesigned_check_iff` | the Bool check agrees with the well-designedness Prop |
| `kleene_sound` | T(φ) and F(φ) hold exactly when φ is true and false in three-valued logic |
| `resultOrder_total` | the result order is a strict total order on rows |
| `rdfProj_member`, `pgProj_member` | a projection holds only what members of the scope give |
| `sparql_translate_fragment`, `cypher_translate_fragment` | every translation is a non-recursive, safe Datalog-fragment program |
| `sparql_translate_rename`, `cypher_translate_rename` | consistent renaming of variables does not change the translation up to α |
| `sparql_lift_translate`, `cypher_lift_translate` | lifting a Compiled query and translating again gives the same Compiled query (program, shape and modifiers) |
| `sparql_translate_sound`, `cypher_translate_sound` | the translated query's row set equals the reference evaluator's rows as a Finset, the reference taking the name table |

## Capabilities

### New Capabilities

- `frontends`: the SPARQL and Cypher subsets, the mapping of their constructs onto Elements, Contexts and scopes, translation into DSL programs, optional patterns and three-valued filters, set semantics and request modifiers, reference projections and semantic preservation, printing back, result serialisation, error reporting, and the conformance corpora.

### Modified Capabilities

(none in this change: front-ends use the `query-codec`, `query` and reasoning capabilities through the interfaces listed in design.md, Interfaces assumed. Two of them, A9 (an M4 solve over a supplied, unstored rule base) and A10 (an M3 run of one query clause over that rule base), are not in the M3 and M4 drafts and must be added to those capabilities before M7 is un-parked.)

## Impact

- **New code:** `lean/Metastrudel/Frontend/**`, `crates/metastrudel-frontends`, `testvectors/frontends/**`, and front-end requests in `metastrudel-ref`.
- **New dependencies:** none in Lean. Rust: none beyond the workspace (`serde_json` exists). The W3C SPARQL 1.1 test suite (W3C Software and Document License) and the openCypher TCK (Apache 2.0) are vendored as test data with their licences.
- **Depends on:** M2 `add-query-codec` (the encoder, `q:` vocabulary, the `Frontend` trait, the name resolver), M3 `add-query-engine` (query semantics, scopes, `AsOf` runs, comparison builtins) and M4 `add-reasoning` (Calls of auxiliary predicates on the Datalog engine, over a supplied rule base). See design.md, Interfaces assumed; A9 and A10 are required before un-parking.
- **Docs and graph sections touched** (from `tg search`):
  - `[[concept-model#Concept model#Stored queries]]` explains that front-end queries are stored queries, and gets a `decided_by::` edge to ADR 0065; it lists `frontends` in its `openspec:` frontmatter.
  - `[[concept-model#Concept model#Scope and absence]]` gains the `GRAPH` and `NOT EXISTS` reading.
  - `CONTEXT.md` gains the terms under Glossary additions.
  - `docs/predesign.md` §7.4 and §11 M7 are marked as history once the spec is archived.
- **Decisions and constraints binding the area** (from `tg cypher` over `motivated_by`, `constrains` and `contradicts`): [[tg.md/adr/0016-one-language-one-stored-form]], [[tg.md/adr/0009-closed-primitives]], [[tg.md/adr/0010-negation-is-scoped-absence]], [[tg.md/adr/0011-match-and-call]], [[tg.md/adr/0015-two-reasoning-engines]]; `[[constraints#Constraints#lean-elpi literal set]]` (no float for Dec) and `[[constraints#Constraints#lean-elpi trust boundary]]` (verified claims stop at the codec). No `contradicts` edge touches the area.
- **Requirements added** (all in `[[openspec:frontends]]`, 44 requirements): Front-ends translate into the DSL; Front-ends are read-only; Front-end queries run unstored; Auxiliary predicates are private to their query; SPARQL subset; Cypher subset; Compile errors; First fault is reported; IRIs denote Elements; Names resolve to one Element; Literals map to Primitives; Unsupported literals are rejected; Patterns map to Links; Cypher relationship patterns; Property paths expand into patterns; Class and label patterns are derived typing; Cypher properties are Attribute links; GRAPH is a scope; Translations are safe Datalog; Optional patterns compile to presence masks; Optional patterns are well-designed; Absence patterns; Existence patterns; Filters use three-valued logic; Comparisons follow closed primitives; Answers are sets; Aggregation is rejected; Ordering and slicing are request modifiers; Result order; Requests carry scope and time; Results carry the run outcome; Front-end limits; RDF projection; Property-graph projection; Reference evaluators; SPARQL semantic preservation; Cypher semantic preservation; Variable names do not change identity; Printing back; Rendering outside the image; SPARQL result format; Cypher result format; SPARQL conformance corpus; Cypher conformance corpus.

## Glossary additions

To be added to `CONTEXT.md` in this change (task 1.3):

- **Front-end**: a translator from a foreign query notation (SPARQL or Cypher) into a Metastrudel DSL program. It is read-only and never a stored form. _Avoid_: query language (generic), dialect.
- **Compiled query**: what a front-end returns: a DSL program, its result shape and its request modifiers.
- **Request modifier**: ordering, offset or limit applied by a front-end to the answer set of one run. It is part of the request, never of the stored query. _Avoid_: solution modifier (that is SPARQL's term for the source syntax).
- **Presence mask**: which projected variables a result row binds, carried as one bound flag per variable. _Avoid_: binding shape (a **Binding** fills a Parameter), null value, null marker.
- **Result row**: one row of a front-end result: per projected column, a Term or unbound. It is assembled from one **Answer** of the entry predicate. _Avoid_: tuple, solution (SPARQL's word, for source syntax only); use **Answer** for what a query run returns.
- **Projection** (RDF projection, property-graph projection): the view of one scope at one time as an RDF dataset or a property graph, used only to define and test a front-end's meaning. _Avoid_: export, mapping.
- **Well-designed**: a pattern in which, for every optional part, each variable of that part that also occurs outside it, in a triple pattern, path or `GRAPH` term, occurs in the part it is optional to (Pérez, Arenas and Gutierrez). Occurrences in filters do not count.
- Note under _Flagged ambiguities_: the words named graph, triple pattern, label, relationship, property and null name front-end source syntax only. In Metastrudel terms they are a Context scope, a Match, derived typing, a Link, an Attribute link and an unbound variable.
