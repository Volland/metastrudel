# Proposal

## Why

`add-query-frontends` (milestone M7) implements and tests the SPARQL and Cypher front-ends. Six of its tasks are still open: the proofs about the translators, and printing a compiled query back in its own language, which so far covers only flat SPARQL queries. Each is a large piece of work. They move here so that `add-query-frontends` can be archived.

The proofs are not a formality: preparing the first one (2026-12-23) showed that the SPARQL translator returned wrong rows for some accepted queries with nested groups. That is fixed; see `notes.md` of `add-query-frontends`.

## What Changes

- **Safe Datalog**: `sparql_translate_fragment`, `sparql_translate_rename`, `translate_guarded` and their Cypher twins.
- **Printing back**: `lift` for both translators, checked by compiling what it reads. A rendered text is proved to compile to the same query (`renderFor_compile`); a query with no text found is refused. That every translated query prints back, the first aim, is not proved and was dropped (see `notes.md`).
- **Semantic preservation**: `sparql_translate_sound` and `cypher_translate_sound`.

Code changes only for `lift`, and where a proof shows a translator to be wrong.

## Capabilities

### Modified Capabilities
- `frontends`: adds the requirements Printing back and A query with no text found is refused. The other proofs add `verifies:: … {level: proof}` annotations to requirements that exist.

## Impact

`lean/Metastrudel/Frontend/`.
