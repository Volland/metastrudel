# Proposal

## Why

`add-query-frontends` (milestone M7) implements and tests the SPARQL and Cypher front-ends. Six of its tasks are still open: the proofs about the translators, and printing a compiled query back in its own language, which so far covers only flat SPARQL queries. Each is a large piece of work. They move here so that `add-query-frontends` can be archived.

The proofs are not a formality: preparing the first one (2026-12-23) showed that the SPARQL translator returned wrong rows for some accepted queries with nested groups. That is fixed; see `notes.md` of `add-query-frontends`.

## What Changes

- **Safe Datalog**: `sparql_translate_fragment`, `sparql_translate_rename`, `translate_guarded` and their Cypher twins.
- **Printing back**: `lift` for the whole image of both translators, with `sparql_lift_translate` and `cypher_lift_translate`. The requirement moves here from `add-query-frontends`, because it does not hold yet.
- **Semantic preservation**: `sparql_translate_sound` and `cypher_translate_sound`.

Code changes only for `lift`, and where a proof shows a translator to be wrong.

## Capabilities

### Modified Capabilities
- `frontends`: adds the requirement Printing back. The other proofs add `verifies:: … {level: proof}` annotations to requirements that exist.

## Impact

`lean/Metastrudel/Frontend/`.
