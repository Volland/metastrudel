# Notes

Decisions and findings made while working on this change.

## Wrong rows for `EXISTS` with a `UNION` inside `GRAPH` (2026-12-23)

Commit `0153fde`, which closed `add-query-frontends`, answers some accepted SPARQL queries wrongly. When an `EXISTS` group holds a `GRAPH` whose body has a `UNION`, and a branch of it leaves a shared variable unbound, `EXISTS` returned no rows where the reference returns them, and `NOT EXISTS` was wrong the other way. The translator decided whether the group must read the outer solution by looking for a `UNION` at the group's top level only.

`readsOuter` now asks whether some shared variable is not certain to be bound by the group. `DiffTests.lean` compares these queries with the reference. The induction step for `EXISTS` in the proof of 1.4 could not be closed with the old test, which is how the error was found; the earlier random queries did not nest deeply enough to reach it. A generator with deeper nesting finds it (3 of 144 queries).

## Fuel comes from the query (2026-12-23)

`fuelOf` was `4 * depth + 16`. It is now the number of nested calls the query needs, so the theorems do not need a case for running out of fuel.

## Hypotheses of `translate_guarded` (2026-12-23)

- `WellDesigned`: the checker rejects every other query (`wellDesigned_check_iff`).
- `NoClash`: no two different definitions of the translated program have the same hashed id. A hypothesis that the hash is injective would be false for every real hash, and the theorem would then say nothing. This one is decidable for a given program.
