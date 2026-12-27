# Tasks

## 1. Defects

- [x] 1.1 Export: publish the exported horizon before the indexes are rebuilt. Verify the new conformance test fails before and passes after on redb.
- [x] 1.2 Pool: run nested calls in place. Verify with a time-limited test on both lanes.
- [x] 1.3 Typer: end a reading with its solve, keep the memo tables. Verify with two views at one address.
- [x] 1.4 Import: judge by the TxChecker. Verify that a write to the Ledger is refused, and time imports.

## 2. Cost and structure

- [x] 2.1 Read no view for an External check without a `not` over `of`.
- [x] 2.2 Extract `metastrudel-store-kv`. Verify the durable suites, the fault and crash tests and the differentials on both stores.
- [x] 2.3 Let the retention thread sleep until its next check.
- [x] 2.4 Commit on what the delta reaches. Verify the same outcomes with and without the indexes, that each part of the fetch is needed, and the commit benchmark at 10,000 and 100,000 Elements.
- [x] 2.5 Compact from `by_tx`. Verify with a corrupt live record and a corrupt removed one.

## 3. Verification

- [x] 3.1 Run the tests of the changed crates with the differentials, `tg check`, `tg ontology check` and `openspec validate --all --strict`.
