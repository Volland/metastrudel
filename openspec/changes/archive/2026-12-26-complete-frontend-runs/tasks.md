# Tasks

## 1. Run budgets

- [x] 1.1 Add `deadline` and `cancel` to `FrontendRunOptions`. Verify with tests that a passed deadline gives a run error with outcome exhausted and a set token one with outcome cancelled, on both engines.

## 2. Streaming

- [x] 2.1 Add `stream_compiled` and build `run_compiled` on it (design D2). Verify that each row reaches the sink as its Answer arrives and without the sort limit, that a sink can stop the run, and that a fault after some rows is a run error.

## 3. The note

- [x] 3.1 Find the accessed keys (design D1). Verify on `RETURN p.name`, on a property map, on `WHERE b <= b` and on SPARQL.
- [x] 3.2 Match subtypes of the key, draw on the budget (design D3) and attach the notes. Verify that a run over a multi-valued key carries the note with the key and the first Element by id, that a run over single-valued keys carries none, and that a small version limit ends the scan.

## 4. Verification

- [x] 4.1 Remove `confidence: partial` from the three edges and update `tg.md/decisions.md`. Run the workspace tests, the conformance job, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace frontends --gaps`. Verify that all pass.
