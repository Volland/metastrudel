# Tasks

## 1. Stores

- [x] 1.1 Index `sub_of` Links first; index set 2. Verify the conformance test fails before and passes after on the three stores.
- [x] 1.2 Decide member-of from the candidate's `members` rows. Verify the read bound.
- [x] 1.3 Count under a growing cap. Verify the estimate tests.
- [x] 1.4 Draw a database's identity at random. Verify in the durable suite.

## 2. Kernel and engines

- [x] 2.1 Index Links by subject and versions by id in `Cand`. Verify the kernel differentials against `metastrudel-ref`, and time imports.
- [x] 2.2 Join Calls through an index in the Datalog engine and the executor. Verify the Datalog differential, also with every join indexed.
- [x] 2.3 Send the Frame in Certificate requests. Verify the Certificate tests.

## 3. Verification

- [x] 3.1 Run the tests of the changed crates with the differentials, `tg check`, `tg ontology check` and `openspec validate --all --strict`.
