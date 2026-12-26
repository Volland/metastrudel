# Tasks

## 1. Reading the file

- [x] 1.1 Add the `import` module with `parse` (design D6) and its values. Verify with unit tests for each kind, unknown and repeated fields, a bare fraction, null, an integer out of range and line numbers, and with a property test that any Value round trips. Annotate the code and tests with "Import file format", "Import value forms" and "Import values are exact".

## 2. Building the delta

- [x] 2.1 Add `resolve` for names, kinds, Homes, `q:Name` Atoms and `attributes`. Verify first that the FastChecker accepts a library with names, since the front-end fixtures commit without it. Verify with unit tests for lines in any order, a library name from an earlier import, unknown, ambiguous and doubly declared names, and an Atom used as a type. Annotate with "Import names", "Import name errors", "Import stores names", "Import homes" and "Import attributes".
- [x] 2.2 Leave out what exists (design D3). Verify with a property test that a generated file imported twice asserts nothing the second time, and with a test that a changed declaration is refused. Annotate with "Repeating an import changes nothing".

## 3. The command

- [x] 3.1 Add `metastrudel import` with `--store`, `--home` and FILE or `-`, one commit under the FastChecker, and the printed report. Verify through the binary, on redb and SQLite, every scenario of "Import is one checked commit" and "Import chooses and reports the library", and the queries of "Import attributes", "Import homes" and "Import stores names".
- [x] 3.2 Annotate `create`, engine detection and the exit codes, which exist, and add the tests their scenarios still lack: a misleading file name, import into a missing store, and empty standard output on failure. Verify with `tg trace command-line --gaps`.

## 4. Documentation and verification

- [x] 4.1 Add a worked example to `README.md`, from `cargo install` to a query, and a file `examples/people.jsonl`. Verify with a test that runs the commands of the example.
- [x] 4.2 Measure time and memory of importing 10,000 and 100,000 Links on both engines, in release mode, and write the figures in the docs.
- [x] 4.3 Record D1 to D5 in `tg.md/decisions.md` as typed sections, correct the sentence that says the command cannot load data, and update `CHANGELOG.md`.
- [x] 4.4 Run the workspace tests, clippy, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace command-line --gaps`. Verify that all pass and that the `sorry` count is still 0; no Lean file changes.
- [x] 4.5 Set the version to 0.2.2 and date the changelog. Verify with `cargo publish --workspace --dry-run --locked` on the committed tree.

## Workflow follow-up

- Archive the change, push, and wait for the three GitHub jobs.
- Tag `v0.2.2`, publish the 16 crates, and run the README example with the command installed from crates.io.
