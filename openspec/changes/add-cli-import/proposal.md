# Proposal

## Why

`metastrudel create` makes an empty store that only Rust code can fill, so nobody can go from an installed command line to a first query. An import command closes that gap and makes the redb and SQLite stores usable without writing code.

## What Changes

- `metastrudel import --store PATH [--home ID] (FILE | -)` reads a file of JSON lines and asserts the Elements it describes in one commit.
- A line declares a Type, a Link type, an Attribute, a Context, an Atom or a Link. Lines refer to each other by name, and every name becomes a `q:Name` of the home library, so SPARQL and Cypher find it at once.
- Without `--home`, import makes a new library and prints its id, which is what `metastrudel query --home` takes.
- Import is all or nothing, runs the FastChecker, and changes nothing when the same file is imported again.
- `create`, and `query` on either engine, are already on `main` with no requirement. This change writes theirs too.
- The work is released as 0.2.2.

Not in this change: export, CSV or RDF or Cypher `CREATE` input, retraction, valid time, streaming a file larger than memory, and stored queries.

## Capabilities

### New Capabilities

- `command-line`: what the `metastrudel` command creates, imports and queries, and how it reports failure.

### Modified Capabilities

None. `[[openspec:frontends#Requests carry scope and time]]` keeps its text.

## Impact

- **Code:** `crates/metastrudel-cli` (new module `import`), which gains a dependency on `metastrudel-types` for the FastChecker and on `metastrudel-codec` for the name table. No change to the core, the stores or any Lean code.
- **Milestone:** after M4, as tooling over finished parts; it belongs to no milestone of `docs/predesign.md` §11.
- **ADRs realised:** `[[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]`, `[[tg.md/adr/0030-id-kinds-are-tagged]]`, `[[tg.md/adr/0080-checker-lifetime-per-store]]`. None is departed from. The rule that users write only the DSL (ADR 0016) is about queries and rules; an import file holds data and can hold neither.
- **Docs:** `tg.md/decisions.md`, section "The metastrudel command line creates stores and reads both engines", which says that the command cannot load data.
- **Requirements added:** all of `command-line`.
- **Lean theorems:** none. The change is file input and process behaviour over a commit path whose laws are proved already.
