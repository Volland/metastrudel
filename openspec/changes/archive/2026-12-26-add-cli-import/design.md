# Design

## Context

See proposal.md for the motivation. What shapes the approach:

- A front end resolves names only through `q:Name` Atoms that are members of the home library. Data with no names cannot be queried by SPARQL or Cypher.
- `metastrudel-codec::names` reads a library's name table. `content_id` and `key_link_id` of the core give a `q:Name` its id.
- `kernel::commit` takes one delta and a Checker, and judges both before it writes.
- `UlidGen` gives fresh ids. Ids with the top bit set are kept for hash-derived ones (ADR 0030).

No Lean statement is added: import builds an ordinary delta, and the laws of commit cover any delta.

## Goals / Non-Goals

**Goals:** a person can write the file by hand; a script can produce it in any language; repeating an import is safe.

**Non-Goals:** speed on very large files. The file, its delta and the existing Links of its subjects are held in memory.

## Decisions

### D1: JSON lines with a `kind`

Every line is one object that says what it is. A line number is then enough to locate a fault, and no field changes meaning with its neighbours.

Rejected: the Metastrudel DSL, which has no form for data and would need a grammar change in Lean; CSV, which needs one file and a column mapping per Type; RDF, which has no Contexts as Homes and no Attributes on Links; Cypher `CREATE`, since the front ends are read-only.

Reasons: `motivated_by` [[tg.md/adr/0065-query-front-ends-are-translators]].

### D2: Names in the file, fresh ids in the store

The file has names only. A name maps to the library's Element or to a fresh ULID.

Rejected: ids in the file, which make files collide between stores and are hard to write by hand; ids hashed from names, which the top-bit rule keeps for content-addressed Atoms, and which would bring back a retracted Element under its old id.

Reasons: `motivated_by` [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] and [[tg.md/adr/0030-id-kinds-are-tagged]].

### D3: Repeating an import is found by reading, not by ids

Declared names are looked up in the library. For Links, the live Links of each subject that already existed are read once and compared by type, subject, object and Home. A new subject has none, so a first import reads nothing.

Consequence: two equal Links with one Home cannot be imported. The model allows them, but no query here can tell them apart, since Answers are sets.

### D4: Everything is homed in the library unless a line says otherwise

One place holds the schema, the data and the names, and `scope all` sees them. `in` moves an Element to a Context, which `--scope` can then select.

Rejected: Root as the default, which mixes every import together.

### D5: The FastChecker, always

There is no option to skip it. A store whose last commit had another checker gets one full check first (`motivated_by` [[tg.md/adr/0080-checker-lifetime-per-store]]).

### D6: Two phases

`parse` turns text into lines with numbers and touches no store. `resolve` takes the lines, the name table and a view, and gives the delta. Both are pure enough to test without files; only `run_import` opens a store and commits. A line is read with a visitor that rejects repeated and unknown keys, because `serde_json::Value` silently keeps the last of two.

## Risks / Trade-offs

- [A large file is slow or fills memory] → the time and memory of 10,000 and 100,000 Links on both engines are measured in task 4.2 and written in the docs; batching would give up all-or-nothing, so it is not added now.
- [The format cannot change once released] → unknown fields and kinds are errors, so later additions cannot change the meaning of an old file.
- [A name with characters a query language cannot write] → import accepts any non-empty name; Cypher can quote it with backticks.
