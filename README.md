# Metastrudel

A database whose native model is a typed metagraph. Everything stored is an element; elements are connected by links; every element is typed inside a context. Contexts nest, and a context can be closed by declaring that it conforms to a signature: a schema stored as ordinary data.

Metastrudel is dependently typed in a restricted, decidable fragment. Types can be indexed by stored contexts (a parameter type `Agent` denotes `Agent@M` in context `M`) and refined by decidable value predicates. There is no user-writable Π or Σ and no type-level computation, so type checking stays decidable.

This repository is the reference implementation described in Part Four of the book [*Metagraphs for AI Agents*](https://leanpub.com/metagraphforaiagents) (Chapter 12, *Metastrudel: Typed Metagraphs*; Chapter 13, *Higher-Order Logic in the Metagraph*; Appendix C). The book's companion code is at <https://github.com/Volland/metagraphs-for-ai-agents>.

## Status

Research software under active development. Milestones M0–M7 are built; [`CHANGELOG.md`](CHANGELOG.md) lists what each release contains. The book was run against commit `224ced1`. No Lean proof is open: the build counts the `sorry` placeholders against `lean/.sorry-baseline`, now 0, and fails if the count grows. There were 14 at `224ced1`; Appendix C of the book lists those.

## Try the command line

You need Rust, a C compiler and [elan](https://github.com/leanprover/elan). The first install compiles the Lean sources, which takes several minutes.

Save this as `people.jsonl` (it is also in `examples/`). An import file has one JSON object on each line, and lines refer to each other by name, in any order:

```json
{"kind": "type", "name": "Person"}
{"kind": "attribute", "name": "age"}
{"kind": "link_type", "name": "knows"}
{"kind": "context", "name": "team42"}
{"kind": "atom", "name": "alice", "type": "Person", "in": "team42", "attributes": {"age": 30}}
{"kind": "atom", "name": "bob", "type": "Person", "attributes": {"age": 25}}
{"kind": "link", "type": "knows", "from": "alice", "to": "bob"}
```

```sh
cargo install metastrudel-cli
metastrudel create --engine sqlite --store graph.db      # or --engine redb
metastrudel import --store graph.db people.jsonl
```

`import` prints the id of the library it made, where the names of the file live. Give it to a query as `--home`:

```sh
metastrudel query --lang cypher --store graph.db --home 0x... \
  "MATCH (a:Person)-[:knows]->(b:Person) RETURN a.age, b.age"
```

In an import file:

- `type`, `link_type` and `attribute` take an optional `sub_of`; a `link` takes `to` or `value`; `in` puts an element in a context, which a query selects with `--scope`.
- A value is a string, a boolean or an integer, or one of `{"dec": "1.5"}`, `{"time": microseconds}`, `{"duration": microseconds}`, `{"iri": "..."}` and `{"bytes": "hex"}`. A bare `1.5` is an error, so nothing is rounded.
- A fault on any line, or a violation, leaves the store as it was.
- To add to a library, or to repeat an import safely, pass its id with `--home`. Without it, every import makes a new library.

## Build the reference executable

You need `git`, a C compiler (`cc`) and [elan](https://github.com/leanprover/elan), the Lean toolchain manager. `lean/lean-toolchain` pins Lean 4.35.0; elan installs it the first time you run `lake` in `lean/`.

```sh
git clone https://github.com/Volland/metastrudel.git
cd metastrudel
git checkout 224ced1            # the commit the book uses; omit for the latest main
cd lean
lake build metastrudel-ref      # the reference executable
lake build                      # the library (default targets)
cd ..
```

On the first build, Lake fetches [lean-elpi](https://github.com/Volland/lean-elpi) at the version pinned in `lean/lakefile.lean` (release `v0.4.6` on `main`, commit `b8f861a` at `224ced1`). The executable is written to `lean/.lake/build/bin/metastrudel-ref`. It is not a default target, so a plain `lake build` does not produce it. Run the book's commands from the repository root.

## Repository layout

| Path | Contents |
| --- | --- |
| `lean/Metastrudel/` | the Lean 4 specification and reference implementation: elements, typing rules, the FastChecker, queries, the codec and their proofs |
| `crates/` | Rust crates: core model, identity, types, query engine, codec, the Datalog and λProlog (ELPI) reasoners, certified checking, the in-memory, redb and SQLite stores, the DSL, SPARQL and Cypher front ends, the `metastrudel` command line, conformance suites, and the bridge to the Lean reference |
| `docs/paper/` | the working papers: *Metastrudel: A Dependently Typed Metagraph Database*, and *Type-Checked Agent Memory* with its runnable case study in `docs/paper/agent-memory/` |
| `CONTEXT.md` | the project's vocabulary: element, link, type, context, signature, layers |
| `testvectors/` | test vectors shared by the Lean and Rust sides |
| `openspec/` | change proposals and specifications |

The book needs only the Lean side and `metastrudel-ref`; the Rust crates are not required to follow it.

## Related projects

- [Tiramemsu](https://github.com/Volland/tiramemsu): the bitemporal statement-graph store used in Parts Two and Three of the book.
- [lean-elpi](https://github.com/Volland/lean-elpi): λProlog in Lean 4, used for stored rules.
- [rdf-lean](https://github.com/Volland/rdf-lean): LeanRDF, RDF 1.2 and statement graphs in Lean 4.
