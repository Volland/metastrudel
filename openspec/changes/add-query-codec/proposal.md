# Proposal

## Why

Milestone **M2 Codec** (`docs/predesign.md` §11): the `q:` vocabulary, `Codec.lean` on the lean-elpi AST with the round-trip theorem, parse, print, encode and decode exported in-process ([[tg.md/adr/0014-rely-on-lean-elpi]]), and the Rust marshalling round-trip test. Stored queries become queryable data.

M0 fixed the identity rule that stored queries rely on (key marks, recursive key entries, one home per query, the reserved range `[2^15, 2^16)`), but no query can be written, stored or read yet. M3 (query engine) and M4 (reasoning) both consume decoded stored queries, so the stored form, its decoded form and the ABI they cross must be fixed first. Three questions the predesign left open are settled here: how a surface name becomes an id (open question 8), how a constant is told apart from a query node, and what a predicate's identity is.

## What Changes

- **ADRs 0040–0044** (`tg.md/adr/`, status `proposed`):
  - [[tg.md/adr/0040-query-constants-are-nodes]]: every term is a Value or a `q:` node, and a constant is a content-addressed `q:Const`.
  - [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]: names resolve through shipped names, explicit ids, `q:Name` atoms of the encoding scope, then library predicates (open question 8).
  - [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]: a predicate is a `q:Pred` keyed by (home, name, arity).
  - [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]: one decoder, in Lean, to a canonical α-normal AST that Rust holds as data; variable names as per-clause hints.
  - [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]: a Match's type is exact (`q:type`) or with subtypes (`q:isa`), with an optional shape.
- **Lean** (`lean/`, lean-elpi joins as a Lake dependency, pinned to the toolchain of `[[constraints#Constraints#lean-elpi platform]]`):
  - `Vocab.lean`: the 136 Elements of the `q:` vocabulary with fixed ids, and `base := prelude ++ qVocab`.
  - `Query.lean` (spec, total): the canonical AST `Query.Term`, `Query.Goal`, `Query.Clause`, `Query.Program`, `Normal`, `AlphaEq` on `Elpi.Host.Ast`.
  - `Codec.lean` (spec, total): `normalize` (surface AST → canonical), `encode`, `decode`, `present` (canonical → surface AST), `rootId`.
  - `Wire.lean` (spec, total): the codec wire format for every ABI payload.
  - `Surface.lean` (shell): parse and print through `Elpi.Host` only.
  - `Export.lean` (shell): `@[export metastrudel_*]` for init, finalize, parse, print, encode, decode.
  - Kernel changes: `WF` and the `prelude` rule cover the shipped range; `Ref.lean` gains codec requests and vectors.
- **Rust**:
  - `metastrudel-core`: the generated `q:` vocabulary table, the store seeding it at creation, and `query` (plain mirror types of the canonical AST, `QueryGraph`, the `Codec` and `Frontend` traits).
  - `metastrudel-lean-sys` (new): builds and links `libmetastrudel_lean`, owns the registered Lean worker thread, exposes safe calls.
  - `metastrudel-codec` (new): the wire format in Rust, `LeanCodec: Codec`, the name-table and key-closure readers over a `ReadView`.
  - `metastrudel-dsl-elpi` (new): `ElpiFrontend: Frontend` over `LeanCodec`.
- **`testvectors/v1/`**: `q-vocab.json`, `golden-query-ids.json` and `query-codec/` vectors.
- **Requested from lean-elpi** (upstream, not worked around): a printer of `Elpi.Host.Ast`, and a Host parse that reports every source construct the public AST does not represent (CHR, macros, clause attributes), without compiling the program.
- Out of scope: planning and executing queries (M3), solving Calls (M4), a `q:` Signature (left to a later change; the kernel's key marks and decode judge validity in M2), signatures written in the DSL (`signature … [ … ]` and `conforms`, which stay M1 data), collecting nodes no live program reaches.

**Milestone and ADRs realised:** M2. [[tg.md/adr/0011-match-and-call]], [[tg.md/adr/0012-content-addressed-ids]], [[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0016-one-language-one-stored-form]], [[tg.md/adr/0019-key-marks-and-recursive-content-ids]], [[tg.md/adr/0025-identity-and-storage-encodings]], [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]], and the new ADRs 0040–0044.

**Departures from accepted ADRs**, each with its amending ADR in this change:

| Accepted ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0011-match-and-call]] | a constant is a `q:Const` node, not a direct `Ref`; a Match has `q:type` or `q:isa` and an optional `q:shape` | [[tg.md/adr/0040-query-constants-are-nodes]], [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]] |
| [[tg.md/adr/0016-one-language-one-stored-form]] | its expected Rust decoder for Datalog is replaced by the one Lean decoder | [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] |

The predesign's `q:hint` on each `q:Var` (§7.3) becomes one `q:hints` per clause, and `M |- G` becomes `q:Within` rather than `q:Hyp`; both are predesign history, not ADRs.

**Lean theorems this change states.** All are to be proved in this change except `encode_commits`, which may land as a tracked `sorry`:

| Theorem | Law |
|---|---|
| `base_wf` | the prelude with the `q:` vocabulary is well-formed |
| `decode_encode` | `q.Normal → decode h (rootId h q) (encode h q ls) = .ok q` |
| `encode_decode` | decode succeeds only on graphs that contain the encoding, at its root id |
| `encode_alpha` | α-equivalent surface programs encode to the same Elements |
| `normalize_normal` | every encoded program is in α-normal form |
| `normalize_present` | printing a normal program and encoding it again gives it back (no parser) |
| `encode_keyHash` | every Element `encode` emits has the id `key-hash` computes, home h, and the timeless interval |
| `encode_commits` | committing an encoding to a well-formed graph with its dependencies gives no kernel violation |
| `decodeWire_encodeWire`, `encodeWire_decodeWire` | each wire payload round-trips and is canonical |
| `prelude_check_iff` (re-proved) | the `prelude` rule over the whole reserved range |

## Capabilities

### New Capabilities

- `query-codec`: the `q:` vocabulary, the encoding of programs, clauses, goals and terms as Elements, name resolution, α-normal form and query content ids, encode and decode with their round-trip laws, surface parse and print through `Elpi.Host`, the decoded query interface for engines, the C ABI with its payloads, statuses, error codes and runtime lifecycle, the marshalling round trip, and the codec test vectors.

### Modified Capabilities

- `kernel`: *Prelude* (the store also holds the shipped vocabularies from creation) and *Closed Meta* (no client retracts any Element of the reserved range).

## Impact

- **New code:** `lean/Metastrudel/{Vocab,Query,Codec,Wire,Surface,Export}.lean`, `lean/ffi/metastrudel.c`, `lean/lakefile.lean` (lean-elpi dependency, static library `metastrudel_lean`), `crates/metastrudel-lean-sys`, `crates/metastrudel-codec`, `crates/metastrudel-dsl-elpi`, `metastrudel-core::query`, and `testvectors/v1/` additions.
- **Changed code:** `lean/Metastrudel/{Prelude,Wf,Graph,Laws,Ref}.lean` (shipped range), the Rust prelude seeding and the `prelude` check in `metastrudel-core::kernel`.
- **New dependencies:** Lean: lean-elpi (git, pinned). Rust: `cc` (build-time, for the C shim) in `metastrudel-lean-sys`, whose `extern "C"` declarations are written by hand; no new runtime crates.
- **Docs and graph sections touched** (from `tg search`):
  - `[[concept-model#Concept model#Stored queries]]` gains the codec's decisions and `openspec: [query-codec]`.
  - `[[kernel-invariants#^prelude-table]]` and `[[kernel-invariants#^prelude]]` cover the shipped range (initial graph, retract of shipped Elements).
  - `[[constraints#Constraints#lean-elpi platform]]` records the requested Host API additions; `[[constraints#Constraints#lean-elpi literal set]]` is realised by the Value syntax requirement.
  - `docs/predesign.md` §7.3, §9 and §12 (open question 8) are marked as history where this spec covers them.
  - `CONTEXT.md` gains the glossary additions below.
- **Constraints binding the area:** `[[constraints#Constraints#lean-elpi platform]]` constrains [[tg.md/adr/0014-rely-on-lean-elpi]] and [[tg.md/adr/0011-match-and-call]]; `[[constraints#Constraints#lean-elpi literal set]]` constrains [[tg.md/adr/0009-closed-primitives]]; `[[constraints#Constraints#lean-elpi trust boundary]]` constrains [[tg.md/adr/0011-match-and-call]] and [[tg.md/adr/0027-proof-first-and-source-precedence]] (round-trip claims stop at the codec, so `parse (print q)` is tested, not proved).
- **Interfaces other changes rely on:** M3 and M4 read the decoded `Query.Program` (Lean) and its mirror in `metastrudel-core::query`; the M4 change builds lean-elpi sessions on the worker pool that `metastrudel-lean-sys` introduces ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]).
- **Requirements added:** every requirement of `specs/query-codec/spec.md`, cited as `[[openspec:query-codec#<Requirement>]]`: Shipped q: vocabulary, Program and clause structure, Goal blocks, Match atoms, Call atoms and argument positions, Terms are nodes, Value syntax, Match and typing sugar, Goal sugar, Canonical printing, Name resolution, Name table, Predicates and function symbols, Alpha-normal form, Query content ids, Decode inverts encode, Decode rejects malformed graphs, Surface round trip, Variable name hints, Unsupported constructs are rejected, Parsing through Elpi.Host only, Ad-hoc goals, Stored-query homes, Encoded programs commit, Stored queries are queryable, Stored-query validity, Decoded query interface, Codec exported over the C ABI, ABI payloads and statuses, Codec error codes, Lean runtime lifecycle, Marshalling round trip, Codec test vectors.
- **Requirements modified:** `[[openspec:kernel#Prelude]]`, `[[openspec:kernel#Closed Meta]]`.

## Glossary additions

To be added to `CONTEXT.md` by task 1.3, under *Querying*:

- **Shipped vocabulary**: Schema elements with fixed ids in `[2^15, 2^16)`, homed in Root and present from store creation, like the prelude but not part of Meta. The `q:` vocabulary is the only one in v1. Clients cannot retract them or link from them. _Avoid_: built-in schema, system types.
- **Library**: a **Context** of type `q:Library` that is the home of stored queries, the predicates they define and the **Names** they use. _Avoid_: module, package, namespace.
- **Name**: a `q:Name` atom that gives an **Element** a surface spelling for the queries of the scope it is a member of. _Avoid_: label, alias, identifier.
- **Canonical program**: the decoded form of a **Stored query**: names replaced by ids, sugar removed, and variables numbered by binding order. Engines read only this form. _Avoid_: AST (unqualified), parse tree, QueryGraph (that is the set of stored elements).
- **Codec**: the Lean functions that turn DSL text into a **Stored query** and back (parse, encode, decode, print). _Avoid_: compiler, serializer.
