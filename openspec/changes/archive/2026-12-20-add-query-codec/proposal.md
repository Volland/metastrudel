# Proposal

## Why

Milestone **M2 Codec** (`docs/predesign.md` §11): the `q:` vocabulary, `Codec.lean` on the lean-elpi AST with the round-trip theorem, parse, print, encode and decode exported in-process ([[tg.md/adr/0014-rely-on-lean-elpi]]), and the Rust marshalling round-trip test. Stored queries become queryable data.

M0 fixed the identity rule that stored queries rely on (key marks, recursive key entries, one home per query, the reserved range `[2^15, 2^16)`), but no query can be written, stored or read yet. M3 (query engine) and M4 (reasoning) both consume decoded stored queries, so the stored form, its decoded form and the ABI they cross must be fixed first. Three questions the predesign left open are settled here: how a surface name becomes an id (open question 8), how a constant is told apart from a query node, and what a predicate's identity is.

## What Changes

- **ADRs 0040–0044** (`tg.md/adr/`, accepted at `13c06d4`), and **ADRs 0077–0078** (status `proposed`, from the round-3 review):
  - [[tg.md/adr/0040-query-constants-are-nodes]]: every term is a Value or a `q:` node, and a constant is a content-addressed `q:Const`.
  - [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]: names resolve through shipped names, explicit ids, `q:Name` atoms of the encoding scope, then library predicates (open question 8).
  - [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]: a predicate is a `q:Pred` keyed by (home, name, arity).
  - [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]: one decoder, in Lean, to a canonical α-normal AST that Rust holds as data; variable names as per-clause hints.
  - [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]: a Match's type is exact (`q:type`) or with subtypes (`q:isa`), with an optional shape.
  - [[tg.md/adr/0077-query-references-pin-their-targets]]: `q:target`, `q:pred` and `q:fun` stay key Links, so an element a live stored query names cannot be retracted; `retractProgram` computes the retraction of a stored query.
  - [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]: an assumed clause is a `q:HypClause`, never a rule; the codec's `clausesOf` gives the clauses of a predicate.
- **Lean** (`lean/`, lean-elpi joins as a Lake dependency, pinned to the toolchain of `[[constraints#Constraints#lean-elpi platform]]`):
  - `Vocab.lean`: the 141 Elements of the `q:` vocabulary with fixed, append-only ids, and `base := prelude ++ qVocab`.
  - `Query.lean` (spec, total): the canonical AST `Query.Term`, `Query.Goal`, `Query.Clause`, `Query.Program`, `Normal`, `Encodable`, `LocalsOk`, `AlphaEq` on `Elpi.Host.Ast`.
  - `Codec.lean` (spec, total): `normalize` (surface AST → canonical program, locals and hints), `encode`, `decode`, `decodeLocals`, `decodeClause`, `clausesOf`, `retractProgram`, `present` (canonical → surface AST), `rootId`.
  - `Wire.lean` (spec, total): the codec wire format for every ABI payload.
  - `Surface.lean` (shell): parse and print through `Elpi.Host` only.
  - `Export.lean` (shell): `@[export metastrudel_*]` for init, finalize, parse, print, encode, decode, clauses, retract.
  - Kernel changes: `WF` and the `prelude` rule cover the shipped range; `Ref.lean` gains codec requests and vectors.
- **Rust**:
  - `metastrudel-core`: the generated `q:` vocabulary table, the store seeding it at creation, and `query` (plain mirror types of the canonical AST, `QueryGraph`, the `Codec` and `Frontend` traits).
  - `metastrudel-lean-sys` (new): builds and links `libmetastrudel_lean`, owns the Lean worker pool with one worker reserved for commit-path checks and codec calls ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]), exposes safe calls.
  - `metastrudel-codec` (new): the wire format in Rust, `LeanCodec: Codec`, the name-table and key-closure readers over a `ReadView`.
  - `metastrudel-dsl-elpi` (new): `ElpiFrontend: Frontend` over `LeanCodec`.
- **`testvectors/v1/`**: `q-vocab.json`, `golden-query-ids.json` and `query-codec/` vectors.
- **Requested from lean-elpi** (upstream, not worked around): a printer of `Elpi.Host.Ast`, and a Host parse that reports every source construct the public AST does not represent (CHR, macros, clause attributes), without compiling the program.
- Out of scope: planning and executing queries (M3), solving Calls (M4), a `q:` Signature (left to a later change; the kernel's key marks and decode judge validity in M2), signatures written in the DSL (`signature … [ … ]` and `conforms`, which stay M1 data), LF declarations (`kind`, `type`, Π; rejected as `unsupported-construct`, and M6 adds a stored form if it needs one), collecting nodes no live program reaches beyond those `retractProgram` removes.

**Milestone and ADRs realised:** M2. [[tg.md/adr/0011-match-and-call]], [[tg.md/adr/0012-content-addressed-ids]], [[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0016-one-language-one-stored-form]], [[tg.md/adr/0019-key-marks-and-recursive-content-ids]], [[tg.md/adr/0025-identity-and-storage-encodings]], [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]], the ADRs 0040–0044 and 0077–0078, and the parts of [[tg.md/adr/0072-base-version-on-disk]] (append-only shipped ids) and [[tg.md/adr/0088-lean-pool-ownership-and-priority]] (pool owner, reserved worker) that bind the codec.

**Departures from accepted ADRs**, each with its amending ADR in this change:

| Accepted ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0011-match-and-call]] | a constant is a `q:Const` node, not a direct `Ref`; a Match has `q:type` or `q:isa` and an optional `q:shape` | [[tg.md/adr/0040-query-constants-are-nodes]], [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]] |
| [[tg.md/adr/0016-one-language-one-stored-form]] | its expected Rust decoder for Datalog is replaced by the one Lean decoder | [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] |

The predesign's `q:hint` on each `q:Var` (§7.3) becomes one `q:hints` per clause, and `M |- G` becomes `q:Within` rather than `q:Hyp`; both are predesign history, not ADRs.

**Lean theorems this change states.** Every codec law holds under `Good H h ls q := q.Normal ∧ Encodable H h ls q ∧ LocalsOk H h ls q`. All are to be proved in this change except `encode_commits`, which may land as a tracked `sorry`:

| Theorem | Law |
|---|---|
| `base_wf` | the prelude with the `q:` vocabulary is well-formed |
| `isEncodable_iff`, `isLocalsOk_iff` | the Bool checks decide `Encodable` and `LocalsOk` |
| `normalize_good`, `decode_encodable` | `normalize` and `decode` return only `Good` programs |
| `hints_length` | `normalize` returns one hint per clause |
| `decode_encode`, `decodeLocals_encode` | `Good H h ls q → decode H h (rootId H h q) (encode H h q ls) = .ok q`, and the locals decode to ls |
| `encode_decode` | decode succeeds only on graphs that contain the encoding (id, home, type and link of each Element), at its root id |
| `rootId_injective` | under `Function.Injective H`, distinct `Good` programs have distinct root ids |
| `encode_alpha` | α-equivalent surface programs encode to the same Elements |
| `normalize_normal` | every encoded program is in α-normal form |
| `normalize_present` | printing a `Good` program and normalising it again gives it back (no parser) |
| `decodeClause_encode`, `clausesOf_sound`, `clausesOf_complete` | the clauses of a predicate are exactly its home's live decoded `q:Clause` atoms that head it |
| `retractProgram_commits` | the retraction of a stored query commits and leaves every other program of its home decoding the same |
| `encode_keyHash` | every Element `encode` emits has the id `key-hash` computes, home h, and the timeless interval |
| `encode_commits` | committing an encoding to a well-formed graph with its dependencies gives no kernel violation |
| `decodeWire_encodeWire`, `encodeWire_decodeWire`, `decodeWire_total` | each wire payload round-trips and is canonical, and decoding arbitrary bytes never aborts |
| `prelude_check_iff` (re-proved) | the `prelude` rule over the whole reserved range |

## Capabilities

### New Capabilities

- `query-codec`: the `q:` vocabulary, the encoding of programs, clauses, goals and terms as Elements, name resolution, α-normal form, encodable programs and query content ids, encode and decode with their round-trip laws, the clauses of a predicate, retracting a stored query, surface parse and print through `Elpi.Host`, the decoded query interface for engines, the C ABI with its payloads, statuses, error codes and runtime lifecycle, the marshalling round trip, and the codec test vectors.

### Modified Capabilities

- `kernel`: *Prelude* (rebased on the typing change's text, so M1's refinement rows and scenario stay; the store also holds the shipped vocabularies, `q:` from M2 and `chk:` from M6, from creation, and reserved ids are append-only) and *Closed Meta* (no client retracts any Element of the reserved range). Merge note: add-typing (M1, which lands first) also MODIFIES `kernel` *Prelude*; this change's text is the union of both (M1's refinement rows and scenario plus the shipped vocabularies), per [[tg.md/adr/0073-test-vector-format-registry]].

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
- **Interfaces other changes rely on:** M3 and M4 read the decoded `Query.Program` (Lean) and its mirror in `metastrudel-core::query`; M4 builds its rule bases from `clausesOf` ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]); the M4 change builds lean-elpi sessions on the worker pool that `metastrudel-lean-sys` owns ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]); M5 records the base version of the shipped tables ([[tg.md/adr/0072-base-version-on-disk]]); M7 takes variable-name hints from `parse`. M6 cannot assume LF declarations round-trip through M2: they are out of scope here.
- **Requirements added:** every requirement of `specs/query-codec/spec.md`, cited as `[[openspec:query-codec#<Requirement>]]`: .
- **Requirements modified:** `[[openspec:kernel#Prelude]]`, `[[openspec:kernel#Closed Meta]]`.

## Glossary additions

Already in `CONTEXT.md` (proposed M2 terms); task 1.3 checks them and the final pass of round 3 applies the wording below (the *Shipped vocabulary* change and the new *Hypothetical clause*):

- **Shipped vocabulary**: Schema elements with fixed ids in `[2^15, 2^16)`, homed in Root and present from store creation, like the prelude but not part of Meta. The shipped vocabularies are `q:` (from M2) and `chk:` (from M6). Their ids are append-only. Clients cannot retract them or link from them. _Avoid_: built-in schema, system types.
- **Library**: a **Context** of type `q:Library` that is the home of stored queries, the predicates they define and the **Names** they use. _Avoid_: module, package, namespace.
- **Name**: a `q:Name` atom that gives an **Element** a surface spelling for the queries of the scope it is a member of. _Avoid_: label, alias, identifier.
- **Canonical program**: the decoded form of a **Stored query**: names replaced by ids, sugar removed, and variables numbered by binding order. Engines read only this form. _Avoid_: AST (unqualified), parse tree, QueryGraph (that is the set of stored elements).
- **Codec**: the Lean functions that turn DSL text into a **Stored query** and back (parse, encode, decode, print). _Avoid_: compiler, serializer.
- **Hypothetical clause**: a clause assumed by `=>` inside a goal, stored as a `q:HypClause` atom. It holds only while its goal runs and is never a rule of its head's predicate. _Avoid_: local rule, assumption clause.
