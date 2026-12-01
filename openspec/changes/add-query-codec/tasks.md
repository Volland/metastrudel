# Tasks

Each section follows the order Lean statement → Lean definition → Lean proof → Rust → differential or integration test. Annotation forms:

- Lean theorems: `-- @tg: verifies:: [[openspec:query-codec#<Requirement>]] {level: proof}`, directly above the theorem.
- Lean and Rust implementations: `-- @tg: implements:: [[openspec:query-codec#<Requirement>]]` / `// @tg: implements:: …` on the line above the function, type or file, with `{confidence: partial}` while a part is missing.
- Rust tests: `// @tg: verifies:: [[openspec:query-codec#<Requirement>#<Scenario>]] {level: differential|unit|integration}`, directly above the test.

## 0. Decisions and upstream

- [ ] 0.1 Review ADRs 0040–0044 and set each to `accepted`, or change it and the requirements that cite it. This gates every task from 2.1 on. Verify that `grep -l "status: proposed" tg.md/adr/004[0-4]*.md` prints nothing.
- [ ] 0.2 File the two lean-elpi requests of design D4 (`Elpi.Host.parseAst` reporting every construct outside the public AST with its position, and `Elpi.Host.Ast.print`), each with the Metastrudel vector that needs it. When a release ships them, raise the pin and update `[[constraints#Constraints#lean-elpi platform]]` (version, commit, coverage table). Verify that the constraint section names the release and that `lake build` uses it.
- [ ] 0.3 Reconcile names with the concurrent `add-query-engine` and `add-reasoning` changes: `Query.Program` / `Query.Clause` / `Query.Goal`, the builtin spellings (`!=`, `=<`), `q.here`, and the `withSubtypes` flag. Verify that each name used in their specs appears in `specs/query-codec/spec.md` or design D3, or that their task 0.1 records the mapping.

## 1. Scaffolding, glossary and graph

- [ ] 1.1 Add lean-elpi as a git dependency in `lean/lakefile.lean`, and add the static library target `metastrudel_lean` (roots `Metastrudel.Export`, C shim `lean/ffi/metastrudel.c`). Verify that `lake build metastrudel_lean` produces `libmetastrudel_lean.a`, and that `lean-toolchain` is unchanged.
- [ ] 1.2 Create `crates/metastrudel-lean-sys` (build.rs runs `lake build metastrudel_lean` and links it with the Lean runtime), `crates/metastrudel-codec` and `crates/metastrudel-dsl-elpi`. Verify that `cargo build --workspace` succeeds, and that `cargo tree -p metastrudel-core` shows no codec or lean crate.
- [ ] 1.3 Add the glossary additions of proposal.md (Shipped vocabulary, Library, Name, Canonical program, Codec) to `CONTEXT.md`, and change *Stored query* and *Meta* where they say the `q:` ids are "reserved for shipped vocabularies". Verify that no requirement in `specs/` uses a word that `CONTEXT.md` lists under _Avoid_.
- [ ] 1.4 Record design D1, D2, D4, D6, D7 and D9 as typed `Decision` sections in `tg.md/decisions.md`, with `<option>` elements and `motivated_by::` edges to the ADRs and constraints named there. Record the requested lean-elpi additions under `[[constraints#Constraints#lean-elpi platform]]`, with `constrains:: [[openspec:query-codec#Parsing through Elpi.Host only]] {strength: must}`. Add ADRs 0040–0044 to `tg.md/adr/adr.md`. Verify `tg check` and `tg ontology check`.
- [ ] 1.5 Move the vocabulary table of design D1 into `tg.md/kernel-invariants.md` as `<rule id="q-vocab-table">`, and make `[[openspec:query-codec#Shipped q: vocabulary]]` cite it as `[[kernel-invariants#^q-vocab-table]]`. Amend `[[kernel-invariants#^prelude-table]]` (the initial graph is the prelude followed by the shipped vocabularies) and `[[kernel-invariants#^prelude]]` (no Element of the reserved range is retracted). Verify `scripts/check-rule-ids.sh` and `tg check`.

## 2. Lean vocabulary and kernel changes

- [ ] 2.1 In `Metastrudel/Vocab.lean`, define the 136 Elements of `[[openspec:query-codec#Shipped q: vocabulary]]`, their surface spellings, `qVocab`, `isShippedId` and `base := prelude ++ qVocab`, annotated `implements::` that requirement. Verify `#guard`s that the ids are distinct, in `[2^15, 2^16)`, and equal to the vocabulary table, and that every mark with `0..*` or `0..1` has its `card` Link.
- [ ] 2.2 Change `Wf.lean` (accept shipped ids in `qVocab`) and the `prelude` rule in `Graph.lean` (reject a retract of any reserved id). Re-prove `prelude.check_iff`, annotated `verifies:: [[openspec:kernel#Closed Meta]] {level: proof}`, and prove `base_wf` by `decide +kernel`, annotated `verifies::` [[openspec:query-codec#Shipped q: vocabulary]] and [[openspec:kernel#Prelude]] `{level: proof}`. Verify `lake build`, with no new `sorry` and all M0 `#guard`s passing.

## 3. Lean canonical AST and codec

- [ ] 3.1 In `Metastrudel/Query.lean`, state the types of design D3, `Normal`, `isNormal` and `isNormal_iff`. In `Metastrudel/Codec.lean`, state `CodecError` (the 14 codes of `[[openspec:query-codec#Codec error codes]]`), `NameTable`, the signatures of `normalize`, `encode`, `rootId`, `decode` and `present`, and the theorems `decode_encode`, `encode_decode`, `encode_alpha`, `normalize_normal`, `normalize_present`, `encode_keyHash` and `encode_commits`, each with `sorry` and recorded in `lean/.sorry-baseline`. Verify `lake build`, and that `scripts/sorry-count.sh` reports exactly the new statements.
- [ ] 3.2 Define `encode`, `rootId` and `decode` (key-Link walk with fuel `|g| + 1`; errors `not-a-program`, `missing-node`, `malformed-node`, `non-canonical`) over the node table of design D2, with `implements::` annotations for Program and clause structure, Goal blocks, Match atoms, Call atoms and argument positions, Terms are nodes, Query content ids and Decode rejects malformed graphs. Verify a `#guard` for every scenario of those requirements, including the `ScenarioTests.lean` Call/arg/pos case.
- [ ] 3.3 Prove `isNormal_iff`, `decode_encode`, `encode_decode` and `encode_keyHash`, annotated `verifies::` [[openspec:query-codec#Decode inverts encode]], [[openspec:query-codec#Decode rejects malformed graphs]], [[openspec:query-codec#Program and clause structure]], [[openspec:query-codec#Goal blocks]], [[openspec:query-codec#Match atoms]], [[openspec:query-codec#Call atoms and argument positions]], [[openspec:query-codec#Terms are nodes]], [[openspec:query-codec#Query content ids]] and [[openspec:query-codec#Predicates and function symbols]] `{level: proof}`. Verify `lake build`, with the `sorry` count lowered by four.
- [ ] 3.4 Define `normalize` (binders, shipped names, explicit ids, the name table, library predicates and symbols; the sugar list; the Value syntax; α-numbering; `bad-arity`, `bad-slot`, `head-not-predicate`, `unknown-name`, `ambiguous-name`, `bad-value`, `float-number`, `unsupported-builtin`, `unsupported-construct`), `AlphaEq` and ad-hoc goal wrapping. Prove `normalize_normal` and `encode_alpha`, annotated `verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}`. Verify `#guard`s for every scenario of Value syntax, Match and typing sugar, Goal sugar, Name resolution, Name table, Alpha-normal form, Codec error codes, Ad-hoc goals and Unsupported constructs are rejected.
- [ ] 3.5 Define `present` (one spelling per canonical form, names only when they resolve back, hints when usable) and prove `normalize_present`, annotated `verifies::` [[openspec:query-codec#Surface round trip]], [[openspec:query-codec#Match and typing sugar]], [[openspec:query-codec#Goal sugar]], [[openspec:query-codec#Canonical printing]], [[openspec:query-codec#Name resolution]] and [[openspec:query-codec#Value syntax]] `{level: proof}`. Verify `lake build` with the `sorry` count lowered by three.
- [ ] 3.6 Prove `encode_commits`, annotated `verifies:: [[openspec:query-codec#Encoded programs commit]] {level: proof}`. A tracked `sorry` is allowed here; if it stays, give the missing lemma in this task and keep the baseline. Verify `scripts/sorry-count.sh`.

## 4. Lean surface, wire format and exports

- [ ] 4.1 In `Metastrudel/Surface.lean`, implement `parse` (through `Elpi.Host` only; `parse-error` with position; `unsupported-construct` for every construct the Host reports outside the view, or the D4 fallback) and `print` (through the Host printer). Add a Lean property test that `parse (print (present q))` normalises back to `q` over generated normal programs, and a build check that no module imports an `Elpi` module other than `Elpi.Host` and `Elpi.Host.Ast`, annotated `verifies:: [[openspec:query-codec#Parsing through Elpi.Host only]] {level: unit}`. Verify that both run in `lake build`.
- [ ] 4.2 In `Metastrudel/Wire.lean`, define the format of design D8 for the eight payload kinds, and prove `decodeWire_encodeWire` and `encodeWire_decodeWire`, annotated `verifies:: [[openspec:query-codec#ABI payloads and statuses]] {level: proof}`. Verify `#guard`s on hand-written edge cases (an empty program, a 1 MiB Str, a truncated buffer rejected).
- [ ] 4.3 In `Metastrudel/Export.lean`, add the `@[export metastrudel_*_impl]` functions for init, finalize, abi version, parse, print, encode, decode and echo (each in `IO` with `try … catch`, mapping to the statuses of the spec), and `lean/ffi/metastrudel.c` with the C signatures of design D9. Annotate them `implements:: [[openspec:query-codec#Codec exported over the C ABI]]`. Verify that `grep -rn "@\[export" lean/Metastrudel` lists only `Export.lean`, and that `grep -rnE "panic!|get!|\]!" lean/Metastrudel/{Query,Codec,Wire,Vocab}.lean` prints nothing.

## 5. metastrudel-ref and vectors

- [ ] 5.1 Extend `Ref.lean`: `gen` writes `q-vocab.json`, `golden-query-ids.json` and one vector per `query-codec` scenario under `testvectors/v1/query-codec/`; `serve` answers `parse`, `print`, `encode` and `decode`, and accepts encoded programs inside commit sequences. Annotate it `implements:: [[openspec:query-codec#Codec test vectors]]`. Regenerate the M0 vectors, whose scans over a fresh store now also return the vocabulary. Verify that `metastrudel-ref gen` reproduces the corpus byte for byte, that `prelude.json` is unchanged, and that the diff of every other M0 vector adds only vocabulary rows.

## 6. Rust core

- [ ] 6.1 In `metastrudel-core`, generate `vocab` from `testvectors/v1/q-vocab.json`, seed new stores with it after the prelude, and extend the `prelude` check to retracts of any reserved id, with `implements::` annotations for [[openspec:query-codec#Shipped q: vocabulary]], [[openspec:kernel#Prelude]] and [[openspec:kernel#Closed Meta]]. Verify unit tests for the scenarios of those three requirements (`verifies:: … {level: unit}`), and that the M0 conformance suite still passes.
- [ ] 6.2 Add `metastrudel-core::query` (the mirror types of design D10, `QueryGraph`, and the `Codec` and `Frontend` traits) with `implements:: [[openspec:query-codec#Decoded query interface]]`. Verify that `cargo doc -p metastrudel-core` builds with no warnings.

## 7. metastrudel-lean-sys

- [ ] 7.1 Implement the worker thread, the once-only initialisation, the channel calls and the status mapping of design D9, with `implements:: [[openspec:query-codec#Lean runtime lifecycle]]`. Verify integration tests for the scenarios of Lean runtime lifecycle (eight concurrent callers; status 3 after finalize, in its own test binary) and of ABI payloads and statuses (statuses 1, 2 and 4 provoked from Rust), and a Rust test that the `CodecError` mirror has the 14 codes of Codec error codes, each annotated `verifies:: … {level: integration}`.

## 8. metastrudel-codec and metastrudel-dsl-elpi

- [ ] 8.1 Implement `wire` (mirror of `Wire.lean`), `LeanCodec: Codec`, `load` (the key closure), `names` (`q:Name` members of a scope) and `store_hints` (a `q:hints` Link only when the clause has none), with `implements::` annotations for Codec exported over the C ABI, Name table, Variable name hints and Stored-query homes. Verify one integration test per entry point.
- [ ] 8.2 Implement `ElpiFrontend: Frontend` in `metastrudel-dsl-elpi` (`compile` = parse + encode; all unknown names reported together). Verify an integration test that compiles, commits, loads and renders `owners X :- owns E, owner E X.` back to text with X and E.

## 9. Boundary, vector and differential tests

- [ ] 9.1 Marshalling: a proptest over generated canonical programs and Element lists that checks Rust → bytes → Lean (`decodeWire`/`encodeWire`) → bytes → Rust, with bytes and values unchanged, and encode-then-decode through the ABI returns the program. Annotate it `verifies:: [[openspec:query-codec#Marshalling round trip]] {level: integration}`, with one test per scenario. Verify 1,000 cases pass.
- [ ] 9.2 Vector replay: replay every `testvectors/v1/query-codec` vector through the ABI, and check the golden query ids, annotated `verifies:: [[openspec:query-codec#Codec test vectors#Codec vector replay]] {level: integration}` and `verifies:: [[openspec:query-codec#Query content ids#Golden query ids are stable]] {level: unit}`. Verify that a doctored vector fails the harness.
- [ ] 9.3 Differential commits: add the strategy of design D11 to `metastrudel-ref-bridge` (generated programs encoded through the ABI, committed on the in-memory store and on metastrudel-ref, with scans for `q:target`, `q:type`, `q:isa` and member scans of clauses), annotated `verifies::` [[openspec:query-codec#Encoded programs commit]], [[openspec:query-codec#Stored-query homes]], [[openspec:query-codec#Stored queries are queryable]] and [[openspec:query-codec#Stored-query validity]] `{level: differential}`. Verify 1,000 cases with identical outcomes, and that hand-built malformed nodes hit `key-hash` on both sides.
- [ ] 9.4 Scenario annotations: put one `verifies:: [[openspec:query-codec#<Requirement>#<Scenario>]]` comment directly above the `#guard`, Lean test or Rust test that proves each scenario of `specs/query-codec/spec.md` and the two `kernel` deltas. Verify that `tg trace query-codec --gaps` lists no scenario without a `verifies::`.

## 10. Docs and graph

- [ ] 10.1 Add `openspec: [query-codec]` to the frontmatter of `tg.md/concept-model.md`, and update `[[concept-model#Concept model#Stored queries]]` with `decided_by::` edges to ADRs 0040–0044. Verify `tg check` and `tg ontology check`.
- [ ] 10.2 Mark `docs/predesign.md` §7.3, §9 (`Query.lean` / `Codec.lean` lines and theorem 1) and §12 open question 8 as history covered by this spec, and fix the lines this design changed (`q:hint` → `q:hints`, `M |- G` → `q:Within`, constants as `q:Const`, the `q:type` / `q:isa` slots). Verify with `grep` that `q:hint =` no longer appears.

## 11. Integration check

- [ ] 11.1 Run `lake build`, `scripts/sorry-count.sh`, `cargo test --workspace --all-features`, `openspec validate add-query-codec --strict`, `tg check`, `tg ontology check` and `tg trace query-codec --gaps` / `tg trace kernel --gaps`, and close every gap they report. Verify that all pass, that the `sorry` count did not grow beyond the baseline recorded in 3.6, and that every requirement has an `implements::` and a `verifies::`.

## Workflow follow-up

- Before archiving, report the theorems proved, any `sorry` still open (with its baseline), and the requirements verified below proof level (Codec exported over the C ABI, ABI payloads and statuses on the Rust side, Codec error codes, Name table, Lean runtime lifecycle, Marshalling round trip, Codec test vectors, Variable name hints, Stored-query homes, Stored queries are queryable, Stored-query validity, Parsing through Elpi.Host only).
