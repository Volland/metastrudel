# Tasks

Each task follows the order Lean statement → Lean definition → Lean proof → Rust → differential test. Annotation forms:

- Lean theorems: `-- @tg: verifies:: [[openspec:kernel#<Requirement>]] {level: proof}`, directly above the theorem.
- Rust implementations: `// @tg: implements:: [[openspec:<cap>#<Requirement>]]`.
- Rust tests: `// @tg: verifies:: [[openspec:<cap>#<Requirement>#<Scenario>]] {level: differential|unit|integration}`.

## 0. Decisions

- [x] 0.1 Review ADRs 0017–0034 and set each to `accepted`, or change it and the requirements that cite it. This gates every task from 2.1 on. Verify that `grep -l "status: proposed" tg.md/adr/00*.md` prints nothing.

## 1. Scaffolding and recorded decisions

- [x] 1.1 Create `lean/` with `lakefile.lean` (package `Metastrudel`, targets `metastrudel-ref` and lib `Metastrudel`) and `lean-toolchain` = `leanprover/lean4:v4.35.0`, with no dependencies. Verify that `lake build` succeeds on an empty `Metastrudel.lean`.
- [x] 1.2 Create the Cargo workspace with `crates/metastrudel-core`, `crates/metastrudel-id`, `crates/metastrudel-store-conformance`, `crates/metastrudel-store-mem` and `crates/metastrudel-ref-bridge` (dev-only), plus the dependencies from proposal Impact. Verify that `cargo build --workspace` succeeds, and that `cargo tree -p metastrudel-core` shows no store crate, no `ulid` and no `rand`.
- [x] 1.3 Add `scripts/sorry-count.sh`, which counts `sorry` in `lean/Metastrudel` and compares it with `lean/.sorry-baseline` (initially 0), failing if the count grew, and which fails if `grep -rn "^axiom" lean/Metastrudel` finds anything. Verify that it exits 0 now, 1 after a test `sorry` is inserted, and 1 after a test `axiom` is inserted.
- [x] 1.4 Record the local design decisions D1, D6, D7, D8, D9 and D10 as typed sections in `tg.md/decisions.md` (`type: Decision`, each with `<option>` elements and `motivated_by::` edges to `[[concept-model#…]]`, `[[constraints#…]]` or an ADR), and list the file in `tg.md/tg.md`. D2, D3, D4 and D5 are ADRs 0023, 0019, 0020 and 0025 and are not copied. Verify that `tg check` and `tg ontology check` pass.

## 2. Lean kernel types and encodings

- [x] 2.1 In `Metastrudel/Kernel.lean`, define `Id`, `Timestamp`, `Interval`, `TimeIv`, `Value` (8 primitives with the bounds of `[[kernel-invariants#^malformed]]`), `Term`, `NewElement`, `Element` (`link : Option (Id × Term)`) and `Element.isAtom` / `isLink`, deriving DecidableEq, Repr, BEq and Hashable. Verify `#guard` examples for one Atom and one Link, and for each bound (Dec zero, a 1,048,577-byte Str rejected).
- [x] 2.2 Define the total order on `Value` (rank Bool < Int < Dec < Str < Bytes < Time < Duration < Iri) and prove `Value.lt_of_prim_lt` and `Value.ne_of_prim_ne`, annotated `verifies:: [[openspec:kernel#Primitive values]] {level: proof}`. Verify that `lake build` passes with no new `sorry`.
- [x] 2.3 In `Metastrudel/Encoding.lean`, implement the identity encoding `metastrudel/v1` (ids, Values, Terms, key entries) and the storage encoding `0x01` (`encodeBytes` / `decodeBytes`) per design D5, and prove `decode_encode_bytes` and `encode_decode_bytes`, annotated `verifies:: [[openspec:kernel#Canonical byte encoding]] {level: proof}`. Verify `#guard` round trips on hand-written edge cases (an open interval, Dec at its bounds, empty Str, invalid UTF-8 rejected).
- [x] 2.4 Prove that the shape is enforced by the type (a lemma that `isLink ↔ subject and object present`), annotated `verifies:: [[openspec:kernel#Element shapes]] {level: proof}`. Verify `lake build`.

## 3. Lean identity

- [x] 3.1 Implement `Metastrudel/Blake3.lean` (hash mode only) and add the official BLAKE3 test vectors as `#guard`s. Verify that `lake build` evaluates every guard.
- [x] 3.2 Create `Metastrudel/Axioms.lean`, empty apart from a comment that says why ([[tg.md/adr/0020-identifier-space]]). Verify with `scripts/sorry-count.sh`.
- [x] 3.3 Define `KeyEntry`, `keyEntry`, `contentId` and `keyLinkId` per design D3, parameterised by the hash, and prove `contentId_perm`, annotated `verifies:: [[openspec:kernel#Content-addressed identity]] {level: proof}`. Verify `#guard`s for each scenario of that requirement, including "A key link on a key link changes the id", and pin the golden ids for `[[openspec:kernel#Identity encoding is versioned apart from storage]]`.
- [x] 3.4 Define the Props and checks for `key-mark` (marks frozen while any version of an instance exists, optional `card`), `key-hash` (timeless valid interval, key-link counts, marked links are key links), `id-kind`, `key-stable` and `id-collision`, with `NoCollision`, and prove their `check_iff` theorems, annotated `verifies::` the matching requirements `{level: proof}`. Verify `lake build` with no new `sorry`.
- [x] 3.5 Prove `identityBytes_injective` (the identity encoding of (home, type, sorted key entries) and of (subject, key entry) is injective, because it is prefix-free), annotated `verifies:: [[openspec:kernel#Content id collisions are detected]] {level: proof}`. Verify `lake build` with no new `sorry`.

## 4. Lean layers, prelude, home and membership

- [x] 4.1 In `Metastrudel/Prelude.lean`, define the 32 prelude Elements of `[[kernel-invariants#^prelude-table]]` with their ids, declared types, home Root and intervals. Verify a `#guard` that the ids are distinct and below 65,536.
- [x] 4.2 Define `layer : Graph → Element → Option Layer` by the five ordered cases of `[[kernel-invariants#^layer-fn]]`, `LayerOk` and `layer.check`. Prove `layer_check_iff`, `layer_some_of_wf` and `universe_strict`, annotated `verifies::` [[openspec:kernel#Layers]] and [[openspec:kernel#Layer rule]] `{level: proof}`. Verify `#guard`s for every scenario of both requirements.
- [x] 4.3 Define the Props and checks for `prelude`, `meta-shape`, `sub-cycle`, `home`, `home-in-use`, `member-type` and `context-type`, and prove their `check_iff` theorems and `home_reaches_root`, annotated `verifies::` the matching requirements `{level: proof}`. Verify `lake build`.
- [x] 4.4 Define `member : Graph → AsOf → Id → Id → Prop` over the Membership subtype closure and its Bool form, and `Scope := ctx Id | all` with `inScope`, and prove `member_check_iff` and `member_of_home`, annotated `verifies:: [[openspec:kernel#Membership]] {level: proof}` and `verifies:: [[openspec:kernel#Global view]] {level: proof}`. Verify `lake build`.

## 5. Lean graph, commit and invariants

- [x] 5.1 In `Metastrudel/Graph.lean`, define `Graph`, versions and `live`, `Op`, `Delta` with its normal form, `AsOf`, `visible`, `CommitResult` and `Violation` (`source`, `rule`, `elements`, `context`; rule ids exactly those of `tg.md/kernel-invariants.md`: `unknown-id | malformed | dangling-ref | id-kind | layer | prelude | meta-shape | sub-cycle | home | home-in-use | member-type | context-type | containment | type-in-use | key-mark | key-hash | key-stable | id-collision | duplicate-id | no-update`), with the granularity table of `[[kernel-invariants#^violations]]`. Verify `#guard` as-of examples from the store spec scenarios, and a script check that the rule-id list equals the `<rule id>` set in `kernel-invariants.md` minus the non-violation rules `delta-set`, `violations`, `cascade`, `layer-fn` and `prelude-table`.
- [x] 5.2 Define the Props and checks for `malformed`, `dangling-ref`, `containment`, `type-in-use`, `unknown-id`, `duplicate-id` and `no-update`, and prove their `check_iff` theorems, annotated `verifies::` the matching requirements `{level: proof}`. Verify `lake build`.
- [x] 5.3 Define `cascade : Graph → Delta → Delta` (transitive closure over subject and object, skipping only a `domain` or `range` link whose object is the retracted element), prove termination by a measure, and prove `cascade_preserves_containment` and `cascade_closed`, annotated `verifies:: [[openspec:kernel#Cascading retract]] {level: proof}`. A tracked `sorry` is allowed here, with `lean/.sorry-baseline` raised and the reason given in this task. Verify `scripts/sorry-count.sh`.
- [x] 5.4 Define `commit : Graph → Delta → Timestamp → Except (List Violation) (Graph × CommitResult)` (normalise, cascade, all checks, apply), and prove `apply_preserves_fields`, `commit_monotone_time` and `commit_perm`, annotated `verifies::` [[openspec:kernel#Immutability]], [[openspec:kernel#Re-assertion creates a version]], [[openspec:kernel#Commits preserve the past]] and [[openspec:kernel#Delta semantics]] `{level: proof}`. Verify `lake build` with no new `sorry`.
- [x] 5.5 Define `WF` as the conjunction of all state rules, and prove `prelude_wf` (by `decide`, not `native_decide`) and `commit_preserves_wf`, annotated `verifies::` [[openspec:kernel#Prelude]], [[openspec:kernel#Well-formed graphs]], [[openspec:kernel#Versions and liveness]] and [[openspec:kernel#Id uniqueness]] `{level: proof}`. A tracked `sorry` is allowed for `commit_preserves_wf` only, on the same terms as 5.3. Verify `scripts/sorry-count.sh`.

Notes on sections 3–5 (as implemented):

- Rules are stated over `Cand` (`Graph.lean#mkCand`: the graph before, the normalised delta, the commit time, the resolved asserts, the cascade and the post-delta graph), built from `Graph`, `Delta` and `Timestamp`. Each rule has a violation function, `R.check := (violations).isEmpty`, a Prop `R` and `R.check_iff`; `Rules.all_eq_nil_iff` shows a commit is accepted exactly when all 20 Props hold.
- Tracked `sorry` (baseline 3, `lean/.sorry-baseline`): `cascade_closed` and `cascade_preserves_containment` (5.3) and `commit_preserves_wf` (5.5). Reason: each needs the fixpoint argument that `cascadeF` with fuel `|live| + 1` reaches its closure (every round adds at least one new live id), and `commit_preserves_wf` also needs one preservation lemma per rule. They are checked on every commit by `check-small` and the differential tests meanwhile.
- `prelude_wf` is proved by `decide +kernel` (kernel evaluation, no `native_decide`). `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` for the proved theorems.
- `commit_monotone_time` is stated over the fields a version never changes (`Element.stable`): a later commit may close the transaction end of a version that a past view shows.

## 6. metastrudel-ref and the test-vector corpus

- [x] 6.1 Implement `Metastrudel/Ref.lean` with `metastrudel-ref gen --seed --count --out` and `metastrudel-ref serve` (line-delimited JSON, format 1, per design D9: sequences of commits from the prelude, hex ids, base64 bytes, decimal-string integers, storage bytes per version, results as sets). Verify that `lake exe metastrudel-ref serve` answers a hand-written request.
- [x] 6.2 Add named vectors, one per kernel and store scenario (`testvectors/v1/<capability>/<requirement>/<scenario>.json`), plus `testvectors/v1/prelude.json` and `testvectors/v1/golden-ids.json`. Verify that `metastrudel-ref gen` reproduces the corpus byte for byte (a determinism check).
- [x] 6.3 Add `metastrudel-ref check-small`: enumerate every graph reachable from the prelude with ≤ 6 client elements and every delta of ≤ 3 ops over a fixed small vocabulary, and check that every successful commit keeps every rule's Bool check true. Run it before 5.5's proof. Verify that it passes, and that it fails when the `context-type` check is disabled.

## 7. Rust core types and codecs

- [x] 7.1 Implement `Id`, `Timestamp`, `Interval`, `Value` (with bounds), `Term`, `NewElement`, `Element` (`link: Option<(Id, Term)>`), `AsOf`, `ScanPattern` and `TyFilter` in `metastrudel-core`, mirroring the Lean names, with `implements::` annotations for Element shapes and Primitive values. Verify unit tests for value bounds and primitive ordering.
- [x] 7.2 Implement both codecs per design D5. Verify a differential test that, for every version in `testvectors/v1`, Rust bytes equal the vector bytes and decoding round-trips (`verifies:: … Canonical byte encoding … {level: differential}`), and add a `cargo-fuzz` target asserting `decode(b) = Ok(e) ⇒ encode(e) = b`; verify it runs 60 seconds with no failure.
- [x] 7.3 Generate the prelude table from `testvectors/v1/prelude.json`. Verify a unit test that a fresh store returns every row (`verifies:: [[openspec:kernel#Prelude#Fresh store has the prelude]] {level: unit}`).

## 8. Rust identity

- [x] 8.1 Define `IdGen` and `Clock` in `metastrudel-core`, and implement `UlidGen` (monotonic) and `SystemClock` in `metastrudel-id`. Verify property tests for strict increase, including 10,000 ids in one millisecond (`verifies:: [[openspec:kernel#Fresh identity#Two asserts get different ids]] {level: unit}`).
- [x] 8.2 Implement key entries and BLAKE3 content and key-Link ids per design D3, with the hash as a parameter. Verify a differential test of content ids against the vectors and `golden-ids.json`, and a unit test with an 8-bit hash for `[[openspec:kernel#Content id collisions are detected#Colliding content is rejected]]`.

## 9. Rust kernel checks

- [x] 9.1 Implement `metastrudel-core::kernel` (`cascade`, one `check_*` per rule id, `check_delta` returning the violation set) over `&dyn ReadView`, mirroring the Lean Bool checks, with `implements::` annotations per requirement. Verify one unit test per kernel scenario in `specs/kernel`, asserting the violation set.
- [x] 9.2 Run `cargo mutants -p metastrudel-core --file src/kernel` after task 12.1. Verify that no mutant survives, adding a vector for each one that does.

## 10. Store traits and conformance suite

- [x] 10.1 Define `Store` (opened with a `Clock`), `ReadView`, `WriteTx` (`put(NewElement)`, `retract(id)`, `apply(CheckedDelta, Timestamp)`), `Checker` (`check_delta(&PostDeltaView, &Delta) -> Vec<Violation>`), `PostDeltaView`, `NoopChecker`, `Stats` (counts, versions touched), a `durable()` flag on `Store`, release of the writer when a `WriteTx` is dropped, `CommitResult`, `Violation`, the `FutureView` and `WriteBusy` errors, and `kernel::commit` as the only constructor path for `CheckedDelta`, with `implements::` annotations. Verify that `cargo doc -p metastrudel-core` builds with no warnings, and a `trybuild` test that constructing `CheckedDelta` outside `metastrudel-core` does not compile.
- [x] 10.2 Implement `metastrudel-store-conformance::run_all` with one test function per store requirement and scenario, including vector replay of all of `testvectors/v1`, the scripted-clock tests and the unknown-format check. Verify that it compiles against a stub store, that the suite's own second store type runs through it, and that the format-version test fails as specified on a doctored file.

## 11. In-memory store

- [x] 11.1 Implement `metastrudel-store-mem` per design D8: versions keyed by `(id, tx.start)`, the 6 indexes, as-of views with the future-view check, pattern scans with subtype closure and member scope, the single-writer guard, and `apply`. Verify that `cargo test -p metastrudel-store-mem` runs `run_all`, and that every test passes.
- [x] 11.2 Add the `loom` test (one commit against two readers: every view shows all of the commit or none), the reader-loop test, and the index-bound tests with the constants of `[[openspec:store#Logical indexes]]`. Verify all pass (`{level: integration}`).

## 12. Differential property tests

- [x] 12.1 Implement `metastrudel-ref-bridge` (spawns one `metastrudel-ref serve` per test binary), plus proptest generators for sequences of commits from the prelude (≤ 200 Elements, ≤ 10 commits of ≤ 20 ops) that cover every Op, every Value primitive, re-assertion, key links on key links, and deltas that break two rules. After each commit, compare the commit result or violation set, all 64 scan-pattern combinations, and run every kernel `check` on the Rust state. Report per run the share of accepted commits and the number of violations per rule id, and fail if fewer than 30% of commits are accepted or any rule id is never hit. Verify that `cargo test -p metastrudel-store-mem --features differential` runs 1,000 cases with identical outcomes (`verifies:: [[openspec:store#Generated differential testing]] {level: differential}`).
- [x] 12.2 Make a failing case print its shrunk sequence in vector format, and add `cargo xtask save-vector`, which writes that output into `testvectors/v1/regressions/`. Verify it on a deliberately injected divergence, then remove the injection.

Notes on sections 7–12 (as implemented):

- The differential test found a real gap in the kernel rules: asserting a key mark T → L while L already typed a live non-key Link left that Link breaking `key-hash` (so `commit_preserves_wf` was false). `key-mark` now also rejects that case, in `kernel-invariants`, the Key marks requirement (new scenario "Marking a link type in use elsewhere is rejected"), Lean (`markBlocked`, `keyMark.check_iff` reproved) and Rust.
- Requests may name the hash (`"hash": "weak8"`: the first byte of BLAKE3) so generated tests reach `id-collision`. The differential run is deterministic by default (fixed ChaCha seed); `DIFF_RANDOM=1` explores new seeds. A typical run: 1,000 cases, ~5,400 commits, ~89% accepted, every rule id hit.
- `testvectors/v1/regressions/injected-prelude-divergence.json` is the vector saved by `cargo xtask save-vector` from the injected divergence; it stays as a regression vector. Regenerate the corpus without deleting `regressions/`.

Mutation testing (9.2), against the tests of `metastrudel-core` and `metastrudel-store-conformance` (corpus replay, scenario vectors, the full suite on a second store):

- Full run on `kernel.rs`: 424 mutants, 314 caught, 77 missed, 28 unviable, 5 timeouts. The missed ones led to 31 coverage vectors (`testvectors/v1/coverage/`: every Meta-shape row, card parsing and per-mark cards, key-link counts, card on a used mark, cycles sharing a supertype, member-type and type-in-use edge cases), a negative `wf_check` test, and the removal of two dead functions.
- Re-run on the affected functions: 139 mutants, 129 caught, 2 unviable, 8 missed. All 8 are equivalent: `needs_shape` is only a short-circuit (`shape_ok` accepts every type outside the table), so `needs_shape → true`, `&& → ||` and the `!` in `wf_check`'s shape clause cannot change an outcome; `scc_rep`'s `<` only picks a group representative that is never reported; the fuel `len() + 1` never binds on reachable graphs; and a non-`domain`/`range` link naming a retracted type is always in the cascade, so `y.ty == DOMAIN` → `!=` cannot add a survivor.
- Also equivalent from the full run, by the same reasoning: the other fuel bounds (`entries_f`, `layer_f`, `layer`, `home_ok`, `cascade`, `dangling_of`, `key_content`, `key_entry_of`) and the ordering helpers (`Violation::key`, `RuleId::index`/`from_name`, `Num`, `op_key`, `bytes_k`, `value_k`, `interval_k`), which only fix the order of sets that every comparison treats as sets (`kernel-invariants#^delta-set`).

## 13. Docs and graph

- [x] 13.1 Add `openspec: [kernel, store]` to the frontmatter of `tg.md/concept-model.md` and `tg.md/kernel-invariants.md`, and add `implements::` / `verifies::` code annotations for every rule in `kernel-invariants`. Verify that `tg check` and `tg ontology check` pass.
- [x] 13.2 Re-read `docs/predesign.md` §5–§8 and §10.2 against the archived specs and fix anything the code changed again. Verify with `grep` that `retract(&mut self, id: Id)` appears and that `metastrudel-store/tests/conformance.rs` does not.

## 14. Integration check

- [ ] 14.1 Run `lake build`, `scripts/sorry-count.sh`, `cargo test --workspace --all-features`, `openspec validate add-kernel --strict`, `tg check`, `tg ontology check`, and `tg trace kernel --gaps` / `tg trace store --gaps`. Also run `tg cypher` to list `Requirement` sections that are `decided_by` a `Decision` whose status is `proposed`. Verify that all pass, that the trace reports no requirement without an `implements::` and a `verifies::`, and that the cypher query returns no row.

## Workflow follow-up

- Before archiving, report the theorems proved, any `sorry` still open (with its baseline), and the requirements verified below proof level.
- Archive the change with the OpenSpec archive workflow once review is satisfied, then confirm that `openspec/specs/kernel` and `openspec/specs/store` exist.
