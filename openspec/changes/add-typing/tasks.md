# Tasks

Each group follows the order Lean statement → Lean definition → Lean proof (or a tracked `sorry`) → Rust → differential test. Annotation forms:

- Lean theorems: `-- @tg: verifies:: [[openspec:typing#<Requirement>]] {level: proof}`, directly above the theorem.
- Rust implementations: `// @tg: implements:: [[openspec:<cap>#<Requirement>]]`, on the line above the function, type or file.
- Rust and Lean tests: `// @tg: verifies:: [[openspec:<cap>#<Requirement>#<Scenario>]] {level: differential|unit|integration}`, directly above the test.

## 0. Decisions

- [ ] 0.1 Review ADRs 0035–0039 and set each to `accepted`, or change it and the requirements that cite it. This gates every task from 2.1 on. Verify that `grep -l "status: proposed" tg.md/adr/003[5-9]*.md` prints nothing.

## 1. Docs and graph first

- [ ] 1.1 Create `tg.md/typing-rules.md` (`type: Requirement`, `openspec: [typing]`) from design D4: an intro saying it is the single list of typing rule ids, one `<rule id="…" strength="must">` per id (`allowed-type`, `domain`, `range`, `card`, `member-card`, `binding`, `rule-conflict`, `foreign-parameter`, `refinement`) with its condition, the granularity table, and `decided_by::` edges to ADRs 0013, 0035, 0036 and 0037. List it in `tg.md/tg.md`. Then replace each backticked typing rule name in `openspec/changes/add-typing/specs/typing/spec.md` (or, after archive, `openspec/specs/typing/spec.md`) with `[[typing-rules#^<id>]]` where it names the rule's condition. Verify that `tg check` passes.
- [ ] 1.2 In `tg.md/kernel-invariants.md`, add ids 29–33 to `^prelude-table` and the three rows of design D3 to `^meta-shape`, and reserve id 34 in a sentence. Verify that `tg check` passes and that `scripts/check-rule-ids.sh` still passes.
- [ ] 1.3 Add the proposal's Glossary additions to `CONTEXT.md`, and the five predicate Link types to its Meta paragraph. Verify that no requirement in `specs/typing` uses a word that `CONTEXT.md` lists under _Avoid_ (a `grep` over the _Avoid_ lists).
- [ ] 1.4 Record the local decisions D1, D2, D5, D7 and D9 as typed sections in `tg.md/decisions.md` (`type: Decision`, `<option>` elements, `motivated_by::` edges to `[[concept-model#…]]`, `[[constraints#…]]` or an ADR), and the constraints of design Context as `constrains::` edges (`{strength: must}`) to the requirements they bind, adding a `Constraint` section to `tg.md/constraints.md` for "decidable write-time checking" and for the crate dependency rule. Check that `tg.md/adr/adr.md` lists ADRs 0035–0039 with their summaries. Verify that `tg check` and `tg ontology check` pass.
- [ ] 1.5 Add `typing` to the `openspec:` frontmatter of `tg.md/concept-model.md`, and update its Signature, Parameters and bindings, Declared and derived types and Values sections to name the rule table, conformance, refinement predicates and the FastChecker, each with a `decided_by::` edge to the ADR that settles it. Verify that `tg check` passes.

## 2. Lean patterns

- [ ] 2.1 In `Metastrudel/Pattern.lean`, state `Re`, `Matches : Re → List Char → Prop`, `match_iff`, `pderiv_bound` and `parse_size` (with `sorry` bodies allowed only until 2.3 in the same commit series; the baseline must not grow at the end of 2.3). Verify `lake build`.
- [ ] 2.2 Define the parser of design D6 (total, on fuel bounded by the input length), `positions`, `nullable`, `pd`, `pdWord` and `matchB`. Add `#guard`s for every scenario of [[openspec:typing#Pattern syntax]] and [[openspec:typing#Pattern matching]], for each grammar production, and for the rejection of `^`, `$`, `\1`, `*?`, `a**`, `{2,1}`, `{1001}` and `(abc){100}`. Verify `lake build` evaluates every guard.
- [ ] 2.3 Prove `match_iff`, `parse_size` and `pderiv_bound`, annotated `verifies:: [[openspec:typing#Pattern matching]] {level: proof}` and `verifies:: [[openspec:typing#Pattern syntax]] {level: proof}`. A tracked `sorry` is allowed for `pderiv_bound` only, with `lean/.sorry-baseline` raised by one and the reason written here. Verify `scripts/sorry-count.sh`.

## 3. Lean prelude, kernel shapes and violations

- [ ] 3.1 In `Prelude.lean` add ids 29–33 with names; in `Graph.lean` add the `meta-shape` rows of design D3 (calling `Pattern.parse` and `parseCard`). Change `Violation.rule` to `RuleRef` and add `TypingRuleId` with names, per design D8. Verify `#guard`s for the new kernel scenarios of [[openspec:kernel#Meta link shapes]] and [[openspec:kernel#Prelude]], and a `#guard` that the kernel and typing rule names are disjoint.
- [ ] 3.2 Re-prove `prelude_wf` (by `decide +kernel`) and `metaShape_check_iff`, and check that every M0 theorem still builds. Regenerate `testvectors/v1/` for the new prelude (format 1). Verify `lake build`, `scripts/sorry-count.sh`, and that `metastrudel-ref gen` reproduces the regenerated corpus byte for byte.

## 4. Lean signature view

- [ ] 4.1 In `Metastrudel/Sig.lean`, state `decodeSig_sound`, `closure_mono` and `ruleTable_union`. Define `Sig`, `decodeSig`, `closure`, `params`, `conformances`, `bindingOf`, `Table`, `table` and `allowed` per design D2. Verify `#guard`s for every scenario of [[openspec:typing#Signature view]] and [[openspec:typing#Signature extension]].
- [ ] 4.2 Prove `decodeSig_sound`, `closure_mono` and `ruleTable_union`, annotated `verifies::` [[openspec:typing#Signature view]], [[openspec:typing#Signature extension]] and [[openspec:typing#Rule applicability]] `{level: proof}`. Verify `lake build` with no new `sorry`.

## 5. Lean typing and conformance

- [ ] 5.1 In `Metastrudel/Typing.lean`, state `Typed` (with its `ExtJudge` parameter), `typed_check_iff`, `typed_sub` and `refined_sub`; define `typedB`, `bases` and `predsHold` (design D1, D3). Prove the three theorems, annotated `verifies::` [[openspec:typing#Derived typing]] and [[openspec:typing#Value refinement semantics]] `{level: proof}`. Verify `#guard`s for every scenario of both requirements.
- [ ] 5.2 Define, per typing rule id, the violation function, the Prop and `<rule>.check` (design D4, with `tv` building `checker "fast"` violations), and prove the nine `<rule>_check_iff` theorems, annotated `verifies::` [[openspec:typing#Parameters and bindings]], [[openspec:typing#Rule conflicts]], [[openspec:typing#Foreign parameters]], [[openspec:typing#Allowed member types]], [[openspec:typing#Domain rule]], [[openspec:typing#Range rule]], [[openspec:typing#Cardinality rule]], [[openspec:typing#Member cardinality]] and [[openspec:typing#Refinement well-formedness]] `{level: proof}`. Verify `#guard`s for every scenario of those requirements.
- [ ] 5.3 Define `Conforms`, `SigConsistent`, `RefinementsOk` and `TypedWF`, and prove `conforms_check_iff`, `sigConsistent_check_iff`, `refinementsOk_check_iff` and `conforms_antitone`, annotated `verifies::` [[openspec:typing#Conformance]] and [[openspec:typing#Signature extension]] `{level: proof}`. Add the External `#guard`s of design D8 on a hand-built `Sig`, annotated `verifies:: [[openspec:typing#External refinements without an ElpiChecker]] {level: unit}`. Verify `lake build` with no new `sorry`.

## 6. Lean affected contexts and the FastChecker

- [ ] 6.1 In `Metastrudel/FastCheck.lean`, state `affected_complete`, `refinement_untouched`, `fastcheck_sound`, `fastcheck_exact`, `fastcheck_preserves_typedwf`, `fastcheck_open_silent`, `fastcheck_source`, `commitChecked_kernel_first`, `commitChecked_nil`, `prelude_typedwf` and `commitChecked_typedwf` (design D5, D8).
- [ ] 6.2 Define `affected` (the five clauses of design D5), `refTouched`, `fastCheck`, `deferred` and `commitChecked`. Verify `#guard`s for every scenario of [[openspec:typing#Affected contexts]], [[openspec:typing#FastChecker verdict]], [[openspec:typing#Closing and opening a context]], [[openspec:typing#Rebinding a parameter]] and [[openspec:typing#Typing violations]].
- [ ] 6.3 Prove every theorem of 6.1, annotated `verifies::` [[openspec:typing#Affected contexts]], [[openspec:typing#FastChecker verdict]], [[openspec:typing#Closed contexts are the only typed contexts]], [[openspec:typing#Typing violations]] and [[openspec:typing#Reachable graphs are typed-well-formed]] `{level: proof}`. Run task 7.3's model check first. A tracked `sorry` is allowed for `affected_complete` only, on the same terms as 2.3. Verify `scripts/sorry-count.sh`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## 7. metastrudel-ref

- [ ] 7.1 Extend `Json.lean` and `Ref.lean` with format 2 per design D10: read formats 1 and 2, the `checker` entry (`none`, `fast`, run through `commitChecked`), the `typed`, `matches` and `affected` entries and their replies. Verify that `lake exe metastrudel-ref serve` answers a hand-written format 2 request and still answers a format 1 request unchanged.
- [ ] 7.2 Add named typing vectors, one per scenario of `specs/typing` that a commit sequence can express (`testvectors/v2/typing/<requirement>/<scenario>.json`), and one per new kernel scenario under `testvectors/v1/kernel/`. Verify that `metastrudel-ref gen` reproduces both corpora byte for byte.
- [ ] 7.3 Add `metastrudel-ref check-small --typing [--disable-affected N]` per design D10. Verify that it passes, and that it fails for each N in 1–5.

## 8. Rust core

- [ ] 8.1 In `metastrudel-core`: `Rule::{Kernel, Typing}` and `TypingRuleId` in `Violation`, `Checker::committed` (default no-op) called by `kernel::commit` after an applied commit that changed a version, `PostDeltaView::last_commit()`, the prelude rows regenerated from `testvectors/v1/prelude.json`, and the `meta-shape` rows. Update every caller in the workspace. Annotate `implements:: [[openspec:store#Checker sees the commits it builds on]]`, `[[openspec:kernel#Prelude]]` and `[[openspec:kernel#Meta link shapes]]`. Verify `cargo test --workspace`, and an integration test with a recording checker for both scenarios of [[openspec:store#Checker sees the commits it builds on]] `{level: integration}`.
- [ ] 8.2 Implement `metastrudel-core::pattern` (parser, `positions`, Antimirov matcher with hash-consed terms and an optional bounded transition cache) mirroring `Pattern.lean`, annotated `implements::` [[openspec:typing#Pattern syntax]] and [[openspec:typing#Pattern matching]]. Verify unit tests for every pattern scenario and the integration cost test of design D6 (`{level: integration}`).
- [ ] 8.3 Update the vector harness of `metastrudel-store-conformance` for format 2: read formats 1 and 2, replay only checker-`none` vectors, and fail on any other format. Verify the three scenarios of [[openspec:store#Lean reference and test vectors]] `{level: differential}` and that the whole `testvectors/v1/` corpus replays.

## 9. Rust FastChecker

- [ ] 9.1 Create `crates/metastrudel-types` (depends on `metastrudel-core` only): `sig.rs`, `typed.rs`, `rules.rs`, `affected.rs`, `fast.rs` mirroring the Lean Bool functions name for name (design D7), with `FastChecker` named `fast`. Annotate `implements::` for every requirement of `specs/typing` on the function that realises it. Verify `cargo tree -p metastrudel-types` lists no other workspace crate (`verifies:: [[openspec:typing#FastChecker in Rust]] {level: unit}`).
- [ ] 9.2 Implement the cache of design D9 in `cache.rs`, annotated `implements:: [[openspec:typing#Rule table cache]]`. Verify the integration test "Commit the cache did not see" `{level: integration}`.

## 10. Differential tests

- [ ] 10.1 Replay every `testvectors/v2/typing/` vector on `metastrudel-store-mem` with the `FastChecker`, comparing results, violation sets, affected sets and query answers, with one `verifies:: [[openspec:typing#<Requirement>#<Scenario>]] {level: differential}` per scenario. Verify all pass.
- [ ] 10.2 Add proptest generators per design D10 in `metastrudel-types/tests/differential.rs`, comparing every commit outcome, affected set and `typed` answer with `metastrudel-ref`, and failing below 30% accepted commits or with any typing rule id unhit. Verify 1,000 cases pass (`verifies:: [[openspec:typing#Typing reference and differential testing#Generated typing sequences agree]] {level: differential}`).
- [ ] 10.3 Add a pattern proptest (patterns from the grammar with near-miss mutations, inputs from the pattern's alphabet plus noise) comparing `parse` and `matchB` with `metastrudel-ref` `matches` queries. Verify 10,000 cases pass `{level: differential}`.
- [ ] 10.4 Run 10.2 with the cache on and off and require identical violation sets (`verifies:: [[openspec:typing#Rule table cache#Rule change invalidates the cached table]] {level: differential}`).
- [ ] 10.5 Run `cargo mutants -p metastrudel-types` and `cargo mutants -p metastrudel-core --file src/pattern.rs`. Verify that no mutant survives except equivalent ones, each listed here with its reason; add a coverage vector under `testvectors/v2/typing/coverage/` for each one that is not.

## 11. Annotations and trace

- [ ] 11.1 Check that every requirement of `specs/typing`, and each modified or added `kernel` and `store` requirement, has an `implements::` annotation on its code and a `verifies::` annotation on a theorem or test, and that every scenario has a `verifies::` annotation directly above its test (`#guard` block, vector replay test or integration test). Add the missing ones. Verify `tg trace typing --gaps` reports no gap.

## 12. Integration check

- [ ] 12.1 Run `lake build`, `scripts/sorry-count.sh`, `cargo test --workspace --all-features`, `openspec validate add-typing --strict`, `tg check`, `tg ontology check`, and `tg trace typing --gaps`, `tg trace kernel --gaps` and `tg trace store --gaps`. Run `tg cypher` to list `Requirement` sections `decided_by` a `Decision` whose status is `proposed`. Verify that all pass, that the `sorry` count did not grow beyond the tracked exceptions of 2.3 and 6.3, and that the cypher query returns no row.

## Workflow follow-up

- Before archiving, report the theorems proved, any `sorry` still open (with its baseline), and the requirements verified below proof level.
