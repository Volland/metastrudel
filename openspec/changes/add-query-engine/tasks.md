# Tasks

Each section follows the order Lean statement → Lean definition → Lean proof → Rust → differential test. Annotation forms:

- Lean theorems: `-- @tg: verifies:: [[openspec:query#<Requirement>]] {level: proof}`, directly above the theorem.
- Rust implementations: `// @tg: implements:: [[openspec:<cap>#<Requirement>]]`, on the line above the function, type or file.
- Rust tests: `// @tg: verifies:: [[openspec:<cap>#<Requirement>#<Scenario>]] {level: differential|unit|integration}`, directly above the test.

## 0. Decisions

- [ ] 0.1 Review ADRs 0045–0049 and set each to `accepted`, or change it and the requirements that cite it. This gates every task from 2.1 on. Verify that `grep -l "status: proposed" tg.md/adr/004[5-9]*.md` prints nothing.
- [ ] 0.2 Confirm the decoded-form interface with `add-query-codec` (proposal, Interfaces): answer variables, numbered variables, optional scope, and the goal forms Match (with the closure flag), comparison, negation, scoped conjunction and Call. Record any difference in design D1 and in `Eval.ofDecoded` before task 2.1. Verify that both changes' design texts name the same goal forms.

## 1. Scaffolding and recorded decisions

- [ ] 1.1 Add `lean/Metastrudel/Eval.lean`, `Plan.lean` and `History.lean` to the `Metastrudel` lib, empty apart from their module docs. Verify `lake build`.
- [ ] 1.2 Add `crates/metastrudel-query` (depends only on `metastrudel-core`) and `crates/metastrudel-query-conformance` (test library: `metastrudel-core`, `metastrudel-query`, `serde_json`) to the workspace. Verify `cargo build --workspace`, and that `cargo tree -p metastrudel-query` shows no store crate.
- [ ] 1.3 Record the local design decisions D5 (plans are checked), D7 (pull-based executor), D8 (streaming scans with batch locks) and D10 (crates and format 2) as typed sections in `tg.md/decisions.md` (`type: Decision`, each with `<option>` elements and `motivated_by::` edges to an ADR, `[[concept-model#…]]` or `[[constraints#…]]`), and add `constrains::` edges from `[[constraints#Constraints#lean-elpi platform]]` where D1 relies on it. D2, D4, D6 and D9 are ADRs 0046–0049 and are not copied. Verify `tg check` and `tg ontology check`.

## 2. Lean statements

- [ ] 2.1 In `Eval.lean`, define the engine form (`Var`, `Slot`, `ScopeRef`, `Match`, `CmpOp`, `Goal`, `Query`, `Answer`, `Interp`) per design D1, deriving DecidableEq, Repr, BEq and Hashable, and `Eval.ofDecoded`, which maps comparison builtins to `cmp`, `q:Within` to `scoped` and `q.here` to the run's scope, and refuses the constructs of [[openspec:query#Unsupported goals are refused]] with `unsupported-goal`. Verify `#guard`s for `[[openspec:query#Accepted query form#Comparison builtin becomes a comparison]]` and that a `=>` goal is refused.
- [ ] 2.2 State, with `sorry` bodies counted against the baseline, every theorem of the proposal's table: `mem_eval_iff`, `eval_nodup`, `eval_sorted`, `scope_flatten`, `scope_innermost`, `not_iff_absent`, `cmp_iff`, `bound_check_iff`, `safe_check_iff`, `eval_commit_past`, `eval_instantiate`, `isAnswer_indep_interp`, `planOk_check_iff`, `plan_preserves_answers` and `mem_history_iff`. Verify `lake build`, and record the temporary `sorry` count in this task; tasks 3.1–3.6 bring it back to the baseline.

## 3. Lean definitions and proofs

- [ ] 3.1 Define `Slot.agrees`, `SatMatch`, `SatGoal` / `SatAll` (mutual, structural), `IsAnswer`, `Bound`, `Safe` and their Bool checks, and `eval`. Prove `bound_check_iff`, `safe_check_iff`, `cmp_iff`, `not_iff_absent`, `isAnswer_indep_interp`, `eval_sorted`, `eval_nodup` and `mem_eval_iff`, annotated `verifies::` [[openspec:query#Bound variables]], [[openspec:query#Safe queries]], [[openspec:query#Comparisons]], [[openspec:query#Negation is scoped absence]], [[openspec:query#Answers are sets]], [[openspec:query#Match semantics]], [[openspec:query#Match field equality]], [[openspec:query#Members in a scope]], [[openspec:query#Scope terms]] and [[openspec:query#Lean query semantics]] `{level: proof}`. Verify one `#guard` per scenario of those requirements, and `#print axioms` on each theorem.
- [ ] 3.2 Define `flatten` and prove `scope_flatten` and `scope_innermost`, annotated `verifies:: [[openspec:query#Scope of a goal]] {level: proof}`. Verify a `#guard` for `[[openspec:query#Scope of a goal#Inner scope replaces the outer one]]`.
- [ ] 3.3 Prove `eval_commit_past` from `commit_monotone_time`, annotated `verifies:: [[openspec:query#Answers as of the past are stable]] {level: proof}`. Verify `lake build` with no new `sorry`.
- [ ] 3.4 Define `Query.instantiate` and prove `eval_instantiate`, annotated `verifies:: [[openspec:query#Query arguments]] {level: proof}`. Verify the `#guard` for `[[openspec:query#Query arguments#Owner given as an argument]]`.
- [ ] 3.5 In `Plan.lean`, define `Access`, `Step`, `Plan`, `ValidPlan`, `planOk` and `run` per design D5, and prove `SatAll_perm`, `scan_pushed_iff`, `planOk_check_iff` and `plan_preserves_answers`, annotated `verifies::` [[openspec:query#Valid plans]] and [[openspec:query#Plans preserve answers]] `{level: proof}`. A tracked `sorry` is allowed for `plan_preserves_answers` only, with `lean/.sorry-baseline` raised and the reason written here. Verify `#guard`s for `[[openspec:query#Valid plans#Negation placed too early]]` and `scripts/sorry-count.sh`.
- [ ] 3.6 In `History.lean`, define `EventKind`, `Event`, `HistoryPattern` and `history` per design D9, and prove `mem_history_iff`, annotated `verifies:: [[openspec:store#History scans]] {level: proof}`. Verify `#guard`s for both scenarios of that requirement.

## 4. metastrudel-ref and vectors

- [ ] 4.1 Extend `Json.lean` and `Ref.lean` with format 2 (design D10): the `query`, `planCheck` and `history` requests, answers as sorted arrays, and reading formats 1 and 2. Verify that `lake exe metastrudel-ref serve` answers one hand-written request of each kind, and still answers a format 1 request.
- [ ] 4.2 Add named format 2 vectors, one per scenario of `specs/query` and of the new `store` requirements (`testvectors/v2/<capability>/<requirement>/<scenario>.json`), from `Vectors.lean`. Verify that `metastrudel-ref gen` reproduces `testvectors/v2/` byte for byte and leaves `testvectors/v1/` unchanged.

## 5. Rust core

- [ ] 5.1 In `metastrudel-core::query`, define the engine form mirroring `Eval.lean` names, the conversion from the decoded form (as in task 2.1), `Answer`, and the errors `UnsupportedGoal`, `UnsafeVariable`, `CallNeedsReasoner`, annotated `implements::` [[openspec:query#Accepted query form]] and [[openspec:query#Unsupported goals are refused]]. Verify unit tests for `[[openspec:query#Unsupported goals are refused#Hypothetical goal is refused]]`, `[[openspec:query#Accepted query form#Default scope is All]]` and `[[openspec:query#Accepted query form#Comparison builtin becomes a comparison]]`.
- [ ] 5.2 In `store.rs`, rename the `Stats` struct to `Counters` (`Store::counters()`), add the `Stats` trait and `IndexKey` with `ReadView: Stats`, make `ReadView::scan` return a stream and add `scan_all`, and add `HistoryPattern`, `EventKind`, `Event`, `Store::history` and the `UnsupportedPattern` error; update every caller in the workspace. Annotate `implements::` [[openspec:store#Planner statistics]], [[openspec:store#Streaming scans]], [[openspec:store#History scans]] and [[openspec:store#History scan limits]]. Verify `cargo build --workspace` and `cargo doc -p metastrudel-core` with no warnings.
- [ ] 5.3 Implement `Stats` for `PostDeltaView` by counting its overlay. Verify that the M0 conformance suite still passes.

## 6. In-memory store

- [ ] 6.1 Implement the transaction-time index (`by_tx`, an assert entry on insert and a retract entry when `apply` closes a transaction end) and `history` with its limits, annotated `implements::` [[openspec:store#Transaction-time index]], [[openspec:store#History scans]] and [[openspec:store#History scan limits]]. Verify unit tests for every scenario of those three requirements.
- [ ] 6.2 Implement streaming scans with batch-wise read locks (design D8), annotated `implements:: [[openspec:store#Streaming scans]]`, and extend the `loom` model with a streaming scan interleaved with a commit. Verify the loom test, and `[[openspec:store#Streaming scans#First results of a large scan]]`.
- [ ] 6.3 Implement per-key counts, distinct counts and `estimate` (design D6), annotated `implements::` [[openspec:store#Planner statistics]] and [[openspec:store#Estimates bound scans]]. Verify unit tests for `[[openspec:store#Planner statistics#Estimates read nothing]]` and `[[openspec:store#Estimates bound scans#Single-key estimate is tight]]`.

- [ ] 6.4 Only if `add-persistent-stores` has landed: implement tasks 6.1–6.3 in `metastrudel-store-redb` and `metastrudel-store-sqlite` (each durable store keeps the transaction-time index crash-consistent with its other indexes). Verify that the store conformance suite passes on each.

## 7. Store conformance

- [ ] 7.1 Add to `metastrudel-store-conformance` one test function per scenario of Streaming scans, History scans, History scan limits, Transaction-time index, Planner statistics, Estimates bound scans and Format 2 vectors, plus replay of every store entry in `testvectors/v2/`, each annotated `verifies:: [[openspec:store#<Requirement>#<Scenario>]]` with its level. Update the `Logical indexes` tests to read `Counters` (`verifies:: [[openspec:store#Logical indexes#Reverse adjacency]]` and `#History counts toward the bound`, `{level: integration}`), and the harness to accept formats 1 and 2 (`verifies::` the three scenarios of [[openspec:store#Lean reference and test vectors]]). Verify that the suite passes on the in-memory store and on its own second store type.

## 8. Planner

- [ ] 8.1 Implement `safe` (the Bool check of `Safe`, naming the first offending variable) and the Call refusal, annotated `implements::` [[openspec:query#Bound variables]], [[openspec:query#Safe queries]] and [[openspec:query#Calls need a reasoner]]. Verify unit tests for `[[openspec:query#Safe queries#Answer variable only under negation]]`, `[[openspec:query#Safe queries#Comparison on an unbound variable]]`, `[[openspec:query#Bound variables#Bound variables flow into a negation]]` and `[[openspec:query#Calls need a reasoner#Derived typing is refused]]`.
- [ ] 8.2 Implement `flatten`, the cost model, access paths and greedy order with cached estimates (design D2, D6), annotated `implements::` [[openspec:query#Scope of a goal]], [[openspec:query#Planner order]], [[openspec:query#Planner cost and access paths]] and [[openspec:query#Planning cost is bounded]]. Verify golden-plan unit tests for `[[openspec:query#Planner order#Selective constant goes first]]`, `[[openspec:query#Planner order#Ties keep goal order]]`, `[[openspec:query#Planner cost and access paths#Bound id becomes a lookup]]` and `[[openspec:query#Planning cost is bounded#Planning reads nothing]]`.

## 9. Executor

- [ ] 9.1 Implement `Executor::run`, `Run` and `Outcome` per design D7 (cursor stack, negation as a first-witness probe, `HashSet` deduplication, argument instantiation, one view per run), annotated `implements::` [[openspec:query#Match semantics]], [[openspec:query#Match field equality]], [[openspec:query#Members in a scope]], [[openspec:query#Scope terms]], [[openspec:query#Negation is scoped absence]], [[openspec:query#Comparisons]], [[openspec:query#Answers are sets]], [[openspec:query#Query time]], [[openspec:query#Query arguments]] and [[openspec:query#Executor streams answers]]. Verify that every scenario of those requirements passes as a vector replay (task 11.1).
- [ ] 9.2 Implement the answer limit, the version limit and the cancellation flag, annotated `implements::` [[openspec:query#Run outcomes]], [[openspec:query#Run budgets]] and [[openspec:query#Cancellation]]. Verify integration tests for `[[openspec:query#Run outcomes#Limit returns a subset]]`, `[[openspec:query#Run outcomes#Limit above the answer count]]`, `[[openspec:query#Run budgets#Version budget ends the run]]` and `[[openspec:query#Cancellation#Cancel during a long scan]]` (`{level: integration}`).
- [ ] 9.3 Add the performance tests on a 100,000-Element graph: `[[openspec:query#Executor streams answers#First answer comes early]]`, `[[openspec:query#Index nested-loop bound#Owner's items]]` and `[[openspec:query#Query time#Commit during a run is not seen]]`, annotated `verifies::` `{level: integration}`, and annotate the probe code `implements:: [[openspec:query#Index nested-loop bound]]`. Verify all pass in `--release`.

## 10. Differential property tests

- [ ] 10.1 Extend `metastrudel-ref-bridge` with the `query`, `planCheck` and `history` requests. Add proptest generators for safe queries with no Call (≤ 6 goals, ≤ 4 variables, nesting ≤ 2, every comparison, slot kind and scope kind) over the M0 commit generators (≤ 200 Elements), at generated as-of times. For each case compare the Rust answer set with `eval`, send the Rust plan to `planCheck` (it must pass), replan with random estimates (it must pass and give the same answers), and compare history scans. Report the share of non-empty answer sets and the number of cases per goal form, and fail if fewer than 30% are non-empty or a goal form is never generated. Verify 1,000 cases with identical outcomes (`verifies::` [[openspec:query#Query differential testing]], [[openspec:query#Plans preserve answers#Two join orders, one answer set]], [[openspec:query#Planner order]] and [[openspec:query#Run outcomes]] `{level: differential}`).
- [ ] 10.2 Print a failing case's shrunk graph, query and as-of time as a format 2 vector, and let `cargo xtask save-vector` write it to `testvectors/v2/regressions/`. Verify on an injected divergence (`verifies:: [[openspec:query#Query differential testing#Divergence is captured]] {level: differential}`), then remove the injection.

## 11. Query conformance

- [ ] 11.1 Implement `metastrudel-query-conformance::run_all<S: OpenStore>`, replaying every query vector of `testvectors/v2/query/` through the planner and executor and running every `query` integration test, each test annotated `verifies:: [[openspec:query#<Requirement>#<Scenario>]]` with its level, including [[openspec:query#Query vectors#Query vector replay]] and [[openspec:query#Query conformance across stores#In-memory store passes query conformance]]. Annotate `run_all` `implements::` [[openspec:query#Query vectors]] and [[openspec:query#Query conformance across stores]]. Verify that `cargo test -p metastrudel-store-mem` runs it and every test passes.

## 12. Annotation sweep

- [ ] 12.1 For each of the 30 `query` requirements and the 9 `store` requirements added or modified here, confirm an `implements::` annotation above the code that realises it (Lean definitions count for Lean query semantics, Valid plans and Plans preserve answers), adding `{confidence: partial}` where the code covers only part. Verify with `tg trace query --gaps` and `tg trace store --gaps`.
- [ ] 12.2 For each of the 60 scenarios, confirm exactly one `verifies::` annotation directly above the test, `#guard` or theorem that proves it. Verify with `tg trace query --gaps`.

## 13. Docs and graph

- [ ] 13.1 Add the proposal's glossary additions (Answer, Variable unless M2 added it, Safe, Plan, Run, History scan) to `CONTEXT.md` under *Querying*. Verify that no spec of this change uses a word those entries list under _Avoid_ (`grep -rni "binding\|solution\|changelog" openspec/changes/add-query-engine/specs`).
- [ ] 13.2 Update `[[concept-model#Concept model#Scope and absence]]` (innermost scope, Answers as sets, stratified by construction without Calls) and `[[concept-model#Concept model#Stored queries]]`, with `decided_by::` edges to ADRs 0045–0047, and add `query` to the `openspec:` frontmatter of `tg.md/concept-model.md`. Verify `tg check` and `tg ontology check`.
- [ ] 13.3 Fix `docs/predesign.md` §5.4 (the `time` index holds assert and retract events), §7.2 (`M |- G` replaces the scope; ADR 0046), §8.1 (`Counters`, `Stats`, streaming `scan`, `history`) and §8.2 (planner and executor signatures of design D5–D7). Verify with `grep` that `facts_of M => G` no longer appears unqualified and that `fn stats(&self) -> Stats` does not appear.
- [ ] 13.4 Add ADRs 0045–0049 to `tg.md/adr/adr.md`. Verify `tg check`.

## 14. Integration check

- [ ] 14.1 Run `lake build`, `scripts/sorry-count.sh`, `cargo test --workspace --all-features`, `openspec validate add-query-engine --strict`, `tg check`, `tg ontology check`, `tg trace query --gaps` and `tg trace store --gaps`, and `tg cypher` for `Requirement` sections `decided_by` a `Decision` whose status is `proposed`. Verify that all pass, that the `sorry` count did not grow beyond the tracked exception of 3.5, that the trace reports no requirement without an `implements::` and a `verifies::`, and that the cypher query returns no row.

## Workflow follow-up

- Before archiving, report the theorems proved, any `sorry` still open (with its baseline), and the requirements verified below proof level.
- Archive with the OpenSpec archive workflow once review is satisfied, then confirm that `openspec/specs/query` exists and `openspec/specs/store` carries the new requirements.
