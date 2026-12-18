## 1. answers_scope_local (from add-reasoning 2.4)

- [x] 1.1 Prove `answers_scope_local` (`Datalog/Semantics.lean`), annotated `verifies::` [[openspec:reasoning#Rule sets read the caller's scope]] and [[openspec:reasoning#Rules and facts are read from one view]] `{level: proof}`. Verify `lake build` with the `sorry` count lowered by one. Missing: `evalClause` reads the view only through `inScope`, `isContextB`, `PS.supers` and `ofBV`, so an analogue of `LocalProof.evalClause_local` for views (the facts-locality lemma exists), then the equality of `demanded` and `scopesReached` sets under the hypotheses (they depend on `scopeUniverse V` and `isContextB V`). _Done (2026-12-18): the statement was false as written (`scopesReached` was built from Calls alone and missed a scope only a Match reads), so `scopesReached` is now a predicate over the clauses reached and the scopes their bodies read; the proof is in `Datalog/ScopeLocal.lean`, with `lean/.sorry-baseline` lowered from 10 to 9._

## 2. answers_noCall_eq_eval (from add-reasoning 2.5)

- [x] 2.0 Settle the two missing hypotheses of design `Two hypotheses the statement lacks`: pin the `here`-under-`M |- G` difference and the non-Context scope difference with `#guard`s in `Datalog/Tests.lean`, then add `HereFree d` and `Eval.ViewOk (Eval.View g a)` to the statement. _Done (2026-12-18): both differences are pinned by `#guard`s (`hereUnderScope`, `nonContextScope`), and the statement has `Lit.hereOkL d.body = true` and `Eval.ViewOk (Eval.View g a)`._
- [x] 2.2 Parts A and B of the design: `answers` of a Call-free clause is `normTuples (evalClause ⟨V, adom, [], []⟩ s d)`, and `inScope`, `PS.supers`, `PS.isContext` and `matchesEl` read the same through `observe`. _Done (2026-12-18): in `Datalog/NoCall.lean` (`answers_noCall`, the `observe` lemmas, `Lit.hasCallL`)._
- [x] 2.3 Parts C and D: the `lowerGoals`/`ofGoals` correspondence, `Annotated (ofDecoded …)` and `unscopedL`. _Done (2026-12-18), part D: `ofDecoded_annotated` (`Annotated`, `unscopedL`). Part C needs no relation: the simulation of 2.4 and 2.5 recurses on the one `Query.Goal` list that `lowerGoals` and `ofGoals` both read._
- [ ] 2.4 Part E, Matches and comparisons: soundness and completeness of `evalLits` for a conjunction of Matches and comparisons.
- [ ] 2.5 Part E, `M |- G` and `not`.
- [ ] 2.1 Prove `answers_noCall_eq_eval` against M3's `eval`, annotated `verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: proof}`. It now assumes `OrderedSafe d` (the first statement was false: `Datalog/Tests.lean` pins the counterexample `cmpFirst`). Plan: relate `evalLits` (left to right, `of` over the active domain) to `SatAll` goal by goal (Match, comparison, `not`, `M |- G`), with `OrderedSafe` giving the binding order, then `mem_eval_iff` (M3) for `eval`; needs `Annotated q` and `Goal.unscopedL q.body = true` from `ofDecoded`, which the statement does not yet assume. _Last of 2.0–2.5: parts E and F of the design assemble the pieces._

## 3. plan_preserves_answers_calls (from add-reasoning 2.9)

- [ ] 3.1 Give `Goal.call` a `ScopeRef` (as `Match.scope`), set it in `Goal.flatten` (it drops the enclosing `M |-` today, which makes `flatten_sat` false for a Call), and make `Eval.Interp` scope-indexed (`Scope → Id → List Term → Prop`, `SatGoal`'s Call case `∃ sc ts, s = some sc ∧ … ∧ I sc p ts`). About 47 `.call` uses in `Eval.lean` and `Plan.lean`, and the hash of `Goal`.
- [ ] 3.2 Add `Step.call` (a generator over a finite `I`) to `Plan.lean` with `runSteps`, `checkSteps`, `canonicalPlan` and `greedy`, let `SafeGoal` accept Calls with free arguments, and re-prove the soundness and completeness lemmas that assume `Goal.hasCall = false` (`noCall_of_safe`, `safe_has_plan_of_noCalls`, `run_iff_isAnswer'`).
- [ ] 3.3 Prove `plan_preserves_answers_calls`, annotated `verifies:: [[openspec:query#Plans preserve answers]] {level: proof}` and `verifies:: [[openspec:query#Calls have a scope-indexed interpretation]] {level: proof}`; `plan_preserves_answers` becomes its Call-free instance. Verify `lake build` with no new `sorry`, and that the Rust planner and executor of `metastrudel-query` still agree (`query_calls_differential.rs`).

## 4. sccwise_eq_perfect (optional, from add-reasoning 2.6)

- [x] 4.1 Prove `sccwise_eq_perfect`: `evalSCCs`'s per-component fixpoints are the strata's least fixpoints (`IsPerfect`, then `perfect_unique` and the canonical form of `normFacts`). Needs the components of a stratum in `S.flatten` in dependency order (not stated by `stratify_order`) and the locality of negation (`LocalProof`, proved for the facts). _Done (2026-12-18): in `Datalog/SccWise.lean`. The statement gained two hypotheses: one arity per predicate (the fuel bound of `naive` needs it, as `naive_isPerfect` does) and no clause headed by `of` (such a clause adds no edge, so no component order covers it). `lean/.sorry-baseline` is 8._

## 5. Close

- [ ] 5.1 Run `lake build`, `scripts/sorry-count.sh` (lower `lean/.sorry-baseline` with each proof), `openspec validate add-reasoning-proofs --strict`, `tg check` and `tg ontology check`.
