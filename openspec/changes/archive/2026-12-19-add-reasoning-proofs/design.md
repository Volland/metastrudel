## Context

Plan for task 2.1, `answers_noCall_eq_eval`: on goals without Calls the Datalog `answers` equal M3's `eval`. The two sides are built apart. M3 states a goal as a Prop over substitutions (`SatAll`, any order) and `eval` is proved equal to it (`mem_eval_iff`). Datalog runs a lowered body left to right and collects the substitutions it reaches (`evalLits`). This plan was written from the definitions in `Eval.lean`, `Datalog.lean` and `Datalog/Semantics.lean` (2026-12-18), after 1.1 and 4.1 each turned out to need a corrected statement.

## Decisions

### Three hypotheses the statement lacked

The proof cannot start until these are settled, because without them the theorem is false. Each is pinned by a `#guard` in `Datalog/Tests.lean`.

- **`here` under `M |- G`.** `Eval.ofGoal` resolves `here` with the run's scope (`ofGoals s b` inside `within`), while `evalLits` evaluates the body of `M |- G` in `M`, so `here` there is `M`. A clause `M |- el X _ here` gives different answers. The fix is a hypothesis `HereFree d` (no `DTerm.here` inside a scoped body), because changing `ofGoal` would reopen M3. First pin the difference with a `#guard` on a small graph.
- **`ViewOk`.** M3 judges `M |- G` in `ctx m` even when `m` is not a Context, and reads its members through `inScope`. Datalog returns no answer there. They agree only if `memberB V m x = false` for a non-Context `m`, which is `memberB_nonctx` and needs `Eval.ViewOk (Eval.View g a)`. Add it as a hypothesis (a well-formed graph gives it).

- **A scoped body without a Match.** For `M |- G` with `M` not a Context, the query semantics judges `G` in a scope with no members, where `X = 1` or `not (el _ _ _)` still hold. A clause has no answer there. The two agree when `G` has a Match among its goals, which a scope with no members cannot satisfy. Add `Lit.scopedOkL d.body = true` (found while planning part E, pinned by `scopeWithoutMatch`).

Two differences that look like defects are not. A closure type variable is bound by the Match in Datalog, and by other goals in M3 (`SafeGoal`), but both give the same answer set. `PS.descends V ty t` is `t ∈ PS.supers V ty`.

### Proof outline

- **A. Reduce `answers`.** With no Call, `demanded` is empty, so `naive` is empty and `answers` is `normTuples (evalClause ⟨V, adom, [], []⟩ s d)`.
- **B. The view.** M3 reads `View g a = (view g a).map observe`. Prove that `inScope`, `PS.supers`, `PS.isContext` and `matchesEl` read the same through `observe`.
- **C. Lowering and `ofDecoded` correspond.** Both read one `Query.Goal` list, so the simulation of E recurses on that list and unfolds `lowerGoal` and `ofGoal` together, with no relation between the two results. `or`, `pi`, `sigma`, `=>` and Calls make one of them fail, so they do not occur. Comparison builtins become `cmp` in both.
- **D. Annotation.** `ofDecoded` gives `Annotated q` (`annotate` is idempotent) and `Goal.unscopedL q.body` (`ofGoals` builds every Match with scope `all`).
- **E. The simulation, the main part.** For related `ℓs` and `gs`, with `σ'` extending `σ`:
  - soundness: `σ' ∈ evalLits E b s σ ℓs → SatAll … σ' gs`;
  - completeness: from `SatAll … σ'' gs` with `σ ⊑ σ''`, and the variables the ordered walk (`Lit.walk`) has bound, some `σ' ∈ evalLits … σ ℓs` agrees with `σ''` on every variable of the clause.

  By goal: a Match (`matchEl` against `matchesEl`, the closure through `supers`), a comparison (`cmpLit`, including `X = t` binding), `not` (`evalLits … true` empty against `¬∃σ'` over the locals; `SafeGoal.not` bounds the outer variables, and a local is bound by a Match, so its value is in the active domain), `M |- G` (`scopeOf` against `Slot.scope?`).
- **F. Answers.** `restrict σ answer` against `(vs.zip ts).mergeSort`, `normTuples` against `normalizeAnswers`, then `mem_eval_iff` (`Annotated`, `unscopedL`, `Safe`).

### Order and cost

B and C are small (about 100 lines each). D is about 80. F is about 80. E is the work: 500 to 800 lines, with `not` the hardest part. Each part builds in its own file on top of the oleans, so a check takes seconds.

### Plan for `not` (task 2.5), written after 2.4

The simulation of 2.4 does not change; `not` adds five pieces, in this order.

1. **Flag independence.** On Call-free literals `evalLits E b` does not depend on `b`, so the `not` body (run with `inNeg = true`) can reuse the simulation (about 30 lines, a mutual induction on `Lit`).
2. **Free variables.** `SimG` and `SimL` say every variable of the goals is bound, which is false for a `not`'s locals. Replace the `Goal.varsL` conjunct with `fvL` (the variables outside the locals of a `not`), and prove `SatAll_fvcongr`, the version of M3's `SatAll_congr` that needs agreement only on `fvL` (about 50 lines, built on `SatGoal_not_congr`).
3. **The `not` case.** Given the simulation of the body at the same scope, `(∀ v ∈ varsL body, v ∉ L → v ∈ bnd)` and `(∀ v ∈ L, v ∉ bnd)`: soundness is the completeness of the body (a witness agreeing off `L` extends `σ`, so `evalLits` would not be empty); completeness is the soundness of the body (about 80 lines).
4. **The locals.** `annotate` computes `L` from the outside list `o ++ before ++ varsL later` (with `s.vars` added under `M |- G`), the walk checks `outer ++ pre ++ varsL later` and has bound `bnd`. Thread two invariants through `sim_goal`/`sim_list`: `o ⊆ outer ∪ bnd` and `bnd ⊆ o ∪ before`, with `Lit.vars` and `Goal.vars` related slot by slot. These give the two side conditions of the `not` case (about 150 lines).
5. **The statement.** `QNF` admits `not`, `annotate` is no longer the identity (the simulation runs on `Goal.annotateL answer [] hs`), and `answers_noCall_eq_eval` follows from the new `_nf` (about 80 lines).

Estimated 400 lines. The negation-free theorem stays valid throughout.

### Plan for Calls in plans (tasks 3.1 to 3.3), written 2026-12-19

M3's `Safe`, planner and `run` refuse a Call (`noCall_of_safe`), so `plan_preserves_answers` is the Call-free case. Three steps, each leaving `lake build` green.

1. **3.1, the statement.** `Goal.call (pred) (args) (scope : ScopeRef := .all)`, set by `Goal.flatten` as for `Match.scope`; `Interp := Scope → Id → List Term → Prop` (the `ScopedInterp` of `Datalog/Semantics.lean`, so `toInterp` fits); `SatGoal`'s Call case `∃ sc ts, scope.resolve σ s = some sc ∧ args.mapM (·.get σ) = some ts ∧ I sc p ts`; `noCalls := fun _ _ _ => False`. About 50 uses in `Eval.lean` (`decEq`, `hash`, `vars`, `inst`, `ofCall`, `annotate`, `flatten_sat`) and 44 in `Plan.lean`. The Datalog proofs of 2.x use `noCalls` only as a constant, so they recompile.
2. **3.2, the planner.** A Call step cannot enumerate a Prop, so `run` takes `facts : Scope → Id → List (List Term)` and `I sc p ts := ts ∈ facts sc p` (finite, as the executor's one solve per Call and scope gives). `Step.call goalIx p args scope`: `runSteps` binds the argument slots to each tuple (as `bindMatch` binds a Match), `eligible` needs the scope variables bound and no more, `runBinds` is the argument variables, `checkSteps` and `greedy` get a Call case. `SafeGoal` accepts a Call with free arguments. Re-prove what assumes no Call: `noCall_of_safe` goes, `safe_has_plan_of_noCalls` and `run_iff_isAnswer'` take the Call case beside the Match case, whose lemmas (`bindSlot_complete`, `Ext`) they reuse.
3. **3.3, the theorem.** `plan_preserves_answers_calls` for a finite `facts`, with `plan_preserves_answers` its instance for `facts := fun _ _ => []`. The Rust planner needs no change if the vectors keep no Call steps (check `crates/metastrudel-query/tests/calls.rs`).

Cost: 1500 to 2500 lines changed or added, mostly in step 2. Do 3.1 first and commit; the rest follows only if 3.1 leaves the build green without reopening proofs.

## Risks

- A third mismatch may appear while proving E, as `cmpFirst` and the two above did. Each is fixed by a hypothesis or a corrected definition, recorded here and in `tg.md/decisions.md`.
- The proof reads M3's `Safe`, which is order-free, next to Datalog's `OrderedSafe`. If E needs more than `Bound` gives, state the missing fact as its own lemma first.
