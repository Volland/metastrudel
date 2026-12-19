import Metastrudel.Datalog.NoCallSimNeg

/-!
# `answers_noCall_eq_eval`

Task 2.1 of `add-reasoning-proofs`, assembled from the steps of its design. On a Call-free clause
that is ordered safe, `answers` is M3's `eval`, under the hypotheses the pins of
`Datalog/Tests.lean` show are needed.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

mutual
theorem hasCall_annotate (o : List Eval.Var) : ∀ g : Eval.Goal, Eval.Goal.hasCall (Eval.Goal.annotate o g) = Eval.Goal.hasCall g
  | .match_ _ => rfl
  | .cmp _ _ _ => rfl
  | .call _ _ _ => rfl
  | .not l b => by simp only [Eval.Goal.annotate, Eval.Goal.hasCall, hasCallL_annotateL o [] b]
  | .scoped sl b => by simp only [Eval.Goal.annotate, Eval.Goal.hasCall, hasCallL_annotateL (o ++ sl.vars) [] b]
theorem hasCallL_annotateL (o b : List Eval.Var) : ∀ gs : List Eval.Goal,
    Eval.Goal.hasCallL (Eval.Goal.annotateL o b gs) = Eval.Goal.hasCallL gs
  | [] => rfl
  | g :: gs => by
    simp only [Eval.Goal.annotateL, Eval.Goal.hasCallL, hasCall_annotate, hasCallL_annotateL o (b ++ Eval.Goal.vars g) gs]
end

end SimProof

open SimProof in
/-- On goals without Calls, `answers` is M3's `eval` on the query `ofDecoded` gives, read as tuples of
the (distinct) head variables. The clause must be ordered safe: the Datalog semantics reads a body left
to right, the query semantics in no order, so a comparison written before the Match that binds its
variable has answers in one and none in the other (`Datalog/Tests.lean`, `cmpFirst`). Three more
differences are excluded, each pinned in `Datalog/Tests.lean`: `q.here` under `M |- G`
(`hereUnderScope`), a scope that is not a Context in a view that is not `ViewOk` (`nonContextScope`),
and a scoped body without a Match (`scopeWithoutMatch`). The goals are Matches, comparisons, `not` and
`M |- G`, but no `here |- G`, which `ofGoal` flattens. -/
-- @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: proof}
theorem answers_noCall_eq_eval (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (h : Id)
    (c : Query.Clause) (d : DClause) (q : Eval.Query) (vs : List Nat) :
    lower h c = .ok d → OrderedSafe d → Lit.hereOkL d.body = true → Lit.scopedOkL d.body = true →
    Eval.ViewOk (Eval.View g a) → Eval.ofDecoded s c = .ok q → Eval.Goal.hasCallL q.body = false →
    Eval.Safe q → IsContext (view g a) s → d.args = vs.map DTerm.var → vs.Nodup →
    (match c with | .mk _ _ body => QOKL body) = true →
    ∀ τ, τ ∈ Eval.eval g a s q ↔
      ∃ ts ∈ answers P g a s d, τ = (vs.zip ts).mergeSort fun u v => u.1 ≤ v.1 := by
  intro hl hos hhere hsc hvo hq hnc hsafe hctx hargs hnd hqnf τ
  have hdecoded := NoCallProof.ofDecoded_annotated hq
  obtain ⟨pred, cargs, cbody⟩ := c
  simp only at hqnf
  -- the lowered clause
  unfold lower at hl
  cases hr : lowerReason? (Query.Clause.mk pred cargs cbody) with
  | some r => simp [hr] at hl
  | none =>
    simp only [hr, bind, Except.bind, pure, Except.pure, Query.Clause.args, Query.Clause.body, Query.Clause.pred] at hl
    cases hargs' : cargs.mapM lowerTerm with
    | error e => simp [hargs'] at hl
    | ok args' =>
      cases hbody : lowerGoals cbody with
      | error e => simp [hargs', hbody] at hl
      | ok ls =>
        simp only [hargs', hbody, Except.ok.injEq] at hl
        subst hl
        -- the query
        simp only [Eval.ofDecoded, bind, Except.bind] at hq
        cases hv : cargs.mapM Eval.headVar with
        | error e => simp [hv] at hq
        | ok vs' =>
          simp only [hv] at hq
          cases hgb : Eval.ofGoals s cbody with
          | error e => simp [hgb] at hq
          | ok hs =>
            simp only [hgb, pure, Except.pure, Except.ok.injEq] at hq
            have hvs : vs' = vs := by
              have := headVars_lower cargs hv
              rw [hargs'] at this
              simp only [Except.ok.injEq] at this
              exact map_var_inj (this.symm.trans hargs)
            subst hvs
            have hq' : q = ⟨vs', Eval.Goal.annotateL vs' [] hs⟩ := by
              rw [← hq]
              simp only [Eval.Query.annotate]
              rw [dedup_nodup vs' hnd [] (fun _ _ h => by simp at h)]
              simp
            subst hq'
            have hargs2 : args' = vs'.map DTerm.var := hargs
            have hnc0 : Eval.Goal.hasCallL hs = false := by rw [← hasCallL_annotateL vs' []]; exact hnc
            have hlcall : Lit.hasCallL ls = false := lits_noCall_ok s cbody ls hs hqnf hbody hgb hnc0
            have hctxB : isContextB (view g a) s = true := hctx
            have hans : answers P g a s { head := pred, args := args', body := ls, home := h } =
                normTuples (evalClause ⟨view g a, adom P (view g a), [], []⟩ s
                  { head := pred, args := args', body := ls, home := h }) := by
              rw [NoCallProof.answers_noCall P g a s _ hlcall]
              simp [hctxB]
            have hheadvars : ({ head := pred, args := args', body := ls, home := h } : DClause).headVars = vs' := by
              show args'.flatMap DTerm.vars = vs'
              rw [hargs2, flatMap_vars_var]
            have hsim := sim_list' (V := view g a) (dom := adom P (view g a)) (pos := []) (neg := []) hvo
              cbody ls hs s s (({ head := pred, args := args', body := ls, home := h } : DClause).headVars) [] []
              (fun _ => none) vs' [] hqnf hbody hgb hnc0 (Or.inl rfl) hhere hsc hctxB (fun v => by simp)
              hos.1 (by intro v hv; left; rw [hheadvars]; exact hv) (fun v => Iff.rfl)
              (by intro v hv; simp at hv)
            have hbound : ∀ v ∈ vs', v ∈ (Lit.walkL (({ head := pred, args := args', body := ls, home := h } : DClause).headVars) [] [] ls).1 := by
              intro v hv
              apply hos.2
              rw [hheadvars]; exact hv
            rw [Eval.mem_eval_iff hdecoded.1 hdecoded.2 hsafe, hans]
            unfold Eval.IsAnswer Eval.IsAnswerI
            simp only [mem_normTuples]
            constructor
            · rintro ⟨σ, hsat, hres⟩
              obtain ⟨σ', hm, hle, hbd⟩ := hsim.2.2 σ (fun v t h => by simp at h) hsat
              obtain ⟨g', hg'⟩ : ∃ g' : Nat → Term, ∀ v ∈ vs', σ' v = some (g' v) :=
                ⟨fun v => (σ' v).getD (Term.ref ⟨0⟩), fun v hv => by
                  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hbd v).2 (hbound v hv))
                  simp [ht]⟩
              refine ⟨vs'.map g', ?_, ?_⟩
              · unfold evalClause
                simp only [List.mem_filterMap]
                refine ⟨σ', hm, ?_⟩
                rw [hargs2, mapM_get_var]
                exact mapM_some_map _ g' vs' hg'
              · have hσ : ∀ v ∈ vs', σ v = some (g' v) := fun v hv => hle v _ (hg' v hv)
                have := restrict_eq vs' hnd σ g' hσ
                rw [this] at hres
                exact (Option.some.inj hres).symm
            · rintro ⟨ts, hts, rfl⟩
              unfold evalClause at hts
              simp only [List.mem_filterMap] at hts
              obtain ⟨σ', hm, hmap⟩ := hts
              rw [hargs2, mapM_get_var] at hmap
              obtain ⟨hsome, hts_eq⟩ := getD_mapM σ' vs' hmap
              obtain ⟨g', hg'⟩ : ∃ g' : Nat → Term, ∀ v ∈ vs', σ' v = some (g' v) :=
                ⟨fun v => (σ' v).getD (Term.ref ⟨0⟩), fun v hv => by
                  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hsome v hv)
                  simp [ht]⟩
              have hts' : ts = vs'.map g' := by
                rw [hts_eq]
                apply List.map_congr_left
                intro v hv
                simp [hg' v hv]
              refine ⟨σ', (hsim.2.1 σ' hm).2.2, ?_⟩
              rw [restrict_eq vs' hnd σ' g' hg', hts']

end Metastrudel.Datalog
