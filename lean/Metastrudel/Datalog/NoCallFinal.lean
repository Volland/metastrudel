import Metastrudel.Datalog.NoCallSimList

/-!
# `answers_noCall_eq_eval`: the negation-free fragment, assembled

Task 2.4 of `add-reasoning-proofs`. What the simulation of `NoCallSimList` leaves: the goals
`ofGoals` builds contain no `not`, so `annotate` changes nothing; the lowered body has no Call; then
the answers of the two sides.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

theorem mapM_length {α β ε : Type} (f : α → Except ε β) : ∀ (xs : List α) {ys : List β},
    xs.mapM f = .ok ys → ys.length = xs.length
  | [], ys, h => by simp [pure, Except.pure] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : f x with
    | error e => simp [h1] at h
    | ok y =>
      cases h2 : xs.mapM f with
      | error e => simp [h1, h2] at h
      | ok ys' =>
        simp only [h1, h2, Except.ok.injEq] at h
        subst h
        simp [mapM_length f xs h2]

mutual
/-- No `not` anywhere: `annotate` has nothing to fill. -/
def NoNot : Eval.Goal → Bool
  | .not _ _ => false
  | .scoped _ b => NoNotL b
  | _ => true
def NoNotL : List Eval.Goal → Bool
  | [] => true
  | g :: gs => NoNot g && NoNotL gs
end

theorem noNotL_append (l l' : List Eval.Goal) : NoNotL (l ++ l') = (NoNotL l && NoNotL l') := by
  induction l with
  | nil => simp [NoNotL]
  | cons g gs ih => simp [NoNotL, ih, Bool.and_assoc]

mutual
theorem annotate_id (o : List Eval.Var) : ∀ g : Eval.Goal, NoNot g = true → Eval.Goal.annotate o g = g
  | .match_ _, _ => rfl
  | .cmp _ _ _, _ => rfl
  | .call _ _ _, _ => rfl
  | .not _ _, h => by simp [NoNot] at h
  | .scoped sl b, h => by
    simp only [NoNot] at h
    simp only [Eval.Goal.annotate, annotateL_id (o ++ sl.vars) [] b h]
theorem annotateL_id (o b : List Eval.Var) : ∀ gs : List Eval.Goal, NoNotL gs = true →
    Eval.Goal.annotateL o b gs = gs
  | [], _ => rfl
  | g :: gs, h => by
    simp only [NoNotL, Bool.and_eq_true] at h
    simp only [Eval.Goal.annotateL, annotate_id _ g h.1, annotateL_id o _ gs h.2]
end

open Eval in
mutual
theorem ofGoal_noNot (s : Scope) : ∀ (g : Query.Goal) (gs : List Goal), QNF g = true → ofGoal s g = .ok gs →
    NoNotL gs = true
  | .match_ m, gs, _, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hm : ofMatch s m with
    | error e => simp [hm] at h
    | ok m' =>
      simp only [hm, pure, Except.pure] at h
      cases h
      simp [NoNotL, NoNot]
  | .call p args, gs, _, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hc : ofCall s p args with
    | error e => simp [hc] at h
    | ok g' =>
      simp only [hc, pure, Except.pure] at h
      cases h
      obtain ⟨as, _, hcc⟩ := ofCall_cases hc
      rcases hcc with ⟨a, b, _, hcl⟩ | rfl
      · rcases hcl with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [NoNotL, NoNot]
      · simp [NoNotL, NoNot]
  | .or _ _, _, hq, _ => by simp [QNF] at hq
  | .not _, _, hq, _ => by simp [QNF] at hq
  | .pi _ _, _, hq, _ => by simp [QNF] at hq
  | .sigma _ _, _, hq, _ => by simp [QNF] at hq
  | .hyp _ _, _, hq, _ => by simp [QNF] at hq
  | .within sc b, gs, hq, h => by
    simp only [QNF] at hq
    simp only [ofGoal, bind, Except.bind] at h
    cases hb : ofGoals s b with
    | error e => simp [hb] at h
    | ok body =>
      simp only [hb] at h
      have hbody := ofGoals_noNot s b body hq hb
      iterate 6 (all_goals (try split at h))
      all_goals first
        | (simp only [pure, Except.pure] at h; cases h; simp [NoNotL, NoNot, hbody]; done)
        | (simp only [pure, Except.pure] at h; cases h; exact hbody)
        | (simp [bind, Except.bind] at h; split at h <;> (simp only [pure, Except.pure] at h; first | (cases h; simp [NoNotL, NoNot, hbody]) | cases h))
        | (cases h)
theorem ofGoals_noNot (s : Scope) : ∀ (gs : List Query.Goal) (hs : List Goal), QNFL gs = true →
    ofGoals s gs = .ok hs → NoNotL hs = true
  | [], hs, _, h => by simp [ofGoals, pure, Except.pure] at h; subst h; rfl
  | g :: gs, hs, hq, h => by
    simp only [QNFL, Bool.and_eq_true] at hq
    simp only [ofGoals, bind, Except.bind] at h
    cases h1 : ofGoal s g with
    | error e => simp [h1] at h
    | ok a =>
      simp only [h1] at h
      cases h2 : ofGoals s gs with
      | error e => simp [h2] at h
      | ok b =>
        simp only [h2, pure, Except.pure] at h
        cases h
        rw [noNotL_append, ofGoal_noNot s g a hq.1 h1, ofGoals_noNot s gs b hq.2 h2]
        rfl
end

open Eval in
theorem ofGoal_within_body (s : Scope) {sc : Query.Slot} {b : List Query.Goal} {gl : List Goal}
    (h : ofGoal s (.within sc b) = .ok gl) (hnc : Goal.hasCallL gl = false) :
    ∃ hb, ofGoals s b = .ok hb ∧ Goal.hasCallL hb = false := by
  simp only [ofGoal, bind, Except.bind] at h
  cases hb : ofGoals s b with
  | error e => simp [hb] at h
  | ok body =>
    simp only [hb] at h
    refine ⟨body, rfl, ?_⟩
    iterate 6 (all_goals (try split at h))
    all_goals first
      | (simp only [pure, Except.pure] at h; cases h; simpa [Goal.hasCallL, Goal.hasCall] using hnc; done)
      | (simp only [pure, Except.pure] at h; cases h; exact hnc)
      | (simp [bind, Except.bind] at h; split at h <;> (simp only [pure, Except.pure] at h; first | (cases h; simpa [Goal.hasCallL, Goal.hasCall] using hnc) | cases h))
      | (cases h)

open Eval in
mutual
theorem lit_noCall (s : Scope) : ∀ (q : Query.Goal) (l : Lit) (gl : List Goal), QNF q = true →
    lowerGoal q = .ok l → ofGoal s q = .ok gl → Goal.hasCallL gl = false → Lit.hasCall l = false
  | .match_ m, l, gl, _, hl, _, _ => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at hl
    subst hl; rfl
  | .call p args, l, gl, _, hl, hg, hnc => by
    simp only [lowerGoal] at hl
    simp only [ofGoal, bind, Except.bind] at hg
    cases hc : ofCall s p args with
    | error e => simp [hc] at hg
    | ok g =>
      simp only [hc, pure, Except.pure, Except.ok.injEq] at hg
      subst hg
      have hnc' : Goal.hasCall g = false := by simpa [Goal.hasCallL] using hnc
      obtain ⟨as1, h1, hlc⟩ := lowerCall_cases hl
      obtain ⟨as2, h2, hgc⟩ := ofCall_cases hc
      have hlen : as1.length = as2.length := by rw [mapM_length _ _ h1, mapM_length _ _ h2]
      rcases hgc with ⟨a, b, rfl, hcl⟩ | rfl
      · rcases hlc with ⟨a1, b1, _, hcl1⟩ | ⟨rfl, hne⟩
        · rcases hcl1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · exfalso
          have := hne (by simpa using hlen)
          rcases hcl with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
          · exact this.1 hp
          · exact this.2.1 hp
          · exact this.2.2.1 hp
          · exact this.2.2.2.1 hp
          · exact this.2.2.2.2.1 hp
          · exact this.2.2.2.2.2 hp
      · simp [Goal.hasCall] at hnc'
  | .or _ _, _, _, hq, _, _, _ => by simp [QNF] at hq
  | .not _, _, _, hq, _, _, _ => by simp [QNF] at hq
  | .pi _ _, _, _, hq, _, _, _ => by simp [QNF] at hq
  | .sigma _ _, _, _, hq, _, _, _ => by simp [QNF] at hq
  | .hyp _ _, _, _, hq, _, _, _ => by simp [QNF] at hq
  | .within sc b, l, gl, hq, hl, hg, hnc => by
    simp only [QNF] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      obtain ⟨hb, hgb, hnb⟩ := ofGoal_within_body s hg hnc
      simp only [Lit.hasCall]
      exact lits_noCall s b lb hb hq hlb hgb hnb
theorem lits_noCall (s : Scope) : ∀ (gs : List Query.Goal) (ls : List Lit) (hs : List Goal), QNFL gs = true →
    lowerGoals gs = .ok ls → ofGoals s gs = .ok hs → Goal.hasCallL hs = false → Lit.hasCallL ls = false
  | [], ls, hs, _, hl, _, _ => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    subst hl; rfl
  | g :: gs, ls, hs, hq, hl, hg, hnc => by
    simp only [QNFL, Bool.and_eq_true] at hq
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases h1 : lowerGoal g with
    | error e => simp [h1] at hl
    | ok l =>
      cases h2 : lowerGoals gs with
      | error e => simp [h1, h2] at hl
      | ok ls' =>
        simp only [h1, h2, Except.ok.injEq] at hl
        subst hl
        cases h3 : ofGoal s g with
        | error e => simp [h3] at hg
        | ok gl =>
          cases h4 : ofGoals s gs with
          | error e => simp [h3, h4] at hg
          | ok hs' =>
            simp only [h3, h4, Except.ok.injEq] at hg
            subst hg
            rw [hasCallL_append, Bool.or_eq_false_iff] at hnc
            simp only [Lit.hasCallL, Bool.or_eq_false_iff]
            exact ⟨lit_noCall s g l gl hq.1 h1 h3 hnc.1, lits_noCall s gs ls' hs' hq.2 h2 h4 hnc.2⟩
end

/-! ### The answer as a list of pairs -/

theorem dedup_nodup (vs : List Nat) (hnd : vs.Nodup) :
    ∀ acc : List Nat, (∀ v ∈ vs, v ∉ acc) → vs.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) acc = acc ++ vs := by
  induction vs with
  | nil => intro acc _; simp
  | cons v vs ih =>
    intro acc hdis
    rw [List.nodup_cons] at hnd
    have hv : acc.contains v = false := by
      simpa [List.contains_iff_mem] using hdis v (by simp)
    simp only [List.foldl_cons, hv, Bool.false_eq_true, ite_false]
    rw [ih hnd.2 (acc ++ [v]) (fun w hw hmem => by
      rcases List.mem_append.1 hmem with h | h
      · exact hdis w (by simp [hw]) h
      · simp only [List.mem_singleton] at h
        subst h
        exact hnd.1 hw)]
    simp

theorem sortVars_nodup (vs : List Nat) (hnd : vs.Nodup) : Eval.sortVars vs = vs.mergeSort (· ≤ ·) := by
  unfold Eval.sortVars
  rw [dedup_nodup vs hnd [] (fun _ _ h => by simp at h)]
  simp

theorem mapM_some_map {α β : Type} (f : α → Option β) (h : α → β) : ∀ (l : List α),
    (∀ x ∈ l, f x = some (h x)) → l.mapM f = some (l.map h)
  | [], _ => rfl
  | x :: xs, hf => by
    simp only [List.mapM_cons, hf x (by simp), bind, Option.bind]
    rw [mapM_some_map f h xs (fun y hy => hf y (by simp [hy]))]
    rfl

theorem restrict_eq (vs : List Nat) (hnd : vs.Nodup) (σ : Subst) (g : Nat → Term)
    (hσ : ∀ v ∈ vs, σ v = some (g v)) :
    Eval.restrict σ vs = some ((vs.zip (vs.map g)).mergeSort fun u v => u.1 ≤ v.1) := by
  unfold Eval.restrict
  rw [sortVars_nodup vs hnd]
  have hmem : ∀ v ∈ vs.mergeSort (· ≤ ·), v ∈ vs := fun v hv => (List.mem_mergeSort.1 hv)
  rw [mapM_some_map _ (fun v => (v, g v)) _ (fun v hv => by simp [hσ v (hmem v hv)])]
  congr 1
  have hz : vs.zip (vs.map g) = vs.map (fun v => (v, g v)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.nodup_cons] at hnd
      simp [ih hnd.2 (fun w hw => hσ w (by simp [hw]))]
  rw [hz]
  have hinj : Function.Injective (fun v : Nat => ((v, g v) : Nat × Term)) := fun v w h => congrArg Prod.fst h
  have hnd1 : ((vs.mergeSort (· ≤ ·)).map (fun v => (v, g v))).Nodup :=
    List.Pairwise.map (fun v => ((v, g v) : Nat × Term)) (fun a b hab hh => hab (hinj hh))
      ((List.mergeSort_perm _ _).nodup_iff.2 hnd)
  have hnd2 : ((vs.map (fun v => (v, g v))).mergeSort fun u v => u.1 ≤ v.1).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2
      (List.Pairwise.map (fun v => ((v, g v) : Nat × Term)) (fun a b hab hh => hab (hinj hh)) hnd)
  have hp1 : ((vs.mergeSort (· ≤ ·)).map (fun v => (v, g v))).Pairwise
      (fun u v => decide (u.1 ≤ v.1) = true) := by
    rw [List.pairwise_map]
    exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hp2 : ((vs.map (fun v => (v, g v))).mergeSort fun u v => u.1 ≤ v.1).Pairwise
      (fun u v => decide (u.1 ≤ v.1) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  refine List.Perm.eq_of_pairwise (le := fun u v : Nat × Term => decide (u.1 ≤ v.1) = true) ?_ hp1 hp2 ?_
  · intro a b ha hb h1 h2
    simp only [List.mem_map] at ha
    obtain ⟨v, _, rfl⟩ := ha
    have hb' := List.mem_mergeSort.1 hb
    simp only [List.mem_map] at hb'
    obtain ⟨w, _, rfl⟩ := hb'
    simp only [decide_eq_true_eq] at h1 h2
    have : v = w := by omega
    subst this
    rfl
  · refine (List.perm_ext_iff_of_nodup hnd1 hnd2).2 (fun x => ?_)
    simp only [List.mem_map, List.mem_mergeSort]

theorem headVars_lower : ∀ (args : List Query.Term) {vs : List Nat}, args.mapM Eval.headVar = .ok vs →
    args.mapM lowerTerm = .ok (vs.map DTerm.var)
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | t :: ts, vs, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h ⊢
    cases t with
    | var i =>
      cases h2 : ts.mapM Eval.headVar with
      | error e => simp [Eval.headVar, h2, pure, Except.pure] at h
      | ok vs' =>
        simp only [Eval.headVar, h2, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [lowerTerm, pure, Except.pure, headVars_lower ts h2]
    | const c => simp [Eval.headVar, throw, throwThe, MonadExcept.throw] at h
    | val v => simp [Eval.headVar, throw, throwThe, MonadExcept.throw] at h
    | app _ _ => simp [Eval.headVar, throw, throwThe, MonadExcept.throw] at h
    | lam _ _ => simp [Eval.headVar, throw, throwThe, MonadExcept.throw] at h

theorem map_var_inj : ∀ {vs vs' : List Nat}, vs.map DTerm.var = vs'.map DTerm.var → vs = vs'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | v :: vs, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq, DTerm.var.injEq] at h
    rw [h.1, map_var_inj h.2]

theorem mem_normTuples {L : List (List Term)} {ts : List Term} : ts ∈ normTuples L ↔ ts ∈ L := by
  simp [normTuples, List.mem_eraseDups, List.mem_mergeSort]

theorem getD_mapM (f : Nat → Option Term) : ∀ (vs : List Nat) {ts : List Term}, vs.mapM f = some ts →
    (∀ v ∈ vs, (f v).isSome = true) ∧ ts = vs.map (fun v => (f v).getD (Term.ref ⟨0⟩))
  | [], ts, h => by simp at h; subst h; simp
  | v :: vs, ts, h => by
    simp only [List.mapM_cons] at h
    cases hf : f v with
    | none => simp [hf] at h
    | some t =>
      simp only [hf, bind, Option.bind] at h
      cases hr : vs.mapM f with
      | none => simp [hr] at h
      | some ts' =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := getD_mapM f vs hr
        refine ⟨fun w hw => ?_, ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · simp [hf]
          · exact h1 w hw
        · simp [hf, h2]

theorem mapM_get_var (sD : Scope) (σ : Subst) : ∀ vs : List Nat,
    (vs.map DTerm.var).mapM (fun x => x.get sD σ) = vs.mapM (fun v => σ v)
  | [] => rfl
  | v :: vs => by
    have ih := mapM_get_var sD σ vs
    simp only [List.map_cons, List.mapM_cons]
    have e : DTerm.get sD σ (DTerm.var v) = σ v := rfl
    rw [e, ih]

theorem flatMap_vars_var : ∀ vs : List Nat, (vs.map DTerm.var).flatMap DTerm.vars = vs
  | [] => rfl
  | v :: vs => by simp [DTerm.vars, flatMap_vars_var vs]

end SimProof

open SimProof in
/-- The negation-free fragment of `answers_noCall_eq_eval`: Matches, comparisons and `M |- G`. -/
theorem answers_noCall_eq_eval_nf (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (h : Id)
    (c : Query.Clause) (d : DClause) (q : Eval.Query) (vs : List Nat) :
    lower h c = .ok d → OrderedSafe d → Lit.hereOkL d.body = true → Lit.scopedOkL d.body = true →
    Eval.ViewOk (Eval.View g a) → Eval.ofDecoded s c = .ok q → Eval.Goal.hasCallL q.body = false →
    Eval.Safe q → IsContext (view g a) s → d.args = vs.map DTerm.var → vs.Nodup →
    (match c with | .mk _ _ body => QNFL body) = true →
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
            have hnn := ofGoals_noNot s cbody hs hqnf hgb
            have hq' : q = ⟨vs', hs⟩ := by
              rw [← hq]
              simp only [Eval.Query.annotate]
              rw [annotateL_id _ _ _ hnn, dedup_nodup vs' hnd [] (fun _ _ h => by simp at h)]
              simp
            subst hq'
            have hargs2 : args' = vs'.map DTerm.var := hargs
            have hlcall : Lit.hasCallL ls = false := lits_noCall s cbody ls hs hqnf hbody hgb hnc
            have hctxB : isContextB (view g a) s = true := hctx
            have hans : answers P g a s { head := pred, args := args', body := ls, home := h } =
                normTuples (evalClause ⟨view g a, adom P (view g a), [], []⟩ s
                  { head := pred, args := args', body := ls, home := h }) := by
              rw [NoCallProof.answers_noCall P g a s _ hlcall]
              simp [hctxB]
            have hsim := sim_list (V := view g a) (dom := adom P (view g a)) (pos := []) (neg := []) hvo
              cbody ls hs s s (({ head := pred, args := args', body := ls, home := h } : DClause).headVars) [] []
              (fun _ => none) hqnf hbody hgb hnc (Or.inl rfl) hhere hsc hctxB (fun v => by simp)
              hos.1
            have hheadvars : ({ head := pred, args := args', body := ls, home := h } : DClause).headVars = vs' := by
              show args'.flatMap DTerm.vars = vs'
              rw [hargs2, flatMap_vars_var]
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
