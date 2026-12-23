import Metastrudel.Frontend.Sparql.CoverTriple

/-!
# Coverage of an optional part

`add-query-frontends-proofs` 1.1. `HoareS.forIn` is the rule for the translator's loops.
`optionalCore_ok` proves that an optional part's definitions `ex_i` and `opt_i` satisfy the
invariant and that the group stays covered after its Call, given that the part's goals are
covered by the variables it shares with the left side.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal)

/-- The value a loop step leaves, whether it goes on or stops. -/
def stepVal {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

theorem HoareS.forIn {α β : Type} {Inv : TS → β → Prop} (f : α → β → TM (ForInStep β)) :
    ∀ (xs : List α) (init : β), (∀ a ∈ xs, ∀ b, HoareS (fun s => Inv s b) (f a b) (fun s r => Inv s (stepVal r))) →
      HoareS (fun s => Inv s init) (forIn xs init f) Inv
  | [], init, _ => by rw [List.forIn_nil]; exact HoareS.pure _ fun _ h => h
  | a :: xs, init, h => by
    rw [List.forIn_cons]
    refine HoareS.bind (h a (by simp) init) fun r => ?_
    cases r with
    | done b => exact HoareS.pure _ fun _ h => h
    | yield b => exact HoareS.forIn f xs b fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem HoareS.fresh {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) :
    HoareS F fresh (fun s _ => F s) := fun env s hs h => ⟨hs, hF _ _ (Preserves.fresh env s) h⟩

theorem HoareS.newDef {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t)
    (cs : List (List QTerm × List Goal)) (n : Nat) (h : ∀ c ∈ cs, ClauseOk c) :
    HoareS F (newDef cs n) (fun s _ => F s) := fun env s hs hf =>
  ⟨(Hoare.newDef cs n h env s hs).1, hF _ _ (Preserves.newDef cs n env s) hf⟩

theorem tvars_append (a b : List QTerm) : tvars (a ++ b) = tvars a ++ tvars b := by simp [tvars]

/-- What the loop of `optionalCore` keeps: the new arguments are over the part (`W`), their
fillers have no variable, and the environment is over the outside `V`, the part's flag `bi`
and the new arguments. -/
structure OptInv (V W : List Nat) (bi : Nat) (s : TS) (nT nF : List QTerm) (out : FEnv) : Prop where
  okT : ∀ t ∈ nT, NoFn t
  okF : ∀ t ∈ nF, NoFn t
  subT : tvars nT ⊆ W
  subF : tvars nF = []
  env : EnvOk s out (V ++ (bi :: tvars nT))

theorem OptInv.step {V W : List Nat} {bi : Nat} {s : TS} {nT nF : List QTerm} {out : FEnv}
    (h : OptInv V W bi s nT nF out) (v : String) (x : Nat) (hx : List.lookup v s.vars = some x) (hw : x ∈ W)
    (tT tF : List QTerm) (f : QTerm) (h1 : ∀ t ∈ tT, NoFn t) (h2 : ∀ t ∈ tF, NoFn t) (h3 : tvars tT ⊆ W)
    (h4 : tvars tF = []) (h5 : NoFn f) (h6 : termVars f ⊆ bi :: tvars tT) (h7 : x ∈ tvars tT) :
    OptInv V W bi s (nT ++ tT) (nF ++ tF) (out ++ [(v, f)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (h.okT t) (h1 t)
  · intro t ht; exact (List.mem_append.mp ht).elim (h.okF t) (h2 t)
  · rw [tvars_append]; exact List.append_subset.mpr ⟨h.subT, h3⟩
  · rw [tvars_append, h.subF, h4]; rfl
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · refine h.env.mono (fun w hw => ?_) p hp
      simp only [tvars_append, List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (Or.inl hw))
    · simp at hp; subst hp
      refine ⟨h5, fun w hw => ?_, x, hx, ?_⟩
      · have := h6 hw
        simp only [tvars_append, List.mem_append, List.mem_cons] at this ⊢
        rcases this with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inr e))
      · simp only [tvars_append, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr h7))

theorem optionalCore_ok {pre acc qg : List Goal} {fe feQ : FEnv} {sArgs : List QTerm} (left : Nat)
    (newVs : List String) (ha : ∀ t ∈ sArgs, NoFn t) (hq : Cover (tvars sArgs) qg) :
    HoareS (fun s => GroupOk pre s (acc, fe) ∧ EnvOk s feQ (tvars sArgs ++ goalsBinds qg))
      (optionalCore fe acc sArgs left newVs qg feQ) (GroupOk pre) := by
  have bL : goalsBinds (callDef left sArgs :: qg) = tvars sArgs ++ goalsBinds qg := by
    rw [show callDef left sArgs :: qg = [callDef left sArgs] ++ qg from rfl, goalsBinds_append, binds_callDef]
  have cL : Cover [] (callDef left sArgs :: qg) := by
    refine Cover.append (a := [_]) (Cover.callDef [] left sArgs ha) (hq.mono ?_)
    rw [binds_callDef]; simp
  have oneTT : ∀ t ∈ [tt], NoFn t := by intro t ht; simp at ht; subst ht; trivial
  have oneFF : ∀ t ∈ [ff], NoFn t := by intro t ht; simp at ht; subst ht; trivial
  have app : ∀ {a b : List QTerm}, (∀ t ∈ a, NoFn t) → (∀ t ∈ b, NoFn t) → ∀ t ∈ a ++ b, NoFn t :=
    fun h1 h2 t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t)
  unfold optionalCore
  refine HoareS.bind (HoareS.fresh fun s t hg h => ⟨GroupOk.grows s t hg h.1, h.2.grows hg⟩) fun bi => ?_
  dsimp only
  refine HoareS.bind (Q := fun s r => GroupOk pre s (acc, fe) ∧
      OptInv (goalsBinds pre ++ goalsBinds acc) (tvars sArgs ++ goalsBinds qg) bi s r.1 r.2.1 r.2.2) ?_ fun r => ?_
  · refine HoareS.pre (HoareS.post (HoareS.forIn (Inv := fun s r => (GroupOk pre s (acc, fe) ∧
        EnvOk s feQ (tvars sArgs ++ goalsBinds qg)) ∧
        OptInv (goalsBinds pre ++ goalsBinds acc) (tvars sArgs ++ goalsBinds qg) bi s r.1 r.2.1 r.2.2)
        _ newVs _ ?_) fun s r h => ⟨h.1.1, h.2⟩) fun s h => ⟨h, ⟨by simp, by simp, by simp [tvars], by simp [tvars],
          h.1.env.mono (by simp)⟩⟩
    intro v _ r
    refine HoareS.bind (((HoareS.varOf v).frame (pres_varOf v) (F := fun s => (GroupOk pre s (acc, fe) ∧
        EnvOk s feQ (tvars sArgs ++ goalsBinds qg)) ∧
        OptInv (goalsBinds pre ++ goalsBinds acc) (tvars sArgs ++ goalsBinds qg) bi s r.1 r.2.1 r.2.2)
        fun s t hg h => ⟨⟨GroupOk.grows s t hg h.1.1, h.1.2.grows hg⟩,
          ⟨h.2.okT, h.2.okF, h.2.subT, h.2.subF, h.2.env.grows hg⟩⟩).pre fun s h => ⟨trivial, h⟩) fun x => ?_
    cases hf : List.lookup v feQ with
    | none => exact HoareS.pure _ fun s h => h.2
    | some f =>
      dsimp only
      have inW : ∀ s, List.lookup v s.vars = some x → EnvOk s feQ (tvars sArgs ++ goalsBinds qg) →
          NoFn f ∧ termVars f ⊆ tvars sArgs ++ goalsBinds qg ∧ x ∈ tvars sArgs ++ goalsBinds qg := by
        intro s hx he
        obtain ⟨h1, h2, y, h3, h4⟩ := he _ (lookup_mem _ _ _ hf)
        rw [hx] at h3; cases h3; exact ⟨h1, h2, h4⟩
      split
      · refine HoareS.pure _ fun s h => ⟨h.2.1, ?_⟩
        obtain ⟨_, _, hw⟩ := inW s h.1 h.2.1.2
        refine h.2.2.step v x h.1 hw [.var x] [ff] (.var bi) ?_ oneFF ?_ rfl trivial (by simp [termVars]) (by simp [tvars, termVars])
        · intro t ht; simp at ht; subst ht; trivial
        · intro w hm; simp [tvars, termVars] at hm; subst hm; exact hw
      · refine HoareS.pure _ fun s h => ⟨h.2.1, ?_⟩
        obtain ⟨h1, h2, hw⟩ := inW s h.1 h.2.1.2
        refine h.2.2.step v x h.1 hw [f, .var x] [ff, ff] f ?_ ?_ ?_ rfl h1 ?_ (by simp [tvars, termVars])
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | exact h1 | trivial
        · intro t ht; simp at ht; subst ht; trivial
        · intro w hm
          rw [show tvars [f, .var x] = termVars f ++ [x] from rfl] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact h2 hm
          · simp at hm; subst hm; exact hw
        · intro w hm
          rw [show tvars [f, .var x] = termVars f ++ [x] from rfl]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  · obtain ⟨nT, nF, out⟩ := r
    dsimp only
    intro env s hs h
    have hI := h.2
    have exOk : ∀ c ∈ [(sArgs, orderGoals (callDef left sArgs :: qg))], ClauseOk c := by
      intro c hc; simp at hc; subst hc
      exact ClauseOk.of_cover ha cL (by rw [bL]; simp)
    have optOk : ∀ ex, ∀ c ∈ [(sArgs ++ [tt] ++ nT, orderGoals (callDef left sArgs :: qg)),
        (sArgs ++ [ff] ++ nF, [callDef left sArgs, .not [callDef ex sArgs]])], ClauseOk c := by
      intro ex c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ClauseOk.of_cover (app (app ha oneTT) hI.okT) cL ?_
        rw [bL, tvars_append, tvars_append]
        exact List.append_subset.mpr ⟨List.append_subset.mpr ⟨by simp, by simp [tvars, tt, termVars]⟩, hI.subT⟩
      · obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok _ (app (app ha oneFF) hI.okF)
        have g1 := GOk_callDef [] left sArgs ha
        obtain ⟨B', g2, g3, _⟩ := (Each.one (Cover.not_callDef (P := tvars sArgs) ex sArgs ha fun _ h => h)).seq
          ([] ++ tvars sArgs) (by simp)
        refine ⟨as, B', h1, by simpa using GOk_append g1 g2, fun v hv => g3 ?_⟩
        rw [h2, tvars_append, tvars_append, hI.subF] at hv
        simpa [tvars, ff, termVars] using hv
    refine (HoareS.bind (HoareS.newDef (F := fun s => GroupOk pre s (acc, fe) ∧
        EnvOk s out (goalsBinds pre ++ goalsBinds acc ++ (bi :: tvars nT)))
        (fun s t hg h => ⟨GroupOk.grows s t hg h.1, h.2.grows hg⟩) _ _ exOk) fun ex => ?_) env s hs ⟨h.1, hI.env⟩
    refine HoareS.bind (HoareS.newDef (fun s t hg h => ⟨GroupOk.grows s t hg h.1, h.2.grows hg⟩) _ _ (optOk ex))
      fun opt => HoareS.pure _ fun s h => ⟨?_, ?_⟩
    · refine h.1.cover.append (Cover.callDef _ opt _ (app (app ha ?_) hI.okT))
      intro t ht; simp at ht; subst ht; trivial
    · refine h.2.mono fun v hv => ?_
      dsimp only
      rw [goalsBinds_append, binds_callDef, tvars_append, tvars_append]
      have e : tvars [(.var bi : QTerm)] = [bi] := rfl
      rw [e]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      rcases hv with (hv | hv) | hv | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inl (Or.inr hv)))
      · exact Or.inr (Or.inr (Or.inr hv))

end Metastrudel.Frontend.Sparql
