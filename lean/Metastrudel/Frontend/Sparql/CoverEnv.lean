import Metastrudel.Frontend.Sparql.CoverFilter

/-!
# Coverage of environments and of a group's filter

Task 3.3, stage 5c (add-query-frontends). When the state knows the variables of an environment,
`envArgs` changes nothing and returns arguments that carry exactly the environment
(`envArgs_run`), so a binder definition over them binds what the filter needs. `finishFilter`
then keeps the goals of a group covered.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal)

theorem varOf_known {v : String} {s : TS} {x : Nat} (h : List.lookup v s.vars = some x) (env : Env) :
    ((varOf v).run env).run s = (x, s) := by
  unfold varOf
  simp only [run_bind, run_get, h, run_pure]

/-- The arguments that carry one entry of an environment. -/
def argOf (s : TS) (p : String × QTerm) : List QTerm :=
  (if p.2 == tt then [] else [p.2]) ++ [.var ((List.lookup p.1 s.vars).getD 0)]

theorem envArgs_run (fe : FEnv) (s : TS) (env : Env) (h : ∀ p ∈ fe, (List.lookup p.1 s.vars).isSome) :
    ((envArgs fe).run env).run s = (fe.flatMap (argOf s), s) := by
  have loop : ∀ (l : FEnv) (out : List QTerm), (∀ p ∈ l, (List.lookup p.1 s.vars).isSome) →
      (((forIn l out fun (p : String × QTerm) (out : List QTerm) => (do
        let x ← varOf p.1
        pure (ForInStep.yield (out ++ (if p.2 == tt then [] else [p.2]) ++ [.var x])) : TM _)).run env).run s) =
      (out ++ l.flatMap (argOf s), s) := by
    intro l
    induction l with
    | nil => intro out _; simp only [List.forIn_nil, List.flatMap_nil, List.append_nil]; rfl
    | cons p l ih =>
      intro out hl
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hl p (by simp))
      rw [List.forIn_cons]
      simp only [run_bind, varOf_known hx, run_pure]
      rw [ih _ (fun q hq => hl q (by simp [hq]))]
      simp [argOf, hx, List.append_assoc]
  unfold envArgs
  simp only [run_bind, run_pure]
  rw [loop fe [] h]
  simp

theorem EnvOk.known {s : TS} {fe : FEnv} {V : List Nat} (h : EnvOk s fe V) :
    ∀ p ∈ fe, (List.lookup p.1 s.vars).isSome := fun p hp => by
  obtain ⟨_, _, x, h3, _⟩ := h p hp
  simp [h3]

/-- The arguments of an environment are over what it is over, and carry all of it. -/
theorem envArgs_ok {s : TS} {fe : FEnv} {V : List Nat} (h : EnvOk s fe V) :
    (∀ t ∈ fe.flatMap (argOf s), NoFn t) ∧ tvars (fe.flatMap (argOf s)) ⊆ V ∧
    EnvOk s fe (tvars (fe.flatMap (argOf s))) := by
  have flag : ∀ p : String × QTerm, ∀ v ∈ termVars p.2, v ∈ tvars (argOf s p) := by
    intro p v hv
    unfold argOf tvars
    split
    · rename_i e
      have : p.2 = tt := by simpa using e
      rw [this] at hv; simp [tt, termVars] at hv
    · simp [hv]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
    unfold argOf at ht
    rcases List.mem_append.mp ht with ht | ht
    · split at ht
      · simp at ht
      · simp at ht; subst ht; exact (h p hp).1
    · simp at ht; subst ht; trivial
  · intro v hv
    obtain ⟨t, ht, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, h2, x, h3, h4⟩ := h p hp
    unfold argOf at ht
    rcases List.mem_append.mp ht with ht | ht
    · split at ht
      · simp at ht
      · simp at ht; subst ht; exact h2 hv
    · simp at ht; subst ht; simp [termVars, h3] at hv; subst hv; exact h4
  · intro p hp
    obtain ⟨h1, h2, x, h3, _⟩ := h p hp
    have sub : tvars (argOf s p) ⊆ tvars (fe.flatMap (argOf s)) := by
      intro v hv
      obtain ⟨t, ht, hv⟩ := List.mem_flatMap.mp hv
      exact List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨p, hp, ht⟩, hv⟩
    exact ⟨h1, fun v hv => sub (flag p v hv), x, h3, sub (by simp [argOf, tvars, termVars, h3])⟩

/-- An atom of a filter is over the variables the environment carries. -/
def AtomEnv (s : TS) (fe : FEnv) (j : Nat) : Prop := AtomOk s (tvars (fe.flatMap (argOf s))) j

theorem AtomOk.mono {s : TS} {V W : List Nat} {j : Nat} (h : AtomOk s V j) (hs : V ⊆ W) : AtomOk s W j := by
  obtain ⟨k, args, h1, h2, h3⟩ := h
  exact ⟨k, args, h1, h2, fun v hv => hs (h3 hv)⟩

/-- A group's goals followed by its filter stay covered. `pre` binds what comes from outside. -/
theorem finishFilter_ok {pre base : List Goal} {fe : FEnv} (hp : Cover [] pre)
    (hb : Cover (goalsBinds pre) base) (φ : Option Frontend.Expr) (env : Env) (s : TS) (hd : DefsOk s)
    (he : EnvOk s fe (goalsBinds pre ++ goalsBinds base)) (ht : TableOk s)
    (ha : ∀ e, φ = some e → e.atomsAll (AtomEnv s fe)) :
    DefsOk (((finishFilter pre base fe φ).run env).run s).2 ∧
    Cover (goalsBinds pre) (((finishFilter pre base fe φ).run env).run s).1 ∧
    EnvOk (((finishFilter pre base fe φ).run env).run s).2 fe
      (goalsBinds pre ++ goalsBinds (((finishFilter pre base fe φ).run env).run s).1) := by
  cases φ with
  | none => unfold finishFilter; exact ⟨hd, hb, he⟩
  | some e =>
    obtain ⟨a1, a2, a3⟩ := envArgs_ok he
    have hT := (atomsAll_TF _ e (ha e rfl)).1
    unfold finishFilter
    dsimp only
    split
    · simp only [run_bind, envArgs_run fe s env he.known]
      have hc : ∀ c ∈ [(fe.flatMap (argOf s), orderGoals (closeWith pre (fe.flatMap (argOf s)) base))], ClauseOk c := by
        intro c hc; simp at hc; subst hc
        exact ClauseOk.closeWith a1 hp hb a2
      have inv : FilterInv fe (tvars (fe.flatMap (argOf s))) (AtomEnv s fe) s := ⟨a3, ht, fun _ h => h⟩
      obtain ⟨d1, i1, _⟩ := HoareI.newDef _ (fe.flatMap (argOf s)).length hc env s hd inv
      have bd : BinderOk (tvars (fe.flatMap (argOf s)))
          (some ((((newDef [(fe.flatMap (argOf s), orderGoals (closeWith pre (fe.flatMap (argOf s)) base))]
            (fe.flatMap (argOf s)).length).run env).run s).1, fe.flatMap (argOf s))) := by
        intro bj l h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        exact ⟨a1, fun _ h => h⟩
      obtain ⟨d2, i2, q⟩ := HoareI.kform bd _ hT env _ d1 i1
      refine ⟨d2, ?_, ?_⟩
      · refine Cover.append (a := [_]) (Cover.callDef _ _ _ a1) (q.cover.mono ?_)
        rw [binds_callDef]; simp
      · intro p hp'
        obtain ⟨h1, h2, x, h3, h4⟩ := i2.1 p hp'
        have sub : ∀ j gs, tvars (fe.flatMap (argOf s)) ⊆
            goalsBinds pre ++ goalsBinds (callDef j (fe.flatMap (argOf s)) :: gs) := by
          intro j gs v hv
          refine List.mem_append_right _ ?_
          have e : callDef j (fe.flatMap (argOf s)) :: gs = [callDef j (fe.flatMap (argOf s))] ++ gs := rfl
          rw [e, goalsBinds_append]
          exact List.mem_append_left _ (by rw [binds_callDef]; exact hv)
        exact ⟨h1, fun v hv => sub _ _ (h2 hv), x, h3, sub _ _ h4⟩
    · have inv : FilterInv fe (goalsBinds pre ++ goalsBinds base) (AtomEnv s fe) s :=
        ⟨he, ht, fun _ h => AtomOk.mono h a2⟩
      have bd : BinderOk (goalsBinds pre ++ goalsBinds base) none := by intro _ _ h; cases h
      simp only [run_bind, run_pure]
      obtain ⟨d2, i2, q⟩ := HoareI.kform bd _ hT env s hd inv
      refine ⟨d2, hb.append q.cover, ?_⟩
      intro p hp'
      obtain ⟨h1, h2, x, h3, h4⟩ := i2.1 p hp'
      have sub : ∀ gs, goalsBinds pre ++ goalsBinds base ⊆ goalsBinds pre ++ goalsBinds (base ++ gs) := by
        intro gs v hv; rw [goalsBinds_append, ← List.append_assoc]; exact List.mem_append_left _ hv
      exact ⟨h1, fun v hv => sub _ (h2 hv), x, h3, sub _ h4⟩

end Metastrudel.Frontend.Sparql
