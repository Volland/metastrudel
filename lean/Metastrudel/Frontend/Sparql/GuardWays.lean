import Metastrudel.Frontend.Sparql.GuardOptional

/-!
# Each way to bind the maybe-unbound variables

`add-query-frontends-proofs` 1.4. Where an element binds variables that may already be unbound,
the translator makes a clause per way they are bound. A way tests every flag, reads the filler of
an unbound variable into a variable of its own, and uses the bound ones as real values.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## `presence` -/

abbrev Way := List (String × Nat) × List Goal

structure WayOk (ps : List (String × Nat × QTerm)) (y : Way) : Prop where
  sub : ∀ v x, List.lookup v y.1 = some x → ∃ f, (v, x, f) ∈ ps
  test : ∀ p ∈ ps, (List.lookup p.1 y.1).isSome ∨ (.call Eval.Builtin.eq [p.2.2, tt] : Goal) ∈ y.2
  goal : ∀ g ∈ y.2, ∃ p ∈ ps, ∃ b : Bool, g = .call Eval.Builtin.eq [p.2.2, .val (.bool b)]

theorem presence_way : ∀ (ps : List (String × Nat × QTerm)), ∀ y ∈ presence ps, WayOk ps y
  | [], y, h => by
    simp only [presence, List.mem_singleton] at h; subst h
    exact ⟨by simp [List.lookup], by simp, by simp⟩
  | (v, x', f) :: ps, y, h => by
    simp only [presence, List.mem_flatMap] at h
    obtain ⟨⟨sub, gs⟩, hy, h⟩ := h
    have ih := presence_way ps _ hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine ⟨fun u x hu => ?_, fun p hp => ?_, fun g hg => ?_⟩
      · obtain ⟨f', h⟩ := ih.sub u x hu; exact ⟨f', List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr (by simp)
        · exact (ih.test p hp).imp id (List.mem_cons_of_mem _)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨(v, x', f), by simp, true, rfl⟩
        · obtain ⟨p, hp, h⟩ := ih.goal g hg; exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    · refine ⟨fun u x hu => ?_, fun p hp => ?_, fun g hg => ?_⟩
      · by_cases e : u = v
        · subst e; simp [List.lookup] at hu; subst hu; exact ⟨f, by simp⟩
        · simp only [List.lookup, beq_false_of_ne e] at hu
          obtain ⟨f', h⟩ := ih.sub u x hu; exact ⟨f', List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl (by simp [List.lookup])
        · rcases ih.test p hp with h | h
          · left
            by_cases e : p.1 = v
            · simp [List.lookup, e]
            · simpa only [List.lookup, beq_false_of_ne e] using h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨(v, x', f), by simp, false, rfl⟩
        · obtain ⟨p, hp, h⟩ := ih.goal g hg; exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem presence_ne : ∀ ps : List (String × Nat × QTerm), presence ps ≠ []
  | [] => by simp [presence]
  | (v, x', f) :: ps => by
    intro h
    simp only [presence, List.flatMap_eq_nil_iff] at h
    cases e : presence ps with
    | nil => exact presence_ne ps e
    | cons y ys => have := h y (by simp [e]); simp at this

/-- `ps` is `fe` with a fresh variable for each entry. -/
structure FreshOf (w : W) (fe : FEnv) (ps : List (String × Nat × QTerm)) : Prop where
  ent : ps.map (fun p => (p.1, p.2.2)) = fe
  fr : ∀ p ∈ ps, Fr w p.2.1 .opt

theorem FreshOf.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe : FEnv} {ps : List (String × Nat × QTerm)}
    (f : FreshOf w fe ps) : FreshOf w' fe ps := ⟨f.ent, fun p hp => (f.fr p hp).le hw hw' h⟩

theorem FreshOf.mem {w : W} {fe : FEnv} {ps : List (String × Nat × QTerm)} (f : FreshOf w fe ps) {v : String} {x : Nat} {t : QTerm}
    (h : (v, x, t) ∈ ps) : (v, t) ∈ fe := by rw [← f.ent]; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem FreshOf.ex {w : W} {fe : FEnv} {ps : List (String × Nat × QTerm)} (f : FreshOf w fe ps) {v : String} {t : QTerm}
    (h : (v, t) ∈ fe) : ∃ x, (v, x, t) ∈ ps := by
  rw [← f.ent] at h
  obtain ⟨⟨u, x, t'⟩, hm, e⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2; exact ⟨x, hm⟩

theorem Run.withFresh {w : W} (hw : w.Ok) (fe : FEnv) : Run env w (withFresh fe) fun w1 ps => FreshOf w1 fe ps := by
  unfold Sparql.withFresh
  have := Run.mapM (env := env) (fun (p : String × QTerm) => (do return (p.1, (← Sparql.fresh), p.2) : TM (String × Nat × QTerm)))
    (fun d w1 ps => w1.Ok ∧ FreshOf w1 d ps) fe [] w [] hw ⟨hw, by simp, by simp⟩ (by
      intro w1 d a bs h1 le1 _ hi
      refine Run.bind (Run.fresh h1 .opt) fun w2 x h2 le2 fx => Run.pure h2 _ ⟨h2, ?_, fun p hp => ?_⟩
      · simp [hi.2.ent]
      · rcases List.mem_append.mp hp with hp | hp
        · exact (hi.2.le h1 h2 le2).fr p hp
        · simp at hp; subst hp; exact fx.1)
  exact this.post fun w1 a _ _ h => by simpa using h.2

/-! ## Arguments with fillers of their own -/

def subOf (s : TS) (sub : List (String × Nat)) (p : String × QTerm) : List (Pos × QTerm) :=
  match p.2 with
  | .var b => [(.flag b, .var b), (.opt b, .var ((List.lookup p.1 sub).getD (valOf s p.1)))]
  | _ => [(.real, .var ((List.lookup p.1 sub).getD (valOf s p.1)))]

def subPairs (s : TS) (sub : List (String × Nat)) (fe : FEnv) : List (Pos × QTerm) := fe.flatMap (subOf s sub)

theorem subPairs_fst (s : TS) (sub : List (String × Nat)) (fe : FEnv) : (subPairs s sub fe).map (·.1) = (pairs s fe).map (·.1) := by
  unfold subPairs pairs
  rw [List.map_flatMap, List.map_flatMap]
  congr 1; funext p
  obtain ⟨v, f⟩ := p
  cases f <;> rfl

theorem Run.envArgsSub {w : W} (hw : w.Ok) (sub : List (String × Nat)) {fe : FEnv} (hf : FeOk w fe) :
    Run env w (envArgsSub sub fe) fun _ a => a = (subPairs w.s sub fe).map (·.2) := by
  unfold Sparql.envArgsSub
  refine Run.bind (Q := fun _ a => a = (subPairs w.s sub fe).map (·.2)) ?_ fun w1 a h1 _ e => Run.pure h1 _ e
  refine Run.forIn _ (fun d _ (r : List QTerm) => r = (subPairs w.s sub d).map (·.2)) fe [] w _ hw rfl ?_
  intro w1 d p r h1 le1 hd hi
  obtain ⟨v, f⟩ := p
  obtain ⟨tl, hd⟩ := hd
  obtain ⟨x, n, k⟩ := hf.ent (v, f) (by rw [show fe = [] ++ fe from rfl, hd]; simp)
  refine Run.bind (Run.varOf h1 v) fun w2 y h2 le2 n2 => Run.pure h2 _ ⟨_, rfl, ?_⟩
  have e : valOf w.s v = y := by
    have := n.le (le1.trans le2); unfold Named at this n2; rw [this] at n2; cases n2; exact n.val
  subst hi
  rcases k with k | ⟨b, k, _⟩ <;> dsimp only at k <;> subst k <;> simp [subPairs, subOf, e, tt, List.flatMap_append]

theorem of_mem_subPairs {w : W} {fe : FEnv} (hf : FeOk w fe) {sub : List (String × Nat)} {z : Pos × QTerm}
    (h : z ∈ subPairs w.s sub fe) :
    ∃ v x, Named w v x ∧ ((List.lookup v fe = some tt ∧ z = (.real, .var ((List.lookup v sub).getD x))) ∨
      ∃ b, List.lookup v fe = some (.var b) ∧ Fr w b .flag ∧
        (z = (.flag b, .var b) ∨ z = (.opt b, .var ((List.lookup v sub).getD x)))) := by
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp h
  obtain ⟨x, n, e | ⟨b, e, k⟩⟩ := hf.ent p hp
  · simp only [subOf, e, tt, List.mem_singleton] at hz
    exact ⟨p.1, x, n, Or.inl ⟨e ▸ hf.self p hp, by rw [hz, n.val]⟩⟩
  · simp only [subOf, e, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact ⟨p.1, x, n, Or.inr ⟨b, e ▸ hf.self p hp, k, by rwa [n.val] at hz⟩⟩

/-- A way of binding `feR` that fits where the environment `T` holds. -/
structure SubOk (w : W) (feR T : FEnv) (sub : List (String × Nat)) (base : List Goal) : Prop where
  real : ∀ v, List.lookup v feR = some tt → List.lookup v sub = none ∧ List.lookup v T = some tt
  opt : ∀ v b, List.lookup v feR = some (.var b) →
    (∃ x', List.lookup v sub = some x' ∧ Fr w x' .opt) ∨ (List.lookup v sub = none ∧ List.lookup v T = some tt ∧ Tested base b) ∨
    (List.lookup v sub = none ∧ ∃ b', List.lookup v T = some (.var b'))

theorem SubOk.call {w : W} (hw : w.Ok) {feR T : FEnv} (hf : FeOk w feR) {sub : List (String × Nat)} {base : List Goal}
    (h : SubOk w feR T sub base) {j : Nat} (d : Def w j ((pairs w.s feR).map (·.1))) :
    On w.sig (kap w T) base [callDef j ((subPairs w.s sub feR).map (·.2))] ∧
      Vs w T [callDef j ((subPairs w.s sub feR).map (·.2))] := by
  constructor
  · refine on_call (callG_def (by rw [subPairs_fst]; exact d) fun z hz => ?_)
    obtain ⟨v, x, n, ⟨l, rfl⟩ | ⟨b, l, k, rfl | rfl⟩⟩ := of_mem_subPairs hf hz
    · obtain ⟨h1, h2⟩ := h.real v l
      rw [h1]; exact Or.inl (kap_tt hw n h2)
    · exact Or.inr (Or.inr ⟨b, rfl, kap_fr k⟩)
    · intro t' ht'
      have e : t' = .var b := by
        obtain ⟨_, _, _, ⟨_, e⟩ | ⟨_, _, _, e | e⟩⟩ := of_mem_subPairs hf ht' <;> cases e
        rfl
      refine Or.inr ⟨b, e, ?_⟩
      rcases h.opt v b l with ⟨x', h1, f⟩ | ⟨h1, h2, h3⟩ | ⟨h1, b', h2⟩
      · rw [h1]; exact Or.inl ⟨x', rfl, kap_fr f⟩
      · rw [h1]; exact Or.inr ⟨h3, Or.inl (kap_tt hw n h2)⟩
      · rw [h1]; exact Or.inl ⟨x, rfl, kap_opt hw n h2⟩
  · intro y hy
    rw [gvars_callDef] at hy
    obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨v, x, n, ⟨l, rfl⟩ | ⟨b, l, k, rfl | rfl⟩⟩ := of_mem_subPairs hf hz
    · obtain ⟨h1, h2⟩ := h.real v l
      simp only [h1, Option.getD_none, termVars, List.mem_singleton] at hy; subst hy
      exact VarIn.named hw n (has_iff.mpr ⟨_, h2⟩)
    · simp only [termVars, List.mem_singleton] at hy; subst hy; exact VarIn.fr hw k
    · rcases h.opt v b l with ⟨x', h1, f⟩ | ⟨h1, h2, _⟩ | ⟨h1, b', h2⟩ <;>
        simp only [h1, Option.getD_none, Option.getD_some, termVars, List.mem_singleton] at hy <;> subst hy
      · exact VarIn.fr hw f
      · exact VarIn.named hw n (has_iff.mpr ⟨_, h2⟩)
      · exact VarIn.named hw n (has_iff.mpr ⟨_, h2⟩)

theorem sub_vs {w : W} (hw : w.Ok) {feR : FEnv} (hf : FeOk w feR) {sub : List (String × Nat)} {j : Nat}
    (hs : ∀ v x, List.lookup v sub = some x → Fr w x .opt) : Vs w feR [callDef j ((subPairs w.s sub feR).map (·.2))] := by
  intro y hy
  rw [gvars_callDef] at hy
  obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  have val : ∀ v x, Named w v x → feR.has v = true → VarIn w feR ((List.lookup v sub).getD x) := fun v x n l => by
    cases e : List.lookup v sub with
    | none => exact VarIn.named hw n l
    | some x' => exact VarIn.fr hw (hs v x' e)
  obtain ⟨v, x, n, ⟨l, rfl⟩ | ⟨b, l, k, rfl | rfl⟩⟩ := of_mem_subPairs hf hz <;>
    simp only [termVars, List.mem_singleton] at hy <;> subst hy
  · exact val v x n (has_iff.mpr ⟨_, l⟩)
  · exact VarIn.fr hw k
  · exact val v x n (has_iff.mpr ⟨_, l⟩)

/-- The Call carries what the way does not replace. -/
theorem sub_carries {w : W} {feR : FEnv} {sub : List (String × Nat)} {j : Nat} (d : Def w j ((pairs w.s feR).map (·.1)))
    {v : String} {b x : Nat} (l : List.lookup v feR = some (.var b)) (n : Named w v x) (hs : List.lookup v sub = none) :
    Carries w.sig [callDef j ((subPairs w.s sub feR).map (·.2))] b x := by
  have hm := lookup_mem _ _ _ l
  refine carries_def (zs := subPairs w.s sub feR) (by rw [subPairs_fst]; exact d) (l := b) ?_ ?_ (by rw [flatPos_callDef]; simp)
  · exact List.mem_flatMap.mpr ⟨_, hm, by simp [subOf]⟩
  · exact List.mem_flatMap.mpr ⟨_, hm, by simp [subOf, hs, n.val]⟩

/-- The flag tests of a way. -/
theorem way_tests {w : W} (hw : w.Ok) {mb T : FEnv} (hm : ∀ p ∈ mb, ∃ b, p.2 = .var b ∧ Fr w b .flag)
    {ps : List (String × Nat × QTerm)} (hp : FreshOf w mb ps) {y : Way} (hy : WayOk ps y) (base : List Goal) :
    On w.sig (kap w T) base y.2 ∧ Vs w T y.2 := by
  have key : ∀ g ∈ flatPos y.2, ∃ b c, g = .call Eval.Builtin.eq [.var b, .val (.bool c)] ∧ Fr w b .flag := by
    intro g hg
    obtain ⟨g', hg', h⟩ := (mem_flatPos g y.2).mp hg
    obtain ⟨⟨v, x, f⟩, hp', c, rfl⟩ := hy.goal g' hg'
    rw [flatPos_call, List.mem_singleton] at h; subst h
    obtain ⟨b, e, k⟩ := hm _ (hp.mem hp')
    dsimp only at e; subst e
    exact ⟨b, c, rfl, k⟩
  refine ⟨fun g hg => ?_, fun x hx => ?_⟩
  · obtain ⟨b, c, rfl, k⟩ := key g hg
    show CallG _ _ _ _ _ _
    unfold CallG; rw [if_pos (by decide)]
    exact Or.inl ⟨b, c, rfl, rfl, kap_fr k⟩
  · obtain ⟨g, hg, hx⟩ := mem_gvars.mp hx
    obtain ⟨b, c, rfl, k⟩ := key g hg
    simp [goalVs, termVars] at hx; subst hx; exact VarIn.fr hw k

theorem way_tested {ps : List (String × Nat × QTerm)} {y : Way} (hy : WayOk ps y) {v : String} {x b : Nat} (h : (v, x, .var b) ∈ ps) :
    (∃ x', List.lookup v y.1 = some x' ∧ ∃ f, (v, x', f) ∈ ps) ∨ (List.lookup v y.1 = none ∧ Tested y.2 b) := by
  cases e : List.lookup v y.1 with
  | some x' => exact Or.inl ⟨x', rfl, hy.sub v x' e⟩
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    rcases hy.test _ h with h | h
    · dsimp only at h; rw [e] at h; cases h
    · exact (mem_flatPos _ _).mpr ⟨_, h, by rw [flatPos_call]; simp⟩

end Metastrudel.Frontend.Sparql
