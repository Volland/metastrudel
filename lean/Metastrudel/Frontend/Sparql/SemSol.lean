import Metastrudel.Frontend.Sparql.SemPath

/-!
# Solutions as lookups

Task 4.1 (add-query-frontends-proofs), part B. What the operations of the reference evaluator
on solutions do to the lookup of a variable: `unify`, `merge`, `compat`, and a whole triple
pattern (`mem_evalTriple`). The order of the bindings in a solution never matters after this.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend.Sparql.Ref

/-- The value of a variable in a solution. -/
abbrev at_ (μ : Sol) (v : String) : Option Term := List.lookup v μ

theorem lookup_append (v : String) : ∀ a b : Sol, List.lookup v (a ++ b) = (List.lookup v a).or (List.lookup v b)
  | [], b => by simp
  | (w, t) :: a, b => by
    simp only [List.cons_append, List.lookup_cons]
    split
    · simp
    · exact lookup_append v a b

theorem lookup_one (v w : String) (t : Term) : List.lookup v [(w, t)] = if v = w then some t else none := by
  simp only [List.lookup_cons, List.lookup_nil]
  by_cases h : v = w
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

/-- `unify` binds the node to the Term and changes nothing else. -/
theorem unify_sound {c : Ctx} {μ μ' : Sol} {n : Node} {t : Term} (h : unify c μ n t = some μ') :
    nodeVal c μ' n = some t ∧ (∀ v u, at_ μ v = some u → at_ μ' v = some u) ∧ ∀ v, v ∉ nodeVars n → at_ μ' v = at_ μ v := by
  cases n with
  | var w sp =>
    simp only [unify] at h
    split at h
    · rename_i u hu
      split at h
      · rename_i e
        cases h; simp only [beq_iff_eq] at e; subst e
        exact ⟨hu, fun _ _ h => h, fun _ _ => rfl⟩
      · cases h
    · rename_i hu
      cases h
      refine ⟨by simp [nodeVal, lookup_append, hu], fun v u hv => by simp [at_, lookup_append, show List.lookup v μ = some u from hv], fun v hv => ?_⟩
      have : v ≠ w := by simpa [nodeVars] using hv
      simp [at_, lookup_append, lookup_one, this]
  | iri s sp =>
    simp only [unify] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i e
        cases h; simp only [beq_iff_eq] at e; subst e
        exact ⟨by simp [nodeVal, hx], fun _ _ h => h, fun _ _ => rfl⟩
      · cases h
    · cases h
  | lit l sp =>
    simp only [unify] at h
    split at h
    · rename_i u hu
      split at h
      · rename_i e
        cases h; simp only [beq_iff_eq] at e; subst e
        exact ⟨hu, fun _ _ h => h, fun _ _ => rfl⟩
      · cases h
    · cases h

/-- `unify` succeeds when some solution above `μ` gives the node that Term, and stays below it. -/
theorem unify_complete {c : Ctx} {μ ν : Sol} {n : Node} {t : Term} (hle : ∀ v u, at_ μ v = some u → at_ ν v = some u)
    (h : nodeVal c ν n = some t) : ∃ μ', unify c μ n t = some μ' ∧ ∀ v u, at_ μ' v = some u → at_ ν v = some u := by
  cases n with
  | var w sp =>
    simp only [nodeVal] at h
    simp only [unify]
    split
    · rename_i u hu
      have := hle w u hu
      rw [show at_ ν w = some t from h] at this; cases this
      exact ⟨μ, by simp, hle⟩
    · rename_i hu
      refine ⟨_, rfl, fun v u hv => ?_⟩
      simp only [at_, lookup_append, lookup_one, Option.or_eq_some_iff] at hv
      rcases hv with hv | ⟨_, hv⟩
      · exact hle v u hv
      · split at hv
        · rename_i e; cases hv; exact e ▸ h
        · cases hv
  | iri s sp =>
    simp only [nodeVal] at h
    simp only [unify]
    split at h
    · cases h; exact ⟨μ, by simp, hle⟩
    · cases h
  | lit l sp =>
    simp only [nodeVal] at h
    simp only [unify, h]
    exact ⟨μ, by simp, hle⟩

theorem nodeVal_mono {c : Ctx} {μ ν : Sol} (hle : ∀ v u, at_ μ v = some u → at_ ν v = some u) {n : Node} {t : Term}
    (h : nodeVal c μ n = some t) : nodeVal c ν n = some t := by
  cases n with
  | var w sp => exact hle w t h
  | _ => exact h

/-! ## Joining -/

theorem at_merge (a b : Sol) (v : String) : at_ (merge a b) v = (at_ a v).or (at_ b v) := by
  simp only [at_, merge, lookup_append]
  cases ha : List.lookup v a with
  | some t => simp
  | none =>
    simp only [Option.none_or]
    induction b with
    | nil => rfl
    | cons p b ih =>
      obtain ⟨w, t⟩ := p
      by_cases e : v = w
      · subst e; simp [ha]
      · simp only [List.filter_cons]
        split <;> simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e, ih]

theorem mem_of_at {μ : Sol} {v : String} {t : Term} (h : at_ μ v = some t) : (v, t) ∈ μ := by
  induction μ with
  | nil => simp [at_] at h
  | cons p μ ih =>
    obtain ⟨w, u⟩ := p
    by_cases e : v = w
    · subst e; simp [at_] at h; simp [h]
    · simp only [at_, List.lookup_cons, beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A solution with one binding for each variable. The evaluator builds no other. -/
def Fun (μ : Sol) : Prop := ∀ v t, (v, t) ∈ μ → at_ μ v = some t

theorem compat_iff {a b : Sol} (ha : Fun a) :
    compat a b = true ↔ ∀ v t u, at_ a v = some t → at_ b v = some u → t = u := by
  simp only [compat, List.all_eq_true, Prod.forall]
  constructor
  · intro h v t u h1 h2
    have := h v t (mem_of_at h1)
    rw [show List.lookup v b = some u from h2] at this
    simpa using this
  · intro h v t hm
    split
    · rename_i u hu; simpa using h v t u (ha v t hm) hu
    · rfl

theorem Fun.nil : Fun [] := fun _ _ h => by cases h

theorem Fun.merge {a b : Sol} (ha : Fun a) (hb : Fun b) : Fun (merge a b) := fun v t h => by
  rw [at_merge]
  rcases List.mem_append.mp h with h | h
  · rw [ha v t h]; rfl
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    rw [show at_ a v = none by simpa using h2, hb v t h1]; rfl

theorem Fun.unify {c : Ctx} {μ μ' : Sol} (hμ : Fun μ) {n : Node} {t : Term} (h : unify c μ n t = some μ') : Fun μ' := by
  cases n with
  | var w sp =>
    simp only [Ref.unify] at h
    split at h
    · split at h
      · cases h; exact hμ
      · cases h
    · rename_i hu
      cases h
      intro v u hm
      simp only [at_, lookup_append, lookup_one]
      rcases List.mem_append.mp hm with hm | hm
      · rw [show List.lookup v μ = some u from hμ v u hm]; rfl
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm; simp [hu]
  | _ =>
    simp only [Ref.unify] at h
    split at h
    · split at h
      · cases h; exact hμ
      · cases h
    · cases h

theorem mem_joinS {A B : List Sol} {m : Sol} :
    m ∈ joinS A B ↔ ∃ a ∈ A, ∃ b ∈ B, compat a b = true ∧ m = merge a b := by
  simp only [joinS, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact exists_congr fun a => and_congr_right fun _ => ⟨fun ⟨b, ⟨h1, h2⟩, h3⟩ => ⟨b, h1, h2, h3.symm⟩, fun ⟨b, h1, h2, h3⟩ => ⟨b, ⟨h1, h2⟩, h3.symm⟩⟩

/-! ## A triple pattern -/

/-- `ν` has every binding of `μ`. -/
def SolLe (μ ν : Sol) : Prop := ∀ v u, at_ μ v = some u → at_ ν v = some u

theorem SolLe.refl (μ : Sol) : SolLe μ μ := fun _ _ h => h
theorem SolLe.trans {a b c : Sol} (h : SolLe a b) (h' : SolLe b c) : SolLe a c := fun v u hu => h' v u (h v u hu)

/-- The pattern holds of what the solution gives its nodes. -/
def TripleHolds (c : Ctx) (g : List Triple) (ν : Sol) (s : Node) (vb : Verb) (o : Node) : Prop :=
  match vb with
  | .a _ => ∃ t ∈ g, t.p = .typ ∧ nodeVal c ν s = some (.ref t.s) ∧ nodeVal c ν o = some t.o
  | .var v _ => ∃ t ∈ g, ∃ ty, t.p = .link ty ∧ nodeVal c ν s = some (.ref t.s) ∧ at_ ν v = some (.ref ty) ∧ nodeVal c ν o = some t.o
  | .path p => ∃ x y, (x, y) ∈ pathPairs c g p ∧ nodeVal c ν s = some x ∧ nodeVal c ν o = some y

/-- `μ'` extends `μ` by bindings of the variables `vs` only. -/
structure Extends (μ μ' : Sol) (vs : List String) : Prop where
  le : SolLe μ μ'
  same : ∀ v, v ∉ vs → at_ μ' v = at_ μ v
  func : Fun μ → Fun μ'

theorem Extends.trans {a b c : Sol} {u v : List String} (h : Extends a b u) (h' : Extends b c v) : Extends a c (u ++ v) :=
  ⟨h.le.trans h'.le, fun w hw => by simp only [List.mem_append, not_or] at hw; rw [h'.same w hw.2, h.same w hw.1], h'.func ∘ h.func⟩

theorem unify_ext {c : Ctx} {μ μ' : Sol} {n : Node} {t : Term} (h : unify c μ n t = some μ') : Extends μ μ' (nodeVars n) :=
  ⟨(unify_sound h).2.1, (unify_sound h).2.2, fun hf => hf.unify h⟩

/-- Unifying two nodes in turn. -/
theorem unify2 {c : Ctx} {μ : Sol} {n m : Node} {x y : Term} :
    (∀ μ', ((unify c μ n x).bind fun μ1 => unify c μ1 m y) = some μ' →
      Extends μ μ' (nodeVars n ++ nodeVars m) ∧ nodeVal c μ' n = some x ∧ nodeVal c μ' m = some y) ∧
    (∀ ν, SolLe μ ν → nodeVal c ν n = some x → nodeVal c ν m = some y →
      ∃ μ', ((unify c μ n x).bind fun μ1 => unify c μ1 m y) = some μ' ∧ SolLe μ' ν) := by
  constructor
  · intro μ' h
    obtain ⟨μ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(unify_ext h1).trans (unify_ext h2), nodeVal_mono (unify_sound h2).2.1 (unify_sound h1).1, (unify_sound h2).1⟩
  · intro ν hle h1 h2
    obtain ⟨μ1, e1, l1⟩ := unify_complete hle h1
    obtain ⟨μ2, e2, l2⟩ := unify_complete l1 h2
    exact ⟨μ2, by simp [e1, e2], l2⟩

theorem evalTriple_sound {c : Ctx} {g : List Triple} {μ μ' : Sol} {s : Node} {vb : Verb} {o : Node}
    (h : μ' ∈ evalTriple c g μ s vb o) : Extends μ μ' (nodeVars s ++ verbVars vb ++ nodeVars o) ∧ TripleHolds c g μ' s vb o := by
  cases vb with
  | a sp =>
    simp only [evalTriple, List.mem_filterMap] at h
    obtain ⟨t, ht, h⟩ := h
    split at h
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := unify2.1 _ h
      exact ⟨by simpa [verbVars] using h1, t, ht, hp, h2, h3⟩
    · cases h
  | var v sp =>
    simp only [evalTriple, List.mem_filterMap] at h
    obtain ⟨t, ht, h⟩ := h
    split at h
    · rename_i ty hp
      obtain ⟨μ1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h2, h3, h4⟩ := unify2.1 _ h
      refine ⟨by simpa [verbVars, nodeVars] using (unify_ext h1).trans h2, t, ht, ty, hp, nodeVal_mono h2.le (unify_sound h1).1, h3, h4⟩
    · cases h
  | path p =>
    simp only [evalTriple, List.mem_filterMap, Prod.exists] at h
    obtain ⟨x, y, hm, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := unify2.1 _ h
    exact ⟨by simpa [verbVars] using h1, x, y, hm, h2, h3⟩

theorem evalTriple_complete {c : Ctx} {g : List Triple} {μ ν : Sol} {s : Node} {vb : Verb} {o : Node}
    (hle : SolLe μ ν) (h : TripleHolds c g ν s vb o) : ∃ μ' ∈ evalTriple c g μ s vb o, SolLe μ' ν := by
  cases vb with
  | a sp =>
    obtain ⟨t, ht, hp, h1, h2⟩ := h
    obtain ⟨μ', e, l⟩ := unify2.2 ν hle h1 h2
    exact ⟨μ', by simp only [evalTriple, List.mem_filterMap]; exact ⟨t, ht, by simp only [hp]; exact e⟩, l⟩
  | var v sp =>
    obtain ⟨t, ht, ty, hp, h1, h2, h3⟩ := h
    obtain ⟨μ1, e1, l1⟩ := unify_complete hle h1
    obtain ⟨μ', e, l⟩ := (unify2 (n := .var v default) (m := o)).2 ν l1 h2 h3
    refine ⟨μ', ?_, l⟩
    simp only [evalTriple, List.mem_filterMap]
    exact ⟨t, ht, by simp only [hp, e1, Option.bind_some]; exact e⟩
  | path p =>
    obtain ⟨x, y, hm, h1, h2⟩ := h
    obtain ⟨μ', e, l⟩ := unify2.2 ν hle h1 h2
    exact ⟨μ', by simp only [evalTriple, List.mem_filterMap, Prod.exists]; exact ⟨x, y, hm, e⟩, l⟩

end Metastrudel.Frontend.Sparql
