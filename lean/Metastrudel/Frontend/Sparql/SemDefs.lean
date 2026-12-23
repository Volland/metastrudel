import Metastrudel.Frontend.Sparql.SemProgram
import Metastrudel.Frontend.Sparql.GuardQuery
import Metastrudel.Frontend.Sparql.Fragment

/-!
# The definitions of a query are fine

Task 4.1 (add-query-frontends-proofs). The definitions a query translates to pass the coverage
check, have one arity each and call only earlier ones, so the program has a perfect model that
satisfies the equation of every definition (`query_model`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Query (Goal Slot Clause)

/-- What a guarded goal calls has a layout or is a builtin. -/
theorem callG_known {S : Sigs} {κ : Nat → VKind} {T R : Nat → Prop} {p : Id} {args : List QTerm} (h : CallG S κ T R p args) :
    isBuiltin p ∨ ∃ σ, S p σ := by
  unfold CallG at h
  split at h
  · exact Or.inl ‹_›
  · obtain ⟨σ, h, _⟩ := h; exact Or.inr ⟨σ, h⟩

theorem calls_flat : ∀ (gs : List Goal) (p : Id), p ∈ goalsCalls gs →
    ∃ g ∈ flatPos gs, (∃ args, g = .call p args) ∨ (∃ b, g = .not b ∧ p ∈ goalsCalls b) ∨ (∃ a b, g = .or a b) ∨
      (∃ n b, g = .pi n b) ∨ (∃ n b, g = .sigma n b) ∨ ∃ a b, g = .hyp a b
  | [], _, h => by simp [goalsCalls] at h
  | g :: gs, p, h => by
    rw [flatPos_cons]
    simp only [goalsCalls, List.mem_append] at h
    rcases h with h | h
    · suffices ∃ x ∈ flatPos [g], _ from this.imp fun x hx => ⟨List.mem_append_left _ hx.1, hx.2⟩
      cases g with
      | match_ m => simp [goalCalls] at h
      | call q args => simp only [goalCalls, List.mem_singleton] at h; subst h; exact ⟨_, by simp [flatPos], Or.inl ⟨args, rfl⟩⟩
      | not b => exact ⟨_, by simp [flatPos], Or.inr (Or.inl ⟨b, rfl, by simpa [goalCalls] using h⟩)⟩
      | or a b => exact ⟨_, by simp [flatPos], Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))⟩
      | pi n b => exact ⟨_, by simp [flatPos], Or.inr (Or.inr (Or.inr (Or.inl ⟨n, b, rfl⟩)))⟩
      | sigma n b => exact ⟨_, by simp [flatPos], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, b, rfl⟩))))⟩
      | hyp a b => exact ⟨_, by simp [flatPos], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))))⟩
      | within s b =>
        obtain ⟨x, hx, k⟩ := calls_flat b p (by simpa [goalCalls] using h)
        exact ⟨x, by rw [flatPos_within]; exact List.mem_cons_of_mem _ hx, k⟩
    · obtain ⟨x, hx, k⟩ := calls_flat gs p h
      exact ⟨x, List.mem_append_right _ hx, k⟩

theorem on_calls {S : Sigs} {κ : Nat → VKind} {base gs : List Goal} (h : On S κ base gs) : ∀ p ∈ goalsCalls gs, isBuiltin p ∨ ∃ σ, S p σ := by
  intro p hp
  obtain ⟨g, hg, k⟩ := calls_flat gs p hp
  have ok := h g hg
  rcases k with ⟨args, rfl⟩ | ⟨b, rfl, hb⟩ | ⟨a, b, rfl⟩ | ⟨n, b, rfl⟩ | ⟨n, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact callG_known ok
  · obtain ⟨x, hx, k⟩ := calls_flat b p hb
    have flat : ∀ l : List Goal, (∀ g ∈ l, ∃ p args, g = Goal.call p args) → flatPos l = l := by
      intro l
      induction l with
      | nil => intro _; simp [flatPos]
      | cons y l ih =>
        intro h
        obtain ⟨_, _, rfl⟩ := h y (by simp)
        rw [flatPos_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]; simp [flatPos]
    rw [flat b fun g hg => by obtain ⟨p, a, e, _⟩ := ok g hg; exact ⟨p, a, e⟩] at hx
    obtain ⟨q, args, rfl, c⟩ := ok x hx
    rcases k with ⟨_, e⟩ | ⟨_, e, _⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
    exact callG_known c
  all_goals exact ok.elim

theorem defsFine_of {w : W} (hw : w.Ok) (hc : DefsOk w.s) : DefsFine w.s.defs.toList where
  ok := fun d hd c hc' => hc d (by simpa using hd) c hc'
  arity := fun d hd => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    exact ⟨(w.Sg j).length, fun c hc => by obtain ⟨_, h, _⟩ := (hw.defs j d (by simpa using hj)).2 c hc; exact h.symm⟩
  back := fun j d hd c hc p hp => by
    obtain ⟨_, _, _, h⟩ := (hw.defs j d (by simpa using hd)).2 c hc
    exact (on_calls h p hp).imp id fun ⟨_, k, hk, e, _⟩ => ⟨k, hk, e⟩

theorem query_defsFine (env : Env) (q : Sparql.Query) (ho : AbsOk [] (patG q.where_)) : DefsFine (queryDefs env q) := by
  have key := query_defs_ok (fuelOf q) env q env {} (by intro d hd; simp at hd) ⟨by simp [TableOk], GroupOk.nil _⟩
  obtain ⟨U, Sg, ok, _, e, _⟩ := query_guard env q ho
  unfold queryDefs
  simp only [run_bind, run_get] at key ok ⊢
  exact defsFine_of ok key.1

/-- The program of a well-designed query has a perfect model in every graph and view, and the model
satisfies the equation of each definition. -/
theorem query_model (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (env : Env) (q : Sparql.Query) (defs : Array PDef)
    (e : defs.toList = queryDefs env q) (ho : AbsOk [] (patG q.where_)) (hn : NoClash H h (queryDefs env q)) (g : Graph) (a : AsOf) :
    ∃ I, IsPerfect (lowered h (nameDefs H h display defs).1) g a I ∧
      DefEq (view g a) (denIds (nameDefs H h display defs).2.1 I) defs.toList :=
  program_model H h display defs (e ▸ hn) (e ▸ query_defsFine env q ho) g a

end Metastrudel.Frontend.Sparql
