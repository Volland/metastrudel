import Metastrudel.Frontend.Sparql.GuardQuery
import Metastrudel.Frontend.Sparql.TranslateTests

/-!
# `translate_guarded` says something

`add-query-frontends-proofs` 1.4. Its hypotheses hold for every query of the golden file and of the
accepted corpus, and a program that uses a filler without its flag test keeps no layouts at all.
-/
namespace Metastrudel.Frontend.Sparql.GuardTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.TranslateTests
  Metastrudel.Frontend.Sparql.Tests
open Metastrudel.Query (Slot Goal Clause)

/-! ## The hypotheses hold on the corpora -/

/-- The hypotheses of `translate_guarded` for the query `src`. -/
def hypsHold (src : String) : Option Bool :=
  let env := corpusEnv src
  (check env src).toOption.map fun q =>
    (absFaults [] (patG q.where_)).isEmpty && decide (NoClash blake3 home (queryDefs env q))

#guard queries.all fun s => (hypsHold s).getD true
#guard (lines acceptedCorpus).all fun s => hypsHold s == some true

/-! ## An unguarded use keeps no layout -/

def callee : Id := ⟨2 ^ 127 + 1⟩
def entry : Id := ⟨2 ^ 127 + 2⟩

def m1 : Query.MatchPat :=
  { id := some (.var 1), home := none, ty := none, subject := none, object := none, withSubtypes := false, shape := none }

/-- `p(false, false).` and `e(X) :- p(B, X), [X].`: the filler of `p` reaches a Match untested. -/
def loose : List Clause :=
  [.mk callee [ff, ff] [], .mk entry [.var 1] [.call callee [.var 0, .var 1], .match_ m1]]

/-- The same with the test `B = true`. -/
def tested : List Clause :=
  [.mk callee [ff, ff] [], .mk entry [.var 1]
    [.call callee [.var 0, .var 1], .match_ m1, .call Eval.Builtin.eq [.var 0, tt]]]

theorem loose_unguarded : ¬ ∃ S, GuardedBy S loose := by
  rintro ⟨S, wf, has, keep⟩
  have mem : (.mk entry [.var 1] [.call callee [.var 0, .var 1], .match_ m1] : Clause) ∈ loose := by simp [loose]
  obtain ⟨σe, he⟩ := has _ mem
  obtain ⟨κ, _, _, on⟩ := keep _ mem σe he
  have untested : ∀ b, ¬ Tested [.call callee [.var 0, .var 1], .match_ m1] b := by
    intro b h; simp [Tested, flatPos, callee, Eval.Builtin.eq, tt] at h
  have real : κ 1 = .real := by
    have := on (.match_ m1) (by simp [Clause.body, flatPos]) 1 (by simp [slotsVars, slotVars, m1])
    rcases this with h | ⟨_, b, t, _⟩
    · exact h
    · exact absurd t (untested b)
  have call := on (.call callee [.var 0, .var 1]) (by simp [Clause.body, flatPos])
  simp only [GoalOk, CallG] at call
  rw [if_neg (by simp [callee])] at call
  obtain ⟨σ, hs, hl, args⟩ := call
  obtain ⟨κ', _, head, _⟩ := keep (.mk callee [ff, ff] []) (by simp [loose]) σ hs
  match σ, hl with
  | [a, b], _ =>
    have h1 := args (b, .var 1) (by simp)
    have h2 := head (b, ff) (by simp [Clause.args])
    cases b with
    | real => exact h2.1 rfl
    | flag l =>
      rcases h1 with h | h | ⟨x, h, k⟩
      · simp [tt] at h
      · simp [ff] at h
      · cases h; rw [real] at k; cases k
    | opt l =>
      have := wf _ _ hs l (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at this
      subst this
      rcases h1 (.var 0) (by simp) with ⟨h, _⟩ | ⟨x, h, ⟨y, e, k⟩ | ⟨t, _⟩⟩
      · simp [tt] at h
      · cases e; rw [real] at k; cases k
      · exact untested _ t

theorem tested_guarded : ∃ S, GuardedBy S tested := by
  refine ⟨fun p σ => (p = callee ∧ σ = [.flag 0, .opt 0]) ∨ (p = entry ∧ σ = [.real]), ?_, ?_, ?_⟩
  · rintro p σ (⟨_, rfl⟩ | ⟨_, rfl⟩) l hl <;> simp at hl ⊢; exact hl
  · intro c hc
    simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  · intro c hc σ hs
    simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases hs with ⟨_, rfl⟩ | ⟨h, _⟩
      · refine ⟨fun _ => .real, rfl, fun z hz => ?_, On.nil⟩
        simp only [Clause.args, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · intro t' ht'; simp at ht'; exact Or.inr (Or.inl ht')
      · exact absurd h (by decide)
    · rcases hs with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · have r : ∀ gs : List Goal, gs = (Clause.mk entry [.var 1] [.call callee [.var 0, .var 1], .match_ m1,
            .call Eval.Builtin.eq [.var 0, tt]]).body →
            RealIn (fun p σ => (p = callee ∧ σ = [Pos.flag 0, Pos.opt 0]) ∨ (p = entry ∧ σ = [Pos.real]))
              (fun x => if x = 0 then .flag else .opt) gs 1 := by
          rintro _ rfl
          exact Or.inr ⟨rfl, 0, by simp [Tested, Clause.body, flatPos],
            callee, [.flag 0, .opt 0], [.var 0, .var 1], 0, by simp [Clause.body, flatPos], Or.inl ⟨rfl, rfl⟩, by simp, by simp⟩
        refine ⟨fun x => if x = 0 then .flag else .opt, rfl, fun z hz => ?_, fun g hg => ?_⟩
        · simp only [Clause.args, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz
          subst hz; exact ⟨by simp [ff], r _ rfl⟩
        · simp only [Clause.body, flatPos, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · simp only [GoalOk, CallG]
            rw [if_neg (by simp [callee])]
            refine ⟨_, Or.inl ⟨rfl, rfl⟩, rfl, fun z hz => ?_⟩
            simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inr (Or.inr ⟨0, rfl, rfl⟩)
            · intro t' ht'
              simp at ht'; subst ht'
              exact Or.inr ⟨0, rfl, Or.inl ⟨1, rfl, rfl⟩⟩
          · intro x hx
            simp [slotsVars, slotVars, m1] at hx; subst hx; exact r _ rfl
          · simp only [GoalOk, CallG]
            rw [if_pos (by decide)]
            exact Or.inl ⟨0, true, trivial, rfl, rfl⟩

end Metastrudel.Frontend.Sparql.GuardTests
