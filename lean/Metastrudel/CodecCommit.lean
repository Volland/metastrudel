import Metastrudel.Codec
import Metastrudel.Laws

/-!
# Encoded programs commit (task 3.6), stage 1: the candidate

`commit H g (asserts ns) t` judges the candidate `mkCand`. A delta of asserts has no retract,
so the cascade is empty, nothing is closed, and the post-delta graph is `g` and the
asserted Elements `N`. See the plan in `openspec/changes/add-query-codec/design.md`.
-/

namespace Metastrudel.Query
open Metastrudel

theorem mem_dedupAdj' {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: rest, x => by
    unfold dedupAdj
    by_cases h : a = b
    · subst h
      simp only [ite_true, mem_dedupAdj' (a :: rest), List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with h | h | h <;> simp [h]
    · simp only [h, ite_false, List.mem_cons]
      rw [mem_dedupAdj' (b :: rest)]
      simp only [List.mem_cons]

theorem mem_normalize {d : Delta} {x : Op} : x ∈ d.normalize ↔ x ∈ d := by
  unfold Delta.normalize
  rw [mem_dedupAdj', List.mem_mergeSort]

theorem cascade_nil (g : Graph) : cascade g [] = [] := by
  have h : ∀ (L : List Element) (n : Nat), cascadeF L n [] = [] := by
    intro L n
    cases n with
    | zero => rfl
    | succ n =>
      have : dedupIds (cascadeStep L []) = [] := by
        have : cascadeStep L [] = [] := by
          simp only [cascadeStep, List.contains_nil, Bool.not_false, Bool.true_and]
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro a _
          cases a.link with
          | none => simp
          | some p => obtain ⟨s, o⟩ := p; cases o <;> simp
        rw [this]; rfl
      simp [cascadeF, this]
  simp only [cascade, List.filter_nil]
  show sortIds (cascadeF _ _ []) = []
  rw [h]; rfl

theorem closeAt_nil (t : Timestamp) (e : Element) : closeAt [] t e = e := by
  simp [closeAt]

theorem mkCand_asserts (H : Bytes → Bytes) (g : Graph) (ns : List NewElement) (t : Timestamp) :
    (mkCand H g (asserts ns) t).R = [] ∧ (mkCand H g (asserts ns) t).C = [] ∧
    (mkCand H g (asserts ns) t).post = g ++ (mkCand H g (asserts ns) t).N := by
  have hR : ((asserts ns).normalize.filterMap fun | .retract i => some i | .assert _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 (mem_normalize.1 hx)
    rfl
  have hR' : (mkCand H g (asserts ns) t).R = [] := by simp only [mkCand]; exact hR
  have hC : (mkCand H g (asserts ns) t).C = [] := by
    have : (mkCand H g (asserts ns) t).C = cascade g (mkCand H g (asserts ns) t).R := rfl
    rw [this, hR', cascade_nil]
  refine ⟨hR', hC, ?_⟩
  have : (mkCand H g (asserts ns) t).post = g.map (closeAt (mkCand H g (asserts ns) t).C t) ++
      (mkCand H g (asserts ns) t).N := rfl
  rw [this, hC]
  have hid : closeAt [] t = id := funext (closeAt_nil t)
  rw [hid, List.map_id]
