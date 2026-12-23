import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Sparql.RenameRun

/-!
# Renaming a Cypher variable renames its keys

`add-query-frontends-proofs` 2.1. The translator knows variables, anonymous elements and property
values by keys. `KeyMap r ρ` says that `ρ` is what the renaming `r` of variables does to the keys;
`keyMap_exists` gives such a `ρ` for every injective `r`, because the three kinds of key never meet.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend.Sparql

/-! ## The kinds of key -/

theorem varKey_toList (s : String) : (varKey s).toList = if reservedName s.toList then '\x02' :: s.toList else s.toList := by
  unfold varKey; split <;> simp

theorem varKey_inj {s t : String} (h : varKey s = varKey t) : s = t := by
  have h := congrArg String.toList h
  rw [varKey_toList, varKey_toList] at h
  apply String.toList_inj.mp
  split at h <;> split at h
  · simpa using h
  · rename_i _ ht; exact absurd (by rw [← h]; rfl) ht
  · rename_i hs _; exact absurd (by rw [h]; rfl) hs
  · exact h

theorem varKey_head (s : String) : ∀ l, (varKey s).toList ≠ '\x01' :: l := by
  intro l h
  rw [varKey_toList] at h
  split at h
  · simp at h
  · rename_i hs; rw [h] at hs; exact hs rfl

theorem varKey_blank (s : String) : isBlank (varKey s) = false := by
  unfold isBlank
  rw [varKey_toList]
  split
  · rename_i l h
    split at h
    · simp at h
    · rename_i hs; rw [h] at hs; exact absurd rfl hs
  · rfl

theorem propKey_toList (v k : String) : (propKey v k).toList = List.replicate (v.length + 1) '\x01' ++ '\x02' :: (v.toList ++ k.toList) := by
  unfold propKey; rw [String.toList_ofList]

theorem run_inj {a b : Char} (hab : a ≠ b) : ∀ (n m : Nat) (l l' : List Char),
    List.replicate n a ++ b :: l = List.replicate m a ++ b :: l' → n = m ∧ l = l'
  | 0, 0, l, l', h => ⟨rfl, by simpa using h⟩
  | 0, m + 1, l, l', h => by simp [List.replicate_succ] at h; exact absurd h.1.symm hab
  | n + 1, 0, l, l', h => by simp [List.replicate_succ] at h; exact absurd h.1 hab
  | n + 1, m + 1, l, l', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := run_inj hab n m l l' h
    exact ⟨by rw [h1], h2⟩

theorem propKey_inj {v k v' k' : String} (h : propKey v k = propKey v' k') : v = v' ∧ k = k' := by
  have h := congrArg String.toList h
  rw [propKey_toList, propKey_toList] at h
  obtain ⟨h1, h2⟩ := run_inj (by decide) _ _ _ _ h
  have hl : v.toList.length = v'.toList.length := by rw [String.length_toList, String.length_toList]; omega
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨String.toList_inj.mp h3, String.toList_inj.mp h4⟩

theorem propKey_head (v k : String) : ∃ l, (propKey v k).toList = '\x01' :: l := by
  rw [propKey_toList, List.replicate_succ]; exact ⟨_, rfl⟩

theorem propKey_ne_varKey (v k s : String) : propKey v k ≠ varKey s := fun h => by
  obtain ⟨l, e⟩ := propKey_head v k
  rw [h] at e; exact varKey_head s l e

theorem blank_toList {s : String} (h : isBlank s = true) : ∃ l, s.toList = '_' :: ':' :: l := by
  unfold isBlank at h
  split at h
  · rename_i l e; exact ⟨l, e⟩
  · simp at h

theorem anonName_blank (sp : Span) : isBlank (anonName sp) = true := by
  unfold isBlank anonName
  simp [toString]

/-! ## The map -/

/-- `ρ` is the renaming `r` of the variables, on keys. -/
structure KeyMap (r ρ : String → String) : Prop where
  ok : RenOk ρ
  var : ∀ v, ρ (varKey v) = varKey (r v)
  prop : ∀ v k, ρ (propKey (varKey v) k) = propKey (varKey (r v)) k
  anon : ∀ sp, ρ (anonName sp) = anonName sp
  isProp : ∀ s, isPropKey (ρ s) = isPropKey s
  lit : ρ "\x01" = "\x01"

open Classical in
/-- A variable's key goes to the key of its new name, and every other key stays. -/
noncomputable def baseMap (r : String → String) (s : String) : String :=
  if h : ∃ v, s = varKey v then varKey (r h.choose) else s

open Classical in
noncomputable def keyMap (r : String → String) (s : String) : String :=
  if h : ∃ p : String × String, s = propKey p.1 p.2 then propKey (baseMap r h.choose.1) h.choose.2 else baseMap r s

theorem baseMap_var (r : String → String) (v : String) : baseMap r (varKey v) = varKey (r v) := by
  have h : ∃ w, varKey v = varKey w := ⟨v, rfl⟩
  unfold baseMap
  rw [dif_pos h, ← varKey_inj h.choose_spec]

theorem baseMap_other (r : String → String) {s : String} (h : ¬ ∃ v, s = varKey v) : baseMap r s = s := by
  unfold baseMap; rw [dif_neg h]

theorem baseMap_inj {r : String → String} (hr : ∀ a b, r a = r b → a = b) {a b : String} (h : baseMap r a = baseMap r b) : a = b := by
  by_cases ha : ∃ v, a = varKey v
  · obtain ⟨v, rfl⟩ := ha
    by_cases hb : ∃ v, b = varKey v
    · obtain ⟨w, rfl⟩ := hb
      rw [baseMap_var, baseMap_var] at h
      rw [hr _ _ (varKey_inj h)]
    · rw [baseMap_var, baseMap_other r hb] at h; exact absurd ⟨_, h.symm⟩ hb
  · by_cases hb : ∃ v, b = varKey v
    · obtain ⟨w, rfl⟩ := hb
      rw [baseMap_var, baseMap_other r ha] at h; exact absurd ⟨_, h⟩ ha
    · rwa [baseMap_other r ha, baseMap_other r hb] at h

theorem keyMap_prop (r : String → String) (v k : String) : keyMap r (propKey v k) = propKey (baseMap r v) k := by
  have h : ∃ p : String × String, propKey v k = propKey p.1 p.2 := ⟨(v, k), rfl⟩
  unfold keyMap
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := propKey_inj h.choose_spec
  rw [← h1, ← h2]

theorem keyMap_other (r : String → String) {s : String} (h : ¬ ∃ p : String × String, s = propKey p.1 p.2) :
    keyMap r s = baseMap r s := by unfold keyMap; rw [dif_neg h]

theorem baseMap_not_prop (r : String → String) {s : String} (h : ¬ ∃ p : String × String, s = propKey p.1 p.2) :
    ¬ ∃ p : String × String, baseMap r s = propKey p.1 p.2 := by
  rintro ⟨p, e⟩
  by_cases hv : ∃ v, s = varKey v
  · obtain ⟨v, rfl⟩ := hv; rw [baseMap_var] at e; exact propKey_ne_varKey _ _ _ e.symm
  · rw [baseMap_other r hv] at e; exact h ⟨p, e⟩

theorem keyMap_inj {r : String → String} (hr : ∀ a b, r a = r b → a = b) (a b : String) (h : keyMap r a = keyMap r b) : a = b := by
  by_cases ha : ∃ p : String × String, a = propKey p.1 p.2
  · obtain ⟨p, rfl⟩ := ha
    by_cases hb : ∃ p : String × String, b = propKey p.1 p.2
    · obtain ⟨q, rfl⟩ := hb
      rw [keyMap_prop, keyMap_prop] at h
      obtain ⟨h1, h2⟩ := propKey_inj h
      rw [baseMap_inj hr h1, h2]
    · rw [keyMap_prop, keyMap_other r hb] at h
      exact absurd ⟨(_, _), h.symm⟩ (baseMap_not_prop r hb)
  · by_cases hb : ∃ p : String × String, b = propKey p.1 p.2
    · obtain ⟨q, rfl⟩ := hb
      rw [keyMap_prop, keyMap_other r ha] at h
      exact absurd ⟨(_, _), h⟩ (baseMap_not_prop r ha)
    · rw [keyMap_other r ha, keyMap_other r hb] at h; exact baseMap_inj hr h

theorem not_prop_of_head {s : String} (h : ∀ l, s.toList ≠ '\x01' :: l) : ¬ ∃ p : String × String, s = propKey p.1 p.2 := by
  rintro ⟨p, rfl⟩
  obtain ⟨l, e⟩ := propKey_head p.1 p.2; exact h l e

theorem keyMap_blank (r : String → String) {s : String} (h : isBlank s = true) : keyMap r s = s := by
  obtain ⟨l, e⟩ := blank_toList h
  rw [keyMap_other r (not_prop_of_head (by rw [e]; simp)), baseMap_other]
  rintro ⟨v, rfl⟩; rw [varKey_blank] at h; cases h

theorem prop_not_blank (v k : String) : isBlank (propKey v k) = false := by
  cases h : isBlank (propKey v k) with
  | false => rfl
  | true =>
    obtain ⟨l, e⟩ := blank_toList h
    obtain ⟨l', e'⟩ := propKey_head v k
    rw [e] at e'; simp at e'

theorem isPropKey_iff (s : String) : isPropKey s = true ↔ ∃ l, s.toList = '\x01' :: l := by
  unfold isPropKey
  cases s.toList with
  | nil => simp
  | cons c l => simp

theorem isPropKey_var (v : String) : isPropKey (varKey v) = false := by
  cases h : isPropKey (varKey v) with
  | false => rfl
  | true => obtain ⟨l, e⟩ := (isPropKey_iff _).mp h; exact absurd e (varKey_head v l)

/-- Every injective renaming of the variables has a map of the keys. -/
theorem keyMap_exists {r : String → String} (hr : ∀ a b, r a = r b → a = b) : KeyMap r (keyMap r) where
  ok := by
    refine ⟨keyMap_inj hr, fun s => ?_⟩
    by_cases hp : ∃ p : String × String, s = propKey p.1 p.2
    · obtain ⟨p, rfl⟩ := hp; rw [keyMap_prop, prop_not_blank, prop_not_blank]
    · rw [keyMap_other r hp]
      by_cases hv : ∃ v, s = varKey v
      · obtain ⟨v, rfl⟩ := hv; rw [baseMap_var, varKey_blank, varKey_blank]
      · rw [baseMap_other r hv]
  var v := by rw [keyMap_other r (not_prop_of_head (varKey_head v)), baseMap_var]
  prop v k := by rw [keyMap_prop, baseMap_var]
  anon sp := keyMap_blank r (anonName_blank sp)
  isProp s := by
    by_cases hp : ∃ p : String × String, s = propKey p.1 p.2
    · obtain ⟨p, rfl⟩ := hp
      rw [keyMap_prop, (isPropKey_iff _).mpr (propKey_head _ _), (isPropKey_iff _).mpr (propKey_head _ _)]
    · rw [keyMap_other r hp]
      by_cases hv : ∃ v, s = varKey v
      · obtain ⟨v, rfl⟩ := hv; rw [baseMap_var, isPropKey_var, isPropKey_var]
      · rw [baseMap_other r hv]
  lit := by
    rw [keyMap_other, baseMap_other]
    · rintro ⟨v, e⟩; exact varKey_head v [] (by rw [← e]; rfl)
    · rintro ⟨p, e⟩
      have := congrArg (fun s : String => s.toList.length) e
      simp only [propKey_toList] at this
      simp at this
      omega

end Metastrudel.Frontend.Cypher
