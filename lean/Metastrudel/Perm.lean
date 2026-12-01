import Metastrudel.Wf

/-!
# Delta semantics: the order of a delta does not matter

`Op.key` is injective, so sorting by it gives one canonical list for every
permutation of a delta, and `commit` starts from that list.
-/
namespace Metastrudel

/-- Prefix-freeness of a key function. -/
def PF {α} (f : α → List Int) : Prop := ∀ a b r₁ r₂, f a ++ r₁ = f b ++ r₂ → a = b ∧ r₁ = r₂

theorem map_toNat_inj : ∀ (a b : List UInt8), a.map (fun x => (x.toNat : Int)) = b.map (fun x => (x.toNat : Int)) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx : x = y := UInt8.toNat_inj.1 (by omega)
    rw [hx, map_toNat_inj xs ys h.2]

theorem bytesK_pf : PF bytesK := by
  intro a b r₁ r₂ h
  simp only [bytesK, List.cons_append, List.cons.injEq, Int.natCast_inj] at h
  have hl : (a.map fun x => (x.toNat : Int)).length = (b.map fun x => (x.toNat : Int)).length := by simp [h.1]
  obtain ⟨h1, h2⟩ := List.append_inj h.2 hl
  exact ⟨map_toNat_inj a b h1, h2⟩

theorem valueK_pf : PF valueK := by
  intro a b r₁ r₂ h
  cases a <;> cases b <;> simp [valueK] at h
  all_goals first
    | (obtain ⟨h1, h2⟩ := bytesK_pf _ _ _ _ (by simpa using h); subst h1; exact ⟨rfl, h2⟩)
    | (constructor <;> grind)

theorem termK_pf : PF termK := by
  intro a b r₁ r₂ h
  cases a <;> cases b <;> simp [termK] at h
  · rename_i x y; obtain ⟨h1, rfl⟩ := h; exact ⟨by cases x; cases y; simp at h1; simp; omega, rfl⟩
  · obtain ⟨rfl, rfl⟩ := valueK_pf _ _ _ _ (by simpa using h); exact ⟨rfl, rfl⟩

theorem intervalK_pf : PF intervalK := by
  intro a b r₁ r₂ h
  obtain ⟨s, e⟩ := a; obtain ⟨s', e'⟩ := b
  cases e <;> cases e' <;> simp [intervalK] at h <;> grind

theorem validK_pf : PF validK := by
  intro a b r₁ r₂ h
  cases a <;> cases b <;> simp [validK] at h
  · exact ⟨rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := intervalK_pf _ _ _ _ (by simpa using h); exact ⟨rfl, rfl⟩

theorem linkK_inj (a b : Option (Id × Term)) (h : linkK a = linkK b) : a = b := by
  cases a with
  | none => cases b <;> simp_all [linkK]
  | some p =>
    cases b with
    | none => simp [linkK] at h
    | some q =>
      obtain ⟨s, o⟩ := p; obtain ⟨s', o'⟩ := q
      simp only [linkK, List.cons.injEq, Int.natCast_inj] at h
      obtain ⟨-, hs, ho⟩ := h
      obtain ⟨rfl, -⟩ := termK_pf o o' [] [] (by simpa using ho)
      cases s; cases s'; simp_all

theorem Op.key_injective (a b : Op) (h : a.key = b.key) : a = b := by
  cases a with
  | assert n =>
    cases b with
    | retract _ => simp [Op.key] at h
    | assert m =>
      obtain ⟨i, ho, t, l, v⟩ := n; obtain ⟨i', ho', t', l', v'⟩ := m
      simp only [Op.key, List.cons.injEq, Int.natCast_inj, true_and] at h
      obtain ⟨hi, hh, ht, hr⟩ := h
      obtain ⟨rfl, hl⟩ := validK_pf v v' _ _ hr
      have := linkK_inj l l' hl
      cases i; cases i'; cases ho; cases ho'; cases t; cases t'; simp_all
  | retract x =>
    cases b with
    | assert _ => simp [Op.key] at h
    | retract y => cases x; cases y; simp [Op.key] at h; simp; omega

theorem Op.le_trans : ∀ a b c : Op, Op.le a b = true → Op.le b c = true → Op.le a c = true := by
  intro a b c h1 h2; simp only [Op.le, decide_eq_true_eq] at *; exact List.le_trans h1 h2

theorem Op.le_total : ∀ a b : Op, (Op.le a b || Op.le b a) = true := by
  intro a b; simp only [Op.le, Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _

theorem Delta.normalize_perm {d d' : Delta} (h : d.Perm d') : d.normalize = d'.normalize := by
  unfold Delta.normalize
  congr 1
  apply List.Perm.eq_of_pairwise (le := fun a b => Op.le a b = true)
  · intro a b _ _ h1 h2
    simp only [Op.le, decide_eq_true_eq] at h1 h2
    exact Op.key_injective a b (List.le_antisymm h1 h2)
  · exact List.pairwise_mergeSort Op.le_trans Op.le_total d
  · exact List.pairwise_mergeSort Op.le_trans Op.le_total d'
  · exact (List.mergeSort_perm d Op.le).trans (h.trans (List.mergeSort_perm d' Op.le).symm)

theorem mkCand_perm (H g) {d d' : Delta} (t) (h : d.Perm d') : mkCand H g d t = mkCand H g d' t := by
  unfold mkCand; rw [Delta.normalize_perm h]

-- @tg: verifies:: [[openspec:kernel#Delta semantics]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^delta-set]] {level: proof}
/-- The outcome of a commit does not depend on the order of the delta. -/
theorem commit_perm (H : Bytes → Bytes) (g : Graph) {d d' : Delta} (clock : Timestamp) (h : d.Perm d') :
    commit H g d clock = commit H g d' clock := by
  unfold commit; simp only [mkCand_perm H g _ h]

end Metastrudel
