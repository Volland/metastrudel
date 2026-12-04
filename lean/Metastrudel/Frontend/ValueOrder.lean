import Metastrudel.Kernel

/-!
# Laws of the kernel Value order

`Value.cmp` (`Kernel.lean`) orders Values by Primitive rank, then within the
Primitive. The front-ends use it for comparisons (`kleene_sound`, task 2.2)
and for the result order (`resultOrder_total`, task 2.3), which need that it
is antisymmetric (`cmp_swap`), transitive (`cmp_trans`) and, on Values within
the bounds of [[kernel-invariants#^malformed]], equal only on equal Values
(`cmp_eq`).
-/
namespace Metastrudel.Value

/-! ## Byte strings -/

theorem cmpBytes_swap : ∀ a b : List UInt8, (cmpBytes a b).swap = cmpBytes b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [cmpBytes]
    rw [← Nat.compare_swap x.toNat y.toNat]
    cases compare x.toNat y.toNat <;> simp [cmpBytes_swap xs ys]

theorem cmpBytes_eq : ∀ {a b : List UInt8}, cmpBytes a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpBytes] at h
  | _ :: _, [], h => by simp [cmpBytes] at h
  | x :: xs, y :: ys, h => by
    simp only [cmpBytes] at h
    cases hc : compare x.toNat y.toNat <;> rw [hc] at h <;> try simp at h
    rw [cmpBytes_eq h, UInt8.toNat_inj.mp (Nat.compare_eq_eq.mp hc)]

theorem cmpBytes_trans : ∀ {a b c : List UInt8}, cmpBytes a b = .lt → cmpBytes b c = .lt →
    cmpBytes a c = .lt
  | [], [], _, h, _ => by simp [cmpBytes] at h
  | [], _ :: _, [], _, h => by simp [cmpBytes] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [cmpBytes] at h
  | _ :: _, _ :: _, [], _, h => by simp [cmpBytes] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cmpBytes] at h1 h2 ⊢
    cases hxy : compare x.toNat y.toNat <;> rw [hxy] at h1 <;> try simp at h1
    · -- x < y
      have hxy' := Nat.compare_eq_lt.mp hxy
      cases hyz : compare y.toNat z.toNat <;> rw [hyz] at h2 <;> try simp at h2
      · rw [Nat.compare_eq_lt.mpr (Nat.lt_trans hxy' (Nat.compare_eq_lt.mp hyz))]
      · rw [Nat.compare_eq_eq.mp hyz] at hxy'
        rw [Nat.compare_eq_lt.mpr hxy']
    · -- x = y
      have hxy' := Nat.compare_eq_eq.mp hxy
      rw [hxy']
      cases hyz : compare y.toNat z.toNat <;> rw [hyz] at h2 <;> try simp at h2
      all_goals first | rfl | (simp only; exact cmpBytes_trans h1 h2) | exact cmpBytes_trans h1 h2

/-! ## Values -/

theorem rank_eq_prim {a b : Value} (h : a.prim.rank = b.prim.rank) : a.prim = b.prim :=
  Prim.rank_injective h

/-- Within one Primitive, `cmp` is `cmpSame`. -/
theorem cmp_of_prim_eq {a b : Value} (h : a.prim = b.prim) : cmp a b = cmpSame a b := by
  simp [cmp, h]

theorem cmpSame_swap (a b : Value) (h : a.prim = b.prim) : (cmpSame a b).swap = cmpSame b a := by
  cases a <;> cases b <;> simp [prim] at h <;>
    simp only [cmpSame, Nat.compare_swap, Int.compare_swap, cmpBytes_swap]

theorem cmp_swap (a b : Value) : (cmp a b).swap = cmp b a := by
  by_cases h : a.prim = b.prim
  · rw [cmp_of_prim_eq h, cmp_of_prim_eq h.symm, cmpSame_swap a b h]
  · have hr : a.prim.rank ≠ b.prim.rank := fun e => h (rank_eq_prim e)
    simp only [cmp]
    rw [← Nat.compare_swap a.prim.rank b.prim.rank]
    cases hc : compare a.prim.rank b.prim.rank
    · rfl
    · exact absurd (Nat.compare_eq_eq.mp hc) hr
    · rfl

theorem pow10_pos (s : Nat) : (0 : Int) < 10 ^ s := Int.pow_pos (by decide)

theorem dec_trans {m1 m2 m3 : Int} {s1 s2 s3 : Nat}
    (h1 : m1 * 10 ^ s2 < m2 * 10 ^ s1) (h2 : m2 * 10 ^ s3 < m3 * 10 ^ s2) :
    m1 * 10 ^ s3 < m3 * 10 ^ s1 := by
  have p1 := pow10_pos s1
  have p2 := pow10_pos s2
  have p3 := pow10_pos s3
  have a := Int.mul_lt_mul_of_pos_right h1 p3
  have b := Int.mul_lt_mul_of_pos_right h2 p1
  have e1 : m2 * 10 ^ s1 * 10 ^ s3 = m2 * 10 ^ s3 * 10 ^ s1 := Int.mul_right_comm _ _ _
  have e2 : m1 * 10 ^ s2 * 10 ^ s3 = m1 * 10 ^ s3 * 10 ^ s2 := Int.mul_right_comm _ _ _
  have e3 : m3 * 10 ^ s2 * 10 ^ s1 = m3 * 10 ^ s1 * 10 ^ s2 := Int.mul_right_comm _ _ _
  rw [e1] at a
  rw [e2] at a
  rw [e3] at b
  exact Int.lt_of_mul_lt_mul_right (Int.lt_trans a b) (Int.le_of_lt p2)

theorem cmpSame_trans {a b c : Value} (hab : a.prim = b.prim) (hbc : b.prim = c.prim)
    (h1 : cmpSame a b = .lt) (h2 : cmpSame b c = .lt) : cmpSame a c = .lt := by
  cases a <;> cases b <;> simp [prim] at hab <;> cases c <;> simp [prim] at hbc <;>
    simp only [cmpSame] at h1 h2 ⊢
  · exact Nat.compare_eq_lt.mpr (Nat.lt_trans (Nat.compare_eq_lt.mp h1) (Nat.compare_eq_lt.mp h2))
  · exact Int.compare_eq_lt.mpr (Int.lt_trans (Int.compare_eq_lt.mp h1) (Int.compare_eq_lt.mp h2))
  · exact Int.compare_eq_lt.mpr (dec_trans (Int.compare_eq_lt.mp h1) (Int.compare_eq_lt.mp h2))
  · exact cmpBytes_trans h1 h2
  · exact cmpBytes_trans h1 h2
  · exact Int.compare_eq_lt.mpr (Int.lt_trans (Int.compare_eq_lt.mp h1) (Int.compare_eq_lt.mp h2))
  · exact Int.compare_eq_lt.mpr (Int.lt_trans (Int.compare_eq_lt.mp h1) (Int.compare_eq_lt.mp h2))
  · exact cmpBytes_trans h1 h2

/-- `cmp a b = .lt`: a lower rank, or the same Primitive and lower within it. -/
theorem cmp_lt_iff {a b : Value} :
    cmp a b = .lt ↔ a.prim.rank < b.prim.rank ∨ (a.prim = b.prim ∧ cmpSame a b = .lt) := by
  simp only [cmp]
  cases hc : compare a.prim.rank b.prim.rank
  · simp [Nat.compare_eq_lt.mp hc]
  · have e := Nat.compare_eq_eq.mp hc
    have : ¬ a.prim.rank < b.prim.rank := by omega
    simp [rank_eq_prim e]
  · have : b.prim.rank < a.prim.rank := by
      have := Nat.compare_swap a.prim.rank b.prim.rank
      rw [hc] at this
      exact Nat.compare_eq_lt.mp this.symm
    have h1 : ¬ a.prim.rank < b.prim.rank := by omega
    have h2 : a.prim ≠ b.prim := fun e => by rw [e] at this; omega
    simp [h1, h2]

theorem cmp_trans {a b c : Value} (h1 : cmp a b = .lt) (h2 : cmp b c = .lt) : cmp a c = .lt := by
  rw [cmp_lt_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact .inl (Nat.lt_trans h1 h2)
  · exact .inl (by rw [← e2]; exact h1)
  · exact .inl (by rw [e1]; exact h2)
  · exact .inr ⟨e1.trans e2, cmpSame_trans e1 e2 h1 h2⟩

/-- Normalised Decs that compare equal are equal. -/
theorem dec_eq_of_ok {m1 m2 : Int} {s1 s2 : Nat} (o1 : decOk m1 s1 = true) (o2 : decOk m2 s2 = true)
    (h : m1 * 10 ^ s2 = m2 * 10 ^ s1) : m1 = m2 ∧ s1 = s2 := by
  -- With `s1 ≤ s2` and `s2 = s1 + k`: `m1 * 10^k = m2`, so `k = 0`.
  have key : ∀ {m1 m2 : Int} {s1 s2 : Nat}, decOk m2 s2 = true → s1 ≤ s2 →
      m1 * 10 ^ s2 = m2 * 10 ^ s1 → m1 = m2 ∧ s1 = s2 := by
    intro m1 m2 s1 s2 o2 hle h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hp := pow10_pos s1
    have h' : m1 * 10 ^ k * 10 ^ s1 = m2 * 10 ^ s1 := by
      rw [← h, Int.pow_add, Int.mul_comm (10 ^ s1) (10 ^ k), Int.mul_assoc]
    have hm : m1 * 10 ^ k = m2 := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp) h'
    cases k with
    | zero => simp at hm; exact ⟨hm, rfl⟩
    | succ k =>
      exfalso
      have hmod : m2 % 10 = 0 := by
        rw [← hm, Int.pow_succ, ← Int.mul_assoc]; exact Int.mul_emod_left _ _
      simp [decOk, hmod] at o2
  rcases Nat.le_total s1 s2 with hle | hle
  · exact key o2 hle h
  · have := key o1 hle h.symm
    exact ⟨this.1.symm, this.2.symm⟩

/-- On Values within the bounds of `malformed`, `cmp` is `.eq` only on equal Values. -/
theorem cmp_eq {a b : Value} (ha : a.inBounds = true) (hb : b.inBounds = true)
    (h : cmp a b = .eq) : a = b := by
  have hp : a.prim = b.prim := by
    by_cases e : a.prim = b.prim
    · exact e
    · have hr : a.prim.rank ≠ b.prim.rank := fun x => e (rank_eq_prim x)
      simp only [cmp] at h
      cases hc : compare a.prim.rank b.prim.rank <;> rw [hc] at h <;> try simp at h
      exact absurd (Nat.compare_eq_eq.mp hc) hr
  rw [cmp_of_prim_eq hp] at h
  cases a <;> cases b <;> simp [prim] at hp <;> simp only [cmpSame] at h
  · have := Nat.compare_eq_eq.mp h; cases ‹Bool› <;> cases ‹Bool› <;> simp_all
  · rw [Int.compare_eq_eq.mp h]
  · simp only [inBounds] at ha hb
    obtain ⟨e1, e2⟩ := dec_eq_of_ok ha hb (Int.compare_eq_eq.mp h)
    rw [e1, e2]
  · rw [cmpBytes_eq h]
  · rw [cmpBytes_eq h]
  · rw [Int.compare_eq_eq.mp h]
  · rw [Int.compare_eq_eq.mp h]
  · rw [cmpBytes_eq h]

theorem cmp_refl (a : Value) : cmp a a = .eq := by
  have := cmp_swap a a
  cases h : cmp a a <;> rw [h] at this <;> simp [Ordering.swap] at this ⊢

end Metastrudel.Value
