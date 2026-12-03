import Metastrudel.Graph

/-!
# Deterministic walks and their fuel

`chainAtom`, `homeReach` and `layerF` follow one successor at a time, with a
fuel bound by the size of the present set. A walk that stops does so at one
index only, and the points before it are distinct (a repeat would loop), so
fuel `|S| + 1` reaches the stop whenever any fuel does.
-/
namespace Metastrudel
namespace Walk

section Iter
variable {α : Type} (nxt : α → Option α)

/-- `it k a`: the `k`-th successor of `a`. -/
def it : Nat → α → Option α
  | 0, a => some a
  | k + 1, a => (nxt a).bind (it k)

theorem it_add : ∀ (a b : Nat) (x : α), it nxt (a + b) x = (it nxt a x).bind (it nxt b)
  | 0, b, x => by simp [it]
  | a + 1, b, x => by
    rw [Nat.add_right_comm, it, it]
    cases nxt x with
    | none => rfl
    | some y => simp only [Option.bind_some]; exact it_add a b y

theorem it_succ (k : Nat) (x : α) : it nxt (k + 1) x = (it nxt k x).bind nxt := by
  rw [it_add]; cases it nxt k x <;> simp [it]

/-- Before the stop, every point has a successor. -/
theorem it_lt_some {k : Nat} {x y : α} (h : it nxt k x = some y) :
    ∀ i < k, ∃ z, it nxt i x = some z ∧ (nxt z).isSome = true := by
  intro i hi
  have h2 : it nxt (i + 1 + (k - (i + 1))) x = some y := by
    rw [show i + 1 + (k - (i + 1)) = k by omega]; exact h
  rw [it_add, it_succ] at h2
  cases hz : it nxt i x with
  | none => simp [hz] at h2
  | some z =>
    refine ⟨z, rfl, ?_⟩
    cases hn : nxt z with
    | none => simp [hz, hn] at h2
    | some _ => rfl

/-- The stop index is unique: before it the walk continues, after it there is nothing. -/
theorem stop_unique {k k' : Nat} {x y y' : α} (h : it nxt k x = some y) (hy : nxt y = none)
    (h' : it nxt k' x = some y') (hy' : nxt y' = none) : k = k' := by
  rcases Nat.lt_trichotomy k k' with hl | he | hl
  · obtain ⟨z, hz, hs⟩ := it_lt_some nxt h' k hl
    rw [h] at hz; cases hz; simp [hy] at hs
  · exact he
  · obtain ⟨z, hz, hs⟩ := it_lt_some nxt h k' hl
    rw [h'] at hz; cases hz; simp [hy'] at hs

theorem pairwise_range {R : Nat → Nat → Prop} : ∀ k, (∀ i j, i < j → j < k → R i j) → (List.range k).Pairwise R
  | 0, _ => by simp
  | k + 1, h => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_range k fun i j hij hj => h i j hij (by omega), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; subst hb
    exact h a b ha (by omega)

/-- A walk that stops at `k`, through points of `D` before the stop, has `k ≤ |D|`. -/
theorem stop_le (D : List α) {k : Nat} {x y : α} (h : it nxt k x = some y) (hy : nxt y = none)
    (hD : ∀ i z, i < k → it nxt i x = some z → z ∈ D) : k ≤ D.length := by
  refine Classical.byContradiction fun hk => ?_
  have hdup : ∃ i j, i < j ∧ j < k ∧ it nxt i x = it nxt j x := by
    refine Classical.byContradiction fun hn => ?_
    have hnd : ((List.range k).map (it nxt · x)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact pairwise_range k fun i j hij hj he => hn ⟨i, j, hij, hj, he⟩
    have hsub : (List.range k).map (it nxt · x) ⊆ D.map some := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      rw [List.mem_range] at hi
      obtain ⟨z, hz, -⟩ := it_lt_some nxt h i hi
      rw [hz]; exact List.mem_map.2 ⟨z, hD i z hi hz, rfl⟩
    have := hnd.length_le_of_subset hsub
    simp at this; omega
  obtain ⟨i, j, hij, hjk, he⟩ := hdup
  have h1 : it nxt (j + (k - j)) x = some y := by rw [show j + (k - j) = k by omega]; exact h
  rw [it_add, ← he, ← it_add] at h1
  have := stop_unique nxt h hy h1 hy
  omega

end Iter

/-! ## `chainAtom` -/

/-- One step of `chainAtom`: from a present link to its subject. -/
def chainNxt (S : List Element) (x : Id) : Option Id :=
  match PS.find S x with
  | some e => e.subject?
  | none => none

theorem chainAtom_eval (S : List Element) : ∀ k x y, it (chainNxt S) k x = some y → chainNxt S y = none →
    ∀ n, k < n → Rules.chainAtom S n x = (match PS.find S y with | some e => e.isAtom | none => false)
  | 0, x, y, h, hy, n + 1, _ => by
    simp only [it, Option.some.injEq] at h; subst h
    simp only [Rules.chainAtom]
    unfold chainNxt at hy
    cases hf : PS.find S x with
    | none => rfl
    | some e =>
      rw [hf] at hy
      cases hl : e.link with
      | none => simp [Element.isAtom, hl]
      | some p => simp [Element.subject?, hl] at hy
  | k + 1, x, y, h, hy, n + 1, hk => by
    simp only [it] at h
    unfold chainNxt at h
    cases hf : PS.find S x with
    | none => simp [hf] at h
    | some e =>
      rw [hf] at h
      cases hl : e.link with
      | none => simp [Element.subject?, hl] at h
      | some p =>
        obtain ⟨s, o⟩ := p
        simp only [Element.subject?, hl, Option.map_some, Option.bind_some] at h
        simp only [Rules.chainAtom, hf, hl]
        exact chainAtom_eval S k s y h hy n (by omega)

theorem chainAtom_stops (S : List Element) : ∀ n x, Rules.chainAtom S n x = true →
    ∃ k < n, ∃ y, it (chainNxt S) k x = some y ∧ chainNxt S y = none
  | 0, x, h => by simp [Rules.chainAtom] at h
  | n + 1, x, h => by
    simp only [Rules.chainAtom] at h
    cases hf : PS.find S x with
    | none => simp [hf] at h
    | some e =>
      rw [hf] at h
      cases hl : e.link with
      | none => exact ⟨0, by omega, x, rfl, by simp [chainNxt, hf, Element.subject?, hl]⟩
      | some p =>
        obtain ⟨s, o⟩ := p
        simp only [hl] at h
        obtain ⟨k, hk, y, h1, h2⟩ := chainAtom_stops S n s h
        refine ⟨k + 1, by omega, y, ?_, h2⟩
        simp [it, chainNxt, hf, Element.subject?, hl, h1]

/-- Fuel `|S| + 1` suffices for `chainAtom`. -/
theorem chainAtom_fuel {S : List Element} {n : Nat} {x : Id} (h : Rules.chainAtom S n x = true) :
    Rules.chainAtom S (S.length + 1) x = true := by
  obtain ⟨k, hk, y, h1, h2⟩ := chainAtom_stops S n x h
  have hle : k ≤ (S.map (·.id)).length := stop_le (chainNxt S) _ h1 h2 (by
    intro i z hi hz
    obtain ⟨z', hz', hs⟩ := it_lt_some (chainNxt S) h1 i hi
    rw [hz] at hz'; cases hz'
    unfold chainNxt at hs
    cases hf : PS.find S z with
    | none => simp [hf] at hs
    | some e => exact List.mem_map.2 ⟨e, List.mem_of_find?_eq_some hf, by
        have := List.find?_some hf; simpa using this⟩)
  simp only [List.length_map] at hle
  rw [chainAtom_eval S k x y h1 h2 _ (by omega), ← chainAtom_eval S k x y h1 h2 n hk]
  exact h

/-! ## `homeReach` -/

def homeNxt (S : List Element) (x : Id) : Option Id :=
  if x == P.Root then none else (PS.find S x).map (·.home)

theorem homeReach_eval (S : List Element) : ∀ k x y, it (homeNxt S) k x = some y → homeNxt S y = none →
    ∀ n, k < n → homeReach S n x = (y == P.Root)
  | 0, x, y, h, hy, n + 1, _ => by
    simp only [it, Option.some.injEq] at h; subst h
    simp only [homeReach]
    unfold homeNxt at hy
    by_cases hr : (x == P.Root) = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ite_false] at hy ⊢
      cases hf : PS.find S x with
      | none => simp
      | some e => simp [hf] at hy
  | k + 1, x, y, h, hy, n + 1, hk => by
    simp only [it] at h
    unfold homeNxt at h
    by_cases hr : (x == P.Root) = true
    · simp [hr] at h
    · simp only [hr, Bool.false_eq_true, ite_false] at h
      cases hf : PS.find S x with
      | none => simp [hf] at h
      | some e =>
        simp only [hf, Option.map_some, Option.bind_some] at h
        simp only [homeReach, hr, Bool.false_eq_true, ite_false, hf]
        exact homeReach_eval S k e.home y h hy n (by omega)

theorem homeReach_stops (S : List Element) : ∀ n x, homeReach S n x = true →
    ∃ k < n, ∃ y, it (homeNxt S) k x = some y ∧ homeNxt S y = none
  | 0, x, h => by simp [homeReach] at h
  | n + 1, x, h => by
    by_cases hr : (x == P.Root) = true
    · exact ⟨0, by omega, x, rfl, by simp [homeNxt, hr]⟩
    · simp only [homeReach, hr, Bool.false_eq_true, ite_false] at h
      cases hf : PS.find S x with
      | none => simp [hf] at h
      | some e =>
        rw [hf] at h
        obtain ⟨k, hk, y, h1, h2⟩ := homeReach_stops S n e.home h
        exact ⟨k + 1, by omega, y, by simp [it, homeNxt, hr, hf, h1], h2⟩

/-- Fuel `|S| + 1` suffices for `homeReach`. -/
theorem homeReach_fuel {S : List Element} {n : Nat} {x : Id} (h : homeReach S n x = true) :
    homeReach S (S.length + 1) x = true := by
  obtain ⟨k, hk, y, h1, h2⟩ := homeReach_stops S n x h
  have hle : k ≤ (S.map (·.id)).length := stop_le (homeNxt S) _ h1 h2 (by
    intro i z hi hz
    obtain ⟨z', hz', hs⟩ := it_lt_some (homeNxt S) h1 i hi
    rw [hz] at hz'; cases hz'
    unfold homeNxt at hs
    by_cases hr : (z == P.Root) = true
    · simp [hr] at hs
    · simp only [hr, Bool.false_eq_true, ite_false] at hs
      cases hf : PS.find S z with
      | none => simp [hf] at hs
      | some e => exact List.mem_map.2 ⟨e, List.mem_of_find?_eq_some hf, by
          have := List.find?_some hf; simpa using this⟩)
  simp only [List.length_map] at hle
  rw [homeReach_eval S k x y h1 h2 _ (by omega), ← homeReach_eval S k x y h1 h2 n hk]
  exact h

/-! ## `layerF` -/

def layerNxt (S : List Element) (e : Element) : Option Element :=
  if isPreludeId e.id then none
  else match e.link with
    | some (s, _) => PS.find S s
    | none => if schemaTypes.contains e.type then none else if dataTypes.contains e.type then none
      else PS.find S e.type

theorem layerF_eval (S : List Element) : ∀ k e y, it (layerNxt S) k e = some y → layerNxt S y = none →
    ∀ n m, k < n → k < m → layerF S n e = layerF S m e
  | 0, e, y, h, hy, n + 1, m + 1, _, _ => by
    simp only [it, Option.some.injEq] at h; subst h
    unfold layerNxt at hy
    simp only [layerF]
    split
    · rfl
    · rename_i hp
      simp only [hp, Bool.false_eq_true, ite_false] at hy
      split
      · rename_i s o hl
        rw [hl] at hy; simp only at hy; simp [hy]
      · rename_i hl
        rw [hl] at hy; simp only at hy
        split
        · rfl
        · split
          · rfl
          · rename_i h1 h2
            simp only [h1, h2, Bool.false_eq_true, ite_false] at hy
            simp only [hy]
  | k + 1, e, y, h, hy, n + 1, m + 1, hn, hm => by
    simp only [it] at h
    unfold layerNxt at h
    simp only [layerF]
    split
    · rfl
    · rename_i hp
      simp only [hp, Bool.false_eq_true, ite_false] at h
      split
      · rename_i s o hl
        rw [hl] at h; simp only at h
        cases hf : PS.find S s with
        | none => rfl
        | some se =>
          rw [hf] at h; simp only [Option.bind_some] at h
          exact layerF_eval S k se y h hy n m (by omega) (by omega)
      · rename_i hl
        rw [hl] at h; simp only at h
        split
        · rfl
        · split
          · rfl
          · rename_i h1 h2
            simp only [h1, h2, Bool.false_eq_true, ite_false] at h
            cases hf : PS.find S e.type with
            | none => rfl
            | some te =>
              rw [hf] at h; simp only [Option.bind_some] at h
              simp only
              rw [layerF_eval S k te y h hy n m (by omega) (by omega)]

theorem layerF_stops (S : List Element) : ∀ n e l, layerF S n e = some l →
    ∃ k < n, ∃ y, it (layerNxt S) k e = some y ∧ layerNxt S y = none
  | 0, e, l, h => by simp [layerF] at h
  | n + 1, e, l, h => by
    simp only [layerF] at h
    by_cases hp : isPreludeId e.id = true
    · exact ⟨0, by omega, e, rfl, by simp [layerNxt, hp]⟩
    · simp only [hp, Bool.false_eq_true, ite_false] at h
      cases hl : e.link with
      | some p =>
        obtain ⟨s, o⟩ := p
        rw [hl] at h; simp only at h
        cases hf : PS.find S s with
        | none => rw [hf] at h; cases h
        | some se =>
          rw [hf] at h; simp only at h
          obtain ⟨k, hk, y, h1, h2⟩ := layerF_stops S n se l h
          exact ⟨k + 1, by omega, y, by simp [it, layerNxt, hp, hl, hf, h1], h2⟩
      | none =>
        rw [hl] at h; simp only at h
        by_cases h1 : schemaTypes.contains e.type = true
        · exact ⟨0, by omega, e, rfl, by simp only [layerNxt, hp, hl, h1, Bool.false_eq_true, ite_false, ite_true]⟩
        · by_cases h2 : dataTypes.contains e.type = true
          · exact ⟨0, by omega, e, rfl, by simp only [layerNxt, hp, hl, h1, h2, Bool.false_eq_true, ite_false, ite_true]⟩
          · simp only [h1, h2, Bool.false_eq_true, ite_false] at h
            cases hf : PS.find S e.type with
            | none => rw [hf] at h; cases h
            | some te =>
              rw [hf] at h; simp only at h
              split at h
              · rename_i hs
                have : layerF S n te = some .schema := by simpa using hs
                obtain ⟨k, hk, y, h3, h4⟩ := layerF_stops S n te _ this
                exact ⟨k + 1, by omega, y, by simp only [it, layerNxt, hp, hl, h1, h2, hf, h3, Bool.false_eq_true, ite_false, Option.bind_some], h4⟩
              · cases h

/-- Fuel `|S| + 1` suffices for `layerF` from a present element. -/
theorem layerF_fuel {S : List Element} {n : Nat} {e : Element} {l : Layer} (he : e ∈ S)
    (h : layerF S n e = some l) : layerF S (S.length + 1) e = some l := by
  obtain ⟨k, hk, y, h1, h2⟩ := layerF_stops S n e l h
  have hmem : ∀ i z, it (layerNxt S) i e = some z → z ∈ S := by
    intro i
    induction i with
    | zero => intro z hz; simp only [it, Option.some.injEq] at hz; subst hz; exact he
    | succ i ih =>
      intro z hz
      rw [it_succ] at hz
      cases hw : it (layerNxt S) i e with
      | none => simp [hw] at hz
      | some w =>
        simp only [hw, Option.bind_some] at hz
        unfold layerNxt at hz
        split at hz
        · cases hz
        · split at hz
          · exact List.mem_of_find?_eq_some hz
          · split at hz
            · cases hz
            · split at hz
              · cases hz
              · exact List.mem_of_find?_eq_some hz
  have hle : k ≤ S.length := stop_le (layerNxt S) S h1 h2 (fun i z _ hz => hmem i z hz)
  rw [layerF_eval S k e y h1 h2 _ n (by omega) hk]
  exact h

end Walk
end Metastrudel
