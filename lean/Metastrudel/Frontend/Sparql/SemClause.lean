import Metastrudel.Frontend.Sparql.SemJoin

/-!
# The clauses of a branch give the rows of its solutions

Task 4.1 (add-query-frontends-proofs), part B. A branch of a union makes one clause, or, when it
may leave a variable of the left side unbound, a clause per way its variables are bound
(`GuardWays.lean`). Together these clauses give the rows of the joined solutions.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

section
variable {V : List Element} {D : Den} {F : List PDef} {s : Scope} {w : W} {fe feR : FEnv}

/-! ## Heads -/

theorem head_row {ρ : Nat → Term} {m : Sol} : ∀ {L : UL},
    (∀ e ∈ L, e.2.2 = none → ρ e.2.1 = hold m e.1) →
    (∀ e ∈ L, ∀ b, e.2.2 = some b → match List.lookup e.1 feR with
      | none => at_ m e.1 = none
      | some f => ρ e.2.1 = hold m e.1 ∧ tval ρ f = mark m e.1) →
    ((L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (ulEnv L) m
  | [], _, _ => rfl
  | (v, x, o) :: L, h1, h2 => by
    have ih := head_row (L := L) (fun e he => h1 e (List.mem_cons_of_mem _ he)) fun e he => h2 e (List.mem_cons_of_mem _ he)
    unfold rowOf ulEnv at ih ⊢
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append, List.map_append, ih]
    congr 1
    cases o with
    | none => simpa [hdZ, cell, flagT, tt, tval] using h1 _ (List.mem_cons_self ..) rfl
    | some b =>
      have h := h2 _ (List.mem_cons_self ..) b rfl
      dsimp only at h
      cases l : List.lookup v feR with
      | none => rw [l] at h; simp [hdZ, l, cell, flagT, ff, tval, mark, hold, h, filler]
      | some f =>
        rw [l] at h; dsimp only at h
        have e : (if f == tt then tt else f) = f := by
          by_cases k : f = tt
          · subst k; simp
          · simp [k]
        simp only [hdZ, l, e, cell, flagT, List.map_cons, List.map_nil, ← h.1, ← h.2]; rfl

/-- The whole head: the columns of the left side `fe`, then those of the union. -/
theorem full_row {ρ : Nat → Term} {μ m : Sol} {L : UL} (hf : FeOk w fe) (r : Rep w fe ρ μ) (hm : ∀ v, fe.has v = true → at_ m v = at_ μ v)
    (h : ((L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (ulEnv L) m) :
    ((pairs w.s fe).map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (fe ++ ulEnv L) m := by
  rw [List.map_append, h, rep_row hf r, ← rowOf_congr hm]
  simp only [rowOf, List.flatMap_append]

/-- What a clause must know of the branch for its head. -/
theorem branch_row {ρ : Nat → Term} {m : Sol} {N : Nat} {fe0 : FEnv} {flagged : List String} {L : UL} (hL : ULOk w N fe0 flagged L)
    (unf : ∀ e ∈ L, e.2.2 = none → feR.has e.1 = true)
    (h : ∀ v ∈ L.map (·.1), (∀ f, List.lookup v feR = some f → ∀ x, Named w v x → ρ x = hold m v ∧ tval ρ f = mark m v) ∧ (feR.has v = false → at_ m v = none)) :
    ((L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (ulEnv L) m := by
  refine head_row (fun e he ho => ?_) fun e he b _ => ?_
  · obtain ⟨f, l⟩ := has_iff.mp (unf e he ho)
    exact ((h e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)).1 f l _ (hL.name e he)).1
  · have h := h e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
    cases l : List.lookup e.1 feR with
    | none => exact h.2 (has_false.mpr l)
    | some f => exact h.1 f l _ (hL.name e he)

/-! ## The ways -/

theorem way_sem {ps : List (String × Nat × QTerm)} : ∀ {y : Way}, y ∈ presence ps → (ps.map (·.1)).Nodup → (∀ p ∈ ps, Arg p.2.2) →
    ∀ ρ, GSatL V D s ρ y.2 ↔ ∀ p ∈ ps, tval ρ p.2.2 = .val (.bool (List.lookup p.1 y.1).isNone) := by
  induction ps with
  | nil => intro y h _ _ ρ; simp only [presence, List.mem_singleton] at h; subst h; simp [GSatL]
  | cons q ps ih =>
    obtain ⟨v, x', f⟩ := q
    intro y h nd ha ρ
    simp only [presence, List.mem_flatMap] at h
    obtain ⟨⟨sub, gs⟩, hy, h⟩ := h
    simp only [List.map_cons, List.nodup_cons] at nd
    have ih := ih hy nd.2 (fun p hp => ha p (List.mem_cons_of_mem _ hp)) ρ
    have hv : List.lookup v sub = none := by
      cases e : List.lookup v sub with
      | none => rfl
      | some x => obtain ⟨f, hm⟩ := (presence_way ps _ hy).sub v x e; exact absurd (List.mem_map.mpr ⟨_, hm, rfl⟩) nd.1
    have hf : Arg f := ha (v, x', f) (List.mem_cons_self ..)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    dsimp only at ih
    rcases h with rfl | rfl
    · simp only [GSatL, List.forall_mem_cons, hv, Option.isNone_none]
      rw [show (tt : QTerm) = .val (.bool true) from rfl, eqFlag_sat hf, ih]
    · simp only [GSatL, List.forall_mem_cons, List.lookup_cons_self, Option.isNone_some]
      rw [show (ff : QTerm) = .val (.bool false) from rfl, eqFlag_sat hf, ih]
      refine and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun hp => ?_
      have : p.1 ≠ v := fun e => nd.1 (List.mem_map.mpr ⟨p, hp, e⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr this]

/-- There is a way for every choice of bound variables. -/
theorem way_all (P : String → Bool) : ∀ ps : List (String × Nat × QTerm), (ps.map (·.1)).Nodup →
    ∃ y ∈ presence ps, ∀ p ∈ ps, (List.lookup p.1 y.1).isNone = P p.1
  | [], _ => ⟨([], []), by simp [presence], by simp⟩
  | (v, x', f) :: ps, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨⟨sub, gs⟩, hy, h⟩ := way_all P ps nd.2
    have hv : List.lookup v sub = none := by
      cases e : List.lookup v sub with
      | none => rfl
      | some x => obtain ⟨f, hm⟩ := (presence_way ps _ hy).sub v x e; exact absurd (List.mem_map.mpr ⟨_, hm, rfl⟩) nd.1
    cases hp : P v with
    | true =>
      refine ⟨_, List.mem_flatMap.mpr ⟨_, hy, List.mem_cons_self ..⟩, ?_⟩
      simp only [List.forall_mem_cons, hv, hp, Option.isNone_none, true_and]
      exact h
    | false =>
      refine ⟨_, List.mem_flatMap.mpr ⟨_, hy, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
      simp only [List.forall_mem_cons, List.lookup_cons_self, hp, Option.isNone_some, true_and]
      intro p hm
      have : p.1 ≠ v := fun e => nd.1 (List.mem_map.mpr ⟨p, hm, e⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr this]; exact h p hm

/-- The row of a Call whose unbound variables have places of their own. -/
theorem sub_row {sub : List (String × Nat)} {ρ : Nat → Term} {ν : Sol} : ∀ {fe : FEnv}, (∀ p ∈ fe, p.2 = tt ∨ ∃ b, p.2 = .var b) →
    (((subPairs w.s sub fe).map (·.2)).map (tval ρ) = rowOf fe ν ↔
      ∀ p ∈ fe, ρ ((List.lookup p.1 sub).getD (valOf w.s p.1)) = hold ν p.1 ∧ (p.2 ≠ tt → tval ρ p.2 = mark ν p.1))
  | [], _ => by simp [subPairs, rowOf]
  | (v, f) :: fe, h => by
    have ih := sub_row (sub := sub) (ρ := ρ) (ν := ν) (fe := fe) fun p hp => h p (List.mem_cons_of_mem _ hp)
    unfold subPairs rowOf at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, List.forall_mem_cons, ← ih]
    rcases h (v, f) (List.mem_cons_self ..) with e | ⟨b, e⟩ <;> dsimp only at e <;> subst e
    · simp [subOf, cell, tt, tval]
    · simp only [subOf, cell, List.map_cons, List.map_nil, tval, List.cons_append, List.nil_append, List.cons.injEq, ne_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, fun _ => h1⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2 (by simp [tt]), h1, h3⟩

/-! ## The clauses -/

/-- One clause without the left side: the rows of the branch's solutions. -/
theorem Rows.alone {gs : List Goal} {T : List Sol} (h : GS V D s w gs feR T) {N : Nat} {fe0 : FEnv} {flagged : List String} {L : UL}
    (hL : ULOk w N fe0 flagged L) (unf : ∀ e ∈ L, e.2.2 = none → feR.has e.1 = true) :
    Rows V D s (ulEnv L) [((L.flatMap (hdZ feR)).map (·.2), orderGoals gs)] (· ∈ T) := by
  have row : ∀ {ρ ν}, Rep w feR ρ ν → ((L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (ulEnv L) ν := fun r =>
    branch_row hL unf fun v _ => ⟨fun f l x n => ⟨r.val (has_iff.mpr ⟨_, l⟩) n, by obtain ⟨_, _, _, k⟩ := r.ent v f l; exact k⟩, r.out v⟩
  constructor
  · intro c hc ρ hρ
    rw [List.mem_singleton] at hc; subst hc
    obtain ⟨ν, hn, r⟩ := h.order.sound ρ hρ
    exact ⟨ν, hn, row r⟩
  · intro ν hn
    obtain ⟨ρ, hρ, r⟩ := h.order.compl ν hn
    exact ⟨_, List.mem_singleton.mpr rfl, ρ, hρ, row r⟩

/-- One clause with the left side: the rows of the join. -/
theorem Rows.joined {gs : List Goal} {T : List Sol} {feJ : FEnv} (h : GS V D s w gs feJ T) (hf : FeOk w fe) (bo : Both fe feR feJ)
    (ext : ∀ v f, List.lookup v fe = some f → List.lookup v feJ = some f) (extR : ∀ v f, fe.has v = false → List.lookup v feR = some f → List.lookup v feJ = some f)
    {N : Nat} {fe0 : FEnv} {flagged : List String} {L : UL} (hL : ULOk w N fe0 flagged L) (hn : ∀ e ∈ L, fe.has e.1 = false)
    (hJ : ∀ v, feJ.has v = true → fe.has v = true ∨ feR.has v = true)
    (unf : ∀ e ∈ L, e.2.2 = none → feR.has e.1 = true) :
    Rows V D s (fe ++ ulEnv L) [((pairs w.s fe).map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2), orderGoals gs)] (· ∈ T) := by
  have _ := bo
  have row : ∀ {ρ m}, Rep w feJ ρ m → ((pairs w.s fe).map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (fe ++ ulEnv L) m := fun {ρ m} r => by
    refine full_row hf (r.restr ext) (fun v hv => by rw [at_restr, ite_eq_left hv]) (branch_row hL unf fun v hv => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have h0 := hn e he
    refine ⟨fun f l x n => ?_, fun h => r.out _ ?_⟩
    · have l' := extR _ f h0 l
      obtain ⟨_, _, _, k⟩ := r.ent _ f l'
      exact ⟨r.val (has_iff.mpr ⟨_, l'⟩) n, k⟩
    · cases h' : feJ.has e.1 with
      | false => rfl
      | true => rcases hJ _ h' with h' | h' <;> simp_all
  constructor
  · intro c hc ρ hρ
    rw [List.mem_singleton] at hc; subst hc
    obtain ⟨ν, hn, r⟩ := h.order.sound ρ hρ
    exact ⟨ν, hn, row r⟩
  · intro ν hn
    obtain ⟨ρ, hρ, r⟩ := h.order.compl ν hn
    exact ⟨_, List.mem_singleton.mpr rfl, ρ, hρ, row r⟩

/-- **A clause per way**: together the rows of the join. -/
theorem Rows.ways (hD : DefEq V D F) {acc gr : List Goal} {G : List Sol} {T : Sol → List Sol} {wrap : List Goal → List Goal} {sc : Sol → Scope}
    (hw : w.Ok) (ha : GS V D s w acc fe G) (hwr : WrapS V D s w fe G wrap sc) (hb : ∀ μ ∈ G, InS V D (sc μ) w gr feR (T μ)) (hs : Sep w acc fe gr feR)
    (hf : FeOk w fe) (hr : FeOk w feR) (cl : ∀ v f, feR.has v = true → List.lookup v fe = some f → f = tt)
    {mb : FEnv} (hmb : mb = feR.filter fun p => fe.has p.1 && !(p.2 == tt)) {ps : List (String × Nat × QTerm)} (hps : FreshOf w mb ps)
    (hnew : ∀ p ∈ ps, ¬ Uses w acc fe p.2.1)
    {rj n : Nat} (hj : F[rj]? = some ⟨[((pairs w.s feR).map (·.2), orderGoals gr)], n⟩)
    {N : Nat} {fe0 : FEnv} {flagged : List String} {L : UL} (hL : ULOk w N fe0 flagged L) (hn : ∀ e ∈ L, fe.has e.1 = false)
    (unf : ∀ e ∈ L, e.2.2 = none → feR.has e.1 = true) :
    Rows V D s (fe ++ ulEnv L) ((presence ps).map fun y => ((pairs w.s fe).map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2),
      orderGoals (acc ++ wrap [callDef rj ((subPairs w.s y.1 feR).map (·.2))] ++ y.2))) (· ∈ joinD G T) := by
  classical
  have mbIn : ∀ v b, List.lookup v feR = some (.var b) → fe.has v = true → ∃ x, (v, x, .var b) ∈ ps := fun v b l h =>
    hps.ex (by rw [hmb]; exact List.mem_filter.mpr ⟨lookup_mem _ _ _ l, by simp [h, tt]⟩)
  have psIn : ∀ p ∈ ps, List.lookup p.1 feR = some p.2.2 ∧ fe.has p.1 = true ∧ ∃ b, p.2.2 = .var b ∧ Fr w b .flag := fun p hp => by
    have h := hps.mem (v := p.1) (x := p.2.1) (t := p.2.2) hp
    rw [hmb, List.mem_filter] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have l := hr.self _ h.1
    obtain ⟨_, b, _, e, k⟩ := hr.not_tt l h.2.2
    exact ⟨l, h.2.1, b, e, k⟩
  have nd : (ps.map (·.1)).Nodup := by
    have e : ps.map (·.1) = mb.map (·.1) := by rw [← hps.ent, List.map_map]; rfl
    rw [e, hmb]; exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hr.nd
  have pa : ∀ p ∈ ps, Arg p.2.2 := fun p hp => by obtain ⟨_, _, b, e, _⟩ := psIn p hp; rw [e]; trivial
  have kinds : ∀ p ∈ feR, p.2 = tt ∨ ∃ b, p.2 = .var b := fun p hp => by
    obtain ⟨_, _, e | ⟨b, e, _⟩⟩ := hr.ent p hp
    · exact Or.inl e
    · exact Or.inr ⟨b, e⟩
  -- a replaced variable is one of the left side
  have subIn : ∀ y ∈ presence ps, ∀ v x, List.lookup v y.1 = some x → ∃ f, (v, x, f) ∈ ps := fun y hy => (presence_way ps y hy).sub
  have sargs : ∀ y : Way, ∀ t ∈ (subPairs w.s y.1 feR).map (·.2), Arg t := fun y t ht => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, rfl | rfl⟩⟩ := of_mem_subPairs hr hz <;> trivial
  -- the left side's values in the join
  have left : ∀ {μ ν}, μ ∈ G → ν ∈ T μ → ∀ v, fe.has v = true → at_ (Ref.merge μ ν) v = at_ μ v := fun {μ ν} hm hν v hv => by
    rw [at_merge]
    cases h : feR.has v with
    | false => rw [((hb μ hm).of hν).2.out hν h, Option.or_none]
    | true =>
      obtain ⟨f, l⟩ := has_iff.mp hv
      have := cl v f h l; subst this
      obtain ⟨t, ht⟩ := ha.certain hm v l
      rw [ht]; rfl
  have row : ∀ {ρ μ ν}, μ ∈ G → ν ∈ T μ → Rep w fe ρ μ → (∀ v f, fe.has v = false → List.lookup v feR = some f → ∀ x, Named w v x → ρ x = hold ν v ∧ tval ρ f = mark ν v) →
      ((pairs w.s fe).map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2)).map (tval ρ) = rowOf (fe ++ ulEnv L) (Ref.merge μ ν) := fun {ρ μ ν} hm hν r h => by
    refine full_row hf r (left hm hν) (branch_row hL unf fun v hv => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have h0 := hn e he
    have em : at_ (Ref.merge μ ν) e.1 = at_ ν e.1 := by rw [at_merge, r.out _ h0, Option.none_or]
    refine ⟨fun f l x n => ?_, fun h => by rw [em]; exact ((hb μ hm).of hν).2.out hν h⟩
    obtain ⟨k1, k2⟩ := h _ f h0 l x n
    exact ⟨by rw [k1]; simp only [hold, em], by rw [k2]; simp only [mark, em]⟩
  have body : ∀ (y : Way) ρ, GSatL V D s ρ (orderGoals (acc ++ wrap [callDef rj ((subPairs w.s y.1 feR).map (·.2))] ++ y.2)) ↔
      (GSatL V D s ρ acc ∧ GSatL V D s ρ (wrap [callDef rj ((subPairs w.s y.1 feR).map (·.2))])) ∧ GSatL V D s ρ y.2 := fun y ρ => by
    rw [gsatL_order, gsatL_append, gsatL_append]
  have call : ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → ∀ y : Way, GSatL V D s ρ (wrap [callDef rj ((subPairs w.s y.1 feR).map (·.2))]) ↔
      ∃ ν ∈ T μ, ∀ p ∈ feR, ρ ((List.lookup p.1 y.1).getD (valOf w.s p.1)) = hold ν p.1 ∧ (p.2 ≠ tt → tval ρ p.2 = mark ν p.1) := fun μ hm ρ r y => by
    rw [hwr μ hm ρ r]
    simp only [GSatL, and_true]
    cases hc : isContextB V (sc μ) with
    | false => simp [(hb μ hm).2 hc]
    | true =>
      simp only [true_and]
      rw [close_sat hD hc hr (fun _ _ h => h) ((hb μ hm).1 hc) hj (sargs y)]
      exact exists_congr fun ν => and_congr_right fun _ => sub_row kinds
  constructor
  · intro c hc ρ hρ
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := (body y ρ).mp hρ
    obtain ⟨μ, hm, r⟩ := ha.sound ρ h1
    obtain ⟨ν, hν, h2⟩ := (call μ hm ρ r y).mp h2
    have h3 := (way_sem hy nd pa ρ).mp h3
    have val : ∀ v f, List.lookup v feR = some f → List.lookup v y.1 = none → ∀ x, Named w v x → ρ x = hold ν v := fun v f l ls x n => by
      have := (h2 _ (lookup_mem _ _ _ l)).1
      simpa only [ls, Option.getD_none, n.val] using this
    refine ⟨Ref.merge μ ν, mem_joinD.mpr ⟨μ, hm, ν, hν, ?_, rfl⟩, row hm hν r fun v f h0 l x n => ?_⟩
    · refine (compat_iff (ha.func μ hm)).mpr fun v t u e1 e2 => ?_
      have k1 : fe.has v = true := by
        cases h : fe.has v with
        | true => rfl
        | false => rw [r.out v h] at e1; cases e1
      have k2 : feR.has v = true := by
        cases h : feR.has v with
        | true => rfl
        | false => rw [((hb μ hm).of hν).2.out hν h] at e2; cases e2
      obtain ⟨f, l⟩ := has_iff.mp k2
      obtain ⟨x, n, _⟩ := hr.look l
      have ls : List.lookup v y.1 = none := by
        cases e : List.lookup v y.1 with
        | none => rfl
        | some x' =>
          obtain ⟨f', hp⟩ := subIn y hy v x' e
          obtain ⟨l', _, b, e', _⟩ := psIn _ hp
          dsimp only at l' e'
          have k := h3 _ hp
          have k' := (h2 _ (lookup_mem _ _ _ l')).2 (by rw [e']; simp [tt])
          dsimp only at k k'
          rw [k, e] at k'
          simp [mark, e2] at k'
      have a := val v f l ls x n
      rw [r.val k1 n] at a
      simpa [hold, e1, e2] using a
    · have ls : List.lookup v y.1 = none := by
        cases e : List.lookup v y.1 with
        | none => rfl
        | some x' => obtain ⟨f', hp⟩ := subIn y hy v x' e; have := (psIn _ hp).2.1; dsimp only at this; rw [h0] at this; cases this
      refine ⟨val v f l ls x n, ?_⟩
      by_cases e : f = tt
      · subst e; exact mark_tt.mpr (((hb μ hm).of hν).2.certain hν v l)
      · exact (h2 _ (lookup_mem _ _ _ l)).2 e
  · intro m hmJ
    obtain ⟨μ, hm, ν, hν, c, rfl⟩ := mem_joinD.mp hmJ
    obtain ⟨ρ1, s1, r1⟩ := ha.compl μ hm
    obtain ⟨ρ2, _, r2⟩ := ((hb μ hm).of hν).2.compl ν hν
    obtain ⟨y, hy, hP⟩ := way_all (fun v => (at_ ν v).isSome) ps nd
    let ρ : Nat → Term := fun x => if Uses w acc fe x then ρ1 x else if ∃ p ∈ ps, p.2.1 = x then filler else ρ2 x
    have u1 : ∀ x, Uses w acc fe x → ρ x = ρ1 x := fun x h => ite_eq_left h
    have r := r1.uses u1
    have flag : ∀ v b, List.lookup v feR = some (.var b) → ρ b = mark ν v := fun v b l => by
      obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hr.look l
      · simp [tt] at e
      · cases e
        have h1 : ¬ Uses w acc fe b := fun h => by
          obtain ⟨u, n, _⟩ := hs b h (Or.inr (Or.inr ⟨v, l⟩))
          have := (nm_iff hw).mpr n; rw [k.un] at this; cases this
        have h2 : ¬ ∃ p ∈ ps, p.2.1 = b := fun ⟨p, hp, e⟩ => by
          have := (hps.fr p hp).kd; rw [e, k.kd] at this; cases this
        simp only [ρ, h1, h2, ite_false]
        obtain ⟨_, _, _, k⟩ := r2.ent v _ l; exact k
    have val : ∀ v f, List.lookup v feR = some f → (fe.has v = true → ∃ t, at_ ν v = some t) → ∀ x, Named w v x → ρ x = hold ν v := fun v f l hb' x n => by
      have hh := has_iff.mpr ⟨f, l⟩
      by_cases h1 : Uses w acc fe x
      · obtain ⟨u, n', k1, _⟩ := hs x h1 (Or.inr (Or.inl ⟨v, n, hh⟩))
        have := hw.inj _ _ _ n n'; subst this
        obtain ⟨f', l'⟩ := has_iff.mp k1
        have := cl v f' hh l'; subst this
        rw [u1 x h1, r1.val k1 n]
        simp only [hold, compat_eq (ha.func μ hm) c (r1.sure l') (hb' k1)]
      · have h2 : ¬ ∃ p ∈ ps, p.2.1 = x := fun ⟨p, hp, e⟩ => by
          have := (hps.fr p hp).un; rw [e, (nm_iff hw).mpr n] at this; cases this
        simp only [ρ, h1, h2, ite_false]
        exact r2.val hh n
    refine ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, ρ, (body y ρ).mpr ⟨⟨s1.uses u1, (call μ hm ρ r y).mpr ⟨ν, hν, fun p hp => ?_⟩⟩, (way_sem hy nd pa ρ).mpr fun p hp => ?_⟩,
      row hm hν r fun v f h0 l x n => ⟨val v f l (fun h => by rw [h0] at h; cases h) x n, ?_⟩⟩
    · have l := hr.self _ hp
      refine ⟨?_, fun e => ?_⟩
      · cases e : List.lookup p.1 y.1 with
        | some x' =>
          obtain ⟨f, hq⟩ := subIn y hy _ x' e
          have h1 := hnew _ hq
          have k := hP _ hq
          dsimp only at h1 k
          rw [e] at k
          have : at_ ν p.1 = none := by simpa using k.symm
          rw [Option.getD_some]
          simp only [ρ, h1, ite_false, ite_eq_left (show ∃ p ∈ ps, p.2.1 = x' from ⟨_, hq, rfl⟩), hold, this, Option.getD_none]
        | none =>
          obtain ⟨x, n, k⟩ := hr.look l
          rw [Option.getD_none, n.val]
          refine val _ _ l (fun h => ?_) x n
          rcases k with k | ⟨b, k, _⟩
          · rw [k] at l; exact r2.sure l
          · rw [k] at l
            obtain ⟨x', hq⟩ := mbIn _ b l h
            have := hP _ hq
            dsimp only at this
            rw [e] at this
            exact Option.isSome_iff_exists.mp this.symm
      · rcases kinds p hp with k | ⟨b, k⟩
        · exact absurd k e
        · rw [k] at l ⊢; exact flag _ b l
    · obtain ⟨l, _, b, e, _⟩ := psIn p hp
      rw [hP p hp, e]; rw [e] at l
      exact flag _ b l
    · rcases hr.flag l with rfl | ⟨b, rfl⟩
      · exact mark_tt.mpr (r2.sure l)
      · exact flag v b l
end

end Metastrudel.Frontend.Sparql
