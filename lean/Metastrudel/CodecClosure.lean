import Metastrudel.Codec

/-!
# The encoding is closed (task 3.6, stage 3)

Every `.ref x` object of a key entry the encoder emits is the id of another emitted node, an
id the program names (`Program.refs`), or a shape id. `DanglingRef`, `Containment` and
`Layer_` of the commit read this.
-/

namespace Metastrudel.Query
open Metastrudel

section
variable (H : Bytes → Bytes) (h : Id)

/-- `x` is the content id of a node of `L`. -/
def InI (L : List Node) (x : Id) : Prop := ∃ n ∈ L, contentId H h n.1 n.2 = x

/-- Every Ref object of a key entry of `L` satisfies `E`. -/
def NC (E : Id → Prop) (L : List Node) : Prop :=
  ∀ n ∈ L, ∀ k ∈ n.2, ∀ x, k.object = .ref x → E x

variable {H h}

theorem InI.mono_l {a b : List Node} {x : Id} (hx : InI H h a x) : InI H h (a ++ b) x := by
  obtain ⟨n, hn, e⟩ := hx; exact ⟨n, List.mem_append_left _ hn, e⟩
theorem InI.mono_r {a b : List Node} {x : Id} (hx : InI H h b x) : InI H h (a ++ b) x := by
  obtain ⟨n, hn, e⟩ := hx; exact ⟨n, List.mem_append_right _ hn, e⟩
theorem InI.head (t : Id) (es : List KeyEntry) (rest : List Node) : InI H h ((t, es) :: rest) (contentId H h t es) :=
  ⟨(t, es), List.mem_cons_self, rfl⟩
theorem InI.tail {n : Node} {rest : List Node} {x : Id} (hx : InI H h rest x) : InI H h (n :: rest) x := by
  obtain ⟨m, hm, e⟩ := hx; exact ⟨m, List.mem_cons_of_mem _ hm, e⟩

theorem NC.mono {E E' : Id → Prop} {L : List Node} (hE : ∀ x, E x → E' x) (hc : NC E L) : NC E' L :=
  fun n hn k hk x hx => hE x (hc n hn k hk x hx)
theorem NC.nil (E : Id → Prop) : NC E [] := by intro n hn; simp at hn
theorem NC.append {E : Id → Prop} {a b : List Node} (ha : NC E a) (hb : NC E b) : NC E (a ++ b) := by
  intro n hn
  rcases List.mem_append.1 hn with hn | hn
  · exact ha n hn
  · exact hb n hn
theorem NC.cons {E : Id → Prop} {t : Id} {es : List KeyEntry} {rest : List Node}
    (he : ∀ k ∈ es, ∀ x, k.object = .ref x → E x) (hr : NC E rest) : NC E ((t, es) :: rest) := by
  intro n hn
  rcases List.mem_cons.1 hn with rfl | hn
  · exact he
  · exact hr n hn

theorem nc_var (i : Nat) : NC (fun y => InI H h (varNs i) y) (varNs i) := by
  intro n hn k hk x hx
  simp only [varNs, List.mem_singleton] at hn; subst hn
  simp only [List.mem_singleton] at hk; subst hk
  simp at hx

/-! ### Slots and terms -/

theorem slotObj_ref {s : Slot} {x : Id} (hx : slotObj H h s = .ref x) : InI H h (slotNs s) x := by
  cases s with
  | var i => simp only [slotObj, Metastrudel.Term.ref.injEq] at hx; subst hx; exact InI.head _ _ _
  | const c => simp only [slotObj, Metastrudel.Term.ref.injEq, constId] at hx; subst hx; exact InI.head _ _ _
  | val v => simp [slotObj] at hx

theorem slotNs_nc (s : Slot) : NC (fun y => y ∈ Slot.refs s) (slotNs s) := by
  cases s with
  | var i =>
    intro n hn k hk x hx
    simp only [slotNs, varNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hk; subst hk
    simp at hx
  | const c =>
    intro n hn k hk x hx
    simp only [slotNs, constNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hk; subst hk
    simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
    simp [Slot.refs]
  | val v => exact NC.nil _

/-- The entry a Match slot contributes. -/
def entOf (H : Bytes → Bytes) (h t : Id) : Option Slot → List KeyEntry
  | some s => [⟨t, slotObj H h s, []⟩]
  | none => []

theorem optSlot_ent {t : Id} {o : Option Slot} :
    ∀ k ∈ entOf H h t o, ∀ x, k.object = .ref x → InI H h (optSlotNs o) x := by
  intro k hk x hx
  cases o with
  | none => simp [entOf] at hk
  | some s =>
    simp only [entOf, List.mem_singleton] at hk; subst hk
    exact slotObj_ref hx

theorem termObj_ref : ∀ {t : Term} {x : Id}, termObj H h t = .ref x → InI H h (termNs H h t) x
  | .var i, x, hx => by
    simp only [termObj, Metastrudel.Term.ref.injEq, varId] at hx; subst hx; exact InI.head _ _ _
  | .const c, x, hx => by
    simp only [termObj, Metastrudel.Term.ref.injEq, constId] at hx; subst hx; exact InI.head _ _ _
  | .val v, x, hx => by simp [termObj] at hx
  | .app f args, x, hx => by
    simp only [termObj, Metastrudel.Term.ref.injEq] at hx; subst hx; exact InI.head _ _ _
  | .lam b t, x, hx => by
    simp only [termObj, Metastrudel.Term.ref.injEq] at hx; subst hx; exact InI.head _ _ _

theorem argEntries_obj : ∀ (ts : List Term) (n : Nat), ∀ k ∈ argEntries H h n ts,
    ∀ x, k.object = .ref x → InI H h (termNsL H h ts) x
  | [], n, k, hk, x, hx => by simp [argEntries] at hk
  | t :: ts, n, k, hk, x, hx => by
    simp only [argEntries, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact InI.mono_l (termObj_ref hx)
    · exact InI.mono_r (argEntries_obj ts (n + 1) k hk x hx)

mutual
theorem termNs_nc : ∀ t : Term, NC (fun y => InI H h (termNs H h t) y ∨ y ∈ Term.refs t) (termNs H h t)
  | .var i => by
    intro n hn k hk x hx
    simp only [termNs, varNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hk; subst hk
    simp at hx
  | .const c => by
    intro n hn k hk x hx
    simp only [termNs, constNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hk; subst hk
    simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
    simp [Term.refs]
  | .val v => NC.nil _
  | .app f args => by
    refine NC.cons (fun k hk x hx => ?_) ((termNsL_nc args).mono fun y hy => ?_)
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inr (by simp [Term.refs])
      · exact Or.inl (InI.tail (argEntries_obj args 1 k hk x hx))
    · rcases hy with hy | hy
      · exact Or.inl (InI.tail hy)
      · exact Or.inr (by simp [Term.refs, hy])
  | .lam b t => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((nc_var b).mono fun y hy => Or.inl (InI.tail (InI.mono_l hy)))
      ((termNs_nc t).mono fun y hy => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.mono_l (InI.head _ _ _)))
      · exact Or.inl (InI.tail (InI.mono_r (termObj_ref hx)))
    · rcases hy with hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (by simpa [Term.refs] using hy)
theorem termNsL_nc : ∀ ts : List Term, NC (fun y => InI H h (termNsL H h ts) y ∨ y ∈ Term.refsL ts) (termNsL H h ts)
  | [] => NC.nil _
  | t :: ts => by
    refine NC.append ((termNs_nc t).mono fun y hy => ?_) ((termNsL_nc ts).mono fun y hy => ?_)
    · rcases hy with hy | hy
      · exact Or.inl (InI.mono_l hy)
      · exact Or.inr (by simp [Term.refsL, hy])
    · rcases hy with hy | hy
      · exact Or.inl (InI.mono_r hy)
      · exact Or.inr (by simp [Term.refsL, hy])
end

/-! ### Goals and clauses -/

def shapeIds : List Id := [32901, 32902]

theorem goalId_in (g : Goal) : InI H h (goalNs H h g) (goalId H h g) := by
  cases g <;> exact InI.head _ _ _

theorem clauseNodeId_in (t : Id) (c : Clause) : InI H h (clauseNs H h t c) (clauseNodeId H h t c) := by
  cases c; exact InI.head _ _ _

theorem bodyEntries_obj : ∀ (gs : List Goal) (n : Nat), ∀ k ∈ bodyEntries H h n gs,
    ∀ x, k.object = .ref x → InI H h (goalNsL H h gs) x
  | [], n, k, hk, x, hx => by simp [bodyEntries] at hk
  | g :: gs, n, k, hk, x, hx => by
    simp only [bodyEntries, List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp only [refAt, Metastrudel.Term.ref.injEq] at hx; subst hx
      exact InI.mono_l (goalId_in g)
    · exact InI.mono_r (bodyEntries_obj gs (n + 1) k hk x hx)

theorem assumeEntries_obj : ∀ (cs : List Clause) (n : Nat), ∀ k ∈ assumeEntries H h n cs,
    ∀ x, k.object = .ref x → InI H h (clauseNsL H h Q.HypClause cs) x
  | [], n, k, hk, x, hx => by simp [assumeEntries] at hk
  | c :: cs, n, k, hk, x, hx => by
    simp only [assumeEntries, List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp only [refAt, Metastrudel.Term.ref.injEq] at hx; subst hx
      exact InI.mono_l (clauseNodeId_in _ c)
    · exact InI.mono_r (assumeEntries_obj cs (n + 1) k hk x hx)

theorem matchEntries_eq (m : MatchPat) : m.entries H h =
    entOf H h Q.id_ m.id ++ entOf H h Q.home_ m.home ++
      entOf H h (if m.withSubtypes then Q.isa else Q.type_) m.ty ++ entOf H h Q.subject m.subject ++
      entOf H h Q.object m.object ++ (match m.shape with | some s => [refE Q.shape s.id] | none => []) := rfl

theorem matchNs_nc (m : MatchPat) : NC (fun y => InI H h (matchNs H h m) y ∨ y ∈ Goal.refs (.match_ m) ∨ y ∈ shapeIds)
    (matchNs H h m) := by
  have hrefs : ∀ (o : Option Slot), o = m.id ∨ o = m.home ∨ o = m.ty ∨ o = m.subject ∨ o = m.object →
      ∀ y, y ∈ (match o with | some s => s.refs | none => []) → y ∈ Goal.refs (.match_ m) := by
    intro o ho y hy
    simp only [Goal.refs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, hy⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hy⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hy⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hy⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hy⟩
  have hopt : ∀ (o : Option Slot), (o = m.id ∨ o = m.home ∨ o = m.ty ∨ o = m.subject ∨ o = m.object) →
      NC (fun y => y ∈ Goal.refs (.match_ m)) (optSlotNs o) := by
    intro o ho
    cases o with
    | none => exact NC.nil _
    | some s => exact (slotNs_nc s).mono fun y hy => hrefs _ ho y (by simpa using hy)
  have h1 := hopt m.id (Or.inl rfl)
  have h2 := hopt m.home (Or.inr (Or.inl rfl))
  have h3 := hopt m.ty (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := hopt m.subject (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h5 := hopt m.object (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine NC.cons (fun k hk x hx => ?_) ((((h1.append h2).append h3).append h4).append h5 |>.mono fun y hy => Or.inr (Or.inl hy))
  rw [matchEntries_eq] at hk
  simp only [List.mem_append] at hk
  rcases hk with ((((hk | hk) | hk) | hk) | hk) | hk
  · exact Or.inl (InI.tail (InI.mono_l (InI.mono_l (InI.mono_l (InI.mono_l (optSlot_ent k hk x hx))))))
  · exact Or.inl (InI.tail (InI.mono_l (InI.mono_l (InI.mono_l (InI.mono_r (optSlot_ent k hk x hx))))))
  · exact Or.inl (InI.tail (InI.mono_l (InI.mono_l (InI.mono_r (optSlot_ent k hk x hx)))))
  · exact Or.inl (InI.tail (InI.mono_l (InI.mono_r (optSlot_ent k hk x hx))))
  · exact Or.inl (InI.tail (InI.mono_r (optSlot_ent k hk x hx)))
  · cases hs : m.shape with
    | none => rw [hs] at hk; simp at hk
    | some sh =>
      rw [hs] at hk
      simp only [List.mem_singleton] at hk; subst hk
      simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
      refine Or.inr (Or.inr ?_)
      cases sh <;> simp [Shape.id, shapeIds]

theorem callNs_nc (p : Id) (args : List Term) :
    NC (fun y => InI H h (callNs H h p args) y ∨ y ∈ p :: Term.refsL args) (callNs H h p args) := by
  refine NC.cons (fun k hk x hx => ?_) ((termNsL_nc args).mono fun y hy => ?_)
  · simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
      exact Or.inr List.mem_cons_self
    · exact Or.inl (InI.tail (argEntries_obj args 1 k hk x hx))
  · rcases hy with hy | hy
    · exact Or.inl (InI.tail hy)
    · exact Or.inr (List.mem_cons_of_mem _ hy)

mutual
theorem goalNs_nc : ∀ g : Goal,
    NC (fun y => InI H h (goalNs H h g) y ∨ y ∈ Goal.refs g ∨ y ∈ shapeIds) (goalNs H h g)
  | .match_ m => matchNs_nc m
  | .call p args => (callNs_nc p args).mono fun y hy => by
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
  | .or l r => by
    refine NC.cons (fun k hk x hx => ?_) (NC.cons (fun k hk x hx => ?_) (NC.cons (fun k hk x hx => ?_)
      (NC.append ((goalNsL_nc l).mono fun y hy => ?_) ((goalNsL_nc r).mono fun y hy => ?_))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.head _ _ _))
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.tail (InI.head _ _ _)))
    · exact Or.inl (InI.tail (InI.tail (InI.tail (InI.mono_l (bodyEntries_obj l 1 k hk x hx)))))
    · exact Or.inl (InI.tail (InI.tail (InI.tail (InI.mono_r (bodyEntries_obj r 1 k hk x hx)))))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.tail (InI.tail (InI.mono_l hy))))
      · exact Or.inr (Or.inl (by simp [Goal.refs, hy]))
      · exact Or.inr (Or.inr hy)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.tail (InI.tail (InI.mono_r hy))))
      · exact Or.inr (Or.inl (by simp [Goal.refs, hy]))
      · exact Or.inr (Or.inr hy)
  | .not b => by
    refine NC.cons (fun k hk x hx => ?_) ((goalNsL_nc b).mono fun y hy => ?_)
    · exact Or.inl (InI.tail (bodyEntries_obj b 1 k hk x hx))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail hy)
      · exact Or.inr (Or.inl (by simpa [Goal.refs] using hy))
      · exact Or.inr (Or.inr hy)
  | .pi v b => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((nc_var v).mono fun y hy => Or.inl (InI.tail (InI.mono_l hy)))
      ((goalNsL_nc b).mono fun y hy => ?_))
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.mono_l (InI.head _ _ _)))
      · exact Or.inl (InI.tail (InI.mono_r (bodyEntries_obj b 1 k hk x hx)))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (Or.inl (by simpa [Goal.refs] using hy))
      · exact Or.inr (Or.inr hy)
  | .sigma v b => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((nc_var v).mono fun y hy => Or.inl (InI.tail (InI.mono_l hy)))
      ((goalNsL_nc b).mono fun y hy => ?_))
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.mono_l (InI.head _ _ _)))
      · exact Or.inl (InI.tail (InI.mono_r (bodyEntries_obj b 1 k hk x hx)))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (Or.inl (by simpa [Goal.refs] using hy))
      · exact Or.inr (Or.inr hy)
  | .hyp a b => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((clauseNsL_nc Q.HypClause a).mono fun y hy => ?_)
      ((goalNsL_nc b).mono fun y hy => ?_))
    · simp only [List.mem_append] at hk
      rcases hk with hk | hk
      · exact Or.inl (InI.tail (InI.mono_l (assumeEntries_obj a 1 k hk x hx)))
      · exact Or.inl (InI.tail (InI.mono_r (bodyEntries_obj b 1 k hk x hx)))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_l hy))
      · exact Or.inr (Or.inl (by simp [Goal.refs, hy]))
      · exact Or.inr (Or.inr hy)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (Or.inl (by simp [Goal.refs, hy]))
      · exact Or.inr (Or.inr hy)
  | .within sl b => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((slotNs_nc sl).mono fun y hy => Or.inr (Or.inl (by simp [Goal.refs, hy])))
      ((goalNsL_nc b).mono fun y hy => ?_))
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Or.inl (InI.tail (InI.mono_l (slotObj_ref hx)))
      · exact Or.inl (InI.tail (InI.mono_r (bodyEntries_obj b 1 k hk x hx)))
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (Or.inl (by simp [Goal.refs, hy]))
      · exact Or.inr (Or.inr hy)
theorem goalNsL_nc : ∀ gs : List Goal,
    NC (fun y => InI H h (goalNsL H h gs) y ∨ y ∈ Goal.refsL gs ∨ y ∈ shapeIds) (goalNsL H h gs)
  | [] => NC.nil _
  | g :: gs => by
    refine NC.append ((goalNs_nc g).mono fun y hy => ?_) ((goalNsL_nc gs).mono fun y hy => ?_)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.mono_l hy)
      · exact Or.inr (Or.inl (by simp [Goal.refsL, hy]))
      · exact Or.inr (Or.inr hy)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.mono_r hy)
      · exact Or.inr (Or.inl (by simp [Goal.refsL, hy]))
      · exact Or.inr (Or.inr hy)
theorem clauseNs_nc (t : Id) : ∀ c : Clause,
    NC (fun y => InI H h (clauseNs H h t c) y ∨ y ∈ Clause.refs c ∨ y ∈ shapeIds) (clauseNs H h t c)
  | .mk p args body => by
    refine NC.cons (fun k hk x hx => ?_) (NC.append ((callNs_nc p args).mono fun y hy => ?_)
      ((goalNsL_nc body).mono fun y hy => ?_))
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [refE, Metastrudel.Term.ref.injEq] at hx; subst hx
        exact Or.inl (InI.tail (InI.mono_l (InI.head _ _ _)))
      · exact Or.inl (InI.tail (InI.mono_r (bodyEntries_obj body 1 k hk x hx)))
    · rcases hy with hy | hy
      · exact Or.inl (InI.tail (InI.mono_l hy))
      · refine Or.inr (Or.inl ?_)
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [Clause.refs]
        · simp [Clause.refs, hy]
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.tail (InI.mono_r hy))
      · exact Or.inr (Or.inl (by simp [Clause.refs, hy]))
      · exact Or.inr (Or.inr hy)
theorem clauseNsL_nc (t : Id) : ∀ cs : List Clause,
    NC (fun y => InI H h (clauseNsL H h t cs) y ∨ y ∈ Clause.refsL cs ∨ y ∈ shapeIds) (clauseNsL H h t cs)
  | [] => NC.nil _
  | c :: cs => by
    refine NC.append ((clauseNs_nc t c).mono fun y hy => ?_) ((clauseNsL_nc t cs).mono fun y hy => ?_)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.mono_l hy)
      · exact Or.inr (Or.inl (by simp [Clause.refsL, hy]))
      · exact Or.inr (Or.inr hy)
    · rcases hy with hy | hy | hy
      · exact Or.inl (InI.mono_r hy)
      · exact Or.inr (Or.inl (by simp [Clause.refsL, hy]))
      · exact Or.inr (Or.inr hy)
end

theorem clause_in_L (t : Id) : ∀ (cs : List Clause) (c : Clause), c ∈ cs →
    InI H h (clauseNsL H h t cs) (clauseNodeId H h t c)
  | [], c, hc => by simp at hc
  | d :: cs, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact InI.mono_l (clauseNodeId_in t c)
    · exact InI.mono_r (clause_in_L t cs c hc)

theorem localNs_nc (l : Local) : NC (fun _ => False) (localNs l) := by
  intro n hn k hk x hx
  cases l with
  | pred a b =>
    simp only [localNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp at hx
  | sym a =>
    simp only [localNs, List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hk; subst hk
    simp at hx

/-- Every Ref object of an emitted key entry is an emitted node, an id the program names, or a shape. -/
theorem encodeNodes_nc (q : Program) (ls : List Local) :
    NC (fun y => InI H h (encodeNodes H h q ls) y ∨ y ∈ q.refs ∨ y ∈ shapeIds) (encodeNodes H h q ls) := by
  refine NC.cons (fun k hk x hx => ?_) (NC.append ((clauseNsL_nc Q.Clause q.clauses).mono fun y hy => ?_) ?_)
  · obtain ⟨⟨c, n⟩, hcn, rfl⟩ := List.mem_map.1 hk
    simp only [refAt, Metastrudel.Term.ref.injEq] at hx; subst hx
    have hc : c ∈ q.clauses := by
      obtain ⟨-, -, he⟩ := List.mem_zipIdx (show (c, n) ∈ q.clauses.zipIdx 1 from hcn)
      rw [he]; exact List.getElem_mem _
    exact Or.inl (InI.tail (InI.mono_l (clause_in_L Q.Clause q.clauses c hc)))
  · rcases hy with hy | hy | hy
    · exact Or.inl (InI.tail (InI.mono_l hy))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
  · intro n hn k hk x hx
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hn
    exact (localNs_nc l n hl k hk x hx).elim


/-! ### The Links an encoding emits -/

theorem KOk.sub_obj {k : KeyEntry} (hk : KOk k) : ∀ j ∈ k.subs, ∀ x, j.object ≠ .ref x := by
  obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hk
  · intro j hj; rw [h1] at hj; simp at hj
  · intro j hj x; rw [h1] at hj; simp only [List.mem_singleton] at hj; subst hj; simp [posE]

mutual
theorem keyLinkKs_closed (E : Id → Prop) (s : Id) : ∀ (es : List KeyEntry),
    (∀ k ∈ es, KOk k ∧ ∀ x, k.object = .ref x → E x) →
    ∀ a ∈ keyLinkKs H h s es, ∀ s' x, a.1.link = some (s', .ref x) → E x
  | [], _ => by simp [keyLinkKs]
  | e :: es, hk => by
    intro a ha
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact keyLinkK_closed E s e (hk e List.mem_cons_self).1 (hk e List.mem_cons_self).2 a ha
    · exact keyLinkKs_closed E s es (fun k h' => hk k (List.mem_cons_of_mem _ h')) a ha
theorem keyLinkK_closed (E : Id → Prop) (s : Id) : ∀ (e : KeyEntry), KOk e → (∀ x, e.object = .ref x → E x) →
    ∀ a ∈ keyLinkK H h s e, ∀ s' x, a.1.link = some (s', .ref x) → E x
  | ⟨t, o, subs⟩, hk, hE => by
    intro a ha s' x hl
    simp only [keyLinkK, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      exact hE x hl.2
    · refine keyLinkKs_closed E _ subs (fun j hj => ⟨(hk.subs j hj).1, fun x hx => ?_⟩) a ha s' x hl
      exact absurd hx (hk.sub_obj j hj x)
end

theorem items_closed {q : Program} {ls : List Local} {a : NewElement × List KeyEntry}
    (ha : a ∈ encodeItems H h q ls) {s x : Id} (hl : a.1.link = some (s, .ref x)) :
    InI H h (encodeNodes H h q ls) x ∨ x ∈ q.refs ∨ x ∈ shapeIds := by
  obtain ⟨n, hn, ha⟩ := List.mem_flatMap.1 ha
  have hnf := nf_encode H h q ls n hn
  obtain ⟨t, es⟩ := n
  obtain ⟨-, -, -, -, hL, hent, -⟩ := NodeForm.props hnf
  have hnc := encodeNodes_nc (H := H) (h := h) q ls (t, es) hn
  simp only [nodeKs, List.mem_cons] at ha
  rcases ha with rfl | ha
  · simp at hl
  · refine keyLinkKs_closed (fun y => InI H h (encodeNodes H h q ls) y ∨ y ∈ q.refs ∨ y ∈ shapeIds) _ es
      (fun k hk => ?_) a ha s x hl
    obtain ⟨h1, h2⟩ := hent k hk
    refine ⟨?_, hnc k hk⟩
    rcases h2 with ⟨h3, h4, h5⟩ | ⟨m, h3, h4, h5, h6⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inl ⟨h3, h4, h5⟩⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inr ⟨m, h3, h4, h5, h6⟩⟩

end

end Metastrudel.Query
