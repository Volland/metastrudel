import Metastrudel.Frontend.Sparql.SemElt

/-!
# `MINUS` means what the reference says

Task 4.1 (add-query-frontends-proofs), part B. The solutions of a group bind variables of its scope
only (`evalGroup_dom`), so without a shared variable `MINUS` removes nothing. Otherwise the ways to
bind the shared variables of the group each give a negated Call, and together they remove exactly
the solutions that a compatible one shares a variable with (`minus_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

/-- `μ` binds variables in `P` only. -/
def Dom (P : String → Prop) (μ : Sol) : Prop := ∀ v t, at_ μ v = some t → P v

section
variable {P Q : String → Prop} {μ ν : Sol}

theorem Dom.mono (h : ∀ v, P v → Q v) (d : Dom P μ) : Dom Q μ := fun v t e => h v (d v t e)
theorem Dom.nil : Dom P [] := fun _ _ h => by simp [at_] at h
theorem Dom.merge (a : Dom P μ) (b : Dom P ν) : Dom P (Ref.merge μ ν) := fun v t h => by
  rw [at_merge] at h
  cases e : at_ μ v with
  | some u => exact a v u e
  | none => rw [e, Option.none_or] at h; exact b v t h
theorem Dom.ext {vs : List String} (h : Extends μ ν vs) (a : Dom P μ) (hv : ∀ v ∈ vs, P v) : Dom P ν := fun v t e => by
  by_cases k : v ∈ vs
  · exact hv v k
  · rw [h.same v k] at e; exact a v t e
end

/-- Every solution of the evaluator binds what it started with and the scope. -/
theorem eval_dom (c : Ctx) : ∀ m : Nat,
    (∀ g G e (P : String → Prop), (∀ a ∈ G, Dom P a) → (∀ v ∈ scopeE e, P v) → ∀ μ ∈ evalElt m c g G e, Dom P μ) ∧
    (∀ g G es (P : String → Prop), (∀ a ∈ G, Dom P a) → (∀ v ∈ es.flatMap scopeE, P v) → ∀ μ ∈ evalElts m c g G es, Dom P μ) ∧
    (∀ g es, ∀ μ ∈ evalGroup m c g es, Dom (· ∈ es.flatMap scopeE) μ) ∧
    (∀ g gs, ∀ μ ∈ evalGroups m c g gs, Dom (fun v => ∃ es ∈ gs, v ∈ es.flatMap scopeE) μ)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [evalElt] at h, fun _ _ es _ _ _ _ h => by cases es <;> simp [evalElts] at h,
      fun _ _ _ h => by simp [evalGroup] at h, fun _ gs _ h => by cases gs <;> simp [evalGroups] at h⟩
  | m + 1 => by
    obtain ⟨i1, i2, i3, i4⟩ := eval_dom c m
    refine ⟨fun g G e P hG hP μ h => ?_, fun g G es P hG hP μ h => ?_, fun g es μ h => ?_, fun g gs μ h => ?_⟩
    · have join : ∀ B : List Sol, (∀ b ∈ B, Dom P b) → μ ∈ joinS G B → Dom P μ := fun B hB h => by
        obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_joinS.mp h; exact (hG a ha).merge (hB b hb)
      cases e with
      | filter x => simp only [evalElt] at h; exact hG μ h
      | triple s p o =>
        simp only [evalElt, List.mem_flatMap] at h
        obtain ⟨a, ha, h⟩ := h
        exact (hG a ha).ext (evalTriple_sound h).1 fun v hv => hP v (by simpa [scopeE, patElt, inScope] using hv)
      | union gs =>
        simp only [evalElt] at h
        refine join _ (fun b hb => (i4 g gs b hb).mono fun v ⟨es, he, hv⟩ => hP v ?_) h
        rw [show scopeE (.union gs) = inScope (patU gs) by simp [scopeE, patElt, inScope], mem_patU_scope]
        exact ⟨es, he, by rw [patG_scope']; exact hv⟩
      | optional gp sp =>
        have es : ∀ v ∈ gp.flatMap scopeE, P v := fun v hv => hP v (by
          rw [show scopeE (.optional gp sp) = inScope (patG gp) by simp [scopeE, patElt, inScope]; rfl, patG_scope']; exact hv)
        simp only [evalElt, List.mem_flatMap] at h
        obtain ⟨a, ha, h⟩ := h
        split at h
        · rw [List.mem_singleton] at h; subst h; exact hG _ ha
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
          exact (hG a ha).merge (i2 g [[]] gp P (by simp [Dom.nil]) es b (List.mem_filter.mp hb).1)
      | minus gp sp => simp only [evalElt, minusS] at h; exact hG μ (List.mem_filter.mp h).1
      | graph nd gp sp =>
        have es : ∀ v, v ∈ nodeVars nd ∨ v ∈ gp.flatMap scopeE → P v := fun v hv => hP v (by
          have : scopeE (.graph nd gp sp) = nodeVars nd ++ inScope (patG gp) := by simp [scopeE, patElt, inScope]; rfl
          rw [this, List.mem_append]; exact hv.imp id fun h => by rw [patG_scope']; exact h)
        have inn : ∀ tr, ∀ b ∈ evalGroup m c tr gp, Dom P b := fun tr b hb => (i3 tr gp b hb).mono fun v hv => es v (Or.inr hv)
        cases nd with
        | iri i _ =>
          simp only [evalElt] at h
          split at h
          · split at h
            · exact join _ (inn _) h
            · simp at h
          · simp at h
        | var u _ =>
          simp only [evalElt] at h
          refine join _ (fun b hb => ?_) h
          obtain ⟨⟨cid, tr⟩, _, hb⟩ := List.mem_flatMap.mp hb
          obtain ⟨b', hb', e⟩ := List.mem_filterMap.mp hb
          exact (inn tr b' hb').ext (unify_ext e) fun v hv => es v (Or.inl (by simpa [nodeVars] using hv))
        | lit _ _ => simp [evalElt] at h
    · cases es with
      | nil => simp only [evalElts] at h; exact hG μ h
      | cons e es =>
        simp only [evalElts] at h
        simp only [List.flatMap_cons, List.mem_append] at hP
        exact i2 g _ es P (i1 g G e P hG fun v hv => hP v (Or.inl hv)) (fun v hv => hP v (Or.inr hv)) μ h
    · simp only [evalGroup] at h
      exact i2 g [[]] es _ (by simp [Dom.nil]) (fun _ h => h) μ (List.mem_filter.mp h).1
    · cases gs with
      | nil => simp [evalGroups] at h
      | cons x gs =>
        simp only [evalGroups, List.mem_append] at h
        rcases h with h | h
        · exact (i3 g x μ h).mono fun v hv => ⟨x, by simp, hv⟩
        · exact (i4 g gs μ h).mono fun v ⟨es, he, hv⟩ => ⟨es, List.mem_cons_of_mem _ he, hv⟩

/-- The reference's `Minus`, by lookups. -/
theorem mem_minusS {A B : List Sol} {a : Sol} (hA : ∀ a ∈ A, Fun a) :
    a ∈ minusS A B ↔ a ∈ A ∧ ∀ b ∈ B, ¬ (compat a b = true ∧ ∃ v t u, at_ a v = some t ∧ at_ b v = some u) := by
  simp only [minusS, List.mem_filter, List.all_eq_true]
  refine and_congr_right fun ha => forall_congr' fun b => imp_congr_right fun _ => ?_
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_and, List.any_eq_false, Prod.forall, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro (h | h) k ⟨v, t, u, h1, h2⟩
    · rw [h] at k; cases k
    · have := h v t (mem_of_at h1); unfold at_ at h2; rw [h2] at this; cases this
  · intro h
    cases k : compat a b with
    | false => exact Or.inl rfl
    | true =>
      refine Or.inr fun v t hm => ?_
      cases e : List.lookup v b with
      | none => rfl
      | some u => exact absurd ⟨v, t, u, hA a ha v t hm, e⟩ (h k)

section
variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id}

theorem defs_look {w : W} {j : Nat} {d : PDef} (hF : w.s.defs.toList <+: F) (h : w.s.defs[j]? = some d) : F[j]? = some d := by
  obtain ⟨l, hl⟩ := hF
  rw [← Array.getElem?_toList] at h
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem minus_sem {n : Nat} (hD : DefEq V D F) (ih : AloneSem env V D F c classes n) {w : W} (hw : w.Ok) {g : List Elt} {sp : Span} {M : List String} {inG : Bool}
    (hn : needG g ≤ n) (ho : (∀ v ∈ (patG g).allVars, v ∉ M) ∧ AbsOk M (patG g)) (nm : NmG env.nt classes inG g) {acc : List Goal} {fe : FEnv}
    (gi : GI w [] acc fe) (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.minus g sp)) (ES V D F c classes inG w fe acc (.minus g sp)) := by
  refine (elt_minus_shape (X := fun _ w2 q => w2.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ m, evL g + 1 ≤ m →
      GS V D sc w2 q.1 q.2 (evalGroup m c (Metastrudel.Frontend.triples V sc classes) g)) hw (fun w1 h1 _ => ih w1 g M inG h1 hn ho.2 nm) ho.1 gi hM).post
    fun w4 r h4 le4 ⟨ep, sh⟩ => ⟨ep, fun hF sc hs G hG m hm => ?_⟩
  cases m with
  | zero => simp [evElt] at hm
  | succ m =>
  simp only [evElt] at hm
  simp only [evalElt]
  have domB := (eval_dom c m).2.2.1 (Metastrudel.Frontend.triples V sc classes) g
  have mem := fun a => mem_minusS (B := evalGroup m c (Metastrudel.Frontend.triples V sc classes) g) (a := a) hG.func
  generalize hBe : evalGroup m c (Metastrudel.Frontend.triples V sc classes) g = B at *
  have inS : ∀ {μ ν : Sol}, μ ∈ G → ν ∈ B → ∀ {v t u}, at_ μ v = some t → at_ ν v = some u → v ∈ sharedBound fe g := by
    intro μ ν hμ hν v t u h1 h2
    rw [sharedBound_mem]
    refine ⟨?_, by rw [patG_scope']; exact domB ν hν v u h2⟩
    cases e : fe.has v with
    | true => rfl
    | false => rw [hG.out hμ e] at h1; cases h1
  rcases sh with ⟨hs0, rfl⟩ | ⟨w1, w2, q, ps, nots, le1, h2, le2, le3, hX, gr, hps, are, rfl⟩
  · refine (hG.le le4).mem fun μ => (mem μ).trans ⟨And.left, fun h => ⟨h, fun b hb ⟨_, v, t, u, h1, h2⟩ => ?_⟩⟩
    have := inS h hb h1 h2; rw [hs0] at this; simp at this
  have hB := hX (le3.grows.defs.trans hF) sc hs m (by omega)
  rw [hBe] at hB
  obtain ⟨qg, feQ⟩ := q
  dsimp only at gr hps are hB
  have hf := gi.eo
  have hQ := gr.eo
  have le02 := le1.trans le2
  have le04 := le02.trans le3
  generalize hs' : sharedBound fe g = s at *
  have sT : ∀ v ∈ s, List.lookup v fe = some tt := fun v hv => by
    rw [← hs', sharedBound_mem] at hv
    obtain ⟨f, l⟩ := has_iff.mp hv.1
    rcases hf.flag l with rfl | ⟨b, rfl⟩
    · exact l
    · exact absurd (hM v b l) (ho.1 v (groupVars_all (scope_groupVars hv.2)))
  have keys : ps.map (·.1) = (feQ.filter fun p => s.contains p.1 && !(p.2 == tt)).map (·.1) := by rw [← hps, List.map_map]; rfl
  have nd : (ps.map (·.1)).Nodup := by rw [keys]; exact hQ.nd.sublist (List.filter_sublist.map _)
  have pm : ∀ {v f}, (∃ x, (v, x, f) ∈ ps) ↔ (List.lookup v feQ = some f ∧ v ∈ s ∧ f ≠ tt) := by
    intro v f
    have : (∃ x, (v, x, f) ∈ ps) ↔ (v, f) ∈ ps.map (fun p => (p.1, p.2.2)) := by
      simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
      exact ⟨fun ⟨x, h⟩ => ⟨v, x, f, h, rfl, rfl⟩, fun ⟨_, x, _, h, e1, e2⟩ => ⟨x, by rw [← e1, ← e2]; exact h⟩⟩
    rw [this, hps, List.mem_filter]
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact and_congr_left fun _ => ⟨fun h => hQ.self _ h, fun h => lookup_mem _ _ _ h⟩
  have psArg : ∀ p ∈ ps, Arg p.2.2 := fun p hp => by
    obtain ⟨l, _, _⟩ := pm.mp ⟨p.2.1, hp⟩
    rcases hQ.flag l with e | ⟨b, e⟩ <;> rw [e] <;> trivial
  -- what a way's Call says of a solution `μ` of the group so far
  have call : ∀ {y j args}, y ∈ presence ps → MinusDef w4 s qg feQ y j args → ∀ {μ ρ}, μ ∈ G → Rep w fe ρ μ →
      (GSat V D sc ρ (callDef j args) ↔ ∃ ν ∈ B, (∀ p ∈ ps, (List.lookup p.1 y.1).isNone = (at_ ν p.1).isSome) ∧
        ∀ v ∈ minusVars s feQ y, hold ν v = hold μ v) := by
    intro y j args hy md μ ρ hμ r
    obtain ⟨n', hd⟩ := md.def_
    have aArg : ∀ t ∈ args, Arg t := fun t ht => by
      rw [md.args_] at ht; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; trivial
    rw [callDef_sat hD hs.ctx (defs_look hF hd) aArg (by simpa using aArg)]
    simp only [List.mem_singleton, exists_eq_left]
    have row : ∀ {ρ' ν}, Rep w2 feQ ρ' ν → (args.map (tval ρ') = args.map (tval ρ) ↔ ∀ v ∈ minusVars s feQ y, hold ν v = hold μ v) := by
      intro ρ' ν r'
      rw [md.args_, List.map_map, List.map_map, List.map_inj_left]
      refine forall_congr' fun v => imp_congr_right fun hv => ?_
      obtain ⟨h1, h2'⟩ := List.mem_filter.mp hv
      simp only [Bool.and_eq_true] at h2'
      obtain ⟨x, n4⟩ := md.named v hv
      obtain ⟨f, l⟩ := has_iff.mp h2'.1
      obtain ⟨x', n2, _⟩ := hQ.look l
      have hv1 := has_iff.mpr ⟨_, sT v h1⟩
      show ρ' (valOf w4.s v) = ρ (valOf w4.s v) ↔ _
      rw [n4.val, (r'.le le3).val h2'.1 n4, (r.le le04).val hv1 n4]
    constructor
    · rintro ⟨ρ', h1, h2'⟩
      rw [gsatL_order, gsatL_append] at h1
      obtain ⟨ν, hν, r'⟩ := hB.sound ρ' h1.1
      refine ⟨ν, hν, fun p hp => ?_, (row r').mp h2'⟩
      have k := (way_sem hy nd psArg ρ').mp h1.2 p hp
      obtain ⟨l, _, _⟩ := pm.mp ⟨p.2.1, hp⟩
      obtain ⟨_, _, _, m'⟩ := r'.ent _ _ l
      rw [m'] at k
      simpa [mark] using k.symm
    · rintro ⟨ν, hν, h1, h2'⟩
      obtain ⟨ρ', k1, r'⟩ := hB.compl ν hν
      refine ⟨ρ', ?_, (row r').mpr h2'⟩
      rw [gsatL_order, gsatL_append]
      refine ⟨k1, (way_sem hy nd psArg ρ').mpr fun p hp => ?_⟩
      obtain ⟨l, _, _⟩ := pm.mp ⟨p.2.1, hp⟩
      obtain ⟨_, _, _, m'⟩ := r'.ent _ _ l
      rw [m', h1 p hp]; rfl
  have bnd : ∀ {y ν}, y ∈ presence ps → ν ∈ B → (∀ p ∈ ps, (List.lookup p.1 y.1).isNone = (at_ ν p.1).isSome) →
      ∀ v ∈ s, v ∈ minusVars s feQ y ↔ ∃ u, at_ ν v = some u := by
    intro y ν hy hν h v hv
    simp only [minusVars, List.mem_filter, hv, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2'⟩
      obtain ⟨f, l⟩ := has_iff.mp h1
      by_cases e : f = tt
      · subst e; exact hB.certain hν v l
      · obtain ⟨x, hx⟩ := pm.mpr ⟨l, hv, e⟩
        have := h _ hx; dsimp only at this; rw [h2'] at this
        exact Option.isSome_iff_exists.mp this.symm
    · rintro ⟨u, hu⟩
      have h1 : feQ.has v = true := by
        cases e : feQ.has v with
        | true => rfl
        | false => rw [hB.out hν e] at hu; cases hu
      refine ⟨h1, ?_⟩
      cases e : List.lookup v y.1 with
      | none => rfl
      | some x =>
        obtain ⟨f, hm⟩ := (presence_way ps y hy).sub v x e
        have := h _ hm; dsimp only at this; rw [e, hu] at this; cases this
  refine hG.keep le4 fun μ hμ ρ r => ?_
  have goal : (GSatL V D sc ρ nots.flatten ↔ ∀ b ∈ B, ¬ (compat μ b = true ∧ ∃ v t u, at_ μ v = some t ∧ at_ b v = some u)) := by
    rw [gsatL_iff]
    constructor
    · intro h b hb ⟨hc, v, t, u, h1, h2'⟩
      obtain ⟨y, hy, hP⟩ := way_all (fun v => (at_ b v).isSome) ps nd
      have k := bnd hy hb hP
      have hv := (k v (inS hμ hb h1 h2')).mpr ⟨u, h2'⟩
      obtain ⟨j, args, md, hm'⟩ := are.1 y hy (List.ne_nil_of_mem hv)
      have := h _ (List.mem_flatten.mpr ⟨_, hm', List.mem_singleton.mpr rfl⟩)
      refine this ⟨(call hy md hμ r).mpr ⟨b, hb, hP, fun v' hv' => ?_⟩, trivial⟩
      have hs1 := (List.mem_filter.mp hv').1
      obtain ⟨u', e1⟩ := (k v' hs1).mp hv'
      obtain ⟨t', e2⟩ := r.sure (sT v' hs1)
      simp only [hold, e1, e2, (compat_iff (hG.func μ hμ)).mp hc v' t' u' e2 e1]
    · intro h x hx
      obtain ⟨gs, hgs, hx⟩ := List.mem_flatten.mp hx
      rcases are.2 gs hgs with rfl | ⟨y, hy, j, args, md, rfl⟩
      · simp at hx
      · rw [List.mem_singleton] at hx; subst hx
        intro ⟨hc, _⟩
        obtain ⟨b, hb, hP, he⟩ := (call hy md hμ r).mp hc
        have k := bnd hy hb hP
        have eq : ∀ v ∈ minusVars s feQ y, ∃ t, at_ μ v = some t ∧ at_ b v = some t := fun v hv => by
          have hs1 := (List.mem_filter.mp hv).1
          obtain ⟨u, e1⟩ := (k v hs1).mp hv
          obtain ⟨t, e2⟩ := r.sure (sT v hs1)
          have := he v hv
          simp only [hold, e1, e2, Option.getD_some] at this
          exact ⟨t, e2, by rw [e1, this]⟩
        refine h b hb ⟨(compat_iff (hG.func μ hμ)).mpr fun v t u h1 h2' => ?_, ?_⟩
        · obtain ⟨t', e1, e2⟩ := eq v ((k v (inS hμ hb h1 h2')).mpr ⟨u, h2'⟩)
          rw [h1] at e1; rw [h2'] at e2; cases e1; cases e2; rfl
        · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ md.ne
          obtain ⟨t, e1, e2⟩ := eq v hv
          exact ⟨v, t, t, e1, e2⟩
  rw [goal]
  have := mem μ
  simp only [minusS, List.mem_filter, hμ, true_and] at this
  exact this.symm
end

end Metastrudel.Frontend.Sparql
