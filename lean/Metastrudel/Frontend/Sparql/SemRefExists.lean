import Metastrudel.Frontend.Sparql.SemOptElt

/-!
# What `EXISTS` asks of the reference

Task 4.1 (add-query-frontends-proofs), part B. A group evaluated from many solutions is the group
evaluated from each (`elts_linear`), a solution only gains bindings (`elts_ext`) and binds what the
pattern makes certain (`eval_certain`). So the optional parts `dropOptionals` removes do not change
whether an `EXISTS` group has a solution (`drop_empty`), and a group of triple patterns may be
evaluated alone and compared afterwards (`tf_match`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Frontend.Sparql.Ref

variable {c : Ctx} {d : List Triple}

/-! ## From one solution at a time -/

theorem elt_linear (m : Nat) (G : List Sol) (e : Elt) (x : Sol) : x ∈ evalElt m c d G e ↔ ∃ a ∈ G, x ∈ evalElt m c d [a] e := by
  cases m with
  | zero => simp [evalElt]
  | succ m =>
    cases e with
    | filter _ => simp [evalElt]
    | triple s p o => simp [evalElt]
    | union gs => simp [evalElt, joinS]
    | optional g sp => simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left]
    | minus g sp => simp only [evalElt, minusS, List.mem_filter, List.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => ⟨x, h1, rfl, h2⟩, fun ⟨a, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩⟩
    | graph nd g sp =>
      cases nd with
      | iri i _ =>
        simp only [evalElt]
        split
        · split <;> simp [joinS]
        · simp
      | var v _ => simp only [evalElt, joinS, List.mem_flatMap, List.mem_singleton, exists_eq_left]
      | lit _ _ => simp [evalElt]

theorem elts_linear : ∀ (es : List Elt) (m : Nat) (G : List Sol) (x : Sol), x ∈ evalElts m c d G es ↔ ∃ a ∈ G, x ∈ evalElts m c d [a] es
  | es, 0, G, x => by cases es <;> simp [evalElts]
  | [], m + 1, G, x => by simp [evalElts]
  | e :: es, m + 1, G, x => by
    simp only [evalElts]
    rw [elts_linear es m]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨a, ha, hb⟩ := (elt_linear m G e b).mp hb
      exact ⟨a, ha, (elts_linear es m _ x).mpr ⟨b, hb, h⟩⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, h⟩ := (elts_linear es m _ x).mp h
      exact ⟨b, (elt_linear m G e b).mpr ⟨a, ha, hb⟩, h⟩

theorem SolLe.merge (a b : Sol) : SolLe a (merge a b) := fun v u h => by rw [at_merge, h]; rfl

theorem elt_ext {m : Nat} {a : Sol} {e : Elt} {x : Sol} (h : x ∈ evalElt m c d [a] e) : SolLe a x := by
  have jn : ∀ {B : List Sol}, x ∈ joinS [a] B → SolLe a x := fun h => by
    obtain ⟨a', ha, b, _, _, rfl⟩ := mem_joinS.mp h
    rw [List.mem_singleton] at ha; subst ha; exact SolLe.merge _ _
  cases m with
  | zero => simp [evalElt] at h
  | succ m =>
    cases e with
    | filter _ => simp only [evalElt, List.mem_singleton] at h; subst h; exact SolLe.refl _
    | triple s p o => simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left] at h; exact (evalTriple_sound h).1.le
    | union gs => simp only [evalElt] at h; exact jn h
    | optional g sp =>
      simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left] at h
      split at h
      · rw [List.mem_singleton] at h; subst h; exact SolLe.refl _
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1; exact SolLe.merge _ _
    | minus g sp => simp only [evalElt, minusS] at h; rw [List.mem_singleton.mp (List.mem_filter.mp h).1]; exact SolLe.refl _
    | graph nd g sp =>
      cases nd with
      | iri i _ =>
        simp only [evalElt] at h
        split at h
        · split at h
          · exact jn h
          · simp at h
        · simp at h
      | var v _ => simp only [evalElt] at h; exact jn h
      | lit _ _ => simp [evalElt] at h

theorem elts_ext : ∀ {es : List Elt} {m : Nat} {a x : Sol}, x ∈ evalElts m c d [a] es → SolLe a x
  | es, 0, a, x, h => by cases es <;> simp [evalElts] at h
  | [], m + 1, a, x, h => by simp only [evalElts, List.mem_singleton] at h; subst h; exact SolLe.refl _
  | e :: es, m + 1, a, x, h => by
    simp only [evalElts] at h
    obtain ⟨b, hb, h⟩ := (elts_linear es m _ x).mp h
    exact (elt_ext hb).trans (elts_ext h)

/-! ## Certain variables are bound -/

/-- `μ` binds every variable of `vs`. -/
def Bnds (μ : Sol) (vs : List String) : Prop := ∀ v ∈ vs, ∃ t, at_ μ v = some t

theorem Bnds.up {μ ν : Sol} {vs : List String} (h : Bnds μ vs) (l : SolLe μ ν) : Bnds ν vs := fun v hv => by
  obtain ⟨t, ht⟩ := h v hv; exact ⟨t, l v t ht⟩

theorem Bnds.right {a b : Sol} {vs : List String} (h : Bnds b vs) : Bnds (merge a b) vs := fun v hv => by
  obtain ⟨t, ht⟩ := h v hv
  rw [at_merge, ht]
  cases at_ a v with
  | none => exact ⟨t, rfl⟩
  | some u => exact ⟨u, rfl⟩

theorem nodeVal_binds {μ : Sol} {n : Node} {t : Term} (h : nodeVal c μ n = some t) : Bnds μ (nodeVars n) := fun v hv => by
  cases n with
  | var u _ => simp only [nodeVars, List.mem_singleton] at hv; subst hv; exact ⟨t, h⟩
  | _ => simp [nodeVars] at hv

theorem TripleHolds.binds {μ : Sol} {s o : Node} {p : Verb} (h : TripleHolds c d μ s p o) : Bnds μ (nodeVars s ++ verbVars p ++ nodeVars o) := by
  intro v hv
  simp only [List.mem_append] at hv
  cases p with
  | a _ =>
    obtain ⟨t, _, _, h1, h2⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nodeVal_binds h1 v hv
    · simp [verbVars] at hv
    · exact nodeVal_binds h2 v hv
  | var u _ =>
    obtain ⟨t, _, ty, _, h1, h2, h3⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nodeVal_binds h1 v hv
    · simp only [verbVars, List.mem_singleton] at hv; subst hv; exact ⟨_, h2⟩
    · exact nodeVal_binds h3 v hv
  | path _ =>
    obtain ⟨x, y, _, h1, h2⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nodeVal_binds h1 v hv
    · simp [verbVars] at hv
    · exact nodeVal_binds h2 v hv

theorem TripleHolds.mono {μ ν : Sol} (l : SolLe μ ν) {s o : Node} {p : Verb} (h : TripleHolds c d μ s p o) : TripleHolds c d ν s p o := by
  cases p with
  | a _ => obtain ⟨t, h0, h1, h2, h3⟩ := h; exact ⟨t, h0, h1, nodeVal_mono l h2, nodeVal_mono l h3⟩
  | var u _ => obtain ⟨t, h0, ty, h1, h2, h3, h4⟩ := h; exact ⟨t, h0, ty, h1, nodeVal_mono l h2, l _ _ h3, nodeVal_mono l h4⟩
  | path _ => obtain ⟨x, y, h1, h2, h3⟩ := h; exact ⟨x, y, h1, nodeVal_mono l h2, nodeVal_mono l h3⟩

theorem eval_certain : ∀ m : Nat,
    (∀ d G e, ∀ x ∈ evalElt m c d G e, Bnds x (certE e)) ∧ (∀ d G es, ∀ x ∈ evalElts m c d G es, Bnds x (es.flatMap certE)) ∧
    (∀ d es, ∀ x ∈ evalGroup m c d es, Bnds x (es.flatMap certE)) ∧ (∀ d gs, ∀ x ∈ evalGroups m c d gs, ∃ es ∈ gs, Bnds x (es.flatMap certE))
  | 0 => ⟨fun _ _ _ _ h => by simp [evalElt] at h, fun _ _ es _ h => by cases es <;> simp [evalElts] at h,
      fun _ _ _ h => by simp [evalGroup] at h, fun _ gs _ h => by cases gs <;> simp [evalGroups] at h⟩
  | m + 1 => by
    obtain ⟨i1, i2, i3, i4⟩ := eval_certain m
    refine ⟨fun d G e x h => ?_, fun d G es x h => ?_, fun d es x h => ?_, fun d gs x h => ?_⟩
    · cases e with
      | filter _ => intro v hv; simp [certE, patElt, Pat.certain] at hv
      | triple s p o =>
        rw [show certE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o by simp [certE, patElt, Pat.certain]]
        simp only [evalElt, List.mem_flatMap] at h
        obtain ⟨a, _, h⟩ := h; exact (evalTriple_sound h).2.binds
      | union gs =>
        simp only [evalElt] at h
        obtain ⟨a, _, b, hb, _, rfl⟩ := mem_joinS.mp h
        obtain ⟨es, he, k⟩ := i4 d gs b hb
        refine Bnds.right fun v hv => k v ?_
        rw [show certE (.union gs) = (patU gs).certain by simp [certE, patElt, Pat.certain]] at hv
        rw [← patG_cert]; exact (mem_patU_cert v gs hv).2 es he
      | optional _ _ => intro v hv; simp [certE, patElt, Pat.certain] at hv
      | minus _ _ => intro v hv; simp [certE, patElt, Pat.certain] at hv
      | graph nd g sp =>
        rw [show certE (.graph nd g sp) = nodeVars nd ++ (patG g).certain by simp [certE, patElt, Pat.certain, patG], patG_cert]
        cases nd with
        | iri i _ =>
          simp only [evalElt] at h
          split at h
          · split at h
            · obtain ⟨a, _, b, hb, _, rfl⟩ := mem_joinS.mp h
              simpa [nodeVars] using Bnds.right (i3 _ g b hb)
            · simp at h
          · simp at h
        | var u _ =>
          simp only [evalElt] at h
          obtain ⟨a, _, b, hb, _, rfl⟩ := mem_joinS.mp h
          obtain ⟨⟨cid, tr⟩, _, hb⟩ := List.mem_flatMap.mp hb
          obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp hb
          refine Bnds.right fun v hv => ?_
          rcases List.mem_append.mp hv with hv | hv
          · exact nodeVal_binds (c := c) (n := .var u default) (unify_sound e).1 v (by simpa [nodeVars] using hv)
          · exact (i3 tr g y hy).up (unify_sound e).2.1 v hv
        | lit _ _ => simp [evalElt] at h
    · cases es with
      | nil => intro v hv; simp at hv
      | cons e es =>
        simp only [evalElts] at h
        obtain ⟨b, hb, h'⟩ := (elts_linear es m _ x).mp h
        intro v hv
        rw [List.flatMap_cons, List.mem_append] at hv
        exact hv.elim ((i1 d G e b hb).up (elts_ext h') v) (i2 d _ es x h v)
    · simp only [evalGroup] at h; exact i2 d _ es x (List.mem_filter.mp h).1
    · cases gs with
      | nil => simp [evalGroups] at h
      | cons g gs =>
        simp only [evalGroups, List.mem_append] at h
        rcases h with h | h
        · exact ⟨g, by simp, i3 d g x h⟩
        · obtain ⟨es, he, k⟩ := i4 d gs x h; exact ⟨es, List.mem_cons_of_mem _ he, k⟩

/-! ## Dropped optional parts -/

theorem Ag.mono {P Q : String → Prop} {a b : Sol} (h : ∀ v, Q v → P v) (k : Ag P a b) : Ag Q a b := ⟨k.fa, k.fb, fun v hv => k.eq v (h v hv)⟩
theorem Sim.mono {P Q : String → Prop} {G G' : List Sol} (h : ∀ v, Q v → P v) (k : Sim P G G') : Sim Q G G' :=
  ⟨fun a ha => by obtain ⟨b, hb, e⟩ := k.1 a ha; exact ⟨b, hb, e.mono h⟩, fun b hb => by obtain ⟨a, ha, e⟩ := k.2 b hb; exact ⟨a, ha, e.mono h⟩⟩

theorem drop_sim (used : List String) : ∀ (es before : List Elt) (m m' : Nat) (G G' : List Sol), evL es ≤ m → evL (dropFrom used before es) ≤ m' →
    (∀ b ∈ G', Bnds b (before.flatMap certE)) → Sim (fun v => v ∈ used ∨ v ∈ lvG es) G G' →
    Sim (· ∈ used) (evalElts m c d G es) (evalElts m' c d G' (dropFrom used before es))
  | [], before, m, m', G, G', h, h', _, s => by
    simp only [dropFrom, evL] at h h' ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h'
    simp only [evalElts]; exact s.mono fun v hv => Or.inl hv
  | e :: es, before, m, m', G, G', h, h', hb, s => by
    simp only [evL] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    have e1 : ∀ v, v ∈ lvElt e → v ∈ lvG (e :: es) := fun v hv => mem_lvG.mpr ⟨e, by simp, hv⟩
    have e2 : ∀ v, v ∈ lvG es → v ∈ lvG (e :: es) := fun v hv => by
      obtain ⟨x, hx, k⟩ := mem_lvG.mp hv; exact mem_lvG.mpr ⟨x, List.mem_cons_of_mem _ hx, k⟩
    have keep : evL (e :: dropFrom used (before ++ [e]) es) ≤ m' →
        Sim (· ∈ used) (evalElts (m + 1) c d G (e :: es)) (evalElts m' c d G' (e :: dropFrom used (before ++ [e]) es)) := fun h' => by
      simp only [evL] at h'
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h')
      simp only [evalElts]
      rw [(eval_fuel c m' m).2.1 d G' e (by omega) (by omega)]
      refine drop_sim used es (before ++ [e]) m m' _ _ (by omega) (by omega) (fun b hb' v hv => ?_)
        (((eval_agree c m).2.1 _ d G G' e s fun v hv => Or.inr (e1 v hv)).mono fun v hv => hv.imp id (e2 v))
      rcases mem_snoc.mp hv with hv | hv
      · obtain ⟨a, ha, k⟩ := (elt_linear m G' e b).mp hb'
        exact (hb a ha).up (elt_ext k) v hv
      · exact (eval_certain m).1 d G' e b hb' v hv
    cases e with
    | optional gp sp =>
      simp only [dropFrom] at h' ⊢
      by_cases hk : ((groupVars gp).any fun v => used.contains v || (groupVars es).contains v && !(patG before).certain.contains v) = true
      · rw [ite_eq_left hk] at h' ⊢; exact keep h'
      · rw [ite_eq_right hk] at h' ⊢
        simp only [evalElts]
        refine drop_sim used es before m m' _ G' (by omega) h' hb ?_
        simp only [evElt] at h
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
        have hg : ∀ v ∈ lvG gp, v ∉ used ∧ (v ∈ lvG es → v ∈ before.flatMap certE) := fun v hv => by
          simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true', not_exists, not_and, not_or,
            mem_groupVars, patG_cert] at hk
          obtain ⟨h1, h2⟩ := hk v hv
          exact ⟨h1, fun h => by simpa using h2 h⟩
        -- each solution of the part keeps what the rest reads
        have one : ∀ a ∈ G, ∀ b ∈ G', Ag (fun v => v ∈ used ∨ v ∈ lvG (.optional gp sp :: es)) a b → ∀ x ∈ evalElt (m + 1) c d [a] (.optional gp sp),
            Ag (fun v => v ∈ used ∨ v ∈ lvG es) x b := by
          intro a ha b hb' k x hx
          simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left] at hx
          split at hx
          · rw [List.mem_singleton] at hx; subst hx; exact k.mono fun v hv => hv.imp id (e2 v)
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
            have hy := (List.mem_filter.mp hy).1
            have fy : Fun y := by
              obtain ⟨_, _, q⟩ := ((eval_agree c m).2.2.1 (fun _ => True) d [[]] [[]] gp (Sim.one ⟨Fun.nil, Fun.nil, fun _ _ => rfl⟩) fun _ _ => trivial).1 y hy
              exact q.fa
            have dy := (eval_dom c m).2.1 d [[]] gp (· ∈ gp.flatMap scopeE) (by simp [Dom.nil]) (fun _ h => h) y hy
            refine ⟨k.fa.merge fy, k.fb, fun v hv => ?_⟩
            rw [at_merge, k.eq v (hv.imp id (e2 v))]
            cases ey : at_ y v with
            | none => simp
            | some t =>
              obtain ⟨n1, n2⟩ := hg v (scopeG_vars v gp (dy v t ey))
              obtain ⟨u, hu⟩ := hb b hb' v (n2 (hv.resolve_left n1))
              rw [hu]; rfl
        have ne : ∀ a, ∃ x, x ∈ evalElt (m + 1) c d [a] (.optional gp sp) := fun a => by
          simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left]
          split
          · exact ⟨a, by simp⟩
          · rename_i hn; exact List.exists_mem_of_ne_nil _ fun e => hn (by rw [e]; rfl)
        refine ⟨fun x hx => ?_, fun b hb' => ?_⟩
        · obtain ⟨a, ha, hx⟩ := (elt_linear _ G _ x).mp hx
          obtain ⟨b, hb', k⟩ := s.1 a ha
          exact ⟨b, hb', one a ha b hb' k x hx⟩
        · obtain ⟨a, ha, k⟩ := s.2 b hb'
          obtain ⟨x, hx⟩ := ne a
          exact ⟨x, (elt_linear _ G _ x).mpr ⟨a, ha, hx⟩, one a ha b hb' k x hx⟩
    | _ => simp only [dropFrom, ite_true] at h' ⊢; exact keep h'

theorem Drops.filters {g g' : List Elt} (h : Drops g g') : filtersOf g' = filtersOf g := by
  induction h with
  | nil => rfl
  | keep e _ ih => cases e <;> simpa [filtersOf] using ih
  | drop _ _ _ ih => simpa [filtersOf] using ih

theorem Drops.evL {g g' : List Elt} (h : Drops g g') : Ref.evL g' ≤ Ref.evL g := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep e _ ih => simp only [Ref.evL]; omega
  | drop _ _ _ ih => simp only [Ref.evL]; omega

/-- The solutions of the group from `a` that its filters keep. -/
def kept (m : Nat) (c : Ctx) (d : List Triple) (a : Sol) (g : List Elt) : List Sol :=
  (evalElts m c d [a] g).filter fun x => (filtersOf g).all fun f => evalExpr m c d x f == .true

theorem all_agree {m : Nat} {g : List Elt} {P : String → Prop} {a b : Sol} (k : Ag P a b) (h : ∀ f ∈ filtersOf g, ∀ v ∈ lvE f, P v) :
    ((filtersOf g).all fun f => evalExpr m c d a f == .true) = (filtersOf g).all fun f => evalExpr m c d b f == .true := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun f => imp_congr_right fun hf => by rw [(eval_agree c m).1 _ d _ _ f k (h f hf)]

/-- **The optional parts an `EXISTS` drops** do not change whether it has a solution. -/
theorem drop_empty {m : Nat} {a : Sol} (fa : Fun a) {g : List Elt} (h : evL g ≤ m) : (kept m c d a g).isEmpty = (kept m c d a (dropOptionals g)).isEmpty := by
  have dr := dropOptionals_drops g
  have s := drop_sim (c := c) (d := d) ((filtersOf g).flatMap lvE) g [] m m [a] [a] h
    (Nat.le_trans (show evL (dropOptionals g) ≤ _ from dr.evL) h) (by intro b _ v hv; simp at hv) (Sim.one ⟨fa, fa, fun _ _ => rfl⟩)
  unfold kept
  rw [dr.filters]
  exact (Sim.filter (G' := evalElts m c d [a] (dropOptionals g)) s fun _ _ k => all_agree k fun f hf v hv => List.mem_flatMap.mpr ⟨f, hf, hv⟩).empty

/-- Only the mentioned variables of the start matter. -/
theorem kept_agree {m : Nat} {a b : Sol} {g : List Elt} (k : Ag (· ∈ lvG g) a b) : (kept m c d a g).isEmpty = (kept m c d b g).isEmpty :=
  (((eval_agree c m).2.2.1 _ d [a] [b] g (Sim.one k) fun _ h => h).filter fun _ _ k => all_agree k fun _ hf _ hv => lvE_filter hf hv).empty

/-! ## Groups of triple patterns -/

def Elt.simple : Elt → Bool
  | .triple _ _ _ | .filter _ => true
  | _ => false

def holds (c : Ctx) (d : List Triple) (x : Sol) : Elt → Prop
  | .triple s p o => TripleHolds c d x s p o
  | _ => True

theorem tf_sound : ∀ {es : List Elt} {m : Nat} {a x : Sol}, (∀ e ∈ es, e.simple = true) → x ∈ evalElts m c d [a] es →
    Extends a x (es.flatMap scopeE) ∧ ∀ e ∈ es, holds c d x e
  | es, 0, a, x, _, h => by cases es <;> simp [evalElts] at h
  | [], m + 1, a, x, _, h => by
    simp only [evalElts, List.mem_singleton] at h; subst h; exact ⟨⟨SolLe.refl _, fun _ _ => rfl, id⟩, by simp⟩
  | e :: es, m + 1, a, x, hs, h => by
    simp only [evalElts] at h
    obtain ⟨b, hb, h⟩ := (elts_linear es m _ x).mp h
    obtain ⟨k1, k2⟩ := tf_sound (fun e he => hs e (List.mem_cons_of_mem _ he)) h
    cases m with
    | zero => simp [evalElt] at hb
    | succ m =>
      have hs1 := hs e (by simp)
      cases e <;> simp [Elt.simple] at hs1
      · rename_i s p o
        simp only [evalElt, List.mem_flatMap, List.mem_singleton, exists_eq_left] at hb
        obtain ⟨j1, j2⟩ := evalTriple_sound hb
        have es' : scopeE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o := by simp [scopeE, patElt, inScope]
        rw [List.flatMap_cons, es']
        refine ⟨j1.trans k1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact j2.mono k1.le
        · exact k2 e he
      · simp only [evalElt, List.mem_singleton] at hb; subst hb
        rw [List.flatMap_cons, show ∀ f, scopeE (.filter f) = [] from fun _ => rfl, List.nil_append]
        refine ⟨k1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · trivial
        · exact k2 e he

theorem tf_complete : ∀ {es : List Elt} {m : Nat} {a x : Sol}, evL es ≤ m → (∀ e ∈ es, e.simple = true) → SolLe a x → (∀ e ∈ es, holds c d x e) →
    ∃ y ∈ evalElts m c d [a] es, SolLe y x
  | [], m, a, x, h, _, l, _ => by
    simp only [evL] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact ⟨a, by simp [evalElts], l⟩
  | e :: es, m, a, x, h, hs, l, hh => by
    simp only [evL] at h
    have := evElt_pos e
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    have st : ∃ b ∈ evalElt (m + 1) c d [a] e, SolLe b x := by
      have h1 := hs e (by simp)
      have h2 := hh e (by simp)
      cases e <;> simp [Elt.simple] at h1
      · obtain ⟨b, hb, k⟩ := evalTriple_complete l h2
        exact ⟨b, by simpa [evalElt] using hb, k⟩
      · exact ⟨a, by simp [evalElt], l⟩
    obtain ⟨b, hb, k⟩ := st
    obtain ⟨y, hy, k⟩ := tf_complete (m := m + 1) (by omega) (fun e he => hs e (List.mem_cons_of_mem _ he)) k fun e he => hh e (List.mem_cons_of_mem _ he)
    exact ⟨y, by simp only [evalElts]; exact (elts_linear es _ _ y).mpr ⟨b, hb, hy⟩, k⟩

theorem simple_cs {es : List Elt} (h : ∀ e ∈ es, e.simple = true) : es.flatMap certE = es.flatMap scopeE := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    have := h e (by simp)
    cases e <;> simp [Elt.simple] at this
    · simp [certE, scopeE, patElt, Pat.certain, inScope]
    · rfl

/-- **Triple patterns may be evaluated alone**: the solutions from `a` are those from nothing that agree with `a`. -/
theorem tf_match {m : Nat} {a : Sol} (fa : Fun a) {g : List Elt} (hm : evL g ≤ m) (hs : ∀ e ∈ g, e.simple = true)
    (hd : ∀ v t, at_ a v = some t → v ∈ g.flatMap scopeE) : (kept m c d a g).isEmpty = false ↔ ∃ x ∈ kept m c d [] g, SolLe a x := by
  have ag : ∀ {x y : Sol}, x ∈ evalElts m c d [a] g → y ∈ evalElts m c d [[]] g → SolLe y x → Ag (fun _ => True) x y := by
    intro x y hx hy l
    obtain ⟨x1, _⟩ := tf_sound hs hx
    obtain ⟨y1, _⟩ := tf_sound hs hy
    refine ⟨x1.func fa, y1.func Fun.nil, fun v _ => ?_⟩
    by_cases hv : v ∈ g.flatMap scopeE
    · obtain ⟨t, ht⟩ := (eval_certain m).2.1 d _ g y hy v (by rw [simple_cs hs]; exact hv)
      rw [ht, l v t ht]
    · rw [x1.same v hv, y1.same v hv]
      cases e : at_ a v with
      | none => rfl
      | some t => exact absurd (hd v t e) hv
  have fl : ∀ {x y : Sol}, Ag (fun _ => True) x y → ((filtersOf g).all fun f => evalExpr m c d x f == .true) = (filtersOf g).all fun f => evalExpr m c d y f == .true :=
    fun k => all_agree k fun _ _ _ _ => trivial
  rw [List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx, k⟩ := List.mem_filter.mp hx
    obtain ⟨x1, x2⟩ := tf_sound hs hx
    obtain ⟨y, hy, l⟩ := tf_complete (a := []) hm hs (fun _ _ h => by simp [at_] at h) x2
    have := ag hx hy l
    exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← fl this]; exact k⟩, fun v t h => by rw [← this.eq v trivial]; exact x1.le v t h⟩
  · rintro ⟨y, hy, l⟩
    obtain ⟨hy, k⟩ := List.mem_filter.mp hy
    obtain ⟨_, y2⟩ := tf_sound hs hy
    obtain ⟨x, hx, l'⟩ := tf_complete hm hs l y2
    obtain ⟨_, x2⟩ := tf_sound hs hx
    obtain ⟨z, hz, l2⟩ := tf_complete (a := []) hm hs (fun _ _ h => by simp [at_] at h) x2
    -- `x` and `y` bind the same variables
    have e : Ag (fun _ => True) x y := by
      obtain ⟨x1, _⟩ := tf_sound hs hx
      obtain ⟨y1, _⟩ := tf_sound hs hy
      refine ⟨x1.func fa, y1.func Fun.nil, fun v _ => ?_⟩
      by_cases hv : v ∈ g.flatMap scopeE
      · obtain ⟨t, ht⟩ := (eval_certain m).2.1 d _ g x hx v (by rw [simple_cs hs]; exact hv)
        rw [ht, l' v t ht]
      · rw [x1.same v hv, y1.same v hv]
        cases e : at_ a v with
        | none => rfl
        | some t => exact absurd (hd v t e) hv
    exact ⟨x, List.mem_filter.mpr ⟨hx, by rw [fl e]; exact k⟩⟩

end Metastrudel.Frontend.Sparql
