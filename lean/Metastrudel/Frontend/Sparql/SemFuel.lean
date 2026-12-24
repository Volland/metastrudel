import Metastrudel.Frontend.Sparql.SemMinus

/-!
# What the reference evaluator depends on

Task 4.1 (add-query-frontends-proofs), part B. Two facts about the reference alone. Fuel past what
the syntax needs changes nothing (`eval_fuel`). And evaluation depends only on the variables an
element mentions (`eval_agree`): the translator gives an optional part and an `EXISTS` group those
variables only, while the reference starts from the whole solution.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref

theorem evL_pos (g : List Elt) : 1 ≤ evL g := by cases g <;> simp [evL]
theorem evE_filters {g : List Elt} : ∀ f ∈ filtersOf g, evE f + 2 ≤ evL g := by
  induction g with
  | nil => simp [filtersOf]
  | cons e es ih =>
    intro f hf
    cases e with
    | filter x =>
      simp only [filtersOf, List.filterMap_cons, List.mem_cons] at hf
      simp only [evL, evElt]
      rcases hf with rfl | hf
      · omega
      · have := ih f hf; omega
    | _ =>
      have := ih f (by simpa [filtersOf] using hf)
      simp only [evL]; omega

/-- **Fuel past what the syntax needs changes nothing.** -/
theorem eval_fuel (c : Ctx) : ∀ m m' : Nat,
    (∀ g μ e, evE e ≤ m → evE e ≤ m' → evalExpr m c g μ e = evalExpr m' c g μ e) ∧
    (∀ g G e, evElt e ≤ m → evElt e ≤ m' → evalElt m c g G e = evalElt m' c g G e) ∧
    (∀ g G es, evL es ≤ m → evL es ≤ m' → evalElts m c g G es = evalElts m' c g G es) ∧
    (∀ g es, evL es + 1 ≤ m → evL es + 1 ≤ m' → evalGroup m c g es = evalGroup m' c g es) ∧
    (∀ g gs, evGs gs ≤ m → evGs gs ≤ m' → evalGroups m c g gs = evalGroups m' c g gs)
  | 0, m' => ⟨fun _ _ e h => by cases e <;> simp [evE] at h, fun _ _ e h => by cases e <;> simp [evElt] at h,
      fun _ _ es h => by cases es <;> simp [evL] at h, fun _ _ h => by simp at h,
      fun _ gs h _ => by cases gs with
        | nil => cases m' <;> simp [evalGroups]
        | cons _ _ => simp [evGs] at h⟩
  | m + 1, 0 => ⟨fun _ _ e _ h => by cases e <;> simp [evE] at h, fun _ _ e _ h => by cases e <;> simp [evElt] at h,
      fun _ _ es _ h => by cases es <;> simp [evL] at h, fun _ _ _ h => by simp at h,
      fun _ gs _ h => by cases gs with
        | nil => simp [evalGroups]
        | cons _ _ => simp [evGs] at h⟩
  | m + 1, m' + 1 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := eval_fuel c m m'
    have flt : ∀ (g : List Triple) (gp : List Elt) (B : List Sol), evL gp ≤ m + 1 → evL gp ≤ m' + 1 →
        (B.filter fun μ => (filtersOf gp).all fun f => evalExpr m c g μ f == .true) =
        B.filter fun μ => (filtersOf gp).all fun f => evalExpr m' c g μ f == .true := fun g gp B h h' => by
      refine List.filter_congr fun μ _ => ?_
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun f => imp_congr_right fun hf => ?_
      have := evE_filters f hf
      rw [i1 g μ f (by omega) (by omega)]
    refine ⟨fun g μ e h h' => ?_, fun g G e h h' => ?_, fun g G es h h' => ?_, fun g es h h' => ?_, fun g gs h h' => ?_⟩
    · cases e with
      | or a b => simp only [evE] at h h'; simp only [evalExpr]; rw [i1 g μ a (by omega) (by omega), i1 g μ b (by omega) (by omega)]
      | and a b => simp only [evE] at h h'; simp only [evalExpr]; rw [i1 g μ a (by omega) (by omega), i1 g μ b (by omega) (by omega)]
      | not a => simp only [evE] at h h'; simp only [evalExpr]; rw [i1 g μ a (by omega) (by omega)]
      | cmp _ _ _ _ => rfl
      | bound _ _ => rfl
      | «exists» neg gp sp =>
        simp only [evE] at h h'; simp only [evalExpr]
        rw [i3 g _ gp (by omega) (by omega), flt g gp _ (by omega) (by omega)]
    · cases e with
      | filter _ => rfl
      | triple _ _ _ => rfl
      | union gs => simp only [evElt] at h h'; simp only [evalElt]; rw [i5 g gs (by omega) (by omega)]
      | optional gp sp =>
        simp only [evElt] at h h'; simp only [evalElt]
        rw [i3 g _ gp (by omega) (by omega)]
        congr 1; funext a; rw [flt g gp _ (by omega) (by omega)]
      | minus gp sp => simp only [evElt] at h h'; simp only [evalElt]; rw [i4 g gp (by omega) (by omega)]
      | graph nd gp sp =>
        simp only [evElt] at h h'
        have : ∀ tr, evalGroup m c tr gp = evalGroup m' c tr gp := fun tr => i4 tr gp (by omega) (by omega)
        cases nd <;> simp only [evalElt, this]
    · cases es with
      | nil => rfl
      | cons e es => simp only [evL] at h h'; simp only [evalElts]; rw [i2 g G e (by omega) (by omega), i3 g _ es (by omega) (by omega)]
    · simp only [evalGroup]; rw [i3 g _ es (by omega) (by omega), flt g es _ (by omega) (by omega)]
    · cases gs with
      | nil => rfl
      | cons x gs => simp only [evGs] at h h'; simp only [evalGroups]; rw [i4 g x (by omega) (by omega), i5 g gs (by omega) (by omega)]

/-! ## Only the mentioned variables matter -/

/-- Two solutions that agree on the variables `P`. -/
structure Ag (P : String → Prop) (a b : Sol) : Prop where
  fa : Fun a
  fb : Fun b
  eq : ∀ v, P v → at_ a v = at_ b v

/-- Two lists of solutions that stand for each other on the variables `P`. -/
def Sim (P : String → Prop) (G G' : List Sol) : Prop := (∀ a ∈ G, ∃ b ∈ G', Ag P a b) ∧ ∀ b ∈ G', ∃ a ∈ G, Ag P a b

def OAg (P : String → Prop) : Option Sol → Option Sol → Prop
  | some a, some b => Ag P a b
  | none, none => True
  | _, _ => False

section
variable {P : String → Prop} {G G' : List Sol} {a b : Sol}

theorem Ag.symm (h : Ag P a b) : Ag P b a := ⟨h.fb, h.fa, fun v hv => (h.eq v hv).symm⟩
theorem Sim.symm (h : Sim P G G') : Sim P G' G :=
  ⟨fun b hb => by obtain ⟨a, ha, k⟩ := h.2 b hb; exact ⟨a, ha, k.symm⟩, fun a ha => by obtain ⟨b, hb, k⟩ := h.1 a ha; exact ⟨b, hb, k.symm⟩⟩
theorem Sim.one (h : Ag P a b) : Sim P [a] [b] := ⟨by simpa using h, by simpa using h⟩
theorem Sim.nil : Sim P [] [] := ⟨by simp, by simp⟩
theorem Sim.empty (h : Sim P G G') : G.isEmpty = G'.isEmpty := by
  cases G with
  | nil => cases G' with
    | nil => rfl
    | cons b _ => obtain ⟨_, k, _⟩ := h.2 b (by simp); simp at k
  | cons a _ => cases G' with
    | nil => obtain ⟨_, k, _⟩ := h.1 a (by simp); simp at k
    | cons _ _ => rfl

theorem Sim.flatMap (h : Sim P G G') {f f' : Sol → List Sol} (hf : ∀ a b, Ag P a b → Sim P (f a) (f' b)) :
    Sim P (G.flatMap f) (G'.flatMap f') := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, hb, k⟩ := h.1 a ha
    obtain ⟨y, hy, k⟩ := (hf a b k).1 x hx
    exact ⟨y, List.mem_flatMap.mpr ⟨b, hb, hy⟩, k⟩
  · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a, ha, k⟩ := h.2 b hb
    obtain ⟨y, hy, k⟩ := (hf a b k).2 x hx
    exact ⟨y, List.mem_flatMap.mpr ⟨a, ha, hy⟩, k⟩

theorem Sim.filter (h : Sim P G G') {q q' : Sol → Bool} (hq : ∀ a b, Ag P a b → q a = q' b) : Sim P (G.filter q) (G'.filter q') := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨ha, k⟩ := List.mem_filter.mp ha
    obtain ⟨b, hb, e⟩ := h.1 a ha
    exact ⟨b, List.mem_filter.mpr ⟨hb, by rw [← hq a b e]; exact k⟩, e⟩
  · obtain ⟨hb, k⟩ := List.mem_filter.mp hb
    obtain ⟨a, ha, e⟩ := h.2 b hb
    exact ⟨a, List.mem_filter.mpr ⟨ha, by rw [hq a b e]; exact k⟩, e⟩

theorem Sim.filterMap {α : Type} {f f' : α → Option Sol} (h : ∀ x, OAg P (f x) (f' x)) (l : List α) : Sim P (l.filterMap f) (l.filterMap f') := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp ha
    have := h x; rw [e] at this
    cases e' : f' x with
    | none => rw [e'] at this; exact this.elim
    | some b => rw [e'] at this; exact ⟨b, List.mem_filterMap.mpr ⟨x, hx, e'⟩, this⟩
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hb
    have := h x; rw [e] at this
    cases e' : f x with
    | none => rw [e'] at this; exact this.elim
    | some a => rw [e'] at this; exact ⟨a, List.mem_filterMap.mpr ⟨x, hx, e'⟩, this⟩

theorem OAg.bind {o o' : Option Sol} (h : OAg P o o') {f f' : Sol → Option Sol} (hf : ∀ a b, Ag P a b → OAg P (f a) (f' b)) :
    OAg P (o.bind f) (o'.bind f') := by
  cases o <;> cases o' <;> first | exact h.elim | trivial | exact hf _ _ h

theorem unify_ag (c : Ctx) (h : Ag P a b) {n : Node} (t : Term) (hn : ∀ v ∈ nodeVars n, P v) : OAg P (unify c a n t) (unify c b n t) := by
  cases n with
  | var v sp =>
    have e := h.eq v (hn v (by simp [nodeVars]))
    simp only [at_] at e
    simp only [unify, e]
    cases l : List.lookup v b with
    | some u =>
      dsimp only
      split
      · exact h
      · trivial
    | none =>
      have fa : unify c a (.var v sp) t = some (a ++ [(v, t)]) := by simp only [unify, e, l]
      have fb : unify c b (.var v sp) t = some (b ++ [(v, t)]) := by simp only [unify, l]
      refine ⟨h.fa.unify fa, h.fb.unify fb, fun u hu => ?_⟩
      have := h.eq u hu
      simp only [at_, lookup_append] at this ⊢; rw [this]
  | iri s _ =>
    simp only [unify]
    split
    · split
      · exact h
      · trivial
    · trivial
  | lit l _ =>
    simp only [unify]
    split
    · split
      · exact h
      · trivial
    · trivial

theorem triple_ag (c : Ctx) (g : List Triple) (h : Ag P a b) {s o : Node} {vb : Verb} (hs : ∀ v ∈ nodeVars s, P v) (hv : ∀ v ∈ verbVars vb, P v)
    (ho : ∀ v ∈ nodeVars o, P v) : Sim P (evalTriple c g a s vb o) (evalTriple c g b s vb o) := by
  cases vb with
  | a _ =>
    refine Sim.filterMap (fun t => ?_) _
    cases t.p with
    | typ => exact (unify_ag c h _ hs).bind fun _ _ k => unify_ag c k _ ho
    | link _ => trivial
  | var v _ =>
    refine Sim.filterMap (fun t => ?_) _
    cases t.p with
    | typ => trivial
    | link _ => exact (unify_ag c h _ hs).bind fun _ _ k => (unify_ag c k _ (by simpa [nodeVars, verbVars] using hv)).bind fun _ _ k => unify_ag c k _ ho
  | path p => exact Sim.filterMap (fun ⟨x, y⟩ => (unify_ag c h _ hs).bind fun _ _ k => unify_ag c k _ ho) _

theorem compat_ag (h : Ag P a b) {m : Sol} (hd : Dom P m) : compat a m = compat b m := by
  rw [Bool.eq_iff_iff, compat_iff h.fa, compat_iff h.fb]
  refine forall_congr' fun v => forall_congr' fun t => forall_congr' fun u => ⟨fun k e1 e2 => k ?_ e2, fun k e1 e2 => k ?_ e2⟩
  · rw [h.eq v (hd v u e2)]; exact e1
  · rw [← h.eq v (hd v u e2)]; exact e1

theorem merge_ag (h : Ag P a b) {m : Sol} (hm : Fun m) : Ag P (merge a m) (merge b m) :=
  ⟨h.fa.merge hm, h.fb.merge hm, fun v hv => by rw [at_merge, at_merge, h.eq v hv]⟩

/-- Joining two solutions that agree with the same list. -/
theorem join_ag (h : Ag P a b) {B : List Sol} (hB : ∀ m ∈ B, Fun m ∧ Dom P m) :
    Sim P ((B.filter (compat a)).map (merge a)) ((B.filter (compat b)).map (merge b)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm, k⟩ := List.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := hB m hm
    first
    | exact ⟨_, List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by rw [← compat_ag h h2]; exact k⟩, rfl⟩, merge_ag h h1⟩
    | exact ⟨_, List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by rw [compat_ag h h2]; exact k⟩, rfl⟩, merge_ag h h1⟩
end

theorem lvE_filter {gp : List Elt} {v : String} {f : Expr} (hf : f ∈ filtersOf gp) (hv : v ∈ lvE f) : v ∈ lvG gp := by
  obtain ⟨e, he, k⟩ := List.mem_filterMap.mp hf
  cases e <;> simp at k
  subst k; exact mem_lvG.mpr ⟨_, he, by simpa [lvElt, leavesElt, lvE] using hv⟩

/-- **Evaluation depends only on the variables an element mentions**, and builds solutions with one
binding for each variable. -/
theorem eval_agree (c : Ctx) : ∀ m : Nat,
    (∀ (P : String → Prop) g a b e, Ag P a b → (∀ v ∈ lvE e, P v) → evalExpr m c g a e = evalExpr m c g b e) ∧
    (∀ (P : String → Prop) g G G' e, Sim P G G' → (∀ v ∈ lvElt e, P v) → Sim P (evalElt m c g G e) (evalElt m c g G' e)) ∧
    (∀ (P : String → Prop) g G G' es, Sim P G G' → (∀ v ∈ lvG es, P v) → Sim P (evalElts m c g G es) (evalElts m c g G' es)) ∧
    (∀ g es, ∀ μ ∈ evalGroup m c g es, Fun μ) ∧ (∀ g gs, ∀ μ ∈ evalGroups m c g gs, Fun μ)
  | 0 => ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp only [evalElt]; exact Sim.nil,
      fun _ _ _ _ es _ _ => by cases es <;> simp only [evalElts] <;> exact Sim.nil,
      fun _ _ _ h => by simp [evalGroup] at h, fun _ gs _ h => by cases gs <;> simp [evalGroups] at h⟩
  | m + 1 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := eval_agree c m
    have nilA : ∀ P : String → Prop, Sim P [([] : Sol)] [[]] := fun P => Sim.one ⟨Fun.nil, Fun.nil, fun _ _ => rfl⟩
    have flt : ∀ {P : String → Prop} {g : List Triple} {gp : List Elt} {a b : Sol}, Ag P a b → (∀ v ∈ lvG gp, P v) →
        ((filtersOf gp).all fun f => evalExpr m c g a f == .true) = (filtersOf gp).all fun f => evalExpr m c g b f == .true := fun h hv => by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall_congr' fun f => imp_congr_right fun hf => by rw [i1 _ _ _ _ f h fun v k => hv v (lvE_filter hf k)]
    have dG : ∀ {P : String → Prop} {g : List Triple} {gp : List Elt}, (∀ v ∈ lvG gp, P v) → ∀ μ ∈ evalGroup m c g gp, Fun μ ∧ Dom P μ :=
      fun hv μ hμ => ⟨i4 _ _ μ hμ, ((eval_dom c m).2.2.1 _ _ μ hμ).mono fun v k => hv v (scopeG_vars v _ k)⟩
    refine ⟨fun P g a b e h hv => ?_, fun P g G G' e h hv => ?_, fun P g G G' es h hv => ?_, fun g es μ hμ => ?_, fun g gs μ hμ => ?_⟩
    · cases e with
      | or x y | and x y =>
        simp only [lvE, leavesE, List.flatMap_append, List.mem_append] at hv
        simp only [evalExpr]
        rw [i1 P g a b x h fun v k => hv v (Or.inl k), i1 P g a b y h fun v k => hv v (Or.inr k)]
      | not x => simp only [evalExpr]; rw [i1 P g a b x h (by simpa [lvE, leavesE] using hv)]
      | cmp op x y sp =>
        simp only [lvE, leavesE, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, (nodeLeaf _).1] at hv
        have nv : ∀ n : Node, (∀ v ∈ nodeVars n, P v) → nodeVal c a n = nodeVal c b n := fun n hn => by
          cases n with
          | var v _ => exact h.eq v (hn v (by simp [nodeVars]))
          | _ => rfl
        simp only [evalExpr]
        rw [nv x fun v k => hv v (Or.inl k), nv y fun v k => hv v (Or.inr k)]
      | bound v sp =>
        have := h.eq v (hv v (by simp [lvE, leavesE, leafVars]))
        simp only [at_] at this
        simp only [evalExpr, this]
      | «exists» neg gp sp =>
        have hv' : ∀ v ∈ lvG gp, P v := by simpa [lvE, leavesE, lvG] using hv
        simp only [evalExpr]
        rw [((i3 P g [a] [b] gp (Sim.one h) hv').filter fun x y k => flt k hv').empty]
    · cases e with
      | filter _ => simp only [evalElt]; exact h
      | triple s p o =>
        simp only [evalElt]
        have sc : ∀ v ∈ scopeE (.triple s p o), P v := fun v k => hv v (scopeE_vars v _ k)
        simp only [scopeE, patElt, inScope, List.nil_append, List.mem_append] at sc
        exact h.flatMap fun a b k => triple_ag c g k (fun v k => sc v (Or.inl (Or.inl k))) (fun v k => sc v (Or.inl (Or.inr k))) fun v k => sc v (Or.inr k)
      | union gs =>
        simp only [evalElt]
        refine h.flatMap fun a b k => join_ag k fun μ hμ => ⟨i5 g gs μ hμ, ((eval_dom c m).2.2.2 g gs μ hμ).mono fun v ⟨es, he, kv⟩ => hv v ?_⟩
        exact scopeGs_vars v gs ⟨es, he, by rw [patG_scope']; exact kv⟩
      | optional gp sp =>
        have hv' : ∀ v ∈ lvG gp, P v := by simpa [lvElt, leavesElt, lvG] using hv
        simp only [evalElt]
        refine h.flatMap fun a b k => ?_
        have inner : ∀ μ ∈ evalElts m c g [[]] gp, Fun μ ∧ Dom P μ := fun μ hμ => by
          obtain ⟨_, _, k⟩ := (i3 P g _ _ gp (nilA P) hv').1 μ hμ
          exact ⟨k.fa, (eval_dom c m).2.1 g _ gp P (by simp [Dom.nil]) (fun v k => hv' v (scopeG_vars v _ k)) μ hμ⟩
        have bs := (join_ag k inner).filter (q := fun x => (filtersOf gp).all fun f => evalExpr m c g x f == .true)
          (q' := fun x => (filtersOf gp).all fun f => evalExpr m c g x f == .true) fun x y k => flt k hv'
        rw [bs.empty]
        split
        · exact Sim.one k
        · exact bs
      | minus gp sp =>
        have hv' : ∀ v ∈ lvG gp, P v := by simpa [lvElt, leavesElt, lvG] using hv
        simp only [evalElt, minusS]
        refine h.filter fun a b k => ?_
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun x => imp_congr_right fun hx => ?_
        obtain ⟨_, dx⟩ := dG hv' x hx
        have : (a.any fun p => (List.lookup p.1 x).isSome) = b.any fun p => (List.lookup p.1 x).isSome := by
          have go : ∀ {a b : Sol}, Ag P a b → (a.any fun p => (List.lookup p.1 x).isSome) = true → (b.any fun p => (List.lookup p.1 x).isSome) = true := by
            intro a b k h
            obtain ⟨⟨v, t⟩, h1, h2⟩ := List.any_eq_true.mp h
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
            have e := k.fa v t h1
            rw [k.eq v (dx v u hu)] at e
            exact List.any_eq_true.mpr ⟨_, mem_of_at e, h2⟩
          rw [Bool.eq_iff_iff]; exact ⟨go k, go k.symm⟩
        rw [compat_ag k dx, this]
      | graph nd gp sp =>
        simp only [lvElt, leavesElt, List.flatMap_cons, List.mem_append, (nodeLeaf _).1] at hv
        have hv' : ∀ v ∈ lvG gp, P v := fun v k => hv v (Or.inr k)
        cases nd with
        | iri s _ =>
          simp only [evalElt]
          split
          · split
            · exact h.flatMap fun a b k => join_ag k (dG hv')
            · exact Sim.nil
          · exact Sim.nil
        | var u _ =>
          simp only [evalElt]
          refine h.flatMap fun a b k => join_ag k fun μ hμ => ?_
          obtain ⟨⟨cid, tr⟩, _, hμ⟩ := List.mem_flatMap.mp hμ
          obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hμ
          obtain ⟨h1, h2⟩ := dG hv' x hx
          exact ⟨h1.unify e, h2.ext (unify_ext e) fun v k => hv v (Or.inl (by simpa [nodeVars] using k))⟩
        | lit _ _ => simp only [evalElt]; exact Sim.nil
    · cases es with
      | nil => simp only [evalElts]; exact h
      | cons e es =>
        simp only [evalElts]
        exact i3 P g _ _ es (i2 P g G G' e h fun v k => hv v (mem_lvG.mpr ⟨e, by simp, k⟩)) fun v k => by
          obtain ⟨x, hx, k⟩ := mem_lvG.mp k; exact hv v (mem_lvG.mpr ⟨x, List.mem_cons_of_mem _ hx, k⟩)
    · simp only [evalGroup] at hμ
      obtain ⟨_, _, k⟩ := (i3 (fun _ => True) g _ _ es (nilA _) fun _ _ => trivial).1 μ (List.mem_filter.mp hμ).1
      exact k.fa
    · cases gs with
      | nil => simp [evalGroups] at hμ
      | cons x gs => simp only [evalGroups, List.mem_append] at hμ; exact hμ.elim (i4 g x μ) (i5 g gs μ)

end Metastrudel.Frontend.Sparql
