import Metastrudel.Frontend.Cypher.SemRef
import Metastrudel.Frontend.Cypher.GuardClause
import Metastrudel.Frontend.Sparql.SemGraph
import Metastrudel.Frontend.Sparql.SemFilter
import Metastrudel.Frontend.ValueOrder

/-!
# Property accesses mean what the reference says

Task 4.2 (add-query-frontends-proofs). `CS` relates the goals so far to the reference's rows: the
goals have the rows' non-null values as solutions, for the variables of the environment. A row may
carry property columns the environment has not; they are what an access would give (`PropOk`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)
open Metastrudel.Datalog.SatProof

abbrev Sols := List Sparql.Ref.Sol

/-- The non-null values a row gives the variables of `fe`. -/
def view (fe : FEnv) (μ : Row) : Sparql.Ref.Sol := fe.filterMap fun p => (val μ p.1).map (p.1, ·)

theorem at_view (μ : Row) (v : String) : ∀ fe : FEnv, at_ (view fe μ) v = if fe.has v = true then val μ v else none
  | [] => by simp [view, at_, FEnv.has]
  | (u, f) :: fe => by
    have ih := at_view μ v fe
    have hh : FEnv.has ((u, f) :: fe) v = (u == v || FEnv.has fe v) := rfl
    unfold view at_ at ih ⊢
    rw [List.filterMap_cons, hh]
    by_cases e : u = v
    · subst e
      cases h : val μ u with
      | none => simp only [Option.map_none, beq_self_eq_true, Bool.true_or, ite_true]; rw [ih, h]; simp
      | some t => simp [List.lookup]
    · have e1 : (u == v) = false := by simpa using e
      have e2 : (v == u) = false := by simpa using fun h => e h.symm
      rw [e1, Bool.false_or, ← ih]
      cases h : val μ u with
      | none => rfl
      | some t => simp [List.lookup_cons, e2]

theorem at_view_has {fe : FEnv} {μ : Row} {v : String} (h : fe.has v = true) : at_ (view fe μ) v = val μ v := by rw [at_view, ite_eq_left h]

theorem view_fun (fe : FEnv) (μ : Row) : Fun (view fe μ) := fun v t h => by
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
  obtain ⟨u, h, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  rw [at_view_has (List.any_eq_true.mpr ⟨p, hp, by simp⟩), h]

/-- A row has the variables of the environment and no other, its property columns apart. -/
structure RowOk (c : Ref.Ctx) (fe : FEnv) (μ : Row) : Prop where
  has : ∀ v, fe.has v = true → key μ v = true
  keys : ∀ v, key μ v = true → isPropKey v = false → fe.has v = true
  prop : PropOk c μ

/-- The goals `gs` with environment `fe` have the rows `R`. -/
structure CS (c : Ref.Ctx) (V : List Element) (D : Den) (sc : Scope) (w : W) (gs : List Goal) (fe : FEnv) (R : List Row) : Prop where
  gs : GS V D sc w gs fe (R.map (view fe))
  rows : ∀ μ ∈ R, RowOk c fe μ

variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {labels : List Id} {c : Ref.Ctx}

theorem CS.le {w w' : W} {gs : List Goal} {fe : FEnv} {R : List Row} (h : W.Le w w') (k : CS c V D sc w gs fe R) : CS c V D sc w' gs fe R :=
  ⟨k.gs.le h, k.rows⟩

theorem CS.mem {w : W} {gs : List Goal} {fe : FEnv} {R R' : List Row} (k : CS c V D sc w gs fe R) (h : ∀ μ, μ ∈ R' ↔ μ ∈ R) : CS c V D sc w gs fe R' :=
  ⟨k.gs.ext (fun μ hm => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm; exact ⟨_, List.mem_map.mpr ⟨r, (h r).mpr hr, rfl⟩, fun _ => rfl⟩)
    (fun μ hm => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm; exact ⟨_, List.mem_map.mpr ⟨r, (h r).mp hr, rfl⟩, fun _ => rfl⟩)
    fun μ hm => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; exact view_fun fe r, fun μ hm => k.rows μ ((h μ).mp hm)⟩

theorem GI.usesP {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) {x : Nat} (h : Uses w (pre ++ acc) fe x) : VarIn w fe x := by
  rcases h with h | h
  · rw [goalsV_append, List.mem_append] at h
    exact h.elim (fun h => g.vsp x (on_goalsV g.onp x h)) fun h => g.vs x (on_goalsV g.on x h)
  · rcases h with ⟨v, n, h⟩ | ⟨v, l⟩
    · exact VarIn.named hw n h
    · obtain ⟨_, _, e | ⟨b, e, k⟩⟩ := g.eo.look l
      · simp [tt] at e
      · cases e; exact VarIn.fr hw k

/-! ## One access -/

theorem propVal_some {k : String} (hs : SingleValued c k) {kid : Id} (hk : Ref.nameOf c k = some kid) {id : Id} {t : Term} :
    propVal c (some (.ref id)) k = some t ↔ ∃ x, t = .val x ∧ HasProp c id kid x := by
  have pv : propVal c (some (.ref id)) k = ((c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t).map fun p => Term.val p.2.2).head? := by
    simp only [propVal, hk]
  have mem : ∀ i t' x, (i, t', x) ∈ c.pg.props.filter (fun (e, t, _) => e == id && Ref.readsAs c kid t) ↔ (i, t', x) ∈ c.pg.props ∧ i = id ∧ Ref.readsAs c kid t' = true := by
    intro i t' x; rw [List.mem_filter]; simp
  rw [pv]
  cases hl : c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t with
  | nil =>
    simp only [List.map_nil, List.head?_nil, reduceCtorEq, false_iff]
    rintro ⟨x, _, t', h1, h2⟩
    have := (mem id t' x).mpr ⟨h1, rfl, h2⟩
    rw [hl] at this; cases this
  | cons y ys =>
    obtain ⟨i, t', x⟩ := y
    obtain ⟨h1, rfl, h2⟩ := (mem i t' x).mp (by rw [hl]; simp)
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨x, rfl, t', h1, h2⟩
    · rintro ⟨x', rfl, h⟩; rw [hs kid hk _ x x' ⟨t', h1, h2⟩ h]

theorem propVal_ref {o : Option Term} {k : String} {t : Term} (h : propVal c o k = some t) : ∃ id, o = some (.ref id) := by
  unfold propVal at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The goals of an access: the variable is bound to a node or relationship with the property. -/
theorem accGoals_sat (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) {k : String} (hk : Resolves env k) (hs : SingleValued c k)
    {ρ : Nat → Term} {x y : Nat} :
    GSatL V D sc ρ [linkGoal (idN env k) (.var x) (.var y), .call Eval.Builtin.le [.var y, .var y]] ↔ propVal c (some (ρ x)) k = some (ρ y) := by
  have le : GSat V D sc ρ (.call Eval.Builtin.le [.var y, .var y]) ↔ ∃ v, ρ y = .val v := by
    rw [show Eval.Builtin.le = cmpId .le from rfl, cmp_sat (show Arg (.var y) from trivial) (show Arg (.var y) from trivial)]
    simp only [tval]
    cases ρ y with
    | ref i => simp [Eval.cmp]
    | val v => simp [Eval.cmp, Value.cmp_refl]
  simp only [GSatL, and_true, le]
  constructor
  · rintro ⟨h, v, hv⟩
    obtain ⟨t, _, _, _, _, h1, _⟩ := (linkGoal_sat hf hk.ne (a := .var x) (b := .var y) trivial trivial).mp h
    have h1 : ρ x = .ref t.s := h1
    rw [h1, propVal_some hs (hk.nameOf hc)]
    exact ⟨v, hv, (prop_sat hf hc hk.ne h1 (o := .var y) trivial hv).mp h⟩
  · intro h
    obtain ⟨id, e⟩ := propVal_ref h
    have e := Option.some.inj e
    rw [e, propVal_some hs (hk.nameOf hc)] at h
    obtain ⟨v, hv, h⟩ := h
    exact ⟨(prop_sat hf hc hk.ne e (o := .var y) trivial hv).mpr h, v, hv⟩

/-- The matches of the optional part of an access. -/
def accT (c : Ref.Ctx) (v k : String) (a : Sparql.Ref.Sol) : List Sparql.Ref.Sol :=
  match propVal c (at_ a v) k with
  | some t => [a ++ [(propKey v k, t)]]
  | none => []

theorem access_step (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w w1 : W} (hw : w.Ok) (hw1 : w1.Ok) (le : W.Le w w1) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) {v k : String} (hv : fe.has v = true) (np : isPropKey v = false)
    (hk : Resolves env k) (hs : SingleValued c k) {q : List Goal × FEnv} (sh : AccShape env w w1 pre acc fe v k q) (hF : w1.s.defs.toList <+: F)
    {R : List Row} (cs : CS c V D sc w (pre ++ acc) fe R) :
    CS c V D sc w1 (pre ++ q.1) q.2 (R.flatMap fun μ => Ref.expandAccess c μ v k) := by
  rcases sh with ⟨rfl, h | h⟩ | ⟨hp, w5, f, xv, xk, left, n, h5, le5, le6, lf, nv, nk, dl, sh⟩
  · refine (cs.le le).mem fun μ => ?_
    have one : ∀ ν ∈ R, Ref.expandAccess c ν v k = [ν] := fun ν hν => by
      have := (cs.rows ν hν).has _ h
      unfold key at this
      unfold Ref.expandAccess; dsimp only; rw [ite_eq_left this]
    rw [List.mem_flatMap]
    exact ⟨fun ⟨ν, hν, h⟩ => by rw [one ν hν, List.mem_singleton] at h; exact h ▸ hν, fun h => ⟨μ, h, by rw [one μ h]; simp⟩⟩
  · rw [hv] at h; cases h
  have g5 := g.le hw h5 le5
  have hf5 := g5.eo
  have cs5 := cs.le le5
  have hF5 := le6.grows.defs.trans hF
  have lP : List.lookup v (fe.pick [v]) = some f := by rw [lookup_pick, ite_eq_left (by simp)]; exact lf
  have hP : FeOk w5 (fe.pick [v]) := hf5.pick (by simpa using hv) (by simp)
  have hPe : ∀ u f, List.lookup u (fe.pick [v]) = some f → List.lookup u fe = some f := fun u f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  have pk : propKey v k ≠ v := fun e => by rw [← e, propKey_isProp] at np; cases np
  have hasP : ∀ u, (fe.pick [v]).has u = true ↔ u = v := fun u => by
    rw [has_iff, lookup_pick]
    constructor
    · rintro ⟨f, l⟩; split at l
      · rename_i h; simpa using h
      · cases l
    · rintro rfl; exact ⟨f, by rw [ite_eq_left (by simp)]; exact lf⟩
  have noP : (fe.pick [v]).has (propKey v k) = false := by
    cases e : (fe.pick [v]).has (propKey v k) with
    | false => rfl
    | true => exact absurd ((hasP _).mp e) pk
  have hQ : FeOk w5 (fe.pick [v] ++ [(propKey v k, tt)]) := by
    refine hP.append ⟨by simp, fun p hp => ?_⟩ fun p hp => ?_ <;> rw [List.mem_singleton] at hp <;> subst hp
    · exact ⟨xk, nk, Or.inl rfl⟩
    · exact noP
  have lkQ : ∀ u, List.lookup u (fe.pick [v] ++ [(propKey v k, tt)]) = if u = v then some f else if u = propKey v k then some tt else none := fun u => by
    rw [lookup_append', lookup_pick]
    by_cases e : u = v
    · subst e; simp [lf]
    · by_cases e' : u = propKey v k
      · subst e'; simp [e, List.lookup]
      · simp [e, e', List.lookup, show (u == propKey v k) = false by simpa using e']
  -- the guard of the variable
  have gd : ∀ ρ, GSatL V D sc ρ (guards fe [v]) ↔ tval ρ f = .val (.bool true) := fun ρ => by
    rcases hf5.flag lf with rfl | ⟨b, rfl⟩
    · rw [guards_nil (by simp [lf])]; simp [GSatL, tval, tt]
    · have eg : guards fe [v] = [.call Eval.Builtin.eq [.var b, tt]] := by simp [guards, List.eraseDups_cons, lf, tt]
      rw [eg]; simp only [GSatL, and_true]; exact eqFlag_sat (show Arg (.var b) from trivial)
  have sA := pairs_arg hP
  have lefts : ∀ ρ, (∃ a ∈ R.map (view fe), ((pairs w5.s (fe.pick [v])).map (·.2)).map (tval ρ) = rowOf (fe.pick [v]) a) →
      GSat V D sc ρ (callDef left ((pairs w5.s (fe.pick [v])).map (·.2))) := by
    rintro ρ ⟨a, ha, e⟩
    rw [callDef_sat hD hsc (defs_look hF5 dl) sA (by simpa using sA)]
    obtain ⟨ρ', h1, r⟩ := cs5.gs.compl a ha
    refine ⟨_, List.mem_singleton.mpr rfl, ρ', (gsatL_order _).mpr ?_, ?_⟩
    · rcases closeWith_or pre ((pairs w5.s (fe.pick [v])).map (·.2)) acc with ⟨_, e⟩ | e <;> rw [e]
      · exact ((gsatL_append _ _).mp h1).2
      · exact h1
    · rw [e]; dsimp only; rw [rep_row hP (r.restr hPe), rowOf_restr]
  generalize hqg : callDef left ((pairs w5.s (fe.pick [v])).map (·.2)) :: (guards fe [v] ++ [linkGoal (idN env k) (.var xv) (.var xk), .call Eval.Builtin.le [.var xk, .var xk]]) = qg at sh
  have qgS : ∀ ρ, GSatL V D sc ρ qg ↔ GSat V D sc ρ (callDef left ((pairs w5.s (fe.pick [v])).map (·.2))) ∧ tval ρ f = .val (.bool true) ∧
      propVal c (some (ρ xv)) k = some (ρ xk) := fun ρ => by
    rw [← hqg]
    show _ ∧ GSatL V D sc ρ _ ↔ _
    rw [gsatL_append, gd, accGoals_sat hf hc hk hs]
  have rp : ∀ ρ (q : Sparql.Ref.Sol), tval ρ f = .val (.bool true) → (∀ u, at_ q u = if u = v then some (ρ xv) else if u = propKey v k then some (ρ xk) else none) →
      Rep w5 (fe.pick [v] ++ [(propKey v k, tt)]) ρ q := fun ρ q hfl hq => by
    refine ⟨fun u hu => ?_, fun u f' l => ?_⟩
    · rw [has_false, lkQ] at hu
      rw [hq]
      by_cases e : u = v
      · rw [ite_eq_left e] at hu; cases hu
      · rw [ite_eq_right e] at hu ⊢
        by_cases e' : u = propKey v k
        · rw [ite_eq_left e'] at hu; cases hu
        · rw [ite_eq_right e']
    · rw [lkQ] at l
      by_cases e : u = v
      · subst e; simp at l; subst l
        exact ⟨xv, nv, by simp [hold, hq], by rw [hfl]; simp [mark, hq]⟩
      · rw [ite_eq_right e] at l
        by_cases e' : u = propKey v k
        · subst e'; simp at l; subst l
          exact ⟨xk, nk, by simp [hold, hq, e], by simp [mark, hq, e, tt, tval]⟩
        · rw [ite_eq_right e'] at l; cases l
  have sh' : OptShape w5 w1 fe (fe.pick [v] ++ [(propKey v k, tt)]) (pre ++ acc) qg ((pairs w5.s (fe.pick [v])).map (·.2)) left [propKey v k] (pre ++ q.1, q.2) := by
    obtain ⟨bi, ex, opt, n1, n2, nZ, a1, a2, a3, a4, a5, a6⟩ := sh
    exact ⟨bi, ex, opt, n1, n2, nZ, a1, a2, a3, a4, a5, by rw [a6]; simp⟩
  have fe2 : ∃ bi, q.2 = fe ++ [(propKey v k, .var bi)] := by
    obtain ⟨bi, _, _, _, _, _, _, _, _, _, _, a6⟩ := sh
    have l : List.lookup (propKey v k) (fe.pick [v] ++ [(propKey v k, tt)]) = some tt := by rw [lkQ, ite_eq_right pk, ite_eq_left rfl]
    exact ⟨bi, by rw [a6]; dsimp only; rw [List.flatMap_cons, List.flatMap_nil, newF, l]; rfl⟩
  have has2 : ∀ u, q.2.has u = true ↔ fe.has u = true ∨ u = propKey v k := fun u => by
    obtain ⟨bi, e⟩ := fe2
    rw [e, show FEnv.has (fe ++ [(propKey v k, .var bi)]) u = (FEnv.has fe u || (propKey v k == u)) by simp [FEnv.has], Bool.or_eq_true, beq_iff_eq]
    exact or_congr Iff.rfl eq_comm
  have opt := optional_rows' (Q := fun q => ∃ ρ, GSatL V D sc ρ qg ∧ Rep w5 (fe.pick [v] ++ [(propKey v k, tt)]) ρ q) hD hsc h5 h5 hw1 (W.Le.refl _) le6
    (fun x hx => GI.usesP h5 g5 hx) (Nat.le_refl _) (Nat.le_refl _) hP hPe (fun u f' l => by rw [lookup_append', l]; rfl) hQ (by simp)
    (fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact hp)
    (fun u hu b l => by rw [List.mem_singleton] at hu; subst hu; rw [lkQ, ite_eq_right pk, ite_eq_left rfl] at l; simp [tt] at l)
    cs5.gs
    (fun ρ hρ => by
      obtain ⟨_, h2, _⟩ := (qgS ρ).mp hρ
      have r := rp ρ [(v, ρ xv), (propKey v k, ρ xk)] h2 fun u => by
        unfold at_
        by_cases e : u = v
        · subst e; simp [List.lookup]
        · by_cases e' : u = propKey v k
          · subst e'; simp [List.lookup, e, show (propKey v k == v) = false by simpa using pk]
          · simp [List.lookup, e, e', show (u == v) = false by simpa using e, show (u == propKey v k) = false by simpa using e']
      exact ⟨_, ⟨ρ, hρ, r⟩, r⟩)
    (fun _ h => h) (fun ρ args ha h => by
      -- the Call of the left side only depends on its arguments
      obtain ⟨a, ha', e⟩ := h
      rw [callDef_sat hD hsc (defs_look hF5 dl) ha (by simpa using sA)]
      obtain ⟨ρ', h1, r⟩ := cs5.gs.compl a ha'
      refine ⟨_, List.mem_singleton.mpr rfl, ρ', (gsatL_order _).mpr ?_, ?_⟩
      · rcases closeWith_or pre ((pairs w5.s (fe.pick [v])).map (·.2)) acc with ⟨_, e⟩ | e <;> rw [e]
        · exact ((gsatL_append _ _).mp h1).2
        · exact h1
      · rw [e]; dsimp only; rw [rep_row hP (r.restr hPe), rowOf_restr])
    (T := accT c v k)
    (fun a ha m hm => by
      unfold accT at hm
      split at hm
      · rw [List.mem_singleton] at hm; subst hm
        obtain ⟨μ, _, rfl⟩ := List.mem_map.mp ha
        intro u t h
        show List.lookup u (_ ++ _) = _
        rw [lookup_append]
        rcases List.mem_append.mp h with h | h
        · rw [show List.lookup u (view fe μ) = _ from view_fun fe μ u t h]; rfl
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          rw [show List.lookup (propKey v k) (view fe μ) = none by
            have := at_view μ (propKey v k) fe; rw [hp] at this; exact this]
          simp [List.lookup]
      · cases hm)
    (fun a ha q ⟨ρ, hρ, r⟩ ag => by
      obtain ⟨_, h2, h3⟩ := (qgS ρ).mp hρ
      obtain ⟨x, n, e1, e2⟩ := r.ent v f (by rw [lkQ, ite_eq_left rfl])
      unfold Named at n nv; rw [nv] at n; cases n
      obtain ⟨x, n, e3, e4⟩ := r.ent (propKey v k) tt (by rw [lkQ, ite_eq_right pk, ite_eq_left rfl])
      unfold Named at n nk; rw [nk] at n; cases n
      have b1 : at_ q v = some (ρ xv) := by
        rw [h2] at e2
        obtain ⟨t, ht⟩ : ∃ t, at_ q v = some t := by cases h : at_ q v with | some t => exact ⟨t, rfl⟩ | none => simp [mark, h] at e2
        rw [e1, ht]; simp [hold, ht]
      have b2 : at_ q (propKey v k) = some (ρ xk) := by
        obtain ⟨t, ht⟩ := mark_tt.mp e4; rw [e3, ht]; simp [hold, ht]
      have ea : at_ a v = some (ρ xv) := by rw [← ag v ((hasP v).mpr rfl), b1]
      refine ⟨a ++ [(propKey v k, ρ xk)], by unfold accT; rw [ea, h3]; simp, fun u hu => ?_, fun u hu => ?_⟩
      · rw [List.mem_singleton] at hu; subst hu
        rw [b2]; show List.lookup _ (_ ++ _) = _
        rw [lookup_append, show List.lookup (propKey v k) a = none from cs5.gs.out ha hp]; simp [List.lookup]
      · show List.lookup _ (_ ++ _) = _
        rw [lookup_append]; simp [List.lookup, show (u == propKey v k) = false by simpa using hu])
    (fun a ha m hm => by
      unfold accT at hm
      split at hm
      · rename_i t ht
        rw [List.mem_singleton] at hm; subst hm
        obtain ⟨id, ea⟩ := propVal_ref ht
        obtain ⟨ρ0, h1, r⟩ := cs5.gs.compl a ha
        have rP := r.restr hPe
        have old : ∀ u x, (fe.pick [v]).has u = true → Named w5 u x → x ≠ xk := fun u x hu n e => by
          subst e; exact pk ((h5.inj _ _ _ nk n).trans ((hasP u).mp hu))
        have rP' : Rep w5 (fe.pick [v]) (fun y => if y = xk then t else ρ0 y) (restr (fe.pick [v]) a) :=
          rP.congr (fun u x hu n => ite_eq_right (old u x hu n)) fun u b l => by
            refine ite_eq_right fun e => ?_
            obtain ⟨_, _, e' | ⟨b', e', kb⟩⟩ := hP.look l
            · simp [tt] at e'
            · cases e'; subst e; have := kb.un; rw [(nm_iff h5).mpr nk] at this; cases this
        obtain ⟨x, n, e1, e2⟩ := rP'.ent v f lP
        unfold Named at n nv; rw [nv] at n; cases n
        have ra : at_ (restr (fe.pick [v]) a) v = some (.ref id) := by rw [at_restr, ite_eq_left ((hasP v).mpr rfl), ea]
        have e1 : (if xv = xk then t else ρ0 xv) = .ref id := by rw [e1]; simp [hold, ra]
        have e2 : tval (fun y => if y = xk then t else ρ0 y) f = .val (.bool true) := by rw [e2]; simp [mark, ra]
        refine ⟨[(v, .ref id), (propKey v k, t)], ⟨_, (qgS (fun y => if y = xk then t else ρ0 y)).mpr ⟨lefts _ ⟨a, ha, ?_⟩, e2, ?_⟩, rp _ _ e2 fun u => ?_⟩, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · rw [rep_row hP rP', rowOf_restr]
        · rw [e1, ← ea]; simpa using ht
        · rw [e1]; unfold at_
          by_cases e : u = v
          · subst e; simp [List.lookup]
          · by_cases e' : u = propKey v k
            · subst e'; simp [List.lookup, pk, show (propKey v k == v) = false by simpa using pk]
            · simp [List.lookup, e, e', show (u == v) = false by simpa using e, show (u == propKey v k) = false by simpa using e']
        · obtain rfl := (hasP u).mp hu; rw [ea]; simp [at_, List.lookup]
        · rw [List.mem_singleton] at hu; subst hu
          show List.lookup _ (_ ++ _) = List.lookup _ _
          rw [lookup_append, show List.lookup (propKey v k) a = none from cs5.gs.out ha hp]
          simp [List.lookup, show (propKey v k == v) = false by simpa using pk]
        · show List.lookup _ (_ ++ _) = _
          rw [lookup_append]; simp [List.lookup, show (u == propKey v k) = false by simpa using hu]
      · cases hm)
    sh' hF
  -- the rows of the reference
  have rows : ∀ μ ∈ R, Ref.expandAccess c μ v k ≠ [] ∧ ∀ μ' ∈ Ref.expandAccess c μ v k, RowOk c q.2 μ' ∧
      ∀ u, at_ (view q.2 μ') u = if u = propKey v k then propVal c (val μ v) k else at_ (view fe μ) u := fun μ hμ => by
    have ro := cs.rows μ hμ
    obtain ⟨ne, h⟩ := access_rows hs ro.prop (ro.has v hv) np
    refine ⟨ne, fun μ' hm => ?_⟩
    obtain ⟨p, s, o, hk', n⟩ := h μ' hm
    refine ⟨⟨fun u hu => ?_, fun u hu hnp => ?_, p⟩, fun u => ?_⟩
    · rcases (has2 u).mp hu with hu | rfl
      · unfold key; rw [o u _ (key_iff.mp (ro.has u hu))]; rfl
      · exact hk'
    · refine (has2 u).mpr (Or.inl (ro.keys u ?_ hnp)); unfold key at hu ⊢; rwa [s u hnp] at hu
    · by_cases e : u = propKey v k
      · subst e
        rw [ite_eq_left rfl, at_view_has ((has2 _).mpr (Or.inr rfl)), (p v k _ (key_iff.mp hk')).2]
        unfold val; rw [s v np]
      · rw [ite_eq_right e, at_view, at_view]
        by_cases hu : fe.has u = true
        · rw [ite_eq_left hu, ite_eq_left ((has2 u).mpr (Or.inl hu)), val_of (o u _ (key_iff.mp (ro.has u hu)))]
        · rw [ite_eq_right hu, ite_eq_right fun h => ((has2 u).mp h).elim hu e]
  have T1 : ∀ μ ∈ R, ∀ m ∈ (if (accT c v k (view fe μ)).isEmpty then [view fe μ] else accT c v k (view fe μ)),
      ∀ u, at_ m u = if u = propKey v k then propVal c (val μ v) k else at_ (view fe μ) u := fun μ hμ m hm u => by
    have out : at_ (view fe μ) (propKey v k) = none := by rw [at_view, hp]; rfl
    unfold accT at hm
    rw [at_view_has hv] at hm
    cases e : propVal c (val μ v) k with
    | none =>
      simp [e] at hm; subst hm
      by_cases e' : u = propKey v k
      · rw [ite_eq_left e', e', out]
      · rw [ite_eq_right e']
    | some t =>
      simp [e] at hm; subst hm
      show List.lookup _ (_ ++ _) = _
      rw [lookup_append]
      by_cases e' : u = propKey v k
      · subst e'; rw [show List.lookup (propKey v k) (view fe μ) = none from out]; simp [List.lookup]
      · rw [ite_eq_right e']; simp [List.lookup, show (u == propKey v k) = false by simpa using e']
  have T2 : ∀ a : Sparql.Ref.Sol, ∃ m, m ∈ (if (accT c v k a).isEmpty then [a] else accT c v k a) := fun a => by
    cases e : accT c v k a with
    | nil => exact ⟨a, by simp⟩
    | cons m _ => exact ⟨m, by simp⟩
  refine ⟨opt.ext (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_, fun μ' hm => ?_⟩
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ne, h⟩ := rows μ hμ
    obtain ⟨μ', hm'⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨_, List.mem_map.mpr ⟨μ', List.mem_flatMap.mpr ⟨μ, hμ, hm'⟩, rfl⟩, fun u => by rw [(h μ' hm').2, T1 μ hμ m hm]⟩
  · obtain ⟨μ', hm1, rfl⟩ := List.mem_map.mp hm
    obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm1
    obtain ⟨m, hm'⟩ := T2 (view fe μ)
    exact ⟨m, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, hm'⟩, fun u => by rw [((rows μ hμ).2 μ' hm).2, T1 μ hμ m hm']⟩
  · obtain ⟨μ', _, rfl⟩ := List.mem_map.mp hm; exact view_fun _ _
  · obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm; exact ((rows μ hμ).2 μ' hm).1

/-! ## All accesses of an expression -/

theorem expandAccesses_eq (R : List Row) (as : List (String × String)) : Ref.expandAccesses c R as =
    as.eraseDups.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) R := rfl

/-- The accesses are of variables of the environment and of known properties with one Value. -/
def AccFe (env : Sparql.Env) (c : Ref.Ctx) (fe : FEnv) (as : List (String × String)) : Prop :=
  ∀ a ∈ as, fe.has a.1 = true ∧ isPropKey a.1 = false ∧ Resolves env a.2 ∧ SingleValued c a.2

theorem AccFe.row {fe : FEnv} {as : List (String × String)} (h : AccFe env c fe as) {μ : Row} (r : RowOk c fe μ) : AccOk c μ as := fun a ha => by
  obtain ⟨h1, h2, _, h3⟩ := h a ha; exact ⟨h2, r.has _ h1, h3⟩

theorem AccShape.has {w w1 : W} {pre acc : List Goal} {fe : FEnv} {v k : String} {q : List Goal × FEnv} (sh : AccShape env w w1 pre acc fe v k q)
    (hv : fe.has v = true) (np : isPropKey v = false) : q.2.has (propKey v k) = true := by
  rcases sh with ⟨rfl, h | h⟩ | ⟨_, w5, f, xv, xk, left, n, _, _, _, _, _, _, _, sh⟩
  · exact h
  · rw [hv] at h; cases h
  · obtain ⟨bi, _, _, _, _, _, _, _, _, _, _, a6⟩ := sh
    have : List.lookup (propKey v k) (fe.pick [v] ++ [(propKey v k, tt)]) = some tt := by
      rw [lookup_append', lookup_pick, ite_eq_right (by rw [List.mem_singleton]; intro e; rw [← e, propKey_isProp] at np; cases np)]; simp [List.lookup]
    rw [a6]; dsimp only
    rw [List.flatMap_cons, List.flatMap_nil, newF, this]
    simp [FEnv.has, tt]

/-- The rows after the accesses `d`. -/
def accRows (c : Ref.Ctx) (R : List Row) (d : List (String × String)) : List Row :=
  d.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) R

/-- What holds after the accesses `d`. -/
structure AccInv (c : Ref.Ctx) (V : List Element) (D : Den) (F : List PDef) (sc : Scope) (pre : List Goal) (fe : FEnv) (R : List Row)
    (d : List (String × String)) (w : W) (q : List Goal × FEnv) : Prop where
  ap : AP w pre fe q
  has : ∀ a ∈ d, q.2.has (propKey a.1 a.2) = true
  sem : w.s.defs.toList <+: F → CS c V D sc w (pre ++ q.1) q.2 (accRows c R d)

theorem AccInv.step (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {pre : List Goal} {fe : FEnv} {R : List Row} {d : List (String × String)} {v k : String} (a1 : fe.has v = true) (a2 : isPropKey v = false)
    (a3 : Resolves env k) (a4 : SingleValued c k) {w1 : W} (h1 : w1.Ok) {q0 : List Goal × FEnv} (i : AccInv c V D F sc pre fe R d w1 q0) :
    Run env w1 (access q0.2 pre q0.1 v k) (AccInv c V D F sc pre fe R (d ++ [(v, k)])) := by
  have a1' : q0.2.has v = true := by obtain ⟨x, l⟩ := has_iff.mp a1; exact has_iff.mpr ⟨x, i.ap.ext _ _ l⟩
  refine (access_shape h1 i.ap.gi v k).post fun w2 q h2 le2 ⟨p2, sh⟩ =>
    ⟨⟨p2.gi, i.ap.ext.trans p2.ext, fun v hv => (p2.new v hv).elim (i.ap.new v) Or.inr⟩, fun x hx => ?_, fun hF => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, l⟩ := has_iff.mp (i.has x hx); exact has_iff.mpr ⟨y, p2.ext _ _ l⟩
    · rw [List.mem_singleton] at hx; subst hx; exact sh.has a1' a2
  · unfold accRows; rw [List.foldl_append]
    exact access_step hD hsc hf hc h1 h2 le2 i.ap.gi a1' a2 a3 a4 sh hF (i.sem (le2.grows.defs.trans hF))

theorem accessAll_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) {as : List (String × String)} (ha : AccFe env c fe as) {R : List Row}
    (cs : w.s.defs.toList <+: F → CS c V D sc w (pre ++ acc) fe R) :
    Run env w (accessAll fe pre acc as) (AccInv c V D F sc pre fe R as.eraseDups) := by
  unfold accessAll
  refine Run.bind (Run.forIn _ (AccInv c V D F sc pre fe R) as.eraseDups [] w (acc, fe) hw ⟨AP.refl g, by simp, cs⟩ ?_)
    fun w1 q h1 _ a => Run.pure h1 _ a
  intro w1 d x q h1 _ hr i
  have hm : x ∈ as := by
    obtain ⟨r, hr⟩ := hr
    exact List.mem_eraseDups.mp (by rw [show as.eraseDups = d ++ x :: r from hr]; simp)
  obtain ⟨a1, a2, a3, a4⟩ := ha x hm
  obtain ⟨v, k⟩ := x
  exact Run.bind (i.step hD hsc hf hc a1 a2 a3 a4 h1) fun w2 q h2 _ i => Run.pure h2 _ ⟨_, rfl, i⟩

end Metastrudel.Frontend.Cypher
