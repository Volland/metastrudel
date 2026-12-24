import Metastrudel.Frontend.Sparql.SemRefExists
import Metastrudel.Frontend.Sparql.GuardExpr

/-!
# `EXISTS` and filters mean what the reference says

Task 4.1 (add-query-frontends-proofs), part B. The Call of an `EXISTS` holds of a solution exactly
when the reference finds a solution of the group from it (`exists_goal`). `XM` relates a translated
filter to its source, and `expr_sem` proves it for every filter the translator makes.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

theorem NmG.all {nt : Query.NameTable} {cl : List Id} {inG : Bool} : ∀ {g : List Elt}, NmG nt cl inG g ↔ ∀ e ∈ g, NmElt nt cl inG e
  | [] => by simp [NmG]
  | e :: g => by unfold NmG; rw [NmG.all]; simp

theorem readsOuter_false {fe : FEnv} {g : List Elt} (h : readsOuter fe g = false) :
    (∀ v ∈ sharedVars fe g, v ∈ g.flatMap certE) ∧ ∀ e ∈ g, e.simple = true := by
  unfold readsOuter at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  refine ⟨fun v hv => by rw [← patG_cert]; simpa using h.1 v hv, fun e he => ?_⟩
  have := h.2 e he
  cases e <;> simp_all [Elt.simple]

section
variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id}

/-- **The Call of an `EXISTS`** holds of a solution when the reference extends it to one of the group. -/
theorem exists_goal {n : Nat} (hD : DefEq V D F) (ih : GroupSem env V D F c classes n) {w w' : W} (hw : w.Ok) {fe : FEnv} {base : List Goal} {neg : Bool}
    {g0 : List Elt} {M : List String} {inG : Bool} (hn : needG g0 ≤ n) (gi : GI w [] base fe) (ho : AbsOk M (patG g0)) (nm : NmG env.nt classes inG g0)
    {φ : Frontend.Expr} (sh : ExistsShape env n w fe base neg (dropOptionals g0) w' φ) :
    ∃ j goal, φ = (if neg = true then (Frontend.Expr.atom j).not else Frontend.Expr.atom j) ∧ w'.s.atoms[j]? = some goal ∧
      (w'.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w base fe G → ∀ m, evL g0 ≤ m → ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ →
        (GSat V D sc ρ goal ↔ (kept m c (Metastrudel.Frontend.triples V sc classes) μ g0).isEmpty = false)) := by
  obtain ⟨j, k, nk, args, e1, e2, sh⟩ := sh
  refine ⟨j, _, e1, e2, fun hF sc hs G hG m hm μ hμ ρ rp => ?_⟩
  have hf := gi.eo
  have dr := dropOptionals_drops g0
  have hn' := Nat.le_trans (needG_drop g0) hn
  have ho' := dropOptionals_ok ho
  have nm' : NmG env.nt classes inG (dropOptionals g0) := NmG.all.mpr fun e he => NmG.all.mp nm e (dr.sub e he)
  rw [drop_empty (hG.func μ hμ) hm]
  have hm' : evL (dropOptionals g0) ≤ m := Nat.le_trans dr.evL hm
  generalize dropOptionals g0 = g at *
  have hPl : ∀ v f, List.lookup v (fe.pick (sharedVars fe g)) = some f → List.lookup v fe = some f := fun v f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  have hPs : ∀ v, (fe.pick (sharedVars fe g)).has v = true ↔ v ∈ sharedVars fe g := fun v => by
    constructor
    · intro h
      obtain ⟨f, l⟩ := has_iff.mp h
      rw [lookup_pick] at l; split at l
      · assumption
      · cases l
    · intro h
      obtain ⟨f, l⟩ := has_iff.mp (sharedVars_mem.mp h).1
      exact has_iff.mpr ⟨f, by rw [lookup_pick, ite_eq_left h]; exact l⟩
  -- the start may be cut down to what the group mentions
  have cut : ∀ a ∈ G, Ag (· ∈ lvG g) (restr (fe.pick (sharedVars fe g)) a) a := fun a ha =>
    ⟨(hG.func a ha).restr _, hG.func a ha, fun v hv => by
      rw [at_restr]
      split
      · rfl
      · rename_i h
        cases e : fe.has v with
        | false => rw [hG.out ha e]
        | true => exact absurd ((hPs v).mpr (sharedVars_mem.mpr ⟨e, mem_groupVars.mpr hv⟩)) h⟩
  rw [← kept_agree (cut μ hμ)]
  rcases sh with ⟨w2, w3, left, nl, qg, feQ, ⟨h2, h3⟩, ⟨le2, le3, le4⟩, dis, gl, x3, xQ, hPe, rfl, dks⟩ |
    ⟨hr, sT, w1, w2, qg, feQ, ⟨h1, h2⟩, ⟨le1, le2, le3⟩, x1, cQ, rfl, nmd, dks⟩
  · generalize hfP : fe.pick (sharedVars fe g) = feP at *
    have hP2 := gl.eo
    have hF3 := le4.grows.defs.trans hF
    have hF2 := le3.grows.defs.trans hF3
    have hP3 := hP2.le h2 h3 le3
    have G2 := hG.le le2
    have gsL := GS.left hD hs.ctx hP2 (W.Le.refl w2) hPl G2 (defs_look hF2 dis)
    obtain ⟨w3', e3, _, _, _, f3⟩ := (ih w2 feP _ g M inG h2 hn' gl (fun v b l => by simpa [tt] using (hPe v _ l).2) ho' nm').at_ x3
    have gsQ := (f3 (by rw [e3]; exact hF3) sc hs _ gsL m hm').world e3
    have memQ : ∀ {q}, q ∈ (evalElts m c (Metastrudel.Frontend.triples V sc classes) (G.map (restr feP)) g).filter
        (fun μ => (filtersOf g).all fun f => evalExpr m c (Metastrudel.Frontend.triples V sc classes) μ f == .true) ↔
        ∃ a ∈ G, q ∈ kept m c (Metastrudel.Frontend.triples V sc classes) (restr feP a) g := by
      intro q
      unfold kept
      simp only [List.mem_filter]
      rw [elts_linear]
      constructor
      · rintro ⟨⟨b, hb, h⟩, k⟩; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact ⟨a, ha, h, k⟩
      · rintro ⟨a, ha, h, k⟩; exact ⟨⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩, k⟩
    have cert : ∀ a ∈ G, ∀ v, feP.has v = true → ∃ t, at_ a v = some t := fun a ha v hv => by
      obtain ⟨f, l⟩ := has_iff.mp hv
      obtain ⟨l1, rfl⟩ := hPe v f l
      exact hG.certain ha v l1
    -- a solution of the group has the values it started from
    have same : ∀ {a q}, a ∈ G → q ∈ kept m c (Metastrudel.Frontend.triples V sc classes) (restr feP a) g → ∀ v, feP.has v = true → at_ q v = at_ a v := by
      intro a q ha hq v hv
      obtain ⟨t, ht⟩ := cert a ha v hv
      rw [ht]
      exact elts_ext (List.mem_filter.mp hq).1 v t (by rw [at_restr, ite_eq_left hv]; exact ht)
    have gsS := gsQ.startWith (l := callDef left ((pairs w3.s feP).map (·.2))) fun q hq ρ rq => by
      obtain ⟨a, ha, hq⟩ := memQ.mp hq
      refine (close_sat hD hs.ctx hP2 hPl G2 (defs_look hF2 dis) (pairs_arg hP3)).mpr ⟨a, ha, ?_⟩
      rw [rep_row hP3 (rq.restr xQ), rowOf_restr]
      exact rowOf_congr (same ha hq)
    rw [close_sat hD hs.ctx hP3 xQ gsS (defs_look hF dks) (pairs_arg hP3)]
    have rp3 := (rp.le (le2.trans le3)).restr hPl
    rw [rep_row hP3 rp3, List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨a, ha, hq⟩ := memQ.mp hq
      have k : Ag (· ∈ lvG g) (restr feP μ) (restr feP a) := ⟨(hG.func μ hμ).restr _, (hG.func a ha).restr _, fun v _ => by
        cases h : feP.has v with
        | false => rw [at_restr, at_restr, h]; rfl
        | true =>
          rw [row_inj hP3 rp3 (fun u l => gsQ.certain (memQ.mpr ⟨a, ha, hq⟩) u (xQ u _ l)) e h, same ha hq v h, at_restr, ite_eq_left h]⟩
      rw [← List.isEmpty_eq_false_iff_exists_mem, kept_agree k, List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, memQ.mpr ⟨μ, hμ, hq⟩, by rw [rowOf_restr]; exact (rowOf_congr (same hμ hq)).symm⟩
  · obtain ⟨sc', simp'⟩ := readsOuter_false hr
    have hF2 := le3.grows.defs.trans hF
    have hF1 := le2.grows.defs.trans hF2
    obtain ⟨w1', e1', h1', _, _, f1⟩ := (ih.alone w g M inG hw hn' ho' nm').at_ x1
    have gsQ := (f1 (by rw [e1']; exact hF1) sc hs (m + 1) (by omega)).world e1'
    simp only [evalGroup] at gsQ
    have gsQ : GS V D sc w1 qg feQ (kept m c (Metastrudel.Frontend.triples V sc classes) [] g) := gsQ
    have aArg : ∀ t ∈ ((sharedBound fe g).filter feQ.has).map (fun v => (.var (valOf w2.s v) : QTerm)), Arg t := fun t ht => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; trivial
    have inS : ∀ v, v ∈ (sharedBound fe g).filter feQ.has ↔ v ∈ sharedVars fe g := fun v => by
      rw [List.mem_filter, sharedBound_mem]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact sharedVars_mem.mpr ⟨h1, scope_groupVars h2⟩
      · intro h
        have k := sc' v h
        exact ⟨⟨(sharedVars_mem.mp h).1, by rw [patG_scope', ← simple_cs simp']; exact k⟩, has_iff.mpr ⟨_, cQ v k⟩⟩
    rw [callDef_sat hD hs.ctx (defs_look hF dks) aArg (by simpa using aArg), tf_match ((hG.func μ hμ).restr _) hm' simp' fun v t h => ?_]
    · simp only [List.mem_singleton, exists_eq_left]
      have row : ∀ {ρ' x}, Rep w1 feQ ρ' x → x ∈ kept m c (Metastrudel.Frontend.triples V sc classes) [] g →
          ((((sharedBound fe g).filter feQ.has).map (fun v => (.var (valOf w2.s v) : QTerm))).map (tval ρ') =
            (((sharedBound fe g).filter feQ.has).map (fun v => (.var (valOf w2.s v) : QTerm))).map (tval ρ) ↔ SolLe (restr (fe.pick (sharedVars fe g)) μ) x) := by
        intro ρ' x r' hx
        rw [List.map_map, List.map_map, List.map_inj_left]
        have cell : ∀ v ∈ (sharedBound fe g).filter feQ.has, (tval ρ' (.var (valOf w2.s v)) = tval ρ (.var (valOf w2.s v)) ↔ at_ x v = at_ μ v) := fun v hv => by
          have h := (inS v).mp hv
          obtain ⟨y, n2⟩ := nmd v hv
          obtain ⟨t, ht⟩ := hG.certain hμ v (sT v h)
          obtain ⟨u, hu⟩ := gsQ.certain hx v (cQ v (sc' v h))
          show ρ' (valOf w2.s v) = ρ (valOf w2.s v) ↔ _
          rw [n2.val, (r'.le le2).val (List.mem_filter.mp hv).2 n2, (rp.le (le1.trans le2)).val (sharedVars_mem.mp h).1 n2]
          simp [hold, ht, hu]
        constructor
        · intro h v t ht
          rw [at_restr] at ht
          split at ht
          · rename_i k
            have hv := (inS v).mpr ((hPs v).mp k)
            rw [(cell v hv).mp (h v hv)]; exact ht
          · cases ht
        · intro h v hv
          refine (cell v hv).mpr ?_
          have k := (inS v).mp hv
          obtain ⟨t, ht⟩ := hG.certain hμ v (sT v k)
          rw [ht]; exact h v t (by rw [at_restr, ite_eq_left ((hPs v).mpr k)]; exact ht)
      constructor
      · rintro ⟨ρ', k1, k2⟩
        obtain ⟨x, hx, r'⟩ := gsQ.sound ρ' ((gsatL_order _).mp k1)
        exact ⟨x, hx, (row r' hx).mp k2⟩
      · rintro ⟨x, hx, l⟩
        obtain ⟨ρ', k1, r'⟩ := gsQ.compl x hx
        exact ⟨ρ', (gsatL_order _).mpr k1, (row r' hx).mpr l⟩
    · rw [at_restr] at h
      split at h
      · rename_i k; rw [← simple_cs simp']; exact sc' v ((hPs v).mp k)
      · cases h

/-! ## A translated filter and its source -/

/-- The operand a node becomes. -/
def OpM (nt : Query.NameTable) (w : W) (o : Operand) : Node → Prop
  | .var v _ => ∃ x, o = .var x ∧ Named w v x
  | .iri i _ => ∃ x, o = .term (.ref x) ∧ resolveIri nt i = .ok x
  | .lit l _ => ∃ v, o = .term (.val v) ∧ sparqlLiteral l = .ok v

/-- The expression a filter becomes; `A j g`: atom `j` stands for the group `g`. -/
inductive XM (nt : Query.NameTable) (A : Nat → List Elt → Prop) (w : W) : Frontend.Expr → Sparql.Expr → Prop
  | or {x y a b} : XM nt A w x a → XM nt A w y b → XM nt A w (.or x y) (.or a b)
  | and {x y a b} : XM nt A w x a → XM nt A w y b → XM nt A w (.and x y) (.and a b)
  | not {x a} : XM nt A w x a → XM nt A w (.not x) (.not a)
  | cmp {op o o' a b sp} : OpM nt w o a → OpM nt w o' b → XM nt A w (.cmp op o o') (.cmp op a b sp)
  | bound {x v sp} : Named w v x → XM nt A w (.bound x) (.bound v sp)
  | ex {j g neg sp} : A j g → XM nt A w (if neg = true then (Frontend.Expr.atom j).not else Frontend.Expr.atom j) (.exists neg g sp)

theorem OpM.le {nt : Query.NameTable} {w w' : W} (h : W.Le w w') {o : Operand} : ∀ {n : Node}, OpM nt w o n → OpM nt w' o n
  | .var _ _, ⟨x, e, n⟩ => ⟨x, e, n.le h⟩
  | .iri _ _, k | .lit _ _, k => k

theorem XM.mono {nt : Query.NameTable} {A B : Nat → List Elt → Prop} {w w' : W} (h : W.Le w w') (hA : ∀ j g, A j g → B j g) {x : Frontend.Expr} {e : Sparql.Expr}
    (k : XM nt A w x e) : XM nt B w' x e := by
  induction k with
  | or _ _ i j => exact .or i j
  | and _ _ i j => exact .and i j
  | not _ i => exact .not i
  | cmp a b => exact .cmp (a.le h) (b.le h)
  | bound n => exact .bound (n.le h)
  | ex a => exact .ex (hA _ _ a)

theorem OpM.value {w : W} (hw : w.Ok) (hc : c.nt = env.nt) {μ : Sol} {o : Operand} : ∀ {n : Node}, OpM env.nt w o n → o.value (rowS w.s μ) = nodeVal c μ n
  | .var v _, ⟨x, e, n⟩ => by subst e; simp only [Operand.value, cell_rowS hw, (nm_iff hw).mpr n, Option.bind_some, nodeVal]
  | .iri _ _, ⟨x, e, h⟩ => by subst e; simp only [Operand.value, nodeVal, hc, h]
  | .lit _ _, ⟨v, e, h⟩ => by subst e; simp only [Operand.value, nodeVal, litTerm, h]

theorem OpM.ok {nt : Query.NameTable} {w : W} {o : Operand} : ∀ {n : Node}, OpM nt w o n → OpOk o
  | .var _ _, ⟨_, e, _⟩ => by subst e; trivial
  | .iri _ _, ⟨_, e, h⟩ => by subst e; exact resolveIri_ne_here h
  | .lit _ _, ⟨_, e, _⟩ => by subst e; trivial

theorem XM.ops {nt : Query.NameTable} {A : Nat → List Elt → Prop} {w : W} {x : Frontend.Expr} {e : Sparql.Expr} (k : XM nt A w x e) : x.opsOk := by
  induction k with
  | or _ _ i j => exact ⟨i, j⟩
  | and _ _ i j => exact ⟨i, j⟩
  | not _ i => exact i
  | cmp a b => exact ⟨a.ok, b.ok⟩
  | bound _ => trivial
  | @ex j g neg sp _ => cases neg <;> trivial

/-- **A translated filter has the value of its source** when its atoms do. -/
theorem XM.eval {A : Nat → List Elt → Prop} {w : W} (hw : w.Ok) (hc : c.nt = env.nt) {d : List Triple} {μ : Sol} {σ : Nat → Bool}
    (hA : ∀ j g, A j g → ∀ m, evL g ≤ m → σ j = !(kept m c d μ g).isEmpty) {x : Frontend.Expr} {e : Sparql.Expr}
    (k : XM env.nt A w x e) : ∀ m, evE e ≤ m → eval3 σ (rowS w.s μ) x = evalExpr m c d μ e := by
  induction k with
  | or _ _ i j =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    simp only [eval3, evalExpr]; rw [i m (by omega), j m (by omega)]
  | and _ _ i j =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    simp only [eval3, evalExpr]; rw [i m (by omega), j m (by omega)]
  | not _ i =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    simp only [eval3, evalExpr]; rw [i m (by omega)]
  | cmp a b =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [eval3, evalExpr, a.value hw hc, b.value hw hc]
    cases nodeVal c μ _ <;> cases nodeVal c μ _ <;> rfl
  | bound n =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [eval3, evalExpr, cell_rowS hw, (nm_iff hw).mpr n, Option.bind_some, at_]
  | @ex j g neg sp a =>
    intro m h; simp only [evE] at h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    have := hA j g a m (by omega)
    unfold kept at this
    cases neg
    · simp only [Bool.false_eq_true, ite_false, eval3, evalExpr, this]
    · simp only [ite_true, eval3, evalExpr, this]
      cases ((evalElts m c d [μ] g).filter fun x => (filtersOf g).all fun f => evalExpr m c d x f == .true).isEmpty <;> rfl

/-- Atom `j` stands for the group `g`, for the solutions of `base` in the world `w`. -/
def AtomIs (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (inG : Bool) (w : W) (base : List Goal) (fe : FEnv) (w1 : W) (j : Nat) (g : List Elt) : Prop :=
  ∃ goal, w1.s.atoms[j]? = some goal ∧ (w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w base fe G → ∀ m, evL g ≤ m →
    ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → (GSat V D sc ρ goal ↔ (kept m c (Metastrudel.Frontend.triples V sc classes) μ g).isEmpty = false))

theorem atoms_grow {w w' : W} (h : W.Le w w') {j : Nat} {g : Goal} (e : w.s.atoms[j]? = some g) : w'.s.atoms[j]? = some g := by
  obtain ⟨r, hr⟩ := h.grows.atoms
  rw [← Array.getElem?_toList] at e ⊢
  rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

theorem AtomIs.up {inG : Bool} {w w1 w2 : W} {base : List Goal} {fe : FEnv} (le : W.Le w1 w2) {j : Nat} {g : List Elt} (a : AtomIs V D F c classes inG w base fe w1 j g) :
    AtomIs V D F c classes inG w base fe w2 j g := by
  obtain ⟨goal, h1, h2⟩ := a; exact ⟨goal, atoms_grow le h1, fun hF => h2 (le.grows.defs.trans hF)⟩

theorem AtomIs.back {inG : Bool} {w0 w w1 : W} {base : List Goal} {fe : FEnv} (le : W.Le w0 w) {j : Nat} {g : List Elt} (a : AtomIs V D F c classes inG w base fe w1 j g) :
    AtomIs V D F c classes inG w0 base fe w1 j g := by
  obtain ⟨goal, h1, h2⟩ := a; exact ⟨goal, h1, fun hF sc hs G hG m hm μ hμ ρ r => h2 hF sc hs G (hG.le le) m hm μ hμ ρ (r.le le)⟩

/-- What a filter translated with fuel `n` means. -/
def ExprSem (env : Sparql.Env) (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (n : Nat) : Prop :=
  ∀ (w : W) (fe : FEnv) (base : List Goal) (e : Sparql.Expr) (M : List String) (inG : Bool), w.Ok → needE e ≤ n → GI w [] base fe → FlagsIn fe M → ExOk M e →
    NmE env.nt classes inG e → Run env w (trExpr n fe base e) fun w1 φ => φ.atomsAll (AtomG w1 fe) ∧ XM env.nt (AtomIs V D F c classes inG w base fe w1) w1 φ e

theorem Run.opM {w : W} (hw : w.Ok) : ∀ n : Node, NodeOk env.nt n → Run env w (Sparql.opOf n) fun w1 o => OpM env.nt w1 o n
  | .var v _, _ => by unfold Sparql.opOf; exact Run.bind (Run.varOf hw v) fun _ x h _ n => Run.pure h _ ⟨x, rfl, n⟩
  | .iri i _, ⟨x, hx⟩ => by
    unfold Sparql.opOf
    exact Run.bind (Run.same hw (iriId_run hx w.s)) fun _ y h _ q => Run.pure h _ ⟨x, by rw [q.2], hx⟩
  | .lit l _, ⟨v, hv⟩ => by unfold Sparql.opOf; exact Run.pure hw _ ⟨v, by simp [litValue, hv], hv⟩

theorem expr_sem {n : Nat} (hD : DefEq V D F) (ht : TSpec env n) (ih : GroupSem env V D F c classes n) (ihx : ExprSem env V D F c classes n) :
    ExprSem env V D F c classes (n + 1) := by
  intro w fe base e M inG hw hn gi hM ho nm
  have two : ∀ (a b : Sparql.Expr) (f : Frontend.Expr → Frontend.Expr → Frontend.Expr) (h : Sparql.Expr → Sparql.Expr → Sparql.Expr),
      (∀ A x y, x.atomsAll A → y.atomsAll A → (f x y).atomsAll A) → (∀ A w x y a b, XM env.nt A w x a → XM env.nt A w y b → XM env.nt A w (f x y) (h a b)) →
      needE a ≤ n → needE b ≤ n → ExOk M a → ExOk M b → NmE env.nt classes inG a → NmE env.nt classes inG b →
      Run env w (do let x ← trExpr n fe base a; let y ← trExpr n fe base b; pure (f x y)) fun w1 φ =>
        φ.atomsAll (AtomG w1 fe) ∧ XM env.nt (AtomIs V D F c classes inG w base fe w1) w1 φ (h a b) := by
    intro a b f h hf hh na nb oa ob ma mb
    refine Run.bind (ihx w fe base a M inG hw na gi hM oa ma) fun w1 x h1 le1 hx => ?_
    refine Run.bind (ihx w1 fe base b M inG h1 nb (gi.le hw h1 le1) hM ob mb) fun w2 y h2 le2 hy => Run.pure h2 _ ⟨?_, ?_⟩
    · exact hf _ x y (atomsAll_mono' (fun j => AtomG.le le2) x hx.1) hy.1
    · exact hh _ _ _ _ _ _ (hx.2.mono le2 fun _ _ k => k.up le2) (hy.2.mono (W.Le.refl _) fun _ _ k => k.back le1)
  cases e with
  | or a b =>
    simp only [needE] at hn; simp only [trExpr]; unfold NmE at nm
    exact two a b .or .or (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ _ _ _ _ => .or) (by omega) (by omega) ho.1 ho.2 nm.1 nm.2
  | and a b =>
    simp only [needE] at hn; simp only [trExpr]; unfold NmE at nm
    exact two a b .and .and (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ _ _ _ _ => .and) (by omega) (by omega) ho.1 ho.2 nm.1 nm.2
  | not e =>
    simp only [needE] at hn; simp only [trExpr]; unfold NmE at nm
    exact Run.bind (ihx w fe base e M inG hw (by omega) gi hM ho nm) fun _ x h _ hx => Run.pure h _ ⟨hx.1, .not hx.2⟩
  | cmp op a b sp =>
    simp only [trExpr]; unfold NmE at nm
    exact Run.bind (Run.opM hw a nm.1) fun _ x h1 _ k1 => Run.bind (Run.opM h1 b nm.2) fun _ y h2 le2 k2 => Run.pure h2 _ ⟨trivial, .cmp (k1.le le2) k2⟩
  | bound v sp =>
    simp only [trExpr]
    exact Run.bind (Run.varOf hw v) fun _ x h1 _ k => Run.pure h1 _ ⟨trivial, .bound k⟩
  | «exists» neg g sp =>
    simp only [needE] at hn; unfold NmE at nm
    refine (expr_exists_shape ht hw (by omega) gi hM ho).post fun w1 φ _ _ ⟨a, sh⟩ => ⟨a, ?_⟩
    obtain ⟨j, goal, e, h1, h2⟩ := exists_goal hD ih hw (by omega) gi ho.2 nm sh
    rw [e]; exact .ex ⟨goal, h1, h2⟩
end
end Metastrudel.Frontend.Sparql
