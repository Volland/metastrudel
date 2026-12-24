import Metastrudel.Frontend.Cypher.SemMatch

/-!
# `OPTIONAL MATCH` means what the reference says

Task 4.2 (add-query-frontends-proofs). The rows a clause keeps are a function of the values of the
variables it mentions (`kept_move`), so the optional part may match from a row cut down to them
(`clause_sem`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)
open Metastrudel.Datalog.SatProof

variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {labels : List Id} {c : Ref.Ctx}

/-! ## The rows a clause keeps, by values -/

/-- A row a clause can start from. -/
structure KOk (c : Ref.Ctx) (m : MatchClause) (μ : Row) : Prop where
  prop : PropOk c μ
  acc : ∀ e, m.cond = some e → ∀ a ∈ exprAccesses e, isPropKey a.1 = false ∧ (key μ a.1 = true ∨ a.1 ∈ patNames m.pats) ∧ SingleValued c a.2

/-- The variables bound once the clause's patterns are. -/
def bnd (m : MatchClause) (μ : Row) (v : String) : Bool := key μ v || (patNames m.pats).contains v

theorem bnd_iff {m : MatchClause} {μ : Row} {v : String} : bnd m μ v = true ↔ key μ v = true ∨ v ∈ patNames m.pats := by simp [bnd]

theorem pats_vars {m : MatchClause} {v : String} (h : v ∈ patNames m.pats) : v ∈ clauseVars m := List.mem_append_left _ h

theorem cond_vars {m : MatchClause} {e : Expr} (hc : m.cond = some e) {x : Ident} (h : x ∈ exprVars e) : varKey x.name ∈ clauseVars m := by
  unfold clauseVars; rw [hc]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, h, rfl⟩))

theorem cond_paths {m : MatchClause} {e : Expr} (hc : m.cond = some e) {p : PathPat} (h : p ∈ exprPaths e) {v : String} (hv : v ∈ pathNames' p) : v ∈ clauseVars m :=
  preds_vars (by unfold preds; rw [hc]; exact h) hv

theorem clauseVars_np {m : MatchClause} {v : String} (h : v ∈ clauseVars m) : isPropKey v = false := by
  rcases List.mem_append.mp h with h | h
  · exact pats_np h
  · cases hc : m.cond with
    | none => rw [hc] at h; cases h
    | some e =>
      rw [hc] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h; exact isPropKey_var _
      · obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h; exact pathNames_not_prop p v h

theorem access_vars : ∀ e : Expr, ∀ a ∈ exprAccesses e, ∃ x ∈ exprVars e, a.1 = varKey x.name := by
  have op : ∀ o : Operand, ∀ a ∈ operandAccess o, ∃ x ∈ operandVar o, a.1 = varKey x.name := fun o a h => by
    cases o with
    | prop v k => simp [operandAccess] at h; subst h; exact ⟨v, by simp [operandVar], rfl⟩
    | var v => simp [operandAccess] at h
    | lit l s => simp [operandAccess] at h
  intro e
  induction e with
  | or a b i j | and a b i j =>
    intro x h; rcases List.mem_append.mp h with h | h
    · obtain ⟨y, h, e⟩ := i x h; exact ⟨y, List.mem_append_left _ h, e⟩
    · obtain ⟨y, h, e⟩ := j x h; exact ⟨y, List.mem_append_right _ h, e⟩
  | not e i => exact i
  | cmp o a b sp =>
    intro x h; rcases List.mem_append.mp h with h | h
    · obtain ⟨y, h, e⟩ := op a x h; exact ⟨y, List.mem_append_left _ h, e⟩
    · obtain ⟨y, h, e⟩ := op b x h; exact ⟨y, List.mem_append_right _ h, e⟩
  | isNull n a sp => exact op a
  | bool | path _ => intro x h; cases h

/-- What a kept row is. -/
structure Kept (c : Ref.Ctx) (m : MatchClause) (μ μ' : Row) : Prop where
  same : ∀ v, isPropKey v = false → v ∉ patNames m.pats → μ'.lookup v = μ.lookup v
  old : ∀ v o, μ.lookup v = some o → μ'.lookup v = some o
  bound : ∀ v ∈ patNames m.pats, key μ' v = true
  prop : PropOk c μ'
  pats : PatsHold c (val μ') m.pats
  cond : ∀ e, m.cond = some e → evalG c (bnd m μ) (val μ') e = .true

theorem KOk.step {m : MatchClause} {μ μ1 : Row} (h : KOk c m μ) (x : Ext' μ μ1 (patNames m.pats)) : PropOk c μ1 ∧
    ∀ e, m.cond = some e → AccOk c μ1 (exprAccesses e) := by
  refine ⟨fun v k o l => ?_, fun e he a ha => ?_⟩
  · rw [x.same _ fun hv => by have := pats_np hv; rw [propKey_isProp] at this; cases this] at l
    obtain ⟨h1, h2⟩ := h.prop v k o l
    have old := x.old _ _ (key_iff.mp h1)
    exact ⟨by unfold key; rw [old]; rfl, by rw [h2, val_of old]⟩
  · obtain ⟨h1, h2, h3⟩ := h.acc e he a ha
    refine ⟨h1, ?_, h3⟩
    unfold key
    rcases h2 with h2 | h2
    · rw [x.old _ _ (key_iff.mp h2)]; rfl
    · obtain ⟨t, h⟩ := x.bound _ h2; rw [h]; rfl

theorem Ext'.bnd {m : MatchClause} {μ μ1 : Row} (x : Ext' μ μ1 (patNames m.pats)) (v : String) : key μ1 v = bnd m μ v := by
  rw [Bool.eq_iff_iff, bnd_iff]
  constructor
  · intro h
    by_cases hv : v ∈ patNames m.pats
    · exact Or.inr hv
    · unfold key at h ⊢; rw [x.same v hv] at h; exact Or.inl h
  · rintro (h | h)
    · unfold key; rw [x.old _ _ (key_iff.mp h)]; rfl
    · obtain ⟨t, h⟩ := x.bound v h; unfold key; rw [h]; rfl

theorem kept_sound (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {m : MatchClause} {μ μ' : Row} (h : KOk c m μ) (hm : μ' ∈ keptRows c m μ) : Kept c m μ μ' := by
  obtain ⟨μ1, h1, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨x, hp⟩ := matched_sound hn h1
  obtain ⟨p1, a1⟩ := h.step x
  have b1 : ∀ v ∈ patNames m.pats, key μ1 v = true := fun v hv => by obtain ⟨t, h⟩ := x.bound v hv; unfold key; rw [h]; rfl
  cases hc : m.cond with
  | none =>
    rw [hc] at hm; simp only [List.mem_singleton] at hm; subst hm
    exact ⟨fun v _ hv => x.same v hv, x.old, b1, p1, hp, fun e he => by rw [hc] at he; cases he⟩
  | some e =>
    rw [hc] at hm
    obtain ⟨hm, ev⟩ := List.mem_filter.mp hm
    have a := (expand_rows p1 (a1 e hc)).2 _ hm
    have kE : ∀ v, isPropKey v = false → key μ' v = bnd m μ v := fun v np => by
      rw [← x.bnd v]; unfold key; rw [a.same v np]
    refine ⟨fun v np hv => (a.same v np).trans (x.same v hv), fun v o l => a.old _ _ (x.old _ _ l), fun v hv => ?_, a.prop, hp.congr fun v hv => ?_, fun e' he => ?_⟩
    · rw [kE v (pats_np hv)]; exact bnd_iff.mpr (Or.inr hv)
    · unfold val; rw [a.same v (pats_np hv)]
    · rw [hc] at he; cases he
      have ev : Ref.evalExpr c μ' e = .true := by simpa using ev
      rw [evalExpr_eq hn a.prop e a.has] at ev
      rw [← ev]
      exact evalG_congr e (fun _ _ => rfl) fun p _ v hv => ⟨(kE v (pathNames_not_prop p v hv)).symm, fun _ => rfl⟩

theorem kept_complete (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {m : MatchClause} {μ : Row} (h : KOk c m μ) {g : String → Option Term}
    (hg : ∀ v ∈ clauseVars m, (key μ v = true ∨ v ∉ patNames m.pats) → val μ v = g v) (hp : PatsHold c g m.pats)
    (he : ∀ e, m.cond = some e → evalG c (bnd m μ) g e = .true) : ∃ μ' ∈ keptRows c m μ, ∀ v ∈ patNames m.pats, val μ' v = g v := by
  let g2 : String → Option Term := fun v => if key μ v = true then val μ v else g v
  have e2 : ∀ v ∈ patNames m.pats, g2 v = g v := fun v hv => by
    show (if _ then _ else _) = _
    split
    · rename_i hk; exact hg v (pats_vars hv) (Or.inl hk)
    · rfl
  have ag : Agree μ g2 := fun v o l => by
    show o = if _ then _ else _
    rw [ite_eq_left (by unfold key; rw [l]; rfl), val_of l]
  obtain ⟨μ1, h1, ag1⟩ := matched_complete (c := c) ag (hp.congr fun v hv => (e2 v hv).symm)
  obtain ⟨x, _⟩ := matched_sound hn h1
  obtain ⟨p1, a1⟩ := h.step x
  have v1 : ∀ v ∈ patNames m.pats, val μ1 v = g v := fun v hv => by
    obtain ⟨t, l⟩ := x.bound v hv
    rw [val_of l, ag1 v _ l, e2 v hv]
  have v2 : ∀ v ∈ clauseVars m, val μ1 v = g v := fun v hv => by
    by_cases hp : v ∈ patNames m.pats
    · exact v1 v hp
    · rw [← hg v hv (Or.inr hp)]; unfold val; rw [x.same v hp]
  cases hc : m.cond with
  | none => exact ⟨μ1, List.mem_flatMap.mpr ⟨μ1, h1, by rw [hc]; simp⟩, v1⟩
  | some e =>
    obtain ⟨⟨μ2, h2⟩, r⟩ := expand_rows p1 (a1 e hc)
    have a := r μ2 h2
    have w2 : ∀ v ∈ clauseVars m, val μ2 v = g v := fun v hv => by rw [← v2 v hv]; unfold val; rw [a.same v (clauseVars_np hv)]
    have ev : Ref.evalExpr c μ2 e = .true := by
      rw [evalExpr_eq hn a.prop e a.has, ← he e hc]
      refine evalG_congr e (fun v hv => w2 _ (cond_vars hc hv)) fun p hp v hv => ⟨?_, fun _ => w2 v (cond_paths hc hp hv)⟩
      rw [← x.bnd v]; unfold key; rw [a.same v (pathNames_not_prop p v hv)]
    have hm : μ2 ∈ whereRows c e μ1 := List.mem_filter.mpr ⟨h2, by rw [ev]; rfl⟩
    exact ⟨μ2, List.mem_flatMap.mpr ⟨μ1, h1, by rw [hc]; exact hm⟩, fun v hv => w2 v (pats_vars hv)⟩

/-- Rows that agree on the clause's variables keep the same matches. -/
theorem kept_move (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {m : MatchClause} {μ ν μ' : Row} (h : KOk c m μ) (h' : KOk c m ν)
    (hk : ∀ v ∈ clauseVars m, key μ v = key ν v) (hm : μ' ∈ keptRows c m μ) (hv : ∀ v ∈ clauseVars m, key ν v = true → val ν v = val μ' v) :
    ∃ ν' ∈ keptRows c m ν, ∀ v ∈ patNames m.pats, val ν' v = val μ' v := by
  have k := kept_sound hn h hm
  refine kept_complete hn h' (fun v hc h => ?_) k.pats fun e he => ?_
  · by_cases hk' : key ν v = true
    · exact hv v hc hk'
    · rcases h with h | h
      · exact absurd h hk'
      · have hk' : key ν v = false := by simpa using hk'
        rw [val_none hk']
        rw [← hk v hc] at hk'
        unfold val; rw [k.same v (clauseVars_np hc) h, key_false.mp hk']; rfl
  · rw [← k.cond e he]
    refine evalG_congr e (fun _ _ => rfl) fun p hp v hv => ⟨?_, fun _ => rfl⟩
    unfold bnd; rw [hk v (cond_paths he hp hv)]

/-- A row cut down to some variables. -/
def cut (fe : FEnv) (μ : Row) : Row := μ.filter fun p => fe.has p.1

theorem lookup_cut (fe : FEnv) (v : String) : ∀ μ : Row, (cut fe μ).lookup v = if fe.has v = true then μ.lookup v else none
  | [] => by simp [cut]
  | (u, o) :: μ => by
    have ih := lookup_cut fe v μ
    unfold cut at ih ⊢
    rw [List.filter_cons]
    by_cases e : v = u
    · subst e
      cases h : fe.has v with
      | true => simp [List.lookup]
      | false => simp only [h, Bool.false_eq_true, ite_false] at ih ⊢; exact ih
    · have e' : (v == u) = false := by simpa using e
      simp only [List.lookup_cons, e']
      cases h : fe.has u with
      | true => simp only [ite_true, List.lookup_cons, e']; exact ih
      | false => simp only [Bool.false_eq_true, ite_false]; exact ih

/-! ## The clause -/

theorem CS.world {w w' : W} (e : w.s = w'.s) {gs : List Goal} {fe : FEnv} {R : List Row} (k : CS c V D sc w gs fe R) : CS c V D sc w' gs fe R :=
  ⟨k.gs.world e, k.rows⟩

theorem PreOk.call {w : W} {fe : FEnv} (hf : FeOk w fe) (j : Nat) : PreOk V D sc w fe [callDef j ((pairs w.s fe).map (·.2))] := fun ρ ρ' h k => by
  have e : ((pairs w.s fe).map (·.2)).map (tval ρ) = ((pairs w.s fe).map (·.2)).map (tval ρ') := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left h
  simp only [GSatL, and_true] at k ⊢
  unfold callDef at k ⊢
  rw [call_sat (ph_not_builtin j)] at k ⊢
  obtain ⟨as, ts, h1, h2, h3⟩ := k
  have := (arg_vals (pairs_arg hf) ts).mp ⟨as, h1, h3⟩
  rw [e] at this
  obtain ⟨as', h1', h3'⟩ := (arg_vals (s := sc) (ρ := ρ') (pairs_arg hf) ts).mpr this
  exact ⟨as', ts, h1', h2, h3'⟩

/-- The solution `a` with the values `q` gives the variables `vs`. -/
def withVs (vs : List String) (a q : Sparql.Ref.Sol) : Sparql.Ref.Sol := a ++ vs.filterMap fun v => (Sparql.at_ q v).map (v, ·)

theorem look_vs (q : Sparql.Ref.Sol) (v : String) : ∀ vs : List String, List.lookup v (vs.filterMap fun v => (Sparql.at_ q v).map (v, ·)) = if v ∈ vs then Sparql.at_ q v else none
  | [] => by simp
  | u :: vs => by
    have ih := look_vs q v vs
    rw [List.filterMap_cons]
    by_cases e : v = u
    · subst e
      cases h : Sparql.at_ q v with
      | none => simp only [Option.map_none]; rw [ih, h]; simp
      | some t => simp [List.lookup]
    · have e' : (v == u) = false := by simpa using e
      cases h : Sparql.at_ q u with
      | none => simp only [Option.map_none]; rw [ih]; simp [e]
      | some t => simp only [Option.map_some, List.lookup_cons, e']; rw [ih]; simp [e]

theorem at_withVs {vs : List String} {a q : Sparql.Ref.Sol} (h : ∀ v ∈ vs, Sparql.at_ a v = none) (v : String) :
    Sparql.at_ (withVs vs a q) v = if v ∈ vs then Sparql.at_ q v else Sparql.at_ a v := by
  unfold withVs
  show List.lookup v (_ ++ _) = _
  rw [lookup_append, look_vs]
  by_cases hv : v ∈ vs
  · rw [show List.lookup v a = none from h v hv]; simp [hv]
  · simp only [hv, ite_false, Option.or_none]

theorem withVs_fun {vs : List String} {a q : Sparql.Ref.Sol} (h : ∀ v ∈ vs, Sparql.at_ a v = none) (f : Fun a) : Fun (withVs vs a q) := fun v t hm => by
  show Sparql.at_ _ _ = _
  rw [at_withVs h]
  rcases List.mem_append.mp hm with hm | hm
  · have e : Sparql.at_ a v = some t := f v t hm
    have hv : v ∉ vs := fun hv => by rw [h v hv] at e; cases e
    rw [ite_eq_right hv, e]
  · obtain ⟨u, hu, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨t', e, hm⟩ := Option.map_eq_some_iff.mp hm
    cases hm; rw [ite_eq_left hu, e]

/-- The unbound columns of an `OPTIONAL MATCH` without a match. -/
def nulls (m : MatchClause) (μ : Row) : Row :=
  μ ++ ((m.pats.flatMap pathNames').eraseDups.filter fun v => (μ.lookup v).isNone).map fun v => (v, none)

theorem evalClause_eq (R : List Row) (m : MatchClause) :
    Ref.evalClause c R m = R.flatMap fun μ => if (m.optional && (keptRows c m μ).isEmpty) = true then [nulls m μ] else keptRows c m μ := rfl

theorem lookup_nulls (vs : List String) (v : String) : List.lookup v (vs.map fun v => (v, (none : Option Term))) = if v ∈ vs then some none else none := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    by_cases e : v = u
    · subst e; simp [List.lookup]
    · simp [List.lookup_cons, e, show (v == u) = false by simpa using e, ih]

theorem look_nulls (m : MatchClause) (μ : Row) (v : String) :
    (nulls m μ).lookup v = (μ.lookup v).or (if v ∈ patNames m.pats then some none else none) := by
  unfold nulls
  rw [lookup_app, lookup_nulls]
  cases e : μ.lookup v with
  | some o => rfl
  | none =>
    have : v ∈ ((m.pats.flatMap pathNames').eraseDups.filter fun v => (μ.lookup v).isNone) ↔ v ∈ patNames m.pats := by
      rw [List.mem_filter, List.mem_eraseDups, e]; simp [patNames]
    simp only [this]

/-- The rows of an optional clause, against the matches of its Call. -/
theorem opt_rows (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {w w' : W} {gs gs' : List Goal} {fe feP feQ fe' : FEnv} {R : List Row} {m : MatchClause}
    (ho : m.optional = true) (cs : CS c V D sc w gs fe R) (hk : ∀ μ ∈ R, KOk c m μ)
    (hP : ∀ v, feP.has v = true ↔ fe.has v = true ∧ v ∈ clauseVars m) (hQ : ∀ v, feP.has v = true ∨ v ∈ patNames m.pats → feQ.has v = true)
    {newVs : List String} (hnew : ∀ v, v ∈ newVs ↔ v ∈ patNames m.pats ∧ fe.has v = false) (h' : ∀ v, fe'.has v = true ↔ fe.has v = true ∨ v ∈ newVs)
    {T : Sparql.Ref.Sol → List Sparql.Ref.Sol}
    (hT : ∀ a x, x ∈ T a ↔ ∃ ν ∈ (R.map (cut feP)).flatMap (keptRows c m), (∀ v, feP.has v = true → Sparql.at_ (view feQ ν) v = Sparql.at_ a v) ∧ x = withVs newVs a (view feQ ν))
    (g : GS V D sc w' gs' fe' ((R.map (view fe)).flatMap fun a => if (T a).isEmpty then [a] else T a)) :
    CS c V D sc w' gs' fe' (Ref.evalClause c R m) := by
  have feK : ∀ μ ∈ R, ∀ v ∈ clauseVars m, fe.has v = key μ v := fun μ hμ v hv => (cs.rows μ hμ).has_eq (clauseVars_np hv)
  have keyC : ∀ μ v, key (cut feP μ) v = (feP.has v && key μ v) := fun μ v => by
    unfold key; rw [lookup_cut]; cases feP.has v <;> simp
  have cutK : ∀ μ ∈ R, ∀ v ∈ clauseVars m, key (cut feP μ) v = key μ v := fun μ hμ v hv => by
    rw [keyC, ← feK μ hμ v hv]
    cases h : fe.has v with
    | false => simp
    | true => rw [(hP v).mpr ⟨h, hv⟩]; rfl
  have cutV : ∀ μ ∈ R, ∀ v ∈ clauseVars m, val (cut feP μ) v = val μ v := fun μ hμ v hv => by
    cases h : key μ v with
    | false => rw [val_none h, val_none (by rw [cutK μ hμ v hv, h])]
    | true =>
      unfold val; rw [lookup_cut, ite_eq_left ((hP v).mpr ⟨by rw [feK μ hμ v hv, h], hv⟩)]
  have cutO : ∀ μ ∈ R, KOk c m (cut feP μ) := fun μ hμ => by
    refine ⟨fun v k o l => ?_, fun e he a ha => ?_⟩
    · rw [lookup_cut] at l; split at l
      · rename_i h; have := clauseVars_np ((hP _).mp h).2; rw [propKey_isProp] at this; cases this
      · cases l
    · obtain ⟨h1, h2, h3⟩ := (hk μ hμ).acc e he a ha
      obtain ⟨x, hx, e'⟩ := access_vars e a ha
      exact ⟨h1, h2.imp (fun h => by rw [cutK μ hμ _ (by rw [e']; exact cond_vars he hx)]; exact h) id, h3⟩
  -- the matches of a row are those of its Call
  have fwd : ∀ μ ∈ R, ∀ μ' ∈ keptRows c m μ, ∃ x ∈ T (view fe μ), ∀ v ∈ newVs, Sparql.at_ x v = val μ' v := fun μ hμ μ' hm => by
    have k := kept_sound hn (hk μ hμ) hm
    obtain ⟨ν, h1, h2⟩ := kept_move hn (hk μ hμ) (cutO μ hμ) (fun v hv => (cutK μ hμ v hv).symm) hm fun v hv h => by
      rw [cutV μ hμ v hv]
      rw [cutK μ hμ v hv] at h
      unfold val; rw [k.old _ _ (key_iff.mp h)]; rfl
    have k' := kept_sound hn (cutO μ hμ) h1
    refine ⟨_, (hT _ _).mpr ⟨ν, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, h1⟩, fun v hv => ?_, rfl⟩, fun v hv => ?_⟩
    · obtain ⟨hf, hc⟩ := (hP v).mp hv
      rw [at_view_has (hQ v (Or.inl hv)), at_view_has hf, ← cutV μ hμ v hc]
      exact val_of (k'.old _ _ (key_iff.mp (by rw [cutK μ hμ v hc, ← feK μ hμ v hc]; exact hf)))
    · obtain ⟨hp, hf⟩ := (hnew v).mp hv
      rw [at_withVs (fun u hu => by rw [at_view, ((hnew u).mp hu).2]; rfl), ite_eq_left hv, at_view_has (hQ v (Or.inr hp))]
      exact h2 v hp
  have bwd : ∀ μ ∈ R, ∀ x ∈ T (view fe μ), ∃ μ' ∈ keptRows c m μ, ∀ v ∈ newVs, Sparql.at_ x v = val μ' v := fun μ hμ x hx => by
    obtain ⟨ν, h1, h2, rfl⟩ := (hT _ _).mp hx
    obtain ⟨_, hm, h1⟩ := List.mem_flatMap.mp h1
    obtain ⟨μ0, h0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨μ', h3, h4⟩ := kept_move hn (cutO μ0 h0) (hk μ hμ) (fun v hv => by rw [cutK μ0 h0 v hv, ← feK μ0 h0 v hv, feK μ hμ v hv]) h1 fun v hv h => by
      have hf : fe.has v = true := by rw [feK μ hμ v hv]; exact h
      have hp := (hP v).mpr ⟨hf, hv⟩
      have := h2 v hp
      rw [at_view_has (hQ v (Or.inl hp)), at_view_has hf] at this
      exact this.symm
    refine ⟨μ', h3, fun v hv => ?_⟩
    obtain ⟨hp, hf⟩ := (hnew v).mp hv
    rw [at_withVs (fun u hu => by rw [at_view, ((hnew u).mp hu).2]; rfl), ite_eq_left hv, at_view_has (hQ v (Or.inr hp))]
    exact (h4 v hp).symm
  have emp : ∀ μ ∈ R, (T (view fe μ)).isEmpty = (keptRows c m μ).isEmpty := fun μ hμ => by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    constructor
    · intro h
      refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
      obtain ⟨y, hy, _⟩ := fwd μ hμ x hx; rw [h] at hy; cases hy
    · intro h
      refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
      obtain ⟨y, hy, _⟩ := bwd μ hμ x hx; rw [h] at hy; cases hy
  -- the values of a kept row, and of a row without a match
  have same : ∀ μ ∈ R, ∀ μ' ∈ keptRows c m μ, ∀ x ∈ T (view fe μ), (∀ v ∈ newVs, Sparql.at_ x v = val μ' v) → ∀ v, Sparql.at_ (view fe' μ') v = Sparql.at_ x v := fun μ hμ μ' hm x hx e v => by
    have k := kept_sound hn (hk μ hμ) hm
    by_cases hv : v ∈ newVs
    · rw [at_view_has ((h' v).mpr (Or.inr hv)), e v hv]
    · obtain ⟨ν, _, _, rfl⟩ := (hT _ _).mp hx
      rw [at_withVs (fun u hu => by rw [at_view, ((hnew u).mp hu).2]; rfl), ite_eq_right hv, at_view, at_view]
      by_cases hf : fe.has v = true
      · rw [ite_eq_left hf, ite_eq_left ((h' v).mpr (Or.inl hf))]
        exact val_of (k.old _ _ (key_iff.mp ((cs.rows μ hμ).has v hf)))
      · rw [ite_eq_right hf, ite_eq_right fun h => ((h' v).mp h).elim hf hv]
  have none' : ∀ μ ∈ R, ∀ v, Sparql.at_ (view fe' (nulls m μ)) v = Sparql.at_ (view fe μ) v := fun μ hμ v => by
    rw [at_view, at_view]
    by_cases hf : fe.has v = true
    · rw [ite_eq_left hf, ite_eq_left ((h' v).mpr (Or.inl hf))]
      refine val_of ?_
      rw [look_nulls, key_iff.mp ((cs.rows μ hμ).has v hf)]; rfl
    · rw [ite_eq_right hf]
      split
      · rename_i h
        have hv := ((h' v).mp h).resolve_left hf
        have hp := ((hnew v).mp hv).1
        have : key μ v = false := by rw [← feK μ hμ v (pats_vars hp)]; simpa using hf
        refine val_of ?_
        rw [look_nulls, key_false.mp this, ite_eq_left hp]; rfl
      · rfl
  rw [evalClause_eq]
  simp only [ho, Bool.true_and]
  refine ⟨g.ext (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_, fun μ' hm => ?_⟩
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp ha
    rw [emp μ hμ] at hx
    by_cases he : (keptRows c m μ).isEmpty = true
    · rw [ite_eq_left he, List.mem_singleton] at hx; subst hx
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨μ, hμ, by rw [ite_eq_left he]; exact List.mem_singleton.mpr rfl⟩, rfl⟩, none' μ hμ⟩
    · rw [ite_eq_right he] at hx
      obtain ⟨μ', h1, h2⟩ := bwd μ hμ x hx
      exact ⟨_, List.mem_map.mpr ⟨μ', List.mem_flatMap.mpr ⟨μ, hμ, by rw [ite_eq_right he]; exact h1⟩, rfl⟩, same μ hμ μ' h1 x hx h2⟩
  · obtain ⟨μ', hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm
    by_cases he : (keptRows c m μ).isEmpty = true
    · rw [ite_eq_left he, List.mem_singleton] at hm; subst hm
      exact ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, by rw [emp μ hμ, ite_eq_left he]; exact List.mem_singleton.mpr rfl⟩, none' μ hμ⟩
    · rw [ite_eq_right he] at hm
      obtain ⟨x, h1, h2⟩ := fwd μ hμ μ' hm
      exact ⟨x, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, by rw [emp μ hμ, ite_eq_right he]; exact h1⟩, same μ hμ μ' hm x h1 h2⟩
  · obtain ⟨μ', _, rfl⟩ := List.mem_map.mp hx; exact view_fun _ _
  · obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm
    have ro := cs.rows μ hμ
    have pn : ∀ v, v ∈ patNames m.pats → fe'.has v = true := fun v hp => by
      refine (h' v).mpr ?_
      cases hf : fe.has v with
      | true => exact Or.inl rfl
      | false => exact Or.inr ((hnew v).mpr ⟨hp, hf⟩)
    by_cases he : (keptRows c m μ).isEmpty = true
    · rw [ite_eq_left he, List.mem_singleton] at hm; subst hm
      refine ⟨fun v hv => ?_, fun v hv np => ?_, fun v k o l => ?_⟩
      · unfold key; rw [look_nulls]
        rcases (h' v).mp hv with h | h
        · rw [key_iff.mp (ro.has v h)]; rfl
        · rw [ite_eq_left ((hnew v).mp h).1]; cases μ.lookup v <;> rfl
      · by_cases hp : v ∈ patNames m.pats
        · exact pn v hp
        · refine (h' v).mpr (Or.inl (ro.keys v ?_ np))
          unfold key at hv ⊢; rw [look_nulls, ite_eq_right hp, Option.or_none] at hv; exact hv
      · rw [look_nulls, ite_eq_right (fun h => by have := pats_np h; rw [propKey_isProp] at this; cases this), Option.or_none] at l
        obtain ⟨h1, h2⟩ := ro.prop v k o l
        have old : (nulls m μ).lookup v = some (val μ v) := by rw [look_nulls, key_iff.mp h1]; rfl
        exact ⟨by unfold key; rw [old]; rfl, by rw [h2, val_of old]⟩
    · rw [ite_eq_right he] at hm
      have k := kept_sound hn (hk μ hμ) hm
      refine ⟨fun v hv => ?_, fun v hv np => ?_, k.prop⟩
      · rcases (h' v).mp hv with h | h
        · unfold key; rw [k.old _ _ (key_iff.mp (ro.has v h))]; rfl
        · exact k.bound v ((hnew v).mp h).1
      · by_cases hp : v ∈ patNames m.pats
        · exact pn v hp
        · refine (h' v).mpr (Or.inl (ro.keys v ?_ np))
          unfold key at hv ⊢; rwa [k.same v np hp] at hv

theorem has_pick {fe : FEnv} {vs : List String} {v : String} : (fe.pick vs).has v = true ↔ fe.has v = true ∧ v ∈ vs := by
  rw [has_iff, lookup_pick, has_iff]
  by_cases h : v ∈ vs <;> simp [h]

theorem AccFe.kok {fe : FEnv} {m : MatchClause} (h : ∀ e, m.cond = some e → AccFe env c (addCertain fe (patNames m.pats)) (exprAccesses e)) {μ : Row} (r : RowOk c fe μ) :
    KOk c m μ :=
  ⟨r.prop, fun e he a ha => by
    obtain ⟨h1, h2, _, h3⟩ := h e he a ha
    exact ⟨h2, (has_addCertain.mp h1).imp (r.has _) id, h3⟩⟩

theorem clause_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) {acc : List Goal} {fe : FEnv} (g : GI w [] acc fe) {P : Pat} {seen : List String}
    (h : Env' P seen fe) (m : MatchClause) (ch : CH P m) (ha : ∀ v ∈ seen, isBlank v = true → v ∉ clauseVars m) (hnm : MatchNm env labels c fe m) {R : List Row}
    (cs : w.s.defs.toList <+: F → CS c V D sc w acc fe R) :
    Run env w (trClause fe acc m) fun w1 q => w1.s.defs.toList <+: F → CS c V D sc w1 q.1 q.2 (Ref.evalClause c R m) := by
  have he := g.eo
  have cl := h.clear he ch ha
  unfold trClause
  cases ho : m.optional with
  | false =>
    simp only [Bool.not_false, if_true]
    refine (matchPlain_sem hD hsc hf hc hw g PreOk.nil m cl (h.pred he ch ha fun _ _ h => h) hnm cs).post fun w1 q _ _ r hF => ?_
    have := r.2 hF
    rw [evalClause_eq]; simpa [ho] using this
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have nd : ((fe.map (·.1)).filter (clauseVars m).contains).Nodup := he.nd.filter _
    have sF : ∀ v ∈ (fe.map (·.1)).filter (clauseVars m).contains, fe.has v = true := fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
      exact has_iff.mpr ⟨_, he.self p hp⟩
    have sM : ∀ v, v ∈ (fe.map (·.1)).filter (clauseVars m).contains ↔ fe.has v = true ∧ v ∈ clauseVars m := fun v => by
      refine ⟨fun hv => ⟨sF v hv, by simpa using (List.mem_filter.mp hv).2⟩, fun ⟨h1, h2⟩ => List.mem_filter.mpr ⟨?_, by simpa using h2⟩⟩
      obtain ⟨f, l⟩ := has_iff.mp h1
      exact List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩
    generalize (fe.map (·.1)).filter (clauseVars m).contains = s at *
    have hPk := he.pick sF nd
    have hPe : ∀ v f, List.lookup v (fe.pick s) = some f → List.lookup v fe = some f := fun v f l => by
      rw [lookup_pick] at l; split at l
      · exact l
      · cases l
    have hPh : ∀ v, (fe.pick s).has v = true ↔ fe.has v = true ∧ v ∈ clauseVars m := fun v => by
      rw [has_pick, sM]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    show Run env w (do let sArgs ← envArgsOf fe s
                       let left ← newDef [(sArgs, orderGoals acc)] sArgs.length
                       let q ← trMatchPlain (fe.pick s) [callDef left sArgs] [] m
                       optionalCore fe acc sArgs left ((m.pats.flatMap pathNames').eraseDups.filter fun v => !fe.has v) (callDef left sArgs :: q.1) q.2) _
    refine Run.bind (Run.envArgsOf hw he s sF) fun w1 sArgs h1 le1 e1 => ?_
    subst e1
    have hP1 := hPk.le hw h1 le1
    have g1 := g.le hw h1 le1
    rw [← pairs_le le1 hPk]
    have fit : Fits w1 fe (pairs w1.s (fe.pick s)) := pairs_fits hP1 fun p hp => hPe _ _ (hP1.self p hp)
    refine Run.bind (Run.newDefIs h1 _ fit.wf _ _ fun k hk => ?_) fun w2 left h2 le2 dl => ?_
    · rw [List.mem_singleton] at hk; subst hk
      have := g1.close h1 fit
      unfold closeWith at this
      simpa using this
    obtain ⟨dl, look⟩ := dl
    have hP2 := hP1.le h1 h2 le2
    rw [← pairs_le le2 hP1] at dl look ⊢
    have le12 := le1.trans le2
    have fit2 : Fits w2 (fe.pick s) (pairs w2.s (fe.pick s)) := pairs_fits hP2 hP2.self
    have g0 : GI w2 [callDef left ((pairs w2.s (fe.pick s)).map (·.2))] [] (fe.pick s) :=
      ⟨hP2, On.nil, fit2.on h2 dl _, Vs.nil, fun x hx => fit2.vars h2 x (by rwa [gvars_callDef] at hx), fun v b x l n =>
        ⟨fun hx => by simp [gvars, flatPos] at hx, Or.inr (cov_pairs dl (by rw [flatPos_callDef]; simp) v b x l n)⟩⟩
    have clP : Clear (fe.pick s) (patNames m.pats) := fun v hv f l => cl v hv f (hPe v f l)
    have nmP : MatchNm env labels c (fe.pick s) m := ⟨hnm.pats, fun e hce => ⟨(hnm.cond e hce).1, fun a haa => by
      obtain ⟨a1, a2, a3, a4⟩ := (hnm.cond e hce).2 a haa
      obtain ⟨x, hx, e'⟩ := access_vars e a haa
      exact ⟨has_addCertain.mpr ((has_addCertain.mp a1).imp (fun h => (hPh _).mpr ⟨h, by rw [e']; exact cond_vars hce hx⟩) id), a2, a3, a4⟩⟩⟩
    have cs0 : w2.s.defs.toList <+: F → CS c V D sc w2 ([callDef left ((pairs w2.s (fe.pick s)).map (·.2))] ++ []) (fe.pick s) (R.map (cut (fe.pick s))) := fun hF => by
      have k := cs (le12.grows.defs.trans hF)
      have gl := GS.left hD hsc hP2 (W.Le.refl w2) hPe (k.gs.le le12) (defs_look hF look)
      refine ⟨?_, fun μ hm => ?_⟩
      · rw [List.append_nil]
        have e : ∀ μ v, Sparql.at_ (view (fe.pick s) (cut (fe.pick s) μ)) v = Sparql.at_ (restr (fe.pick s) (view fe μ)) v := fun μ v => by
          rw [at_view, at_restr]
          split
          · rename_i hv
            rw [at_view_has ((hPh v).mp hv).1]; unfold val; rw [lookup_cut, ite_eq_left hv]
          · rfl
        refine gl.ext (fun a h1 => ?_) (fun a h1 => ?_) fun a h1 => ?_
        · obtain ⟨b, h2, e1⟩ := List.mem_map.mp h1
          obtain ⟨μ, hμ, e2⟩ := List.mem_map.mp h2
          exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, rfl⟩, fun v => by rw [← e1, ← e2]; exact e μ v⟩
        · obtain ⟨b, h2, e1⟩ := List.mem_map.mp h1
          obtain ⟨μ, hμ, e2⟩ := List.mem_map.mp h2
          exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, rfl⟩, fun v => by rw [← e1, ← e2]; exact e μ v⟩
        · obtain ⟨b, _, e1⟩ := List.mem_map.mp h1; exact e1 ▸ view_fun _ _
      · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hm
        have ro := k.rows μ hμ
        refine ⟨fun v hv => ?_, fun v hv _ => ?_, fun v k o l => ?_⟩
        · unfold key; rw [lookup_cut, ite_eq_left hv, key_iff.mp (ro.has v ((hPh v).mp hv).1)]; rfl
        · unfold key at hv; rw [lookup_cut] at hv; split at hv
          · assumption
          · cases hv
        · rw [lookup_cut] at l; split at l
          · rename_i h; have := clauseVars_np ((hPh _).mp h).2; rw [propKey_isProp] at this; cases this
          · cases l
    refine Run.bind (matchPlain_sem hD hsc hf hc h2 g0 (PreOk.call hP2 left) m clP (h.pred he ch ha hPe) nmP cs0) fun w3 q h3 le3 r => ?_
    obtain ⟨qg, feQ⟩ := q
    obtain ⟨r, cs3⟩ := r
    dsimp only at r cs3 ⊢
    have hP3 := hP2.le h2 h3 le3
    have gr := r.gr
    have d3 := dl.le le3
    have look3 := defs_grow le3 look
    rw [← pairs_le le3 hP2] at gr d3 look3 cs3 ⊢
    have le03 := le12.trans le3
    have g3 := g.le hw h3 le03
    have xQ : Ext (fe.pick s) feQ := (Ext.addCertain (fe.pick s) _).trans r.ext
    have body : GR w3 [] (callDef left ((pairs w3.s (fe.pick s)).map (·.2)) :: qg) feQ :=
      GR.withLeft h3 hP3 xQ.keep (fun _ h => xQ.has h) d3 gr
    have newM : ∀ v, v ∈ (m.pats.flatMap pathNames').eraseDups.filter (fun v => !fe.has v) ↔ v ∈ patNames m.pats ∧ fe.has v = false := fun v => by
      rw [List.mem_filter, List.mem_eraseDups]; simp [patNames]
    have certQ : ∀ v ∈ patNames m.pats, List.lookup v feQ = some tt := fun v hv => r.ext _ _ (look_certain clP v hv)
    have ndN : ((m.pats.flatMap pathNames').eraseDups.filter fun v => !fe.has v).Nodup := (eraseDups_nodup _ _ (Nat.le_refl _)).filter _
    generalize (m.pats.flatMap pathNames').eraseDups.filter (fun v => !fe.has v) = newVs at newM ndN ⊢
    have hiN : ∀ v ∈ newVs, ∀ b, List.lookup v feQ = some (.var b) → w3.s.next ≤ b := fun v hv b l => by
      rw [certQ v ((newM v).mp hv).1] at l; simp [tt] at l
    refine (optionalCore_shape (N := w3.s.next) (w0 := w3) (scope := patNames m.pats) h3 g3 hP3 hPe d3 body
      List.mem_cons_self xQ.keep ndN (fun v hv => ((newM v).mp hv).2) (fun v hv => ((newM v).mp hv).1) (fun v b l => ?_)
      hiN (Nat.le_refl _) (Nat.le_refl _)).post fun w4 q h4 le4 ⟨_, sh⟩ hF => ?_
    · obtain ⟨_, _, e | ⟨b', e, kb⟩⟩ := g3.eo.look l
      · simp [tt] at e
      · cases e; exact kb.lt
    · classical
      have hF3 := le4.grows.defs.trans hF
      have k := (cs (le03.grows.defs.trans hF3)).le le03
      have k3 := cs3 hF3
      have hout : ∀ a ∈ R.map (view fe), ∀ v ∈ newVs, Sparql.at_ a v = none := fun a ha v hv => k.gs.out ha ((newM v).mp hv).2
      let Q := ((R.map (cut (fe.pick s))).flatMap (keptRows c m)).map (view feQ)
      let T : Sparql.Ref.Sol → List Sparql.Ref.Sol := fun a =>
        (Q.filter fun q => decide (∀ v, (fe.pick s).has v = true → Sparql.at_ q v = Sparql.at_ a v)).map (withVs newVs a)
      have hT : ∀ a x, x ∈ T a ↔ ∃ ν ∈ (R.map (cut (fe.pick s))).flatMap (keptRows c m),
          (∀ v, (fe.pick s).has v = true → Sparql.at_ (view feQ ν) v = Sparql.at_ a v) ∧ x = withVs newVs a (view feQ ν) := fun a x => by
        show x ∈ List.map _ _ ↔ _
        rw [List.mem_map]
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨hq, ag⟩ := List.mem_filter.mp hq
          obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hq
          exact ⟨ν, hν, by simpa using ag, rfl⟩
        · rintro ⟨ν, hν, ag, rfl⟩
          exact ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ν, hν, rfl⟩, by simpa using ag⟩, rfl⟩
      have rows := optional_rows (T := T) hD hsc h3 h3 h4 (W.Le.refl _) le4 g3 (Nat.le_refl _) (Nat.le_refl _) hP3 hPe (fun v f l => xQ v f l) body.eo ndN
        (fun v hv => ((newM v).mp hv).2) hiN k.gs k3.gs
        (fun ρ args haa => close_sat hD hsc hP3 hPe k.gs (defs_look hF3 look3) haa)
        (fun a ha m hm => by
          obtain ⟨ν, _, _, rfl⟩ := (hT a m).mp hm
          exact withVs_fun (hout a ha) (k.gs.func a ha))
        (fun a ha q hq ag => by
          obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hq
          exact ⟨_, (hT a _).mpr ⟨ν, hν, ag, rfl⟩, fun v hv => by rw [at_withVs (hout a ha), ite_eq_left hv], fun v hv => by rw [at_withVs (hout a ha), ite_eq_right hv]⟩)
        (fun a ha m hm => by
          obtain ⟨ν, hν, ag, rfl⟩ := (hT a m).mp hm
          exact ⟨_, List.mem_map.mpr ⟨ν, hν, rfl⟩, ag, fun v hv => by rw [at_withVs (hout a ha), ite_eq_left hv], fun v hv => by rw [at_withVs (hout a ha), ite_eq_right hv]⟩)
        sh hF
      refine opt_rows hc.ends ho k (fun μ hμ => AccFe.kok (fun e he => (hnm.cond e he).2) (k.rows μ hμ)) hPh
        (fun v hv => hv.elim xQ.has fun hv => has_iff.mpr ⟨_, certQ v hv⟩) newM (fun v => ?_) hT rows
      obtain ⟨bi, _, _, _, _, _, _, _, _, _, _, e⟩ := sh
      rw [e]; dsimp only
      have nf : FEnv.has (newVs.flatMap (newF bi feQ)) v = true ↔ v ∈ newVs := by
        unfold FEnv.has
        rw [List.any_eq_true]
        constructor
        · rintro ⟨p, hp, e⟩
          obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
          rw [newF, certQ u ((newM u).mp hu).1] at hp
          simp only [tt, List.mem_singleton] at hp; subst hp
          obtain rfl : u = v := by simpa using e
          exact hu
        · intro hv
          exact ⟨(v, .var bi), List.mem_flatMap.mpr ⟨v, hv, by rw [newF, certQ v ((newM v).mp hv).1]; simp [tt]⟩, by simp⟩
      rw [← nf]; unfold FEnv.has; rw [List.any_append, Bool.or_eq_true]

end Metastrudel.Frontend.Cypher
