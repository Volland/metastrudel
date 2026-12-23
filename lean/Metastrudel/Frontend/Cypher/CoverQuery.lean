import Metastrudel.Frontend.Cypher.CoverPath
import Metastrudel.Frontend.Sparql.NonRec

/-!
# A translated Cypher query is safe Datalog

`add-query-frontends-proofs` 2.1. Property accesses, filters, clauses and the entry keep every
definition fine and their own goals covered, so every clause of a successful translation is in
the Datalog fragment (`cypher_translate_fragment`). It holds for every AST, not only for those
the checker accepts.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Datalog
open Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Clause)

/-- The state between the steps of a query: the group so far is covered after `pre`. -/
abbrev Base (pre : List Goal) (r : List Goal × FEnv) (s : TS) : Prop := TableOk s ∧ GroupOk pre s r

theorem Base.grows {pre : List Goal} {r : List Goal × FEnv} : ∀ s t, Grows s t → Base pre r s → Base pre r t :=
  fun s t hg h => ⟨h.1.grows hg, h.2.grows s t hg⟩

/-- A step that only grows the state keeps its table. -/
theorem keepBase {pre pre' : List Goal} {r : List Goal × FEnv} {m : TM (List Goal × FEnv)} (hm : HoareS (Base pre r) m (GroupOk pre'))
    (hp : Preserves m) : HoareS (Base pre r) m (fun s q => Base pre' q s) :=
  ((hm.frame hp (F := TableOk) fun _ _ hg h => h.grows hg).pre fun _ h => ⟨h, h.1⟩).post fun _ _ h => ⟨h.2, h.1⟩

/-! ## The state only grows -/

theorem pres_trRel (r : RelPat) (a b : Nat) : Preserves (trRel r a b) := by
  unfold trRel
  refine Preserves.bind (pres_varOf _) fun rx => Preserves.bind (Preserves.mapM _ (fun _ => pres_nameId _) _) fun tys => ?_
  dsimp only
  split
  · exact Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_nameId _) fun _ => Preserves.pure _) _ _) fun _ => Preserves.pure _
  · refine Preserves.bind (Preserves.newDef _ _) fun j => ?_
    exact Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_nameId _) fun _ => Preserves.pure _) _ _) fun _ => Preserves.pure _

theorem pres_trPath (p : PathPat) : Preserves (trPath p) := by
  unfold trPath
  refine Preserves.bind (pres_varOf _) fun hx => Preserves.bind (pres_trNode _) fun gs => ?_
  refine Preserves.bind (Preserves.forIn _ (fun _ _ => ?_) _ _) fun _ => Preserves.pure _
  exact Preserves.bind (pres_varOf _) fun _ => Preserves.bind (pres_trRel _ _ _) fun _ => Preserves.bind (pres_trNode _) fun _ => Preserves.pure _

theorem pres_trOperand : ∀ o, Preserves (trOperand o)
  | .var v => by unfold trOperand; exact Preserves.bind (pres_varOf _) fun _ => Preserves.pure _
  | .prop v k => by unfold trOperand; exact Preserves.bind (pres_varOf _) fun _ => Preserves.pure _
  | .lit l _ => by unfold trOperand; exact Preserves.pure _

theorem pres_access (fe : FEnv) (pre acc : List Goal) (v k : String) : Preserves (access fe pre acc v k) := by
  unfold access
  dsimp only
  split
  · exact Preserves.pure _
  · exact Preserves.bind (pres_varOf _) fun _ => Preserves.bind (pres_varOf _) fun _ => Preserves.bind (pres_nameId _) fun _ =>
      Preserves.bind (pres_envArgsOf _ _) fun _ => Preserves.bind (Preserves.newDef _ _) fun _ => pres_optionalCore _ _ _ _ _ _ _

theorem pres_accessAll (fe : FEnv) (pre acc : List Goal) (as : List (String × String)) : Preserves (accessAll fe pre acc as) := by
  unfold accessAll
  exact Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_access _ _ _ _ _) fun _ => Preserves.pure _) _ _) fun _ => Preserves.pure _

theorem pres_trExpr (fe : FEnv) : ∀ e, Preserves (trExpr fe e)
  | .or a b => by unfold trExpr; exact Preserves.bind (pres_trExpr fe a) fun _ => Preserves.bind (pres_trExpr fe b) fun _ => Preserves.pure _
  | .and a b => by unfold trExpr; exact Preserves.bind (pres_trExpr fe a) fun _ => Preserves.bind (pres_trExpr fe b) fun _ => Preserves.pure _
  | .not e => by unfold trExpr; exact Preserves.bind (pres_trExpr fe e) fun _ => Preserves.pure _
  | .bool b _ => by unfold trExpr; exact Preserves.pure _
  | .cmp op a b _ => by unfold trExpr; exact Preserves.bind (pres_trOperand _) fun _ => Preserves.bind (pres_trOperand _) fun _ => Preserves.pure _
  | .isNull neg a _ => by
    unfold trExpr
    refine Preserves.bind (pres_trOperand _) fun o => ?_
    cases o <;> exact Preserves.pure _
  | .path p => by
    unfold trExpr
    refine Preserves.bind (pres_valArgs _) fun _ => Preserves.bind (pres_trPath _) fun _ => Preserves.bind (Preserves.newDef _ _) fun _ => ?_
    refine Preserves.bind (Preserves.modifyGet _ fun s => ?_) fun _ => Preserves.pure _
    exact ⟨List.prefix_refl _, Nat.le_refl _, by rw [Array.toList_push]; exact List.prefix_append _ _, List.prefix_refl _, id⟩

theorem pres_applyCond (fe : FEnv) (pre acc : List Goal) (e : Expr) : Preserves (applyCond fe pre acc e) := by
  unfold applyCond
  exact Preserves.bind (pres_accessAll _ _ _ _) fun _ => Preserves.bind (pres_trExpr _ _) fun _ =>
    Preserves.bind (pres_finishFilter _ _ _ _) fun _ => Preserves.pure _

theorem pres_trMatchPlain (fe : FEnv) (pre acc : List Goal) (m : MatchClause) : Preserves (trMatchPlain fe pre acc m) := by
  unfold trMatchPlain
  refine Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_trPath _) fun _ => Preserves.pure _) _ _) fun _ => ?_
  dsimp only
  split
  · exact pres_applyCond _ _ _ _
  · exact Preserves.pure _

theorem pres_trClause (fe : FEnv) (acc : List Goal) (m : MatchClause) : Preserves (trClause fe acc m) := by
  unfold trClause
  split
  · exact pres_trMatchPlain _ _ _ _
  · exact Preserves.bind (pres_envArgsOf _ _) fun _ => Preserves.bind (Preserves.newDef _ _) fun _ =>
      Preserves.bind (pres_trMatchPlain _ _ _ _) fun _ => pres_optionalCore _ _ _ _ _ _ _

theorem pres_trBody (s : Single) : Preserves (trBody s) := by
  unfold trBody
  exact Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_trClause _ _ _) fun _ => Preserves.pure _) _ _) fun _ =>
    pres_accessAll _ _ _ _

theorem pres_entryArgs (fe : FEnv) (keys : List String) : Preserves (entryArgs fe keys) := by
  unfold entryArgs
  refine Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_varOf _) fun _ => ?_) _ _) fun _ => Preserves.pure _
  dsimp only
  split <;> exact Preserves.pure _

theorem pres_trSingle (s : Single) : Preserves (trSingle s) := by
  unfold trSingle
  exact Preserves.bind (pres_trBody s) fun _ => Preserves.bind (pres_entryArgs _ _) fun _ => Preserves.pure _

/-! ## Property accesses -/

theorem pick_one {fe : FEnv} {v : String} {f : QTerm} (h : List.lookup v fe = some f) : fe.pick [v] = [(v, f)] := by
  simp [FEnv.pick, h]

theorem access_ok {pre acc : List Goal} {fe : FEnv} (hp : Cover [] pre) (v k : String) :
    HoareS (Base pre (acc, fe)) (access fe pre acc v k) (GroupOk pre) := by
  unfold access
  dsimp only
  split
  · exact HoareS.pure _ fun s h => h.2
  · rename_i hc
    have hv : fe.has v = true := by
      cases e : fe.has v
      · simp [e] at hc
      · rfl
    obtain ⟨f, hf⟩ := has_lookup hv
    refine HoareS.bind (HoareS.varOf' Base.grows v) fun xv => ?_
    refine HoareS.bind (HoareS.varOf' (fun s t hg h => And.intro (lookup_of_prefix _ (Grows.vars hg) h.1) (Base.grows s t hg h.2)) _) fun xk => ?_
    have h1 := fun s t hg (h : List.lookup (propKey v k) s.vars = some xk ∧ List.lookup v s.vars = some xv ∧ Base pre (acc, fe) s) =>
      And.intro (lookup_of_prefix _ (Grows.vars hg) h.1) (And.intro (lookup_of_prefix _ (Grows.vars hg) h.2.1) (Base.grows s t hg h.2.2))
    refine HoareS.bind (nameId_ok k) fun kid => ?_
    refine HoareS.bind (envArgsOf_ok h1 [v] (fun s h => h.2.2.2.env) (by simpa using hv)) fun sArgs => ?_
    refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro (And.intro h.1.1 (And.intro h.1.2.1 (h.1.2.2.grows hg)))
      (h1 s t hg h.2)) _ _ fun s h c hc => ?_) fun left => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ClauseOk.closeWith h.1.1 hp h.2.2.2.2.cover h.1.2.1
    refine HoareS.use fun s0 h0 => ?_
    obtain ⟨⟨ha, _, he⟩, lk, lv, hb⟩ := h0
    rw [pick_one hf] at he
    obtain ⟨f1, f2, y, l, m⟩ := he (v, f) (by simp)
    dsimp only at l f1 f2; rw [lv] at l; cases l
    -- the part's goals need only the argument
    have cg : Each (tvars sArgs) (guards fe [v]) := by
      have e : guards fe [v] = guards [(v, f)] [v] := by
        have d : [v].eraseDups = [v] := rfl
        have l : List.lookup v [(v, f)] = some f := by simp [List.lookup]
        unfold guards
        rw [d, List.filterMap_cons, List.filterMap_cons, hf, l]; rfl
      rw [e]; exact guards_ok he [v]
    have cl := link_free kid xv (.var xk)
    have cq : Cover (tvars sArgs) (guards fe [v] ++ [linkGoal kid (.var xv) (.var xk), .call Eval.Builtin.le [.var xk, .var xk]]) := by
      refine cg.cover.append (Cover.append (a := [_]) (cl.1.cover.mono (by simp)) (Cover.cmp _ (by decide) _ _ trivial trivial fun w hw => ?_))
      simp [termVars] at hw; subst hw
      exact List.mem_append_right _ (cl.2.2 (by simp [termVars]))
    have hbl : goalsBinds [callDef left sArgs] = tvars sArgs := binds_callDef left sArgs
    refine (optionalCore_ok left _ ha (Cover.append (a := [_]) (Cover.callDef [] left sArgs ha) (by rw [hbl]; exact cq.mono (by simp)))
      (by rw [goalsBinds_append, hbl]; exact List.subset_append_left _ _)).pre
      fun s h => ⟨h.2.2.2.2, ?_⟩
    rw [goalsBinds_append, hbl]
    have e : (List.lookup v fe).toList.map (v, ·) = fe.pick [v] := by rw [pick_one hf, hf]; rfl
    rw [e]
    refine (h.1.2.2.mono (by simp)).append fun p hp => ?_
    simp at hp; subst hp
    refine ⟨trivial, by simp [tt, termVars], xk, h.2.1, List.mem_append_right _ (mem_app' ?_)⟩
    have := cl.2.2 (show xk ∈ termVars (.var xk) by simp [termVars])
    exact mem_app (gs := [_]) this

theorem accessAll_ok {pre acc : List Goal} {fe : FEnv} (hp : Cover [] pre) (as : List (String × String)) :
    HoareS (Base pre (acc, fe)) (accessAll fe pre acc as) (fun s q => Base pre q s) := by
  unfold accessAll
  refine HoareS.bind (Q := fun s (q : List Goal × FEnv) => Base pre q s) ?_ fun q => HoareS.pure _ fun s h => h
  refine HoareS.forIn (Inv := fun s (q : List Goal × FEnv) => Base pre q s) _ as.eraseDups (acc, fe) ?_
  rintro ⟨v, k⟩ _ ⟨a, f⟩
  exact HoareS.bind (keepBase (access_ok hp v k) (pres_access _ _ _ _ _)) fun q => HoareS.pure _ fun s h => h

/-! ## Filters -/

theorem trOperand_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) : ∀ o, HoareS F (trOperand o) (fun s _ => F s)
  | .var v => by unfold trOperand; exact HoareS.bind (HoareS.varOf' hF _) fun _ => HoareS.pure _ fun _ h => h.2
  | .prop v k => by unfold trOperand; exact HoareS.bind (HoareS.varOf' hF _) fun _ => HoareS.pure _ fun _ h => h.2
  | .lit l _ => by unfold trOperand; exact HoareS.pure _ fun _ h => h

theorem trExpr_ok {pre acc : List Goal} {fe : FEnv} : ∀ e : Expr,
    HoareS (Base pre (acc, fe)) (trExpr fe e) (fun s x => x.atomsAll (AtomEnv s fe) ∧ Base pre (acc, fe) s) := by
  have two : ∀ (a b : Expr) (f : Frontend.Expr → Frontend.Expr → Frontend.Expr),
      (∀ A x y, x.atomsAll A → y.atomsAll A → (f x y).atomsAll A) →
      HoareS (Base pre (acc, fe)) (trExpr fe a) (fun s x => x.atomsAll (AtomEnv s fe) ∧ Base pre (acc, fe) s) →
      HoareS (Base pre (acc, fe)) (trExpr fe b) (fun s x => x.atomsAll (AtomEnv s fe) ∧ Base pre (acc, fe) s) →
      HoareS (Base pre (acc, fe)) (do let x ← trExpr fe a; let y ← trExpr fe b; pure (f x y))
        (fun s x => x.atomsAll (AtomEnv s fe) ∧ Base pre (acc, fe) s) := by
    intro a b f hf ha hb
    refine HoareS.bind ha fun x => ?_
    refine HoareS.bind ((hb.frame (pres_trExpr fe b) (F := fun s => x.atomsAll (AtomEnv s fe) ∧ Base pre (acc, fe) s) fun s t hg h =>
      ⟨atomsAll_mono (fun j => AtomEnv.grows hg h.2.2.env) x h.1, Base.grows s t hg h.2⟩).pre fun s h => ⟨h.2, h⟩) fun y =>
      HoareS.pure _ fun s h => ⟨hf _ x y h.2.1 h.1.1, h.1.2⟩
  intro e
  induction e with
  | or a b iha ihb => simp only [trExpr]; exact two a b .or (fun _ _ _ h1 h2 => ⟨h1, h2⟩) iha ihb
  | and a b iha ihb => simp only [trExpr]; exact two a b .and (fun _ _ _ h1 h2 => ⟨h1, h2⟩) iha ihb
  | not e ih => simp only [trExpr]; exact HoareS.bind ih fun x => HoareS.pure _ fun s h => h
  | bool b _ => simp only [trExpr]; exact HoareS.pure _ fun s h => ⟨trivial, h⟩
  | cmp op a b _ =>
    simp only [trExpr]
    exact HoareS.bind (trOperand_ok Base.grows a) fun x => HoareS.bind (trOperand_ok Base.grows b) fun y => HoareS.pure _ fun s h => ⟨trivial, h⟩
  | isNull neg a _ =>
    simp only [trExpr]
    refine HoareS.bind (trOperand_ok Base.grows a) fun x => ?_
    cases x with
    | var i => refine HoareS.pure _ fun s h => ⟨?_, h⟩; cases neg <;> trivial
    | term t => exact HoareS.pure _ fun s h => ⟨trivial, h⟩
  | path p =>
    simp only [trExpr]
    refine HoareS.useAt fun s0 h0 => ⟨fun s => fe.flatMap (argOf s) = fe.flatMap (argOf s0) ∧
      EnvOk s fe (tvars (fe.flatMap (argOf s0))), ⟨rfl, (envArgs_ok h0.2.env).2.2⟩, ?_⟩
    generalize fe.flatMap (argOf s0) = L
    have hG : ∀ s t, Grows s t → (Base pre (acc, fe) s ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) →
        (Base pre (acc, fe) t ∧ fe.flatMap (argOf t) = L ∧ EnvOk t fe (tvars L)) := fun s t hg h =>
      ⟨Base.grows s t hg h.1, by rw [argOf_grows hg h.2.2]; exact h.2.1, h.2.2.grows hg⟩
    generalize hvs : ((pathNames' p).filter fe.has).eraseDups = vs
    have mv : ∀ v ∈ vs, v ∈ pathNames' p ∧ fe.has v = true := fun v hv => by
      rw [← hvs, List.mem_eraseDups] at hv; exact List.mem_filter.mp hv
    -- the arguments, by value variable
    refine HoareS.bind (Q := fun s a => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L ∧
        ∀ w ∈ tvars a, ∃ v ∈ vs, List.lookup v s.vars = some w) ∧
        Base pre (acc, fe) s ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) ?_ fun a => ?_
    · unfold valArgs
      refine (HoareS.mapM' (F := fun s => Base pre (acc, fe) s ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L))
        (R := fun s t => ∃ v ∈ vs, ∃ x, t = .var x ∧ List.lookup v s.vars = some x ∧ x ∈ tvars L)
        (fun b s t hg ⟨v, hv, x, e, l, m⟩ => ⟨v, hv, x, e, lookup_of_prefix _ (Grows.vars hg) l, m⟩) _
        (fun v => Preserves.bind (pres_varOf v) fun _ => Preserves.pure _) vs fun v hv => ?_).post fun s a h => ⟨⟨?_, ?_, ?_⟩, h.2⟩
      · refine HoareS.bind (HoareS.varOf' hG v) fun x => HoareS.pure _ fun s h => ⟨⟨v, hv, x, rfl, h.1, ?_⟩, h.2⟩
        obtain ⟨y, l, m⟩ := h.2.2.2.bound (mv v hv).2
        rw [h.1] at l; cases l; exact m
      · intro t ht; obtain ⟨_, _, _, rfl, _⟩ := h.1 t ht; trivial
      · intro w hw
        obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨_, _, _, rfl, _, m⟩ := h.1 t ht
        simp [termVars] at hw; subst hw; exact m
      · intro w hw
        obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨v, hv, _, rfl, l, _⟩ := h.1 t ht
        simp [termVars] at hw; subst hw; exact ⟨v, hv, l⟩
    have hK := fun s t hg (h : ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L ∧ ∀ w ∈ tvars a, ∃ v ∈ vs, List.lookup v s.vars = some w) ∧
        Base pre (acc, fe) s ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) =>
      show ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L ∧ ∀ w ∈ tvars a, ∃ v ∈ vs, List.lookup v t.vars = some w) ∧
          Base pre (acc, fe) t ∧ fe.flatMap (argOf t) = L ∧ EnvOk t fe (tvars L) from
      ⟨⟨h.1.1, h.1.2.1, fun w hw => by
        obtain ⟨v, hv, l⟩ := h.1.2.2 w hw; exact ⟨v, hv, lookup_of_prefix _ (Grows.vars hg) l⟩⟩, hG s t hg h.2⟩
    refine HoareS.bind (trPath_ok hK p) fun q => ?_
    obtain ⟨gs, rels⟩ := q
    dsimp only
    refine HoareS.bind (Q := fun s j => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L) ∧
        Base pre (acc, fe) s ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) ?_ fun j => ?_
    · refine HoareS.use fun s1 h1 => ?_
      obtain ⟨⟨g1, g2, g3⟩, ⟨a1, a2, a3⟩, _⟩ := h1
      refine ((HoareS.newDef hG _ _ fun c hc => ?_).pre fun s h => h.2.2).post fun s j h => ⟨⟨a1, a2⟩, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine ClauseOk.of_cover a1 (g1.cover.append ((uniqueness_each rels g2).cover.mono (by simp))) fun w hw => mem_app ?_
      obtain ⟨v, hv, l⟩ := a3 w hw
      obtain ⟨y, l', m⟩ := g3 v (mv v hv).1
      rw [l] at l'; cases l'; exact m
    · refine HoareS.bind (Q := fun s i => AtomEnv s fe i ∧ Base pre (acc, fe) s) (fun env s hs h => ⟨hs, ?_, ?_⟩) fun i =>
        HoareS.pure _ fun s h => h
      · obtain ⟨⟨h1, h2⟩, _, h3, _⟩ := h
        refine ⟨j, a, ?_, h1, ?_⟩
        · show (s.atoms.push (callDef j a))[s.atoms.size]? = _
          rw [Array.getElem?_push_size]
        · show tvars a ⊆ tvars (fe.flatMap (argOf s))
          rw [h3]; exact h2
      · exact ⟨h.2.1.1, h.2.1.2.cover, h.2.1.2.env⟩

theorem applyCond_ok {pre acc : List Goal} {fe : FEnv} (hp : Cover [] pre) (e : Expr) :
    HoareS (Base pre (acc, fe)) (applyCond fe pre acc e) (GroupOk pre) := by
  unfold applyCond
  refine HoareS.bind (accessAll_ok hp _) fun q => ?_
  obtain ⟨acc', fe'⟩ := q
  dsimp only
  refine HoareS.bind (trExpr_ok e) fun φ => ?_
  refine HoareS.bind (Q := fun s gs => GroupOk pre s (gs, fe')) (fun env s hs h => ?_) fun gs => HoareS.pure _ fun s h => h.order
  obtain ⟨h1, h2, h3⟩ := finishFilter_ok hp h.2.2.cover (some φ) env s hs h.2.2.env h.2.1 (fun e he => by cases he; exact h.1)
  exact ⟨h1, h2, h3⟩

/-! ## Clauses -/

theorem trMatchPlain_ok {pre acc : List Goal} {fe : FEnv} (hp : Cover [] pre) (m : MatchClause) :
    HoareS (Base pre (acc, fe)) (trMatchPlain fe pre acc m) (GroupOk pre) := by
  unfold trMatchPlain
  let Inv := fun (d : List PathPat) (s : TS) (q : List Goal × List Nat) =>
    (Free q.1 ∧ (∀ x ∈ q.2, x ∈ goalsBinds q.1) ∧ ∀ v ∈ d.flatMap pathNames', Bound s (goalsBinds q.1) v) ∧ Base pre (acc, fe) s
  refine HoareS.bind (Q := Inv m.pats) ?_ fun q => ?_
  · refine HoareS.pre (HoareS.forInDone (Inv := Inv) _ m.pats [] ([], []) ?_) fun s h => ⟨⟨Cover.nil _, by simp, by simp⟩, h⟩
    rintro p _ d ⟨gs, rels⟩
    dsimp only
    refine HoareS.bind (trPath_ok (F := fun s => Inv d s (gs, rels)) (fun s t hg h =>
      ⟨⟨h.1.1, h.1.2.1, fun v hv => (h.1.2.2 v hv).grows hg⟩, Base.grows s t hg h.2⟩) p) fun q => HoareS.pure _ fun s h => ⟨_, rfl, ?_⟩
    obtain ⟨⟨g1, g2, g3⟩, ⟨i1, i2, i3⟩, f⟩ := h
    refine ⟨⟨i1.append g1, fun x hx => ?_, fun v hv => ?_⟩, f⟩
    · exact (List.mem_append.mp hx).elim (fun h => mem_app (i2 x h)) fun h => mem_app' (g2 x h)
    · rw [List.flatMap_append] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (i3 v hv).sub fun _ h => mem_app h
      · exact (g3 v (by simpa using hv)).sub fun _ h => mem_app' h
  · obtain ⟨gs, rels⟩ := q
    dsimp only
    have all : ∀ s, Inv m.pats s (gs, rels) → Base pre (acc ++ guards fe (m.pats.flatMap pathNames') ++ gs ++ uniqueness rels,
        addCertain fe (m.pats.flatMap pathNames')) s := fun s h =>
      ⟨h.2.1, (h.2.2.extend _ h.1.1.cover h.1.2.2).add ((uniqueness_each rels h.1.2.1).cover.mono fun w hw =>
        List.mem_append_right _ (mem_app' hw))⟩
    split
    · exact (applyCond_ok hp _).pre all
    · exact HoareS.pure _ fun s h => (all s h).2.order

theorem trClause_ok {acc : List Goal} {fe : FEnv} (m : MatchClause) :
    HoareS (Base [] (acc, fe)) (trClause fe acc m) (GroupOk []) := by
  unfold trClause
  split
  · exact trMatchPlain_ok (Cover.nil _) m
  · dsimp only
    generalize hvs : (fe.map (·.1)).filter (clauseVars m).contains = vs
    have hsh : ∀ v ∈ vs, fe.has v = true := fun v hv => by rw [← hvs] at hv; exact mem_shared hv
    refine HoareS.bind (envArgsOf_ok Base.grows vs (fun s h => h.2.env) hsh) fun sArgs => ?_
    have hG := fun s t hg (h : ((∀ t ∈ sArgs, NoFn t) ∧ tvars sArgs ⊆ goalsBinds [] ++ goalsBinds acc ∧ EnvOk s (fe.pick vs) (tvars sArgs)) ∧
        Base [] (acc, fe) s) => And.intro (And.intro h.1.1 (And.intro h.1.2.1 (h.1.2.2.grows hg))) (Base.grows s t hg h.2)
    refine HoareS.bind (HoareS.newDef' hG _ _ fun s h c hc => ?_) fun left => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ClauseOk.of_cover h.1.1 h.2.2.cover (by simpa [goalsBinds] using h.1.2.1)
    refine HoareS.use fun s0 h0 => ?_
    have ha := h0.1.1
    have hb : goalsBinds [callDef left sArgs] = tvars sArgs := binds_callDef left sArgs
    refine HoareS.bind (((trMatchPlain_ok (Cover.callDef _ _ _ ha) m).frame (pres_trMatchPlain _ _ _ _) hG).pre fun s h =>
      ⟨⟨h.2.1, Cover.nil _, ?_⟩, h⟩) fun q => ?_
    · refine EnvOk.mono (V := tvars sArgs) h.1.2.2 ?_
      rw [hb]; simp
    · obtain ⟨qg, feQ⟩ := q
      refine HoareS.use fun s1 h1 => ?_
      have hc := h1.1.cover
      rw [hb] at hc
      refine (optionalCore_ok left _ ha (Cover.append (a := [_]) (Cover.callDef [] left sArgs ha) (by rw [hb]; exact hc.mono (by simp)))
        (by rw [goalsBinds_append, hb]; exact List.subset_append_left _ _)).pre
        fun s h => ⟨h.2.2.2, ?_⟩
      rw [goalsBinds_append]
      exact h.1.env

/-! ## The parts and the entry -/

theorem trBody_ok (p : Single) : HoareS TableOk (trBody p) (fun s q => Base [] q s) := by
  unfold trBody
  refine HoareS.bind (Q := fun s (q : List Goal × FEnv) => Base [] q s) ?_ fun q => accessAll_ok (Cover.nil _) _
  refine HoareS.pre (HoareS.forIn (Inv := fun s (q : List Goal × FEnv) => Base [] q s) _ p.clauses ([], []) ?_)
    fun s h => ⟨h, Cover.nil _, by simp [EnvOk]⟩
  rintro m _ ⟨a, f⟩
  exact HoareS.bind (keepBase (trClause_ok m) (pres_trClause _ _ _)) fun q => HoareS.pure _ fun s h => h

theorem trSingle_ok (p : Single) : HoareS TableOk (trSingle p) (fun s r => ClauseOk (r.1, r.2.1) ∧ TableOk s) := by
  unfold trSingle
  refine HoareS.bind (trBody_ok p) fun q => ?_
  obtain ⟨goals, fe'⟩ := q
  dsimp only
  refine HoareS.bind (Q := fun s (r : List QTerm × List Nat) =>
      ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ Base [] (goals, fe') s) ?_ fun r => HoareS.pure _ fun s h =>
        ⟨ClauseOk.of_cover h.1.1 h.2.2.cover h.1.2, h.2.1⟩
  · unfold entryArgs
    refine HoareS.bind (Q := fun s (r : List QTerm × List Nat) =>
      ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ Base [] (goals, fe') s) ?_ fun r => HoareS.pure _ fun s h => h
    refine HoareS.pre (HoareS.forIn (Inv := fun s (r : List QTerm × List Nat) =>
      ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ Base [] (goals, fe') s) _ _ ([], []) ?_)
      fun s h => And.intro ⟨by simp, by simp [tvars]⟩ h
    intro k _ r
    refine HoareS.bind (HoareS.varOf' (F := fun s => ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ Base [] (goals, fe') s)
      (fun s t hg h => ⟨h.1, Base.grows s t hg h.2⟩) k) fun x => ?_
    have add : ∀ a b : QTerm, NoFn a → NoFn b → termVars a ⊆ goalsBinds goals → termVars b ⊆ goalsBinds goals →
        ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) →
        (∀ t ∈ r.1 ++ [a, b], NoFn t) ∧ tvars (r.1 ++ [a, b]) ⊆ goalsBinds goals := by
      intro a b ha hb va vb h
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases List.mem_append.mp ht with ht | ht
        · exact h.1 t ht
        · simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [tvars_append]
        refine List.append_subset.mpr ⟨h.2, ?_⟩
        rw [show tvars [a, b] = termVars a ++ (termVars b ++ []) from rfl, List.append_nil]
        exact List.append_subset.mpr ⟨va, vb⟩
    split
    · rename_i f hf
      refine HoareS.pure _ fun s h => ⟨?_, h.2.2⟩
      obtain ⟨h1, h2, y, h3, h4⟩ := h.2.2.2.env _ (lookup_mem _ _ _ hf)
      rw [h.1] at h3; cases h3
      exact add f (.var x) h1 trivial (by simpa [goalsBinds] using h2) (by simpa [goalsBinds, termVars] using h4) h.2.1
    · exact HoareS.pure _ fun s h => ⟨add ff ff trivial trivial (by simp [ff, termVars]) (by simp [ff, termVars]) h.2.1, h.2.2⟩

theorem trParts_ok (ps : List Single) : HoareS TableOk (trParts ps) (fun _ r => ∀ c ∈ r.1, ClauseOk c) := by
  unfold trParts
  refine HoareS.bind (HoareS.mapM (F := TableOk) (R := fun _ r => ClauseOk (r.1, r.2.1)) _ ps fun p _ => trSingle_ok p) fun rs => ?_
  refine HoareS.pure _ fun s h c hc => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, _, h⟩ := h.1 r hr; exact h

/-- Every definition of a translated query, its entry included, is fine. -/
theorem query_defs_ok (q : Query) (ar : List (List QTerm × List Goal) → Nat) :
    HoareS TableOk (do let r ← trParts (q.first :: q.rest.map (·.2)); let _ ← newDef r.1 (ar r.1); get : TM TS) (fun s t => t = s) := by
  refine HoareS.bind (trParts_ok _) fun r => HoareS.use fun s h => ?_
  exact HoareS.bind (Q := fun _ _ => True) ((HoareS.newDef (F := fun _ => True) (fun _ _ _ h => h) _ _ h).pre fun _ _ => trivial) fun _ =>
    fun env s hs _ => ⟨hs, rfl⟩

-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: proof}
/-- Every clause of a successful Cypher translation is in the Datalog fragment: it lowers and is
safe in stored order. -/
theorem cypher_translate_fragment (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) (c : Compiled)
    (hc : translate H h env q = .ok c) : ∀ cl ∈ c.program.clauses, InFragment h cl := by
  have key := query_defs_ok q (fun cls => (cls.head?.map (·.1.length)).getD 0) env {} (by intro d hd; simp at hd) (by simp [TableOk])
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc key
  split at hc
  · cases hc
  · cases hc
    refine nameDefs_fragment H h _ _ fun d hd c hc => ?_
    exact ClauseOk.inFragment (key.1 d hd c hc) h auxSelf

-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: proof}
/-- The program of a translated Cypher query is not recursive. -/
theorem cypher_translate_nonrecursive (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) (c : Compiled)
    (hc : translate H h env q = .ok c) : NonRecursive c.program.clauses := by
  have key := query_defs_ok q (fun cls => (cls.head?.map (·.1.length)).getD 0) env {} (by intro d hd; simp at hd) (by simp [TableOk])
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc key
  split at hc
  · cases hc
  · cases hc
    refine nameDefs_nonrecursive H h _ _ fun d hd c hc => ?_
    obtain ⟨_, _, _, ⟨_, _, _, hk⟩, _⟩ := key.1 d hd c hc
    exact hk

end Metastrudel.Frontend.Cypher
