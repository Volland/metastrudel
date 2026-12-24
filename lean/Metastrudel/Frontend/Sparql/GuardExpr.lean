import Metastrudel.Frontend.Sparql.GuardGraph

/-!
# Filters are guarded

`add-query-frontends-proofs` 1.4. An `EXISTS` group shares only variables that are always bound
where it stands, so its atom is a Call over real values.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-- A new atom for a Call over variables that are always bound. -/
theorem Run.atom {w : W} (hw : w.Ok) {fe : FEnv} {k : Nat} {args : List QTerm} (d : Def w k ((realZs args).map (·.1))) (h : Sure w fe args) :
    Run env w (modifyGet fun st : TS => (st.atoms.size, { st with atoms := st.atoms.push (callDef k args) }) : TM Nat)
      fun w1 j => AtomG w1 fe j ∧ w1.s.atoms[j]? = some (callDef k args) := by
  refine ⟨w.U, w.Sg, ⟨hw.tab, hw.bnd, hw.inj, hw.defs⟩, ⟨⟨List.prefix_refl _, Nat.le_refl _, ?_, List.prefix_refl _, id⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h⟩, ⟨k, args, ?_, d, h⟩, ?_⟩
  · show w.s.atoms.toList <+: (w.s.atoms.push _).toList
    simp
  all_goals
    show (w.s.atoms.push _)[w.s.atoms.size]? = _
    rw [Array.getElem?_push_size]

theorem needG_drop (g : List Elt) : needG (dropOptionals g) ≤ needG g :=
  needG_sub (dropOptionals_drops g).sub

/-- What a filter translated with fuel `n` promises. -/
def XSpec (env : Env) (n : Nat) : Prop := ∀ (w : W) (fe : FEnv) (base : List Goal) (e : Sparql.Expr) (M : List String),
  w.Ok → needE e ≤ n → GI w [] base fe → FlagsIn fe M → ExOk M e →
    Run env w (trExpr n fe base e) fun w1 φ => φ.atomsAll (AtomG w1 fe)

theorem pairs_real {w : W} {fe : FEnv} (hf : FeOk w fe) : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe ∧ p.2 = tt) →
    pairs w.s l = realZs ((pairs w.s l).map (·.2)) ∧ Sure w fe ((pairs w.s l).map (·.2))
  | [], _ => by simp [pairs, realZs, Sure]
  | (v, f) :: l, h => by
    obtain ⟨h1, h2⟩ := h _ (by simp : (v, f) ∈ (v, f) :: l)
    dsimp only at h2; subst h2
    obtain ⟨i1, i2⟩ := pairs_real hf l fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨x, n, _⟩ := hf.ent _ h1
    have e : pairs w.s ((v, tt) :: l) = (.real, .var x) :: pairs w.s l := by
      simp only [pairs, List.flatMap_cons, pairOf, tt, n.val]; rfl
    rw [e]
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [List.map_cons, realZs, List.cons.injEq, true_and]; exact i1
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨v, x, rfl, n, hf.self _ h1⟩
      · exact i2 t ht

/-- What the translator builds for `EXISTS`, `g` being the group without the parts it drops: an atom
that calls a definition of the group, started from the rows on the left or evaluated alone. -/
def ExistsShape (env : Env) (n : Nat) (w : W) (fe : FEnv) (base : List Goal) (neg : Bool) (g : List Elt) (w' : W) (φ : Frontend.Expr) : Prop :=
  ∃ (j k nk : Nat) (args : List QTerm), φ = (if neg = true then (Frontend.Expr.atom j).not else Frontend.Expr.atom j) ∧
    w'.s.atoms[j]? = some (callDef k args) ∧
    ((∃ (w2 w3 : W) (left nl : Nat) (qg : List Goal) (feQ : FEnv), (w2.Ok ∧ w3.Ok) ∧ (W.Le w w2 ∧ W.Le w2 w3 ∧ W.Le w3 w') ∧
        w2.s.defs[left]? = some ⟨[((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2), orderGoals base)], nl⟩ ∧
        GI w2 [] [callDef left ((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2))] (fe.pick (sharedVars fe g)) ∧
        (((trElts n (fe.pick (sharedVars fe g)) [callDef left ((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2))] g).run env).run w2.s) = ((qg, feQ), w3.s) ∧
        Ext (fe.pick (sharedVars fe g)) feQ ∧ (∀ v f, List.lookup v (fe.pick (sharedVars fe g)) = some f → List.lookup v fe = some f ∧ f = tt) ∧
        args = (pairs w3.s (fe.pick (sharedVars fe g))).map (·.2) ∧
        w'.s.defs[k]? = some ⟨[(args, orderGoals (startWith (callDef left args) qg))], nk⟩) ∨
      (readsOuter fe g = false ∧ (∀ v ∈ sharedVars fe g, List.lookup v fe = some tt) ∧
        ∃ (w1 w2 : W) (qg : List Goal) (feQ : FEnv), (w1.Ok ∧ w2.Ok) ∧ (W.Le w w1 ∧ W.Le w1 w2 ∧ W.Le w2 w') ∧
          (((trElts n [] [] g).run env).run w.s) = ((qg, feQ), w1.s) ∧ (∀ v ∈ g.flatMap certE, List.lookup v feQ = some tt) ∧
          args = ((sharedBound fe g).filter feQ.has).map (fun v => .var (valOf w2.s v)) ∧
          (∀ v ∈ (sharedBound fe g).filter feQ.has, ∃ x, Named w2 v x) ∧
          w'.s.defs[k]? = some ⟨[(args, orderGoals qg)], nk⟩))

theorem expr_exists_shape {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {fe : FEnv} {base : List Goal} {neg : Bool} {g0 : List Elt} {sp : Span}
    {M : List String} (hn : needG g0 ≤ n) (gi : GI w [] base fe) (hM : FlagsIn fe M)
    (ho : (∀ v ∈ (patG g0).allVars, v ∉ M) ∧ AbsOk M (patG g0)) :
    Run env w (trExpr (n + 1) fe base (.exists neg g0 sp)) fun w1 φ => φ.atomsAll (AtomG w1 fe) ∧
      ExistsShape env n w fe base neg (dropOptionals g0) w1 φ := by
  have hf := gi.eo
  have tail : ∀ (w1 : W) (k : Nat) (args : List QTerm), w1.Ok → Def w1 k ((realZs args).map (·.1)) → Sure w1 fe args →
      Run env w1 (do let a ← modifyGet fun st : TS => (st.atoms.size, { st with atoms := st.atoms.push (callDef k args) })
                     pure (if neg = true then (Frontend.Expr.atom a).not else Frontend.Expr.atom a) : TM Frontend.Expr)
        fun w2 φ => φ.atomsAll (AtomG w2 fe) ∧ W.Le w1 w2 ∧ ∃ j, φ = (if neg = true then (Frontend.Expr.atom j).not else Frontend.Expr.atom j) ∧
          w2.s.atoms[j]? = some (callDef k args) := fun w1 k args h1 d s => by
    refine Run.bind (Run.atom h1 d s) fun w2 j h2 le2 ⟨a, e⟩ => Run.pure h2 _ ⟨?_, le2, j, rfl, e⟩
    cases neg <;> exact a
  have hn' := Nat.le_trans (needG_drop g0) hn
  have ho' : AbsOk M (patG (dropOptionals g0)) := dropOptionals_ok ho.2
  have sT : ∀ v, v ∈ sharedVars fe (dropOptionals g0) → List.lookup v fe = some tt := fun v hv => by
    rw [sharedVars_mem] at hv
    obtain ⟨f, l⟩ := has_iff.mp hv.1
    rcases hf.flag l with rfl | ⟨b, rfl⟩
    · exact l
    · exact absurd (hM v b l) (ho.1 v (groupVars_all (dropOptionals_vars hv.2)))
  unfold ExistsShape
  simp only [trExpr]
  generalize dropOptionals g0 = g at *
  split
  · rename_i hr
    have nd : (sharedVars fe g).Nodup := by unfold sharedVars; exact hf.nd.filter _
    generalize sharedVars fe g = s at *
    have sF : ∀ v ∈ s, fe.has v = true := fun v hv => has_iff.mpr ⟨_, sT v hv⟩
    have hP := hf.pick sF nd
    have hPe : ∀ v f, List.lookup v (fe.pick s) = some f → List.lookup v fe = some f ∧ f = tt := fun v f l => by
      rw [lookup_pick] at l; split at l
      · rename_i hv; refine ⟨l, ?_⟩; rw [sT v hv] at l; cases l; rfl
      · cases l
    refine Run.bind (Run.envArgsOf hw hf s sF) fun w1 sArgs h1 le1 e1 => ?_
    subst e1
    have hP1 := hP.le hw h1 le1
    have g1 := gi.le hw h1 le1
    rw [← pairs_le le1 hP]
    have fit : Fits w1 fe (pairs w1.s (fe.pick s)) := pairs_fits hP1 fun p hp => (hPe _ _ (hP.self p hp)).1
    refine Run.bind (Run.newDefIs h1 _ fit.wf _ _ fun c hcm => ?_) fun w2 left h2 le2 ⟨dl, dis⟩ => ?_
    · rw [List.mem_singleton] at hcm; subst hcm; exact g1.closeNil h1 fit
    have hP2 := hP1.le h1 h2 le2
    rw [← pairs_le le2 hP1] at dl dis ⊢
    refine Run.bind (ih w2 (fe.pick s) _ g M h2 hn' (GI.left h2 hP2 dl) (fun v b l => by simpa [tt] using (hPe v _ l).2) ho').exact fun w3 q h3 le3 ⟨t, x3⟩ => ?_
    obtain ⟨qg, feQ⟩ := q
    dsimp only
    have hP3 := hP2.le h2 h3 le3
    have d3 := dl.le le3
    rw [← pairs_le le3 hP2] at d3 ⊢
    have xQ : Ext (fe.pick s) feQ := fun v f l => by obtain ⟨_, rfl⟩ := hPe v f l; exact t.sure v l
    have gr := GR.startWith h3 hP3 xQ.keep (fun _ h => xQ.has h) d3 t.gr
    obtain ⟨rz, su⟩ := pairs_real (hf.le hw h3 ((le1.trans le2).trans le3)) (fe.pick s) fun p hp => by
      have := hPe _ _ (hP.self p hp); exact ⟨lookup_mem _ _ _ this.1, this.2⟩
    have fit3 : Fits w3 (fe.pick s) (pairs w3.s (fe.pick s)) := pairs_fits hP3 hP3.self
    generalize hzs : pairs w3.s (fe.pick s) = zs at *
    refine Run.bind (Run.newDefIs h3 ((realZs (zs.map (·.2))).map (·.1)) (realZs_wf _) _ _ fun c hcm => ?_) fun w4 j h4 le4 ⟨dj, dks⟩ =>
      (tail w4 j _ h4 dj (su.le le4 fun _ h => h)).post fun w5 φ _ _ ⟨a, le5, i, e1, e2⟩ =>
        ⟨a, i, j, _, _, e1, e2, Or.inl ⟨w2, w3, left, _, qg, feQ, ⟨h2, h3⟩, ⟨le1.trans le2, le3, le4.trans le5⟩, dis, GI.left h2 hP2 dl, x3, xQ, hPe,
          by rw [hzs], defs_grow le5 dks⟩⟩
    rw [List.mem_singleton] at hcm; subst hcm
    refine ClauseG.real (kap w3 feQ) (fun u hu => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
      rw [rz] at hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hu
      obtain ⟨v, x, e, n, l⟩ := su _ hu
      have := fit3 z' hz'
      dsimp only at e ⊢
      rw [e]
      refine ⟨by simp [ff], Or.inl ?_⟩
      have hr : z' = (.real, z'.2) := by
        have : z' ∈ realZs (zs.map (·.2)) := by rw [← rz]; exact hz'
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp this; rfl
      rw [hr] at this
      obtain ⟨v', x', e', n', l'⟩ := this
      rw [e] at e'; cases e'
      exact kap_tt h3 n' (xQ v' _ l')
    · exact gr.nilOn.order
  · rename_i hr
    have cT : ∀ v ∈ sharedBound fe g, List.lookup v fe = some tt ∧ v ∈ (patG g).certain := fun v hv => by
      rw [sharedBound_mem] at hv
      have hs : v ∈ sharedVars fe g := sharedVars_mem.mpr ⟨hv.1, scope_groupVars hv.2⟩
      refine ⟨sT v hs, ?_⟩
      unfold readsOuter at hr
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hr
      simpa using List.any_eq_false.mp hr.1 v hs
    refine Run.bind (ih.alone hw hn' ho').exact fun w1 q h1 le1 ⟨t, x1⟩ => ?_
    obtain ⟨qg, feQ⟩ := q
    dsimp only
    refine Run.bind (Run.valArgs h1 _) fun w2 args h2 le2 ha => ?_
    have q2 := t.gr.le h1 h2 le2
    have ofA : ∀ u ∈ args, ∃ v x, u = .var x ∧ Named w2 v x ∧ v ∈ sharedBound fe g := fun u hu => by
      rw [ha.1] at hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨x, n⟩ := ha.2 v hv
      exact ⟨v, x, by rw [n.val], n, (List.mem_filter.mp hv).1⟩
    refine Run.bind (Run.newDefIs h2 _ (realZs_wf args) _ _ fun c hcm => ?_) fun w3 j h3 le3 ⟨dj, dks⟩ => (tail w3 j _ h3 dj fun u hu => ?_).post
      fun w5 φ _ _ ⟨a, le5, i, e1, e2⟩ => ⟨a, i, j, _, _, e1, e2, Or.inr ⟨by simpa using hr, sT, w1, w2, qg, feQ, ⟨h1, h2⟩, ⟨le1, le2, le3.trans le5⟩, x1, t.cert, ha.1, ha.2,
        defs_grow le5 dks⟩⟩
    · rw [List.mem_singleton] at hcm; subst hcm
      refine ClauseG.real (kap w2 feQ) (fun u hu => ?_) q2.nilOn.order
      obtain ⟨v, x, rfl, n, hv⟩ := ofA u hu
      exact ⟨by simp [ff], Or.inl (kap_tt h2 n (t.cert v (by rw [← patG_cert]; exact (cT v hv).2)))⟩
    · obtain ⟨v, x, rfl, n, hv⟩ := ofA u hu
      exact ⟨v, x, rfl, n.le le3, (cT v hv).1⟩

theorem expr_exists {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {fe : FEnv} {base : List Goal} {neg : Bool} {g0 : List Elt} {sp : Span}
    {M : List String} (hn : needG g0 ≤ n) (gi : GI w [] base fe) (hM : FlagsIn fe M)
    (ho : (∀ v ∈ (patG g0).allVars, v ∉ M) ∧ AbsOk M (patG g0)) :
    Run env w (trExpr (n + 1) fe base (.exists neg g0 sp)) fun w1 φ => φ.atomsAll (AtomG w1 fe) :=
  (expr_exists_shape ih hw hn gi hM ho).post fun _ _ _ _ h => h.1

theorem atomsAll_mono' {A B : Nat → Prop} (h : ∀ j, A j → B j) : ∀ e : Frontend.Expr, e.atomsAll A → e.atomsAll B
  | .cmp .., _ | .bound _, _ | .lit _, _ => trivial
  | .atom j, he => h j he
  | .not e, he => atomsAll_mono' h e he
  | .and a b, hab | .or a b, hab => ⟨atomsAll_mono' h a hab.1, atomsAll_mono' h b hab.2⟩

theorem Run.opOf {w : W} (hw : w.Ok) : ∀ nd : Node, Run env w (opOf nd) fun _ _ => True
  | .var v _ => by unfold Sparql.opOf; exact Run.bind (Run.varOf hw v) fun _ _ h _ _ => Run.pure h _ trivial
  | .iri i _ => by unfold Sparql.opOf; exact Run.bind (Run.iriId hw i) fun _ _ h _ _ => Run.pure h _ trivial
  | .lit l _ => by unfold Sparql.opOf; exact Run.pure hw _ trivial

theorem expr_guard {n : Nat} (ih : TSpec env n) (ihx : XSpec env n) : XSpec env (n + 1) := by
  intro w fe base e M hw hn gi hM ho
  have two : ∀ (a b : Sparql.Expr) (f : Frontend.Expr → Frontend.Expr → Frontend.Expr),
      (∀ A x y, x.atomsAll A → y.atomsAll A → (f x y).atomsAll A) → needE a ≤ n → needE b ≤ n → ExOk M a → ExOk M b →
      Run env w (do let x ← trExpr n fe base a; let y ← trExpr n fe base b; pure (f x y)) fun w1 φ => φ.atomsAll (AtomG w1 fe) := by
    intro a b f hf na nb oa ob
    refine Run.bind (ihx w fe base a M hw na gi hM oa) fun w1 x h1 le1 hx => ?_
    refine Run.bind (ihx w1 fe base b M h1 nb (gi.le hw h1 le1) hM ob) fun w2 y h2 le2 hy => Run.pure h2 _ ?_
    exact hf _ x y (atomsAll_mono' (fun j => AtomG.le le2) x hx) hy
  cases e with
  | or a b =>
    simp only [needE] at hn; simp only [trExpr]
    exact two a b .or (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (by omega) (by omega) ho.1 ho.2
  | and a b =>
    simp only [needE] at hn; simp only [trExpr]
    exact two a b .and (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (by omega) (by omega) ho.1 ho.2
  | not e =>
    simp only [needE] at hn; simp only [trExpr]
    exact Run.bind (ihx w fe base e M hw (by omega) gi hM ho) fun _ x h _ hx => Run.pure h _ hx
  | cmp op a b sp =>
    simp only [trExpr]
    exact Run.bind (Run.opOf hw a) fun _ x h1 _ _ => Run.bind (Run.opOf h1 b) fun _ y h2 _ _ => Run.pure h2 _ trivial
  | bound v sp =>
    simp only [trExpr]
    exact Run.bind (Run.varOf hw v) fun _ x h1 _ _ => Run.pure h1 _ trivial
  | «exists» neg g sp =>
    simp only [needE] at hn
    exact expr_exists ih hw (by omega) gi hM ho

end Metastrudel.Frontend.Sparql
