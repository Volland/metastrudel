import Metastrudel.Frontend.Sparql.GuardFilter

/-!
# Triple patterns are guarded

`add-query-frontends-proofs` 1.4. The goals of a path or a triple pattern use real values only
(`RG`), and after them every variable of the pattern is always bound. `EP` is what every element
of a group promises.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## Goals over real values -/

/-- A term over real values. -/
def RT (w : W) (fe : FEnv) : QTerm → Prop
  | .var x => kap w fe x = .real ∧ VarIn w fe x
  | .const _ | .val _ => True
  | _ => False

theorem RT.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe : FEnv} : ∀ {t : QTerm}, RT w fe t → RT w' fe t
  | .var _, r => ⟨(kap_le hw hw' h fe r.2.1).trans r.1, r.2.le h⟩
  | .const _, _ | .val _, _ => trivial

theorem RT.named {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x : Nat} (n : Named w v x) (h : List.lookup v fe = some tt) :
    RT w fe (.var x) := ⟨kap_tt hw n h, VarIn.named hw n (has_iff.mpr ⟨_, h⟩)⟩

theorem RT.fr {w : W} (hw : w.Ok) {fe : FEnv} {x : Nat} (f : Fr w x .real) : RT w fe (.var x) := ⟨kap_fr f, VarIn.fr hw f⟩

theorem RT.usable {w : W} {fe : FEnv} {gs : List Goal} : ∀ {t : QTerm}, RT w fe t → Usable (RealIn w.sig (kap w fe) gs) t
  | .var _, r => Or.inl r.1
  | .const _, _ | .val _, _ => trivial

theorem RT.vars {w : W} {fe : FEnv} : ∀ {t : QTerm}, RT w fe t → ∀ x ∈ termVars t, kap w fe x = .real ∧ VarIn w fe x
  | .var _, r, x, hx => by simp [termVars] at hx; subst hx; exact r
  | .const _, _, _, hx | .val _, _, _, hx => by simp [termVars] at hx

/-- Goals over real values only, guarded in any body. -/
structure RG (w : W) (fe : FEnv) (gs : List Goal) : Prop where
  on : On w.sig (kap w fe) [] gs
  vs : ∀ x ∈ gvars gs, kap w fe x = .real ∧ VarIn w fe x

theorem RG.nil {w : W} {fe : FEnv} : RG w fe [] := ⟨On.nil, by intro x hx; simp [gvars, flatPos] at hx⟩

theorem RG.append {w : W} {fe : FEnv} {a b : List Goal} (ha : RG w fe a) (hb : RG w fe b) : RG w fe (a ++ b) :=
  ⟨ha.on.append hb.on, fun x hx => by rw [gvars_append] at hx; exact (List.mem_append.mp hx).elim (ha.vs x) (hb.vs x)⟩

theorem RG.any {w : W} {fe : FEnv} {gs : List Goal} (h : RG w fe gs) (base : List Goal) : On w.sig (kap w fe) base gs :=
  h.on.mono (fun _ _ h => h) (by intro g hg; simp [flatPos] at hg) fun _ _ => rfl

theorem RG.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe : FEnv} {gs : List Goal} (g : RG w fe gs) : RG w' fe gs :=
  ⟨g.on.up hw hw' h (Ext.refl _) (fun x hx => (g.vs x hx).2) fun _ h => h,
    fun x hx => ⟨(kap_le hw hw' h fe (g.vs x hx).2.1).trans (g.vs x hx).1, (g.vs x hx).2.le h⟩⟩

theorem RG.failG {w : W} {fe : FEnv} : RG w fe [failG] := ⟨on_failG, by intro x hx; simp [Sparql.failG, gvars_call] at hx⟩

theorem RG.match_ {w : W} {fe : FEnv} (m : Query.MatchPat)
    (h : ∀ x ∈ slotsVars [m.id, m.home, m.ty, m.subject, m.object], kap w fe x = .real ∧ VarIn w fe x) : RG w fe [.match_ m] := by
  refine ⟨fun g hg => ?_, fun x hx => h x (by simpa [gvars, flatPos, goalVs] using hx)⟩
  simp only [flatPos, List.mem_singleton] at hg; subst hg
  exact fun x hx => Or.inl (h x hx).1

theorem RG.elGoal {w : W} {fe : FEnv} {t : QTerm} (h : RT w fe t) : RG w fe [elGoal t] := by
  unfold Sparql.elGoal
  split
  · exact RG.failG
  · exact RG.match_ _ fun x hx => h.vars x (by simpa [slotsVars, slotOf_vars] using hx)

theorem RG.linkGoal {w : W} {fe : FEnv} (p : Id) {s o : QTerm} (hs : RT w fe s) (ho : RT w fe o) : RG w fe [linkGoal p s o] := by
  unfold Sparql.linkGoal
  split
  · exact RG.failG
  · refine RG.match_ _ fun x hx => ?_
    simp only [slotsVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, slotOf_vars, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · simp [slotVars] at hx
    · exact hs.vars x hx
    · exact ho.vars x hx

theorem RG.varPredGoal {w : W} {fe : FEnv} {p s o : QTerm} (hp : RT w fe p) (hs : RT w fe s) (ho : RT w fe o) :
    RG w fe [varPredGoal p s o] := by
  unfold Sparql.varPredGoal
  split
  · exact RG.failG
  · refine RG.match_ _ fun x hx => ?_
    simp only [slotsVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, slotOf_vars, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact hp.vars x hx
    · exact hs.vars x hx
    · exact ho.vars x hx

theorem RG.ofGoal {w : W} {fe : FEnv} {t : QTerm} (h : RT w fe t) (c : Id) : RG w fe [ofGoal t c] := by
  refine ⟨on_call ?_, fun x hx => h.vars x ?_⟩
  · unfold CallG
    rw [if_pos (by decide)]
    refine Or.inr fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · trivial
    · exact h.usable
    · trivial
  · simpa [Sparql.ofGoal, gvars_call, termVars] using hx

theorem RG.cons {w : W} {fe : FEnv} {g : Goal} {gs : List Goal} (h : RG w fe [g]) (hs : RG w fe gs) : RG w fe (g :: gs) :=
  RG.append (a := [g]) h hs

theorem RG.failWith {w : W} {fe : FEnv} : ∀ {ts : List QTerm}, (∀ t ∈ ts, RT w fe t) → RG w fe (failWith ts) := by
  intro ts h
  unfold Sparql.failWith
  refine RG.cons RG.failG ?_
  induction ts with
  | nil => exact RG.nil
  | cons t ts ih =>
    rw [List.flatMap_cons]
    refine RG.append ?_ (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    have ht := h t (by simp)
    cases t with
    | var i => exact RG.elGoal ht
    | _ => exact RG.nil

/-- A Call with real arguments of a definition whose positions are all real. -/
theorem RG.callDef {w : W} {fe : FEnv} {j : Nat} {args : List QTerm} (d : Def w j ((realZs args).map (·.1)))
    (h : ∀ t ∈ args, RT w fe t) : RG w fe [callDef j args] := by
  constructor
  · have := callG_def (κ := kap w fe) (T := Tested []) (R := RealIn w.sig (kap w fe) []) d fun z hz => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      exact (h t ht).usable
    rw [realZs_snd] at this
    exact on_call this
  · intro x hx
    rw [gvars_callDef] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact (h t ht).vars x hx

theorem trPath_guard (fe : FEnv) : ∀ (p : Path) (a b : QTerm) (w : W), w.Ok → RT w fe a → RT w fe b →
    Run env w (trPath p a b) fun w1 gs => RG w1 fe gs
  | .iri s _, a, b, w, hw, ha, hb => by
    unfold trPath
    refine Run.bind (Run.iriId hw s) fun w1 p h1 le1 _ => Run.pure h1 _ ?_
    have ha := ha.le hw h1 le1
    have hb := hb.le hw h1 le1
    split
    · refine RG.cons RG.failG ?_
      cases b with
      | var i => exact RG.elGoal hb
      | _ => exact RG.nil
    · exact RG.linkGoal p ha hb
  | .inv p, a, b, w, hw, ha, hb => by unfold trPath; exact trPath_guard fe p b a w hw hb ha
  | .seq p q, a, b, w, hw, ha, hb => by
    unfold trPath
    refine Run.bind (Run.fresh hw .real) fun w1 z h1 le1 fz => ?_
    refine Run.bind (trPath_guard fe p a (.var z) w1 h1 (ha.le hw h1 le1) (RT.fr h1 fz.1)) fun w2 g1 h2 le2 r1 => ?_
    refine Run.bind (trPath_guard fe q (.var z) b w2 h2 (RT.fr h2 (fz.1.le h1 h2 le2)) (hb.le hw h2 (le1.trans le2)))
      fun w3 g2 h3 le3 r2 => Run.pure h3 _ ((r1.le h2 h3 le3).append r2)
  | .alt p q, a, b, w, hw, ha, hb => by
    unfold trPath
    refine Run.bind (Run.fresh hw .real) fun w1 x h1 le1 fx => ?_
    refine Run.bind (Run.fresh h1 .real) fun w2 y h2 le2 fy => ?_
    have fx2 := fx.1.le h1 h2 le2
    refine Run.bind (trPath_guard fe p (.var x) (.var y) w2 h2 (RT.fr h2 fx2) (RT.fr h2 fy.1)) fun w3 g1 h3 le3 r1 => ?_
    refine Run.bind (trPath_guard fe q (.var x) (.var y) w3 h3 (RT.fr h3 (fx2.le h2 h3 le3)) (RT.fr h3 (fy.1.le h2 h3 le3)))
      fun w4 g2 h4 le4 r2 => ?_
    have le24 := le3.trans le4
    have fx4 := fx2.le h2 h4 le24
    have fy4 := fy.1.le h2 h4 le24
    have clause : ∀ g, RG w4 fe g → ClauseG w4.sig [.real, .real] [.var x, .var y] g := by
      intro g r
      refine ⟨kap w4 fe, rfl, fun z hz => ?_, r.any g⟩
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by simp [ff], Or.inl (kap_fr fx4)⟩
      · exact ⟨by simp [ff], Or.inl (kap_fr fy4)⟩
    refine Run.bind (Run.newDef h4 [.real, .real] (by intro l hl; simp at hl) _ _ fun c hc => ?_) fun w5 j h5 le5 d =>
      Run.pure h5 _ (RG.callDef d fun t ht => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact clause g1 (r1.le h3 h4 le4)
      · exact clause g2 r2
    · have le05 := (le1.trans (le2.trans le24)).trans le5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha.le hw h5 le05
      · exact hb.le hw h5 le05

/-! ## Adding always-bound variables -/

theorem lookup_addCertain (v : String) : ∀ (vs : List String) (fe : FEnv),
    List.lookup v (addCertain fe vs) = (List.lookup v fe).or (if v ∈ vs then some tt else none)
  | [], fe => by simp [addCertain]
  | u :: vs, fe => by
    have ih := lookup_addCertain v vs (if fe.has u then fe else fe ++ [(u, tt)])
    have e : addCertain fe (u :: vs) = addCertain (if fe.has u then fe else fe ++ [(u, tt)]) vs := rfl
    rw [e, ih]
    by_cases hu : fe.has u = true
    · rw [if_pos hu]
      by_cases hv : v = u
      · subst hv
        obtain ⟨f, hf⟩ := has_iff.mp hu
        simp [hf]
      · simp [hv]
    · rw [if_neg hu, lookup_append']
      by_cases hv : v = u
      · subst hv
        rw [has_false.mp (by simpa using hu)]
        simp [List.lookup]
      · simp [List.lookup, beq_false_of_ne hv, hv]

theorem Ext.addCertain (fe : FEnv) (vs : List String) : Ext fe (addCertain fe vs) := fun v f h => by
  rw [lookup_addCertain, h]; rfl

theorem FeOk.addCertain {w : W} : ∀ (vs : List String) {fe : FEnv}, FeOk w fe → (∀ v ∈ vs, ∃ x, Named w v x) →
    FeOk w (addCertain fe vs)
  | [], _, h, _ => h
  | u :: vs, fe, h, hn => by
    show FeOk w (Sparql.addCertain (if fe.has u then fe else fe ++ [(u, tt)]) vs)
    refine FeOk.addCertain vs ?_ fun v hv => hn v (List.mem_cons_of_mem _ hv)
    split
    · exact h
    · rename_i hu
      obtain ⟨x, n⟩ := hn u (by simp)
      refine h.append ⟨by simp, fun p hp => ?_⟩ fun p hp => ?_
      · simp at hp; subst hp; exact ⟨x, n, Or.inl rfl⟩
      · simp at hp; subst hp; simpa using hu

theorem guards_nil {fe : FEnv} {vs : List String} (h : ∀ v ∈ vs, ∀ f, List.lookup v fe = some f → f = tt) : guards fe vs = [] := by
  unfold guards
  rw [List.filterMap_eq_nil_iff]
  intro v hv
  have hv := List.mem_eraseDups.mp hv
  cases e : List.lookup v fe with
  | none => rfl
  | some f => simp [h v hv f e]

/-! ## What an element promises -/

/-- After an element that binds `cert` for certain and `scope` at most, run from `w0`. -/
structure EP (w0 w : W) (pre : List Goal) (fe : FEnv) (cert scope : List String) (r : List Goal × FEnv) : Prop where
  gi : GI w pre r.1 r.2
  ext : Ext fe r.2
  cert : ∀ v ∈ cert, List.lookup v r.2 = some tt
  new : ∀ v, r.2.has v = true → fe.has v = true ∨ v ∈ scope
  fl : ∀ v b, List.lookup v r.2 = some (.var b) → List.lookup v fe = none → w0.s.next ≤ b

/-- The variables of `vs` are not maybe-unbound in `fe`. -/
def Clear (fe : FEnv) (vs : List String) : Prop := ∀ v ∈ vs, ∀ f, List.lookup v fe = some f → f = tt

/-- Goals over real values keep a group guarded, with more always-bound variables. -/
theorem GI.add {w : W} (hw : w.Ok) {pre acc gs : List Goal} {fe fe' : FEnv} (g : GI w pre acc fe) (he : Ext fe fe') (hf : FeOk w fe')
    (hn : ∀ v b, List.lookup v fe' = some (.var b) → List.lookup v fe = some (.var b)) (r : RG w fe' gs) :
    GI w pre (acc ++ gs) fe' where
  eo := hf
  on := (g.on.up hw hw (W.Le.refl w) he g.vs (sub_left _ _)).append (r.any _)
  onp := g.onp.up hw hw (W.Le.refl w) he g.vsp fun _ h => h
  vs := Vs.append (fun x hx => (g.vs x hx).ext he) fun x hx => (r.vs x hx).2
  vsp := fun x hx => (g.vsp x hx).ext he
  cov := fun v b x h1 h2 => by
    obtain ⟨c1, c2⟩ := g.cov v b x (hn v b h1) h2
    refine ⟨fun m => ?_, c2.imp (·.mono (fun _ _ h => h) (sub_left _ _)) id⟩
    rw [gvars_append] at m
    rcases List.mem_append.mp m with m | m
    · exact (c1 m).mono (fun _ _ h => h) (sub_left _ _)
    · have := (r.vs x m).1; rw [kap_opt hw h2 h1] at this; cases this

theorem nodeTerm_guard {w : W} (hw : w.Ok) {fe : FEnv} : ∀ (n : Node), (∀ v ∈ nodeVars n, List.lookup v fe = some tt) →
    Run env w (nodeTerm n) fun w1 t => RT w1 fe t ∧ ∀ v ∈ nodeVars n, ∃ x, Named w1 v x
  | .var v _, h => by
    unfold nodeTerm
    refine Run.bind (Run.varOf hw v) fun w1 x h1 _ n => Run.pure h1 _ ⟨RT.named h1 n (h v (by simp [nodeVars])), fun u hu => ?_⟩
    simp [nodeVars] at hu; subst hu; exact ⟨x, n⟩
  | .iri s _, _ => by
    unfold nodeTerm
    exact Run.bind (Run.iriId hw s) fun w1 x h1 _ _ => Run.pure h1 _ ⟨trivial, by simp [nodeVars]⟩
  | .lit l _, _ => by unfold nodeTerm; exact Run.pure hw _ ⟨trivial, by simp [nodeVars]⟩

theorem trElt_triple_guard (n : Nat) (own : List String) (s : Node) (p : Verb) (o : Node) {w : W} (hw : w.Ok)
    {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (hc : Clear fe (nodeVars s ++ verbVars p ++ nodeVars o)) :
    Run env w (trElt (n + 1) fe own pre acc (.triple s p o)) fun w1 r =>
      EP w w1 pre fe (nodeVars s ++ verbVars p ++ nodeVars o) (nodeVars s ++ verbVars p ++ nodeVars o) r := by
  have hg : guards fe (nodeVars s ++ verbVars p ++ nodeVars o) = [] := guards_nil hc
  have look : ∀ v ∈ nodeVars s ++ verbVars p ++ nodeVars o,
      List.lookup v (addCertain fe (nodeVars s ++ verbVars p ++ nodeVars o)) = some tt := fun v hv => by
    rw [lookup_addCertain, if_pos hv]
    cases e : List.lookup v fe with
    | none => rfl
    | some f => rw [hc v hv f e]; rfl
  simp only [trElt, hg, List.append_nil]
  generalize hvs : nodeVars s ++ verbVars p ++ nodeVars o = vs at look
  generalize hfe : addCertain fe vs = fe' at look
  have hns : ∀ v ∈ nodeVars s, v ∈ vs := fun v hv => by rw [← hvs]; simp [hv]
  have hnp : ∀ v ∈ verbVars p, v ∈ vs := fun v hv => by rw [← hvs]; simp [hv]
  have hno : ∀ v ∈ nodeVars o, v ∈ vs := fun v hv => by rw [← hvs]; simp [hv]
  refine Run.bind (nodeTerm_guard hw s fun v hv => look v (hns v hv)) fun w1 st h1 le1 q1 => ?_
  refine Run.bind (nodeTerm_guard h1 o fun v hv => look v (hno v hv)) fun w2 ot h2 le2 q2 => ?_
  have hs := q1.1.le h1 h2 le2
  have ho := q2.1
  have fin : ∀ (w3 : W) (gs : List Goal), w3.Ok → W.Le w2 w3 → (RG w3 fe' gs ∧ ∀ v ∈ verbVars p, ∃ x, Named w3 v x) →
      EP w w3 pre fe vs vs (acc ++ gs, fe') := by
    intro w3 gs h3 le3 q3
    have le03 := (le1.trans le2).trans le3
    have g3 := g.le hw h3 le03
    have nms : ∀ v ∈ vs, ∃ x, Named w3 v x := fun v hv => by
      rw [← hvs] at hv
      simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · obtain ⟨x, n⟩ := q1.2 v hv; exact ⟨x, n.le (le2.trans le3)⟩
      · exact q3.2 v hv
      · obtain ⟨x, n⟩ := q2.2 v hv; exact ⟨x, n.le le3⟩
    have back : ∀ v b, List.lookup v fe' = some (.var b) → List.lookup v fe = some (.var b) := fun v b h => by
      rw [← hfe, lookup_addCertain] at h
      cases e : List.lookup v fe with
      | some f => rw [e] at h; exact h
      | none => rw [e] at h; split at h <;> simp [tt] at h
    have he : Ext fe fe' := hfe ▸ Ext.addCertain fe vs
    exact {
      gi := g3.add h3 he (hfe ▸ g3.eo.addCertain vs nms) back q3.1
      ext := he
      cert := look
      new := fun v hv => by
        cases e : List.lookup v fe with
        | some f => exact Or.inl (has_iff.mpr ⟨f, e⟩)
        | none =>
          obtain ⟨f, hf⟩ := has_iff.mp hv
          dsimp only at hf
          rw [← hfe, lookup_addCertain, e] at hf
          split at hf
          · exact Or.inr (by assumption)
          · simp at hf
      fl := fun v b h1 h2 => by rw [back v b h1] at h2; cases h2 }
  cases p with
  | a sp =>
    cases o with
    | iri c sp' =>
      refine Run.bind (Run.iriId h2 c) fun w3 x h3 le3 _ => Run.bind (Run.pure (Q := fun w4 gs => w4 = w3 ∧ gs = _) h3 _ ⟨rfl, rfl⟩) fun w4 gs h4 _ q => Run.pure h4 _ ?_
      obtain ⟨rfl, rfl⟩ := q
      exact fin _ _ h3 le3 ⟨RG.cons (RG.elGoal (hs.le h2 h3 le3)) (RG.ofGoal (hs.le h2 h3 le3) x), by simp [verbVars]⟩
    | var v sp' =>
      exact Run.pure h2 _ (fin _ _ h2 (W.Le.refl _) ⟨RG.failWith fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption, by simp [verbVars]⟩)
    | lit l sp' =>
      exact Run.pure h2 _ (fin _ _ h2 (W.Le.refl _) ⟨RG.failWith fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption, by simp [verbVars]⟩)
  | var v sp =>
    refine Run.bind (Run.varOf h2 v) fun w3 x h3 le3 nx => Run.bind (Run.pure (Q := fun w4 gs => w4 = w3 ∧ gs = _) h3 _ ⟨rfl, rfl⟩) fun w4 gs h4 _ q => Run.pure h4 _ ?_
    obtain ⟨rfl, rfl⟩ := q
    refine fin _ _ h3 le3 ⟨?_, fun u hu => by simp [verbVars] at hu; subst hu; exact ⟨x, nx⟩⟩
    have hx : RT w4 fe' (.var x) := RT.named h3 nx (look v (hnp v (by simp [verbVars])))
    have hs3 := hs.le h2 h3 le3
    have ho3 := ho.le h2 h3 le3
    split
    · exact RG.failWith fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption
    · exact RG.varPredGoal hx hs3 ho3
  | path pa =>
    exact Run.bind (trPath_guard fe' pa st ot w2 h2 hs ho) fun w3 gs h3 le3 r => Run.pure h3 _ (fin _ _ h3 le3 ⟨r, by simp [verbVars]⟩)

end Metastrudel.Frontend.Sparql
