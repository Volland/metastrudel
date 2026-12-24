import Metastrudel.Frontend.Cypher.RenameKey
import Metastrudel.Frontend.Sparql.GuardQuery

/-!
# Cypher patterns and filters are guarded

`add-query-frontends-proofs` 2.1. A path pattern whose variables are not maybe-unbound gives
goals over real values only (`path_guard`). A property access is an optional part with one
variable (`access_guard`), and a filter tests the flag of what it reads (`applyCond_guard`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)

variable {env : Sparql.Env}

/-! ## Patterns -/

theorem RG.builtin {w : W} {fe : FEnv} {p : Id} (hp : p.raw < 2 ^ 127) {args : List QTerm} (h : ∀ t ∈ args, RT w fe t) :
    RG w fe [.call p args] := by
  refine ⟨on_call ?_, fun x hx => ?_⟩
  · unfold CallG; rw [if_pos hp]; exact Or.inr fun t ht => (h t ht).usable
  · rw [gvars_call] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact (h t ht).vars x hx

theorem Run.nameId {w : W} (hw : w.Ok) (s : String) : Run env w (nameId s) fun _ _ => True := by
  unfold Cypher.nameId
  refine Run.bind (Q := fun _ _ => True) (m := (read : TM Sparql.Env)) ⟨w.U, w.Sg, hw, W.Le.refl w, trivial⟩ fun w1 e hw1 _ _ => ?_
  split <;> exact Run.pure hw1 _ trivial

theorem names_guard {α : Type} (fe : FEnv) (nm : α → String) (g : α → Id → Goal) (xs : List α) {gs : List Goal} {w : W} (hw : w.Ok)
    (r : RG w fe gs) (h : ∀ a i w1, w1.Ok → W.Le w w1 → RG w1 fe [g a i]) :
    Run env w (forIn xs gs fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i])) : TM (List Goal)) fun w1 r => RG w1 fe r := by
  refine Run.forIn _ (fun _ w1 r => RG w1 fe r) xs [] w gs hw r ?_
  intro w1 d a b h1 le1 _ hi
  exact Run.bind (Run.nameId h1 _) fun w2 i h2 le2 _ => Run.pure h2 _ ⟨_, rfl, (hi.le h1 h2 le2).append (h a i w2 h2 (le1.trans le2))⟩

theorem node_guard (fe : FEnv) (n : NodePat) {w : W} (hw : w.Ok) (h : List.lookup (nodeName n) fe = some tt) :
    Run env w (trNode n) fun w1 gs => RG w1 fe gs := by
  unfold trNode
  refine Run.bind (Run.varOf hw _) fun w1 x h1 _ hx => ?_
  have rx : ∀ w2, w2.Ok → W.Le w1 w2 → RT w2 fe (.var x) := fun w2 _ l => RT.named (by assumption) (hx.le l) h
  have g0 : RG w1 fe [atomGoal (.var x)] := RG.match_ _ fun y hy => by
    simp [slotsVars, slotOf, slotVars] at hy; subst hy; exact rx w1 h1 (W.Le.refl _)
  refine Run.bind (names_guard fe (fun l : Ident => l.name) (fun _ i => ofGoal (.var x) i) n.labels h1 g0 fun a i w2 h2 l =>
    RG.ofGoal (rx w2 h2 l) i) fun w2 g1 h2 le2 r1 => ?_
  refine Run.bind (names_guard fe (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value))) n.props h2 r1
    fun a i w3 h3 l => RG.linkGoal i (rx w3 h3 (le2.trans l)) trivial) fun w3 g2 h3 _ r2 => Run.pure h3 _ r2

theorem relGoal_guard {w : W} {fe : FEnv} {x : Nat} (hx : RT w fe (.var x)) {e : Nat × Nat} (h1 : RT w fe (.var e.1)) (h2 : RT w fe (.var e.2))
    (t : Option Id) : RG w fe [.match_ ⟨some (.var x), none, t.map .const, some (.var e.1), some (.var e.2), true, some .link⟩] := by
  refine RG.match_ _ fun y hy => ?_
  cases t <;> simp [slotsVars, slotVars] at hy <;> rcases hy with rfl | rfl | rfl <;> assumption

theorem relAlts_ends {d : Direction} {a b : Nat} {tys : List Id} : ∀ p ∈ relAlts d a b tys, (p.2.1 = a ∨ p.2.1 = b) ∧ (p.2.2 = a ∨ p.2.2 = b) := by
  intro p hp
  unfold relAlts at hp
  obtain ⟨t, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  cases d
  · simp [relEnds] at he; subst he; simp
  · simp [relEnds] at he; subst he; simp
  · simp only [relEnds, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp

theorem rel_guard (fe : FEnv) (q : RelPat) {a b : Nat} {w : W} (hw : w.Ok) (ha : RT w fe (.var a)) (hb : RT w fe (.var b))
    (h : List.lookup (relName q) fe = some tt) : Run env w (trRel q a b) fun w1 r => RG w1 fe r.1 ∧ Named w1 (relName q) r.2 := by
  unfold trRel
  refine Run.bind (Run.varOf hw _) fun w1 x h1 le1 hx => ?_
  refine Run.bind (Q := fun _ _ => True) (Run.post (Run.mapM _ (fun _ _ _ => True) q.types [] w1 [] h1 trivial
    fun w2 _ t _ h2 _ _ _ => Run.nameId h2 _) fun _ _ _ _ _ => trivial) fun w2 tys h2 le2 _ => ?_
  have le02 := le1.trans le2
  have R : ∀ w3, w3.Ok → W.Le w2 w3 → RT w3 fe (.var x) ∧ RT w3 fe (.var a) ∧ RT w3 fe (.var b) := fun w3 h3 l =>
    ⟨RT.named h3 (hx.le (le2.trans l)) h, ha.le hw h3 (le02.trans l), hb.le hw h3 (le02.trans l)⟩
  have alt : ∀ w3, w3.Ok → W.Le w2 w3 → ∀ p ∈ relAlts q.dir a b tys,
      RG w3 fe [.match_ ⟨some (.var x), none, p.1.map .const, some (.var p.2.1), some (.var p.2.2), true, some .link⟩] := fun w3 h3 l p hp => by
    obtain ⟨r1, r2, r3⟩ := R w3 h3 l
    obtain ⟨e1, e2⟩ := relAlts_ends p hp
    refine relGoal_guard r1 ?_ ?_ p.1
    · rcases e1 with e | e <;> rw [e] <;> assumption
    · rcases e2 with e | e <;> rw [e] <;> assumption
  have props : ∀ (gs : List Goal) (w3 : W), w3.Ok → W.Le w2 w3 → RG w3 fe gs →
      Run env w3 (do let r ← forIn q.props gs fun p r => do let i ← nameId p.key.name; pure (ForInStep.yield (r ++ [linkGoal i (.var x) (.val (cyLitValue p.value))]))
                     pure (r, x) : TM (List Goal × Nat)) fun w4 r => RG w4 fe r.1 ∧ Named w4 (relName q) r.2 := fun gs w3 h3 l r => by
    refine Run.bind (names_guard fe (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value))) q.props h3 r
      fun p i w4 h4 l4 => RG.linkGoal i (R w4 h4 (l.trans l4)).1 trivial) fun w4 g h4 le4 r4 => Run.pure h4 _ ⟨r4, hx.le ((le2.trans l).trans le4)⟩
  dsimp only
  generalize hal : relAlts q.dir a b tys = alts at alt
  split
  · exact props _ w2 h2 (W.Le.refl _) (alt w2 h2 (W.Le.refl _) _ (List.mem_singleton.mpr rfl))
  · refine Run.bind (Run.newDef h2 ((realZs [.var x, .var a, .var b]).map (·.1)) (realZs_wf _) _ _ fun c hc => ?_) fun w3 j h3 le3 d =>
      props _ w3 h3 le3 (RG.callDef d fun t ht => ?_)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨r1, r2, r3⟩ := R w2 h2 (W.Le.refl _)
      refine ClauseG.real (kap w2 fe) (fun t ht => ?_) ((alt w2 h2 (W.Le.refl _) p hp).any _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by simp [ff], RT.usable (by assumption)⟩
    · obtain ⟨r1, r2, r3⟩ := R w3 h3 le3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption

/-- The goals of a path pattern hold real values only. -/
theorem path_guard (fe : FEnv) (p : PathPat) {w : W} (hw : w.Ok) (h : ∀ v ∈ pathNames' p, List.lookup v fe = some tt) :
    Run env w (trPath p) fun w1 r => RG w1 fe r.1 ∧ (∀ x ∈ r.2, RT w1 fe (.var x)) ∧ ∀ v ∈ pathNames' p, ∃ x, Named w1 v x := by
  unfold trPath
  refine Run.bind (Run.varOf hw _) fun w1 hx h1 _ nx => ?_
  have h0 : List.lookup (nodeName p.head) fe = some tt := h _ (by simp [pathNames'])
  refine Run.bind (node_guard fe p.head h1 h0) fun w2 gs h2 le2 r2 => ?_
  dsimp only
  have key : ∀ d q r, p.steps = d ++ q :: r → List.lookup (relName q.1) fe = some tt ∧ List.lookup (nodeName q.2) fe = some tt := fun d q r e => by
    have : q ∈ p.steps := by rw [e]; simp
    exact ⟨h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, this, by simp⟩)), h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, this, by simp⟩))⟩
  refine Run.bind (Run.forIn _ (fun d w3 (st : List Goal × Nat × List Nat) => RG w3 fe st.1 ∧ RT w3 fe (.var st.2.1) ∧
    (∀ x ∈ st.2.2, RT w3 fe (.var x)) ∧ ∀ v ∈ nodeName p.head :: d.flatMap (fun q => [relName q.1, nodeName q.2]), ∃ x, Named w3 v x)
    p.steps [] w2 (gs, hx, []) h2 ⟨r2, RT.named h2 (nx.le le2) h0, by simp, by simpa using ⟨hx, nx.le le2⟩⟩ ?_)
    fun w3 st h3 _ q => Run.pure h3 _ ⟨q.1, q.2.2.1, fun v hv => q.2.2.2 v (by simpa [pathNames'] using hv)⟩
  rintro w3 d ⟨q, n⟩ ⟨g, prev, rels⟩ h3 _ ⟨r, hr⟩ ⟨i1, i2, i3, i4⟩
  obtain ⟨k1, k2⟩ := key d (q, n) r (by simpa using hr)
  dsimp only at k1 k2 i1 i2 i3 i4 ⊢
  refine Run.bind (Run.varOf h3 _) fun w4 y h4 le4 ny => ?_
  refine Run.bind (rel_guard fe q h4 (i2.le h3 h4 le4) (RT.named h4 ny k2) k1) fun w5 rr h5 le5 q5 => ?_
  refine Run.bind (node_guard fe n h5 k2) fun w6 ng h6 le6 q6 => Run.pure h6 _ ⟨_, rfl, ?_⟩
  have l46 := le5.trans le6
  have l36 := le4.trans l46
  refine ⟨((i1.le h3 h6 l36).append (q5.1.le h5 h6 le6)).append q6, RT.named h6 (ny.le l46) k2, fun x hx => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact (i3 x hx).le h3 h6 l36
    · rw [List.mem_singleton] at hx; subst hx; exact RT.named h6 (q5.2.le le6) k1
  · rw [List.flatMap_append, ← List.cons_append] at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨x, m⟩ := i4 v hv; exact ⟨x, m.le l36⟩
    · simp at hv
      rcases hv with rfl | rfl
      · exact ⟨_, q5.2.le le6⟩
      · exact ⟨_, ny.le l46⟩

theorem uniqueness_guard {w : W} {fe : FEnv} : ∀ xs : List Nat, (∀ x ∈ xs, RT w fe (.var x)) → RG w fe (uniqueness xs)
  | [], _ => RG.nil
  | x :: xs, h => by
    unfold uniqueness
    refine RG.append ?_ (uniqueness_guard xs fun y hy => h y (List.mem_cons_of_mem _ hy))
    have : ∀ ys : List Nat, (∀ y ∈ ys, RT w fe (.var y)) → RG w fe (ys.map fun s => (.call Eval.Builtin.ne [.var x, .var s] : Goal)) := by
      intro ys
      induction ys with
      | nil => intro _; exact RG.nil
      | cons y ys ih =>
        intro hy
        refine RG.cons (RG.builtin (by decide) fun t ht => ?_) (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact h x (by simp)
        · exact hy y (by simp)
    exact this xs fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ## Property accesses -/

/-- After property accesses in the environment `fe`. -/
structure AP (w : W) (pre : List Goal) (fe : FEnv) (r : List Goal × FEnv) : Prop where
  gi : GI w pre r.1 r.2
  ext : Ext fe r.2
  new : ∀ v, r.2.has v = true → fe.has v = true ∨ isPropKey v = true

theorem AP.refl {w : W} {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) : AP w pre fe (acc, fe) :=
  ⟨g, Ext.refl _, fun _ h => Or.inl h⟩

theorem propKey_isProp (v k : String) : isPropKey (propKey v k) = true := (isPropKey_iff _).mpr (propKey_head v k)

theorem on_link {S : Sigs} {κ : Nat → VKind} {base : List Goal} (p : Id) {x y : Nat} (hx : RealIn S κ base x) (hy : RealIn S κ base y) :
    On S κ base [linkGoal p (.var x) (.var y)] := by
  intro g hg
  simp only [linkGoal, isVal, Bool.false_eq_true, if_false, flatPos, List.mem_singleton] at hg
  subst hg
  intro z hz
  simp [slotsVars, slotOf, slotVars] at hz
  rcases hz with rfl | rfl <;> assumption

/-- The id a name stands for. -/
def idN (env : Sparql.Env) (s : String) : Id := match resolveIri env.nt s with | .ok x => x | .error _ => 0

theorem nameId_eq (s : String) (st : TS) : ((nameId s).run env).run st = (idN env s, st) := by
  unfold nameId idN
  show (((match resolveIri env.nt s with | .ok x => pure x | .error _ => pure 0 : TM Id).run env).run st) = _
  split <;> rfl

/-- What a property access writes: nothing, or an optional part over the rows of its variable. -/
def AccShape (env : Sparql.Env) (w w1 : W) (pre acc : List Goal) (fe : FEnv) (v k : String) (q : List Goal × FEnv) : Prop :=
  (q = (acc, fe) ∧ (fe.has (propKey v k) = true ∨ fe.has v = false)) ∨
  (fe.has (propKey v k) = false ∧ ∃ (w5 : W) (f : QTerm) (xv xk left n : Nat), w5.Ok ∧ W.Le w w5 ∧ W.Le w5 w1 ∧ List.lookup v fe = some f ∧
    Named w5 v xv ∧ Named w5 (propKey v k) xk ∧
    w5.s.defs[left]? = some ⟨[((pairs w5.s (fe.pick [v])).map (·.2), orderGoals (closeWith pre ((pairs w5.s (fe.pick [v])).map (·.2)) acc))], n⟩ ∧
    OptShape w5 w1 fe (fe.pick [v] ++ [(propKey v k, tt)]) acc
      (callDef left ((pairs w5.s (fe.pick [v])).map (·.2)) :: (guards fe [v] ++ [linkGoal (idN env k) (.var xv) (.var xk), .call Eval.Builtin.le [.var xk, .var xk]]))
      ((pairs w5.s (fe.pick [v])).map (·.2)) left [propKey v k] q)

theorem access_shape {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (v k : String) :
    Run env w (access fe pre acc v k) fun w1 q => AP w1 pre fe q ∧ AccShape env w w1 pre acc fe v k q := by
  unfold access
  dsimp only
  split
  · rename_i hc
    exact Run.pure hw _ ⟨AP.refl g, Or.inl ⟨rfl, by simpa using hc⟩⟩
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at hc
  obtain ⟨hp, hv⟩ := hc
  obtain ⟨f, lf⟩ := has_iff.mp hv
  refine Run.bind (Run.varOf hw v) fun w1 xv h1 le1 nv => ?_
  refine Run.bind (Run.varOf h1 _) fun w2 xk h2 le2 nk => ?_
  refine Run.bind (Run.same h2 (nameId_eq k w2.s)) fun w3 kid h3 le3 ek => ?_
  obtain ⟨_, rfl⟩ := ek
  have le03 := (le1.trans le2).trans le3
  have g3 := g.le hw h3 le03
  have hf3 := g3.eo
  have eP : (List.lookup v fe).toList.map (fun x => (v, x)) = fe.pick [v] := by simp [FEnv.pick, lf]
  rw [eP]
  have hP : FeOk w3 (fe.pick [v]) := hf3.pick (by simpa using hv) (by simp)
  have hPe : ∀ u f, List.lookup u (fe.pick [v]) = some f → List.lookup u fe = some f := fun u f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  have lP : List.lookup v (fe.pick [v]) = some f := by rw [lookup_pick, if_pos (by simp)]; exact lf
  refine Run.bind (Run.envArgsOf h3 hf3 [v] (by simpa using hv)) fun w4 sArgs h4 le4 e4 => ?_
  subst e4
  have hP4 := hP.le h3 h4 le4
  have g4 := g3.le h3 h4 le4
  rw [← pairs_le le4 hP]
  have fit : Fits w4 fe (pairs w4.s (fe.pick [v])) := pairs_fits hP4 fun p hp => hPe _ _ (hP4.self p hp)
  refine Run.bind (Run.newDefIs h4 _ fit.wf _ _ fun c hcm => ?_) fun w5 left h5 le5 ⟨dl, dis⟩ => ?_
  · rw [List.mem_singleton] at hcm; subst hcm; exact g4.close h4 fit
  have hP5 := hP4.le h4 h5 le5
  rw [← pairs_le le5 hP4] at dl dis ⊢
  have le35 := le4.trans le5
  have g5 := g4.le h4 h5 le5
  have nv5 := nv.le ((le2.trans le3).trans le35)
  have nk5 := nk.le (le3.trans le35)
  have noP : (fe.pick [v]).has (propKey v k) = false := by
    cases e : (fe.pick [v]).has (propKey v k) with
    | false => rfl
    | true => obtain ⟨f', l⟩ := has_iff.mp e; rw [has_iff.mpr ⟨f', hPe _ _ l⟩] at hp; cases hp
  have xQ : Ext (fe.pick [v]) (fe.pick [v] ++ [(propKey v k, tt)]) := Ext.append _ _
  have hQ : FeOk w5 (fe.pick [v] ++ [(propKey v k, tt)]) := by
    refine hP5.append ⟨by simp, fun p hp => ?_⟩ fun p hp => ?_ <;> rw [List.mem_singleton] at hp <;> subst hp
    · exact ⟨xk, nk5, Or.inl rfl⟩
    · exact noP
  have lk : List.lookup (propKey v k) (fe.pick [v] ++ [(propKey v k, tt)]) = some tt := by
    rw [lookup_append', has_false.mp noP]; simp [List.lookup]
  have fitQ : Fits w5 (fe.pick [v]) (pairs w5.s (fe.pick [v])) := pairs_fits hP5 hP5.self
  have covP : ∀ gs, Cov w5 (fe.pick [v]) ([callDef left ((pairs w5.s (fe.pick [v])).map (·.2))] ++ gs) := fun gs =>
    cov_pairs dl (sub_left _ _ _ (by rw [flatPos_callDef]; simp))
  have back : ∀ u b, List.lookup u (fe.pick [v] ++ [(propKey v k, tt)]) = some (.var b) → List.lookup u (fe.pick [v]) = some (.var b) := fun u b l => by
    rw [lookup_append'] at l
    cases e : List.lookup u (fe.pick [v]) with
    | some f' => rw [e] at l; exact l
    | none => rw [e] at l; simp [List.lookup, tt] at l; split at l <;> simp at l
  have rk : RT w5 (fe.pick [v] ++ [(propKey v k, tt)]) (.var xk) := RT.named h5 nk5 lk
  have vv : VarIn w5 (fe.pick [v] ++ [(propKey v k, tt)]) xv := VarIn.named h5 nv5 (has_iff.mpr ⟨_, xQ _ _ lP⟩)
  refine (optionalCore_shape (N := w5.s.next) (w0 := w5) (scope := [propKey v k]) h5 g5 hP5 hPe dl
    (GR.withLeft h5 hP5 xQ.keep (fun _ h => xQ.has h) dl ⟨hQ, ?_, ?_, fun u b x l n => covP _ u b x (back u b l) n⟩) (by simp) xQ.keep
    (by simp) (by simpa using hp) (fun _ h => h) (fun u b l => ?_) (fun u hu b l => ?_) (Nat.le_refl _) (Nat.le_refl _)).post
    fun w6 q _ le6 ⟨e, sh⟩ => ⟨⟨e.gi, e.ext, fun u hu => (e.new u hu).imp id fun h => by rw [List.mem_singleton] at h; subst h; exact propKey_isProp v k⟩,
      Or.inr ⟨hp, w5, f, xv, xk, left, _, h5, le03.trans le35, le6, lf, nv5, nk5, dis, sh⟩⟩
  · -- the goals of the part
    have cmpk : On w5.sig (kap w5 (fe.pick [v] ++ [(propKey v k, tt)])) [] [.call Eval.Builtin.le [.var xk, .var xk]] :=
      (RG.builtin (by decide) (by simpa using rk)).on
    have up : ∀ {base gs}, On w5.sig (kap w5 (fe.pick [v] ++ [(propKey v k, tt)])) [] gs → On w5.sig (kap w5 (fe.pick [v] ++ [(propKey v k, tt)])) base gs :=
      fun o => o.mono (fun _ _ h => h) (by intro g hg; simp [flatPos] at hg) fun _ _ => rfl
    rcases hf3.flag lf with rfl | ⟨b, rfl⟩
    · have eg : guards fe [v] = [] := guards_nil (by simp [lf])
      rw [eg, List.nil_append]
      exact On.append (x := [_]) (on_link (idN env k) (Or.inl (kap_tt h5 nv5 (xQ _ _ lP))) (Or.inl rk.1)) (up cmpk)
    · have eg : guards fe [v] = [.call Eval.Builtin.eq [.var b, tt]] := by
        simp [guards, List.eraseDups_cons, lf, tt]
      rw [eg]
      obtain ⟨_, _, e | ⟨b', e, kb⟩⟩ := hQ.look (xQ _ _ lP)
      · simp [tt] at e
      cases e
      refine On.append ?_ (On.append (x := [_]) (on_link (idN env k) (Or.inr ⟨kap_opt h5 nv5 (xQ _ _ lP), b, ?_, covP _ v b xv lP nv5⟩) (Or.inl rk.1)) (up cmpk))
      · refine on_call ?_
        unfold CallG
        rw [if_pos (by decide)]
        exact Or.inl ⟨b, true, rfl, rfl, kap_fr kb⟩
      · refine sub_right _ _ _ (sub_left _ _ _ ?_)
        rw [flatPos_call]; simp
  · refine Vs.append (Vs.append ?_ (Vs.append (a := [_]) ?_ ?_)) Vs.nil |> fun h => by simpa using h
    · intro x hx
      rcases hf3.flag lf with rfl | ⟨b, rfl⟩
      · rw [guards_nil (by simp [lf])] at hx; simp [gvars, flatPos] at hx
      · have eg : guards fe [v] = [.call Eval.Builtin.eq [.var b, tt]] := by
          simp [guards, List.eraseDups_cons, lf, tt]
        rw [eg, gvars_call] at hx
        simp [termVars, tt] at hx; subst hx
        obtain ⟨_, _, e | ⟨b', e, kb⟩⟩ := hQ.look (xQ _ _ lP)
        · simp [tt] at e
        · cases e; exact VarIn.fr h5 kb
    · intro x hx
      simp [gvars, linkGoal, isVal, flatPos, goalVs, slotsVars, slotOf, slotVars] at hx
      rcases hx with rfl | rfl
      · exact vv
      · exact rk.2
    · intro x hx
      rw [gvars_call] at hx; simp [termVars] at hx; subst hx; exact rk.2
  · obtain ⟨_, _, e | ⟨b', e, kb⟩⟩ := g5.eo.look l
    · simp [tt] at e
    · cases e; exact kb.lt
  · rw [List.mem_singleton] at hu; subst hu; rw [lk] at l; simp [tt] at l

theorem access_guard {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (v k : String) :
    Run env w (access fe pre acc v k) fun w1 q => AP w1 pre fe q :=
  (access_shape hw g v k).post fun _ _ _ _ h => h.1

theorem accessAll_guard {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (as : List (String × String)) :
    Run env w (accessAll fe pre acc as) fun w1 q => AP w1 pre fe q := by
  unfold accessAll
  refine Run.bind (Run.forIn _ (fun _ w1 (q : List Goal × FEnv) => AP w1 pre fe q) as.eraseDups [] w (acc, fe) hw (AP.refl g) ?_)
    fun w1 q h1 _ a => Run.pure h1 _ a
  rintro w1 d ⟨v, k⟩ ⟨a, f⟩ h1 _ _ hi
  refine Run.bind (access_guard h1 hi.gi v k) fun w2 q h2 _ a2 => Run.pure h2 _ ⟨_, rfl, a2.gi, hi.ext.trans a2.ext, fun v hv => ?_⟩
  exact (a2.new v hv).elim (hi.new v) Or.inr

/-! ## Filters -/

theorem Run.trOperand {w : W} (hw : w.Ok) (o : Operand) : Run env w (trOperand o) fun _ _ => True := by
  cases o with
  | var v => unfold Cypher.trOperand; exact Run.bind (Run.varOf hw _) fun _ _ h _ _ => Run.pure h _ trivial
  | prop v k => unfold Cypher.trOperand; exact Run.bind (Run.varOf hw _) fun _ _ h _ _ => Run.pure h _ trivial
  | lit l sp => unfold Cypher.trOperand; exact Run.pure hw _ trivial

/-- The variables of a path predicate that `fe` knows are bound for certain. -/
def PredOk (fe : FEnv) (p : PathPat) : Prop := ∀ v ∈ pathNames' p, ∀ f, List.lookup v fe = some f → f = tt

theorem expr_guard (fe : FEnv) : ∀ (e : Expr) {w : W}, w.Ok → (∀ p ∈ exprPaths e, PredOk fe p) →
    Run env w (trExpr fe e) fun w1 φ => φ.atomsAll (AtomG w1 fe)
  | .or a b, w, hw, h | .and a b, w, hw, h => by
    unfold trExpr
    refine Run.bind (expr_guard fe a hw fun p hp => h p (List.mem_append_left _ hp)) fun w1 x h1 _ hx => ?_
    refine Run.bind (expr_guard fe b h1 fun p hp => h p (List.mem_append_right _ hp)) fun w2 y h2 le2 hy => Run.pure h2 _ ?_
    exact ⟨atomsAll_mono' (fun j => AtomG.le le2) x hx, hy⟩
  | .not e, w, hw, h => by
    unfold trExpr
    exact Run.bind (expr_guard fe e hw h) fun w1 x h1 _ hx => Run.pure h1 _ hx
  | .bool b _, w, hw, _ => by unfold trExpr; exact Run.pure hw _ trivial
  | .cmp op a b _, w, hw, _ => by
    unfold trExpr
    exact Run.bind (Run.trOperand hw a) fun _ x h1 _ _ => Run.bind (Run.trOperand h1 b) fun _ y h2 _ _ => Run.pure h2 _ trivial
  | .isNull neg a _, w, hw, _ => by
    unfold trExpr
    refine Run.bind (Run.trOperand hw a) fun w1 x h1 _ _ => ?_
    cases x with
    | var i => cases neg <;> exact Run.pure h1 _ trivial
    | term t => exact Run.pure h1 _ trivial
  | .path p, w, hw, h => by
    have hp := h p (by simp [exprPaths])
    unfold trExpr
    dsimp only
    refine Run.bind (Run.valArgs hw _) fun w1 args h1 _ ha => ?_
    have look : ∀ v ∈ pathNames' p, List.lookup v (addCertain fe (pathNames' p)) = some tt := fun v hv => by
      rw [lookup_addCertain, if_pos hv]
      cases e : List.lookup v fe with
      | none => rfl
      | some f => rw [hp v hv f e]; rfl
    refine Run.bind (path_guard _ p h1 look) fun w2 r h2 le2 q2 => ?_
    have ofA : ∀ t ∈ args, ∃ v x, t = .var x ∧ Named w2 v x ∧ v ∈ pathNames' p ∧ List.lookup v fe = some tt := fun t ht => by
      rw [ha.1] at ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨x, n⟩ := ha.2 v hv
      obtain ⟨hv, hf⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hv)
      obtain ⟨f, l⟩ := has_iff.mp hf
      exact ⟨v, x, by rw [n.val], n.le le2, hv, by rw [l, hp v hv f l]⟩
    refine Run.bind (Run.newDef h2 _ (realZs_wf args) _ _ fun c hc => ?_) fun w3 j h3 le3 d => ?_
    · rw [List.mem_singleton] at hc; subst hc
      refine ClauseG.real (kap w2 (addCertain fe (pathNames' p))) (fun t ht => ?_) (On.order ((q2.1.append (uniqueness_guard _ q2.2.1)).any _))
      obtain ⟨v, x, rfl, n, hv, _⟩ := ofA t ht
      exact ⟨by simp [ff], Or.inl (kap_tt h2 n (look v hv))⟩
    · refine Run.bind (Run.atom h3 d fun t ht => ?_) fun w4 a h4 _ ha => Run.pure h4 _ ha.1
      obtain ⟨v, x, rfl, n, _, l⟩ := ofA t ht
      exact ⟨v, x, rfl, n.le le3, l⟩

/-- After a filter in the environment `fe`. -/
structure CP (w : W) (pre : List Goal) (fe : FEnv) (r : List Goal × FEnv) : Prop where
  gr : GR w pre r.1 r.2
  ext : Ext fe r.2
  new : ∀ v, r.2.has v = true → fe.has v = true ∨ isPropKey v = true

theorem pathNames_not_prop (p : PathPat) : ∀ v ∈ pathNames' p, isPropKey v = false := by
  have an : ∀ sp, isPropKey (anonName sp) = false := fun sp => by
    generalize hs : anonName sp = s
    have hb := anonName_blank sp
    rw [hs] at hb
    obtain ⟨l, e⟩ := blank_toList hb
    cases h : isPropKey s with
    | false => rfl
    | true => obtain ⟨l', e'⟩ := (isPropKey_iff _).mp h; rw [e] at e'; simp at e'
  have nn : ∀ n, isPropKey (nodeName n) = false := fun n => by
    unfold nodeName; cases n.var with
    | none => exact an _
    | some v => exact isPropKey_var _
  have rn : ∀ n, isPropKey (relName n) = false := fun n => by
    unfold relName; cases n.var with
    | none => exact an _
    | some v => exact isPropKey_var _
  intro v hv
  unfold pathNames' at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact nn _
  · obtain ⟨q, _, hv⟩ := List.mem_flatMap.mp hv
    simp at hv; rcases hv with rfl | rfl
    · exact rn _
    · exact nn _

theorem applyCond_guard {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (e : Expr)
    (h : ∀ p ∈ exprPaths e, PredOk fe p) : Run env w (applyCond fe pre acc e) fun w1 q => CP w1 pre fe q := by
  unfold applyCond
  refine Run.bind (accessAll_guard hw g _) fun w1 q h1 _ a1 => ?_
  obtain ⟨acc', fe'⟩ := q
  dsimp only at a1 ⊢
  refine Run.bind (expr_guard fe' e h1 fun p hp v hv f l => ?_) fun w2 φ h2 le2 hφ => ?_
  · rcases a1.new v (has_iff.mpr ⟨f, l⟩) with hn | hn
    · obtain ⟨f', l'⟩ := has_iff.mp hn
      have := a1.ext _ _ l'
      dsimp only at this
      rw [l] at this; cases this; exact h p hp v hv _ l'
    · rw [pathNames_not_prop p v hv] at hn; cases hn
  · refine Run.bind (finishFilter_guard h2 (a1.gi.le h1 h2 le2) (some φ) fun e' he => by cases he; exact hφ) fun w3 gs h3 _ r =>
      Run.pure h3 _ ⟨r.finish (Or.inl rfl), a1.ext, a1.new⟩

end Metastrudel.Frontend.Cypher
