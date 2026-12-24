import Metastrudel.Frontend.Sparql.GuardTriple

/-!
# An optional part is guarded

`add-query-frontends-proofs` 1.4. `optionalCore` gives its definition the layout of the left
side, then the flag of the part, then each new variable: real when the part's flag is `true`,
or beside a flag of its own when the part itself may leave it unbound.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## Heads and Calls over the outside -/

/-- `feQ` keeps what `fe` binds bound, and what `fe` may leave unbound flagged. -/
structure Keep (fe feQ : FEnv) : Prop where
  tt : ∀ v, List.lookup v fe = some tt → List.lookup v feQ = some tt
  fl : ∀ v b, List.lookup v fe = some (.var b) → ∃ b', List.lookup v feQ = some (.var b')

theorem Ext.keep {fe fe' : FEnv} (h : Ext fe fe') : Keep fe fe' := ⟨fun v e => h v _ e, fun v b e => ⟨b, h v _ e⟩⟩

/-- What a member of `pairs` is. -/
theorem of_mem_pairs {w : W} {fe : FEnv} (hf : FeOk w fe) {z : Pos × QTerm} (h : z ∈ pairs w.s fe) :
    (∃ v x, z = (.real, .var x) ∧ Named w v x ∧ List.lookup v fe = some tt) ∨
    ∃ v b x, Named w v x ∧ List.lookup v fe = some (.var b) ∧ Fr w b .flag ∧
      (z = (.flag b, .var b) ∨ z = (.opt b, .var x)) := by
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp h
  obtain ⟨x, n, e | ⟨b, e, k⟩⟩ := hf.ent p hp
  · simp only [pairOf, e, tt, List.mem_singleton] at hz
    exact Or.inl ⟨p.1, x, by rw [hz, n.val], n, e ▸ hf.self p hp⟩
  · simp only [pairOf, e, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inr ⟨p.1, b, x, n, e ▸ hf.self p hp, k, by rwa [n.val] at hz⟩

theorem pairs_flag {w : W} {fe : FEnv} (hf : FeOk w fe) {l : Nat} {t : QTerm} (h : (Pos.flag l, t) ∈ pairs w.s fe) :
    t = .var l ∧ ∃ v, List.lookup v fe = some (.var l) := by
  rcases of_mem_pairs hf h with ⟨_, _, e, _⟩ | ⟨v, b, x, _, l', _, e | e⟩
  · cases e
  · cases e; exact ⟨rfl, v, l'⟩
  · cases e

/-- The arguments of `fe` in a Call, among goals of a larger environment. -/
theorem pairs_args {w : W} (hw : w.Ok) {fe feQ : FEnv} (hf : FeOk w fe) (hk : Keep fe feQ) (T : Nat → Prop) {R : Nat → Prop}
    (hR : ∀ x, kap w feQ x = .real → R x) : ∀ z ∈ pairs w.s fe, ArgOk (kap w feQ) T R (pairs w.s fe) z := by
  intro z hz
  rcases of_mem_pairs hf hz with ⟨v, x, rfl, n, l⟩ | ⟨v, b, x, n, l, k, rfl | rfl⟩
  · exact hR x (kap_tt hw n (hk.tt v l))
  · exact Or.inr (Or.inr ⟨b, rfl, kap_fr k⟩)
  · intro t' ht'
    obtain ⟨rfl, _⟩ := pairs_flag hf ht'
    obtain ⟨b', e⟩ := hk.fl v b l
    exact Or.inr ⟨b, rfl, Or.inl ⟨x, rfl, kap_opt hw n e⟩⟩

theorem pairs_on {w : W} (hw : w.Ok) {fe feQ : FEnv} (hf : FeOk w fe) (hk : Keep fe feQ) {j : Nat}
    (d : Def w j ((pairs w.s fe).map (·.1))) (base : List Goal) :
    On w.sig (kap w feQ) base [callDef j ((pairs w.s fe).map (·.2))] :=
  on_call (callG_def d (pairs_args hw hf hk _ fun _ hx => Or.inl hx))

/-- The arguments of `fe` in a head, before others with labels of their own. -/
theorem pairs_head {w : W} (hw : w.Ok) {fe feQ : FEnv} (hf : FeOk w fe) (hk : Keep fe feQ) {body : List Goal} (hc : Cov w fe body)
    {extra : List (Pos × QTerm)} (hx : ∀ l t, (Pos.flag l, t) ∈ extra → ∀ v, List.lookup v fe ≠ some (.var l)) :
    ∀ z ∈ pairs w.s fe, HeadArg w.sig (kap w feQ) body (pairs w.s fe ++ extra) z := by
  intro z hz
  rcases of_mem_pairs hf hz with ⟨v, x, rfl, n, l⟩ | ⟨v, b, x, n, l, k, rfl | rfl⟩
  · exact ⟨by simp [ff], Or.inl (kap_tt hw n (hk.tt v l))⟩
  · exact Or.inr (Or.inr ⟨b, rfl, kap_fr k⟩)
  · intro t' ht'
    rcases List.mem_append.mp ht' with ht' | ht'
    · obtain ⟨rfl, _⟩ := pairs_flag hf ht'
      obtain ⟨b', e⟩ := hk.fl v b l
      exact Or.inr (Or.inr ⟨b, x, rfl, rfl, kap_opt hw n e, hc v b x l n⟩)
    · exact absurd l (hx _ _ ht' v)

theorem ClauseG.of {S : Sigs} (κ : Nat → VKind) {body : List Goal} (zs : List (Pos × QTerm)) (h : ∀ z ∈ zs, HeadArg S κ body zs z)
    (o : On S κ body body) : ClauseG S (zs.map (·.1)) (zs.map (·.2)) body :=
  ⟨κ, by simp, by rw [zip_fs]; exact h, o⟩

/-- `ClauseG.of` for a head whose positions come from another list. -/
theorem ClauseG.of' {S : Sigs} (κ : Nat → VKind) {body : List Goal} (zs zs' : List (Pos × QTerm)) (e : zs.map (·.1) = zs'.map (·.1))
    (h : ∀ z ∈ zs', HeadArg S κ body zs' z) (o : On S κ body body) : ClauseG S (zs.map (·.1)) (zs'.map (·.2)) body := by
  rw [e]; exact ClauseG.of κ zs' h o

/-! ## A Call added to a group -/

/-- A Call that fits carries its maybe-unbound variables. -/
theorem Fits.carries {w : W} (hw : w.Ok) {fe : FEnv} {zs : List (Pos × QTerm)} (h : Fits w fe zs) {j : Nat} (d : Def w j (zs.map (·.1)))
    {v : String} {b x : Nat} (l : List.lookup v fe = some (.var b)) (n : Named w v x)
    (hx : x ∈ (zs.map (·.2)).flatMap termVars) : Carries w.sig [callDef j (zs.map (·.2))] b x := by
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨k, t⟩, hz, rfl⟩ := List.mem_map.mp ht
  have hh := h _ hz
  cases k with
  | real =>
    obtain ⟨u, y, rfl, n', e⟩ := hh
    simp [termVars] at hx; subst hx
    rw [hw.inj _ _ _ n n', e] at l; cases l
  | flag m =>
    obtain ⟨rfl, k⟩ := hh
    simp [termVars] at hx; subst hx
    have := (nm_iff hw).mpr n; rw [k.un] at this; cases this
  | opt m =>
    obtain ⟨hm, u, y, rfl, n', e⟩ := hh
    simp [termVars] at hx; subst hx
    rw [hw.inj _ _ _ n n', e] at l; cases l
    exact carries_def d hm hz (by rw [flatPos_callDef]; simp)

theorem GI.call {w : W} (hw : w.Ok) {pre acc : List Goal} {fe fe' : FEnv} (g : GI w pre acc fe) (he : Ext fe fe') (hf : FeOk w fe')
    {zs : List (Pos × QTerm)} (hz : Fits w fe' zs) {j : Nat} (d : Def w j (zs.map (·.1)))
    (hn : ∀ v b, List.lookup v fe' = some (.var b) → List.lookup v fe = some (.var b) ∨
      ∃ x, Named w v x ∧ x ∈ (zs.map (·.2)).flatMap termVars) : GI w pre (acc ++ [callDef j (zs.map (·.2))]) fe' where
  eo := hf
  on := (g.on.up hw hw (W.Le.refl w) he g.vs (sub_left _ _)).append (hz.on hw d _)
  onp := g.onp.up hw hw (W.Le.refl w) he g.vsp fun _ h => h
  vs := Vs.append (fun x hx => (g.vs x hx).ext he) fun x hx => hz.vars hw x (by rwa [gvars_callDef] at hx)
  vsp := fun x hx => (g.vsp x hx).ext he
  cov := fun v b x h1 h2 => by
    have call : x ∈ (zs.map (·.2)).flatMap termVars → Carries w.sig (acc ++ [callDef j (zs.map (·.2))]) b x := fun m =>
      (hz.carries hw d h1 h2 m).mono (fun _ _ h => h) (sub_right _ _)
    rcases hn v b h1 with h | ⟨y, n, m⟩
    · obtain ⟨c1, c2⟩ := g.cov v b x h h2
      refine ⟨fun m => ?_, c2.imp (·.mono (fun _ _ h => h) (sub_left _ _)) id⟩
      rw [gvars_append] at m
      rcases List.mem_append.mp m with m | m
      · exact (c1 m).mono (fun _ _ h => h) (sub_left _ _)
      · exact call (by rwa [gvars_callDef] at m)
    · have e : y = x := by unfold Named at n h2; rw [n] at h2; exact Option.some.inj h2
      subst e
      exact ⟨fun _ => call m, Or.inl (call m)⟩

/-! ## The new variables of a part -/

/-- The position and argument of new variable `v` of a part with flag `bi`. -/
def newZ (s : TS) (bi : Nat) (feQ : FEnv) (v : String) : List (Pos × QTerm) :=
  match List.lookup v feQ with
  | some (.var b) => [(.flag b, .var b), (.opt b, .var (valOf s v))]
  | some _ => [(.opt bi, .var (valOf s v))]
  | none => []

def newF (bi : Nat) (feQ : FEnv) (v : String) : FEnv :=
  match List.lookup v feQ with
  | some (.var b) => [(v, .var b)]
  | some _ => [(v, .var bi)]
  | none => []

theorem optional_loop {w : W} (hw : w.Ok) {feQ : FEnv} (hf : FeOk w feQ) (bi : Nat) (newVs : List String) (fe : FEnv) :
    Run env w (forIn newVs (([] : List QTerm), ([] : List QTerm), fe) fun v r => (do
        let x ← varOf v
        match List.lookup v feQ with
        | some f =>
          if (f == tt) = true then
            pure (ForInStep.yield (r.1 ++ [.var x], r.2.1 ++ [ff], r.2.2 ++ [(v, .var bi)]))
          else
            pure (ForInStep.yield (r.1 ++ [f, .var x], r.2.1 ++ [ff, ff], r.2.2 ++ [(v, f)]))
        | none => pure (ForInStep.yield (r.1, r.2.1, r.2.2)) : TM _))
      fun w1 r => r.1 = (newVs.flatMap (newZ w1.s bi feQ)).map (·.2) ∧
        r.2.1 = (newVs.flatMap (newZ w1.s bi feQ)).map (fun _ => ff) ∧ r.2.2 = fe ++ newVs.flatMap (newF bi feQ) := by
  have stable : ∀ {w1 w2 : W}, W.Le w1 w2 → FeOk w1 feQ → ∀ d : List String, d.flatMap (newZ w2.s bi feQ) = d.flatMap (newZ w1.s bi feQ) := by
    intro w1 w2 le hf d
    congr 1; funext v
    unfold newZ
    cases l : List.lookup v feQ with
    | none => rfl
    | some f => obtain ⟨x, n, _⟩ := hf.look l; rw [n.val, (n.le le).val]
  refine Run.forIn _ (fun d w1 (r : List QTerm × List QTerm × FEnv) => r.1 = (d.flatMap (newZ w1.s bi feQ)).map (·.2) ∧
    r.2.1 = (d.flatMap (newZ w1.s bi feQ)).map (fun _ => ff) ∧ r.2.2 = fe ++ d.flatMap (newF bi feQ)) newVs [] w _ hw
    ⟨rfl, rfl, by simp⟩ ?_
  intro w1 d v r h1 le1 _ hi
  have hf1 := hf.le hw h1 le1
  refine Run.bind (Run.varOf h1 v) fun w2 x h2 le2 n => ?_
  have hf2 := hf1.le h1 h2 le2
  obtain ⟨i1, i2, i3⟩ := hi
  rw [← stable le2 hf1] at i1 i2
  cases l : List.lookup v feQ with
  | none =>
    refine Run.pure h2 _ ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp [List.flatMap_append, newZ, newF, l, i1, i2, i3]
  | some f =>
    dsimp only
    obtain ⟨_, _, rfl | ⟨b, rfl, _⟩⟩ := hf2.look l
    · rw [if_pos (by simp)]
      refine Run.pure h2 _ ⟨_, rfl, ?_, ?_, ?_⟩ <;>
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, newZ, newF, l, tt, n.val,
          List.map_append, List.map_cons, List.map_nil, i1, i2, i3, List.append_assoc]
    · rw [if_neg (by simp [tt])]
      refine Run.pure h2 _ ⟨_, rfl, ?_, ?_, ?_⟩ <;>
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, newZ, newF, l, n.val,
          List.map_append, List.map_cons, List.map_nil, i1, i2, i3, List.append_assoc]

theorem of_mem_newZ {w : W} {feQ : FEnv} (hf : FeOk w feQ) {bi : Nat} {vs : List String} {z : Pos × QTerm}
    (h : z ∈ vs.flatMap (newZ w.s bi feQ)) : ∃ v ∈ vs, ∃ x, Named w v x ∧
      ((List.lookup v feQ = some tt ∧ z = (.opt bi, .var x)) ∨
       ∃ b, List.lookup v feQ = some (.var b) ∧ Fr w b .flag ∧ (z = (.flag b, .var b) ∨ z = (.opt b, .var x)) ∧
        (Pos.flag b, (.var b : QTerm)) ∈ vs.flatMap (newZ w.s bi feQ)) := by
  obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp h
  cases l : List.lookup v feQ with
  | none => simp [newZ, l] at hz
  | some f =>
    obtain ⟨x, n, rfl | ⟨b, rfl, k⟩⟩ := hf.look l
    · simp only [newZ, l, tt, n.val, List.mem_singleton] at hz
      exact ⟨v, hv, x, n, Or.inl ⟨l, hz⟩⟩
    · have hm : (Pos.flag b, (.var b : QTerm)) ∈ vs.flatMap (newZ w.s bi feQ) :=
        List.mem_flatMap.mpr ⟨v, hv, by simp [newZ, l]⟩
      simp only [newZ, l, n.val, List.mem_cons, List.not_mem_nil, or_false] at hz
      exact ⟨v, hv, x, n, Or.inr ⟨b, l, k, hz, hm⟩⟩

theorem lookup_newF (bi : Nat) (feQ : FEnv) (v : String) : ∀ vs : List String, vs.Nodup →
    List.lookup v (vs.flatMap (newF bi feQ)) = if v ∈ vs then List.lookup v (newF bi feQ v) else none
  | [], _ => by simp
  | u :: vs, hn => by
    have ih := lookup_newF bi feQ v vs (List.nodup_cons.mp hn).2
    rw [List.flatMap_cons, lookup_append', ih]
    by_cases e : v = u
    · subst e
      have : v ∉ vs := (List.nodup_cons.mp hn).1
      simp [this]
    · have h0 : List.lookup v (newF bi feQ u) = none := by
        unfold newF
        split <;> simp [List.lookup, beq_false_of_ne e]
      simp [h0, e]

theorem lookup_newF' {bi : Nat} {feQ : FEnv} {v : String} {f : QTerm} (h : List.lookup v (newF bi feQ v) = some f) :
    (∃ b, List.lookup v feQ = some (.var b) ∧ f = .var b) ∨ (∃ g, List.lookup v feQ = some g ∧ ∀ b, g ≠ .var b) ∧ f = .var bi := by
  unfold newF at h
  split at h
  · rename_i b l; simp [List.lookup] at h; exact Or.inl ⟨b, l, h.symm⟩
  · rename_i g hg l
    simp [List.lookup] at h
    exact Or.inr ⟨⟨g, l, fun b e => hg b e⟩, h.symm⟩
  · simp at h

theorem newF_nodup (bi : Nat) (feQ : FEnv) : ∀ vs : List String, vs.Nodup → ((vs.flatMap (newF bi feQ)).map (·.1)).Nodup
  | [], _ => by simp
  | u :: vs, hn => by
    have h1 := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨by unfold newF; split <;> simp, newF_nodup bi feQ vs h1.2, ?_⟩
    rintro a ha b hb rfl
    have e : a = u := by unfold newF at ha; split at ha <;> simp at ha <;> exact ha
    obtain ⟨p, hp, e'⟩ := List.mem_map.mp hb
    obtain ⟨u', hu', hp⟩ := List.mem_flatMap.mp hp
    have : p.1 = u' := by unfold newF at hp; split at hp <;> simp at hp <;> rw [hp]
    exact h1.1 (by rw [← e, ← e', this]; exact hu')

/-! ## The optional part -/

theorem flatPos_of_mem {g y : Goal} : ∀ {gs : List Goal}, g ∈ gs → y ∈ flatPos [g] → y ∈ flatPos gs
  | x :: gs, h, hy => by
    rw [show x :: gs = [x] ++ gs from rfl]
    rcases List.mem_cons.mp h with rfl | h
    · exact sub_left _ _ y hy
    · exact sub_right _ _ y (flatPos_of_mem h hy)

/-- The rows a group starts from may stand among its goals. -/
theorem GR.withLeft {w : W} (hw : w.Ok) {feP feQ : FEnv} (hP : FeOk w feP) (hk : Keep feP feQ) (he : ∀ v, feP.has v = true → feQ.has v = true)
    {left : Nat} (d : Def w left ((pairs w.s feP).map (·.1))) {qg : List Goal}
    (r : GR w [callDef left ((pairs w.s feP).map (·.2))] qg feQ) : GR w [] (callDef left ((pairs w.s feP).map (·.2)) :: qg) feQ where
  eo := r.eo
  on := On.append (x := [_]) (pairs_on hw hP hk d _) r.on
  vs := Vs.append (a := [_]) (fun x hx => by
    have := (pairs_fits hP hP.self).vars hw x (by rwa [gvars_callDef] at hx)
    exact ⟨this.1, fun v n => he v (this.2 v n)⟩) r.vs
  cov := r.cov

theorem GR.startWith {w : W} (hw : w.Ok) {feP feQ : FEnv} (hP : FeOk w feP) (hk : Keep feP feQ) (he : ∀ v, feP.has v = true → feQ.has v = true)
    {left : Nat} (d : Def w left ((pairs w.s feP).map (·.1))) {qg : List Goal} (r : GR w [] qg feQ) :
    GR w [] (startWith (callDef left ((pairs w.s feP).map (·.2))) qg) feQ := by
  unfold Sparql.startWith
  split
  · exact r
  · exact GR.withLeft hw hP hk he d ⟨r.eo, r.nilOn.mono (fun _ _ h => h) (sub_right [_] qg) fun _ _ => rfl, r.vs,
      fun v b x h n => (r.cov v b x h n).mono (fun _ _ h => h) (sub_right [_] qg)⟩

theorem mem_startWith (c : Goal) (gs : List Goal) : c ∈ startWith c gs := by
  unfold startWith; split
  · rename_i h; simpa using h
  · simp

/-- A run together with the state it ends in. -/
theorem Run.exact {α : Type} {w : W} {m : TM α} {Q : W → α → Prop} (h : Run env w m Q) :
    Run env w m fun w1 a => Q w1 a ∧ ((m.run env).run w.s) = (a, w1.s) := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := h; exact ⟨U, Sg, h1, h2, h3, rfl⟩

/-- What another reading of an exact run says of its result. -/
theorem Run.at_ {α : Type} {w : W} {m : TM α} {Q : W → α → Prop} (h : Run env w m Q) {a : α} {t : TS} (e : ((m.run env).run w.s) = (a, t)) :
    ∃ w1 : W, w1.s = t ∧ w1.Ok ∧ W.Le w w1 ∧ Q w1 a := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := h
  rw [e] at h1 h2 h3
  exact ⟨_, rfl, h1, h2, h3⟩

theorem Run.newDefIs {w : W} (hw : w.Ok) (σ : Sig) (hσ : σ.Wf) (cs : List (List QTerm × List Goal)) (n : Nat)
    (h : ∀ c ∈ cs, ClauseG w.sig σ c.1 c.2) : Run env w (Sparql.newDef cs n) fun w1 j => Def w1 j σ ∧ w1.s.defs[j]? = some ⟨cs, n⟩ := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := Run.newDef (env := env) hw σ hσ cs n h
  exact ⟨U, Sg, h1, h2, h3, by show (w.s.defs.push ⟨cs, n⟩)[w.s.defs.size]? = _; simp⟩

theorem defs_grow {w w' : W} (h : W.Le w w') {j : Nat} {d : PDef} (e : w.s.defs[j]? = some d) : w'.s.defs[j]? = some d := by
  obtain ⟨l, hl⟩ := h.grows.defs
  rw [← Array.getElem?_toList] at e ⊢
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

theorem newZ_le {w1 w2 : W} (le : W.Le w1 w2) {feQ : FEnv} (hf : FeOk w1 feQ) (bi : Nat) (d : List String) :
    d.flatMap (newZ w2.s bi feQ) = d.flatMap (newZ w1.s bi feQ) := by
  congr 1; funext v
  unfold newZ
  cases l : List.lookup v feQ with
  | none => rfl
  | some f => obtain ⟨x, n, _⟩ := hf.look l; rw [n.val, (n.le le).val]

/-- What `optionalCore` builds from the goals `qg` of the part: a definition that a row has a match,
and one with a clause for a match and a clause for none. -/
def OptShape (w w4 : W) (fe feQ : FEnv) (acc qg : List Goal) (sArgs : List QTerm) (left : Nat) (newVs : List String) (r : List Goal × FEnv) : Prop :=
  ∃ (bi ex opt n1 n2 : Nat) (nZ : List QTerm), w.s.next ≤ bi ∧ nm w4.s bi = none ∧ nZ = (newVs.flatMap (newZ w4.s bi feQ)).map (·.2) ∧
    w4.s.defs[ex]? = some ⟨[(sArgs, orderGoals qg)], n1⟩ ∧
    w4.s.defs[opt]? = some ⟨[(sArgs ++ [tt] ++ nZ, orderGoals qg),
      (sArgs ++ [ff] ++ nZ.map (fun _ => ff), [callDef left sArgs, .not [callDef ex sArgs]])], n2⟩ ∧
    r = (acc ++ [callDef opt (sArgs ++ [.var bi] ++ nZ)], fe ++ newVs.flatMap (newF bi feQ))

theorem optionalCore_shape {w : W} (hw : w.Ok) {pre acc qg : List Goal} {fe feP feQ : FEnv} {left N : Nat} {newVs scope : List String}
    (g : GI w pre acc fe) (hP : FeOk w feP) (hPe : ∀ v f, List.lookup v feP = some f → List.lookup v fe = some f)
    (d : Def w left ((pairs w.s feP).map (·.1)))
    (r : GR w [] qg feQ) (hl : callDef left ((pairs w.s feP).map (·.2)) ∈ qg) (hk : Keep feP feQ)
    (hv : newVs.Nodup) (hn : ∀ v ∈ newVs, fe.has v = false) (hs : ∀ v ∈ newVs, v ∈ scope)
    (lo : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    (hi : ∀ v ∈ newVs, ∀ b, List.lookup v feQ = some (.var b) → N ≤ b) (hN : N ≤ w.s.next) {w0 : W} (h0 : w0.s.next ≤ N) :
    Run env w (optionalCore fe acc ((pairs w.s feP).map (·.2)) left newVs qg feQ) fun w1 q => EP w0 w1 pre fe [] scope q ∧
      OptShape w w1 fe feQ acc qg ((pairs w.s feP).map (·.2)) left newVs q := by
  unfold optionalCore
  refine Run.bind (Run.fresh hw .flag) fun w1 bi h1 le1 fb => ?_
  dsimp only
  refine Run.bind (optional_loop h1 (r.eo.le hw h1 le1) bi newVs fe) fun w2 q h2 le2 hq => ?_
  obtain ⟨nT, nF, out⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := hq
  dsimp only
  have le02 := le1.trans le2
  have g2 := g.le hw h2 le02
  have hP2 := hP.le hw h2 le02
  have r2 := r.le hw h2 le02
  have fb2 := fb.1.le h1 h2 le2
  have d2 := d.le le02
  rw [← pairs_le le02 hP] at d2 hl ⊢
  have bN : N ≤ bi := Nat.le_trans hN fb.2
  generalize hnZ : newVs.flatMap (newZ w2.s bi feQ) = nZ
  generalize hsA : (pairs w2.s feP).map (·.2) = sArgs at r2 hl ⊢
  -- the labels of the new variables are not those of the left side
  have ltP : ∀ v b, List.lookup v feP = some (.var b) → b < N := fun v b h => lo v b (hPe v _ h)
  have ofZ : ∀ z ∈ nZ, ∃ v ∈ newVs, ∃ x, Named w2 v x ∧
      ((List.lookup v feQ = some tt ∧ z = (.opt bi, .var x)) ∨
       ∃ b, List.lookup v feQ = some (.var b) ∧ Fr w2 b .flag ∧ (z = (.flag b, .var b) ∨ z = (.opt b, .var x)) ∧
        (Pos.flag b, (.var b : QTerm)) ∈ nZ) := fun z hz => by
    rw [← hnZ] at hz ⊢; exact of_mem_newZ r2.eo hz
  have zflag : ∀ l t, (Pos.flag l, t) ∈ nZ → t = .var l ∧ N ≤ l ∧ l < bi := by
    intro l t hz
    obtain ⟨v, hv', x, n, ⟨_, e⟩ | ⟨b, hb, k, e | e, _⟩⟩ := ofZ _ hz
    · cases e
    · cases e
      obtain ⟨_, _, e' | ⟨b', e', k'⟩⟩ := r.eo.look hb
      · cases e'
      · cases e'; exact ⟨rfl, hi v hv' _ hb, Nat.lt_of_lt_of_le k'.lt fb.2⟩
    · cases e
  -- the body of the part
  have inQ : ∀ y ∈ flatPos [callDef left sArgs], y ∈ flatPos qg := fun y hy => by
    rw [flatPos_callDef, List.mem_singleton] at hy; subst hy; exact flatPos_of_mem hl (by rw [flatPos_callDef]; simp)
  have covL : Cov w2 feP [callDef left sArgs] := by rw [← hsA]; exact cov_pairs d2 (by rw [flatPos_callDef]; simp)
  have onQ : On w2.sig (kap w2 feQ) qg qg := r2.nilOn
  have covQ : Cov w2 feP (orderGoals qg) := fun v b x h n =>
    ((covL v b x h n).mono (fun _ _ h => h) inQ).order
  have ndP : ∀ extra : List (Pos × QTerm), (∀ l t, (Pos.flag l, t) ∈ extra → N ≤ l) →
      ∀ l t, (Pos.flag l, t) ∈ extra → ∀ v, List.lookup v feP ≠ some (.var l) := fun extra h l t hm v e => by
    have := ltP v l e; have := h l t hm; omega
  -- `ex`
  refine Run.bind (Run.newDefIs h2 _ (pairs_fits hP2 hP2.self).wf _ _ fun c hc => ?_) fun w3 ex h3 le3 dx' => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    dsimp only
    rw [← hsA]
    refine ClauseG.of (kap w2 feQ) _ (fun z hz => ?_) onQ.order
    have := pairs_head h2 hP2 hk covQ (extra := []) (by simp) z hz
    rwa [List.append_nil] at this
  obtain ⟨dx, exIs⟩ := dx'
  have le03 := le02.trans le3
  have hP3 := hP2.le h2 h3 le3
  have r3 := r2.le h2 h3 le3
  have g3 := g2.le h2 h3 le3
  have ep := pairs_le le3 hP2
  have dl3 : Def w3 left ((pairs w3.s feP).map (·.1)) := by rw [ep]; exact d2.le le3
  have dx3 : Def w3 ex ((pairs w3.s feP).map (·.1)) := by rw [ep]; exact dx
  have hsA3 : (pairs w3.s feP).map (·.2) = sArgs := by rw [ep]; exact hsA
  have fb3 := fb2.le h2 h3 le3
  have onQ3 : On w3.sig (kap w3 feQ) qg qg := r3.nilOn
  have covL3 : Cov w3 feP [callDef left sArgs] := by rw [← hsA3]; exact cov_pairs dl3 (by rw [flatPos_callDef]; simp)
  -- the layout, as the Call has it
  let zs : List (Pos × QTerm) := pairs w3.s feP ++ ((.flag bi, .var bi) :: nZ)
  have outL : ∀ v ∈ newVs, List.lookup v (fe ++ newVs.flatMap (newF bi feQ)) = List.lookup v (newF bi feQ v) := fun v hv' => by
    rw [lookup_append', has_false.mp (hn v hv'), lookup_newF _ _ _ _ hv, if_pos hv']; rfl
  have fit : ∀ w4, w4.Ok → W.Le w3 w4 → Fits w4 (fe ++ newVs.flatMap (newF bi feQ)) zs := by
    intro w4 h4 le4 z hz
    rcases List.mem_append.mp hz with hz | hz
    · have f := pairs_fits (fe' := fe ++ newVs.flatMap (newF bi feQ)) (hP3.le h3 h4 le4) fun p hp =>
        Ext.append _ _ _ _ (hPe _ _ (hP.self p hp))
      rw [pairs_le le4 hP3] at f
      have := f z hz
      obtain ⟨k, t⟩ := z
      cases k with
      | real => exact this
      | flag l => exact this
      | opt l => exact ⟨List.mem_append_left _ this.1, this.2⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨rfl, fb3.le h3 h4 le4⟩
      · obtain ⟨v, hv', x, n, ⟨l, rfl⟩ | ⟨b, l, k, rfl | rfl, hm⟩⟩ := ofZ _ hz
        · refine ⟨List.mem_append_right _ (by simp), v, x, rfl, n.le (le3.trans le4), ?_⟩
          rw [outL v hv']; simp [newF, l, tt, List.lookup]
        · exact ⟨rfl, k.le h2 h4 (le3.trans le4)⟩
        · refine ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hm), v, x, rfl, n.le (le3.trans le4), ?_⟩
          rw [outL v hv']; simp [newF, l, List.lookup]
  have exN : ∀ (g : Pos × QTerm → QTerm) (t0 : QTerm), ∀ l t, (Pos.flag l, t) ∈ ((Pos.flag bi, t0) :: nZ.map fun z => (z.1, g z)) → N ≤ l := by
    intro g t0 l t hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact bN
    · obtain ⟨⟨k, u⟩, hz, e⟩ := List.mem_map.mp hm
      cases e; exact (zflag _ _ hz).2.1
  refine Run.bind (Run.newDefIs h3 (zs.map (·.1)) (fit w3 h3 (W.Le.refl _)).wf _ _ fun c hc => ?_) fun w4 opt h4 le4 dopt' => Run.pure h4 _ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · -- the part has a match
      have e2 : sArgs ++ [tt] ++ nZ.map (·.2) = (pairs w3.s feP ++ ((.flag bi, tt) :: nZ)).map (·.2) := by simp [hsA3]
      dsimp only
      rw [e2]
      refine ClauseG.of' (kap w3 feQ) zs _ (by simp [zs]) (fun z hz => ?_) onQ3.order
      rcases List.mem_append.mp hz with hz | hz
      · refine pairs_head h3 hP3 hk (fun v b x h n => ((covL3 v b x h n).mono (fun _ _ h => h) inQ).order) ?_ z hz
        have := exN (·.2) tt
        rw [show (nZ.map fun z : Pos × QTerm => (z.1, z.2)) = nZ from List.map_id _] at this
        exact ndP _ this
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl rfl
        · obtain ⟨v, hv', x, n, ⟨l, rfl⟩ | ⟨b, l, k, rfl | rfl, hm⟩⟩ := ofZ _ hz
          · intro t' ht'
            refine Or.inl ⟨?_, Or.inl (kap_tt h3 (n.le le3) l)⟩
            rcases List.mem_append.mp ht' with ht' | ht'
            · obtain ⟨_, u, e⟩ := pairs_flag hP3 ht'
              have := ltP u bi e; omega
            · rcases List.mem_cons.mp ht' with e | ht'
              · cases e; rfl
              · have := (zflag _ _ ht').2.2; omega
          · exact Or.inr (Or.inr ⟨b, rfl, kap_fr (k.le h2 h3 le3)⟩)
          · intro t' ht'
            have hb := zflag _ _ hm
            refine Or.inr (Or.inr ⟨b, x, ?_, rfl, kap_opt h3 (n.le le3) l, (r3.cov v b x l (n.le le3)).order⟩)
            rcases List.mem_append.mp ht' with ht' | ht'
            · exact (pairs_flag hP3 ht').1
            · rcases List.mem_cons.mp ht' with e | ht'
              · cases e; exact absurd hb.2.2 (Nat.lt_irrefl _)
              · exact (zflag _ _ ht').1
    · -- the part has none
      have e2 : sArgs ++ [ff] ++ nZ.map (fun _ => ff) = (pairs w3.s feP ++ ((.flag bi, ff) :: nZ.map fun z => (z.1, ff))).map (·.2) := by
        simp [hsA3, Function.comp_def]
      dsimp only
      rw [e2]
      refine ClauseG.of' (kap w3 feP) zs _ (by simp [zs, Function.comp_def]) (fun z hz => ?_) ?_
      · rcases List.mem_append.mp hz with hz | hz
        · exact pairs_head h3 hP3 (Ext.refl _).keep (fun v b x h n => (covL3 v b x h n).mono (fun _ _ h => h) (sub_left [_] _))
            (ndP _ (exN (fun _ => ff) ff)) z hz
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inr (Or.inl rfl)
          · obtain ⟨⟨k, u⟩, hz2, rfl⟩ := List.mem_map.mp hz'; dsimp only
            have low : ∀ l t', N ≤ l → (Pos.flag l, t') ∈ pairs w3.s feP ++ ((.flag bi, ff) :: nZ.map fun z => (z.1, ff)) → t' = ff := by
              intro l t' hl ht'
              rcases List.mem_append.mp ht' with ht' | ht'
              · obtain ⟨_, u, e⟩ := pairs_flag hP3 ht'
                have := ltP u l e; omega
              · rcases List.mem_cons.mp ht' with e | ht'
                · cases e; rfl
                · obtain ⟨_, _, e⟩ := List.mem_map.mp ht'; exact (congrArg Prod.snd e).symm
            obtain ⟨v, hv', x, n, ⟨l, e⟩ | ⟨b, l, k', e | e, hm⟩⟩ := ofZ _ hz2
            · cases e; exact fun t' ht' => Or.inr (Or.inl (low _ _ bN ht'))
            · cases e; exact Or.inr (Or.inl rfl)
            · cases e; exact fun t' ht' => Or.inr (Or.inl (low _ _ (zflag _ _ hm).2.1 ht'))
      · refine On.append (x := [_]) (by rw [← hsA3]; exact pairs_on h3 hP3 (Ext.refl _).keep dl3 _) fun y hy => ?_
        simp only [flatPos, List.mem_singleton] at hy
        subst hy
        intro y hy
        rw [List.mem_singleton] at hy; subst hy
        refine ⟨_, _, rfl, ?_⟩
        rw [← hsA3]
        exact callG_def dx3 (pairs_args h3 hP3 (Ext.refl _).keep _ fun _ hx => Or.inl hx)
  · obtain ⟨dopt, optIs⟩ := dopt'
    have le04 := le03.trans le4
    have g4 := g3.le h3 h4 le4
    have r4 := r3.le h3 h4 le4
    have fb4 := fb3.le h3 h4 le4
    have ez : sArgs ++ [.var bi] ++ nZ.map (·.2) = zs.map (·.2) := by simp [zs, hsA3]
    have hout : FeOk w4 (fe ++ newVs.flatMap (newF bi feQ)) := by
      refine g4.eo.append ⟨newF_nodup _ _ _ hv, fun p hp => ?_⟩ fun p hp => ?_
      · obtain ⟨v, hv', hp⟩ := List.mem_flatMap.mp hp
        cases l : List.lookup v feQ with
        | none => simp [newF, l] at hp
        | some f =>
          obtain ⟨x, n, rfl | ⟨b, rfl, k⟩⟩ := r4.eo.look l
          · simp [newF, l, tt] at hp; subst hp; exact ⟨x, n, Or.inr ⟨bi, rfl, fb4⟩⟩
          · simp [newF, l] at hp; subst hp; exact ⟨x, n, Or.inr ⟨b, rfl, k⟩⟩
      · obtain ⟨v, hv', hp⟩ := List.mem_flatMap.mp hp
        have : p.1 = v := by unfold newF at hp; split at hp <;> simp at hp <;> rw [hp]
        rw [this]; exact hn v hv'
    have newOf : ∀ v f, List.lookup v (fe ++ newVs.flatMap (newF bi feQ)) = some f →
        List.lookup v fe = some f ∨ (List.lookup v fe = none ∧ v ∈ newVs ∧ List.lookup v (newF bi feQ v) = some f) := fun v f h => by
      rw [lookup_append'] at h
      cases e : List.lookup v fe with
      | some f' => rw [e] at h; exact Or.inl h
      | none =>
        rw [e, Option.none_or, lookup_newF _ _ _ _ hv] at h
        split at h
        · rename_i hm; exact Or.inr ⟨rfl, hm, h⟩
        · cases h
    refine ⟨?_, bi, ex, opt, _, _, nZ.map (·.2), fb.2, fb4.un, by rw [newZ_le (le3.trans le4) r2.eo, hnZ],
      defs_grow le4 exIs, by rw [List.map_map]; exact optIs, rfl⟩
    rw [ez]
    exact {
      gi := g4.call h4 (Ext.append _ _) hout (fit w4 h4 le4) dopt fun v b h => by
        rcases newOf v _ h with h | ⟨_, hv', h⟩
        · exact Or.inl h
        · refine Or.inr ?_
          obtain ⟨f, l⟩ : ∃ f, List.lookup v feQ = some f := by
            rcases lookup_newF' h with ⟨b, l, _⟩ | ⟨⟨g, l, _⟩, _⟩ <;> exact ⟨_, l⟩
          obtain ⟨x, n, _⟩ := r2.eo.look l
          refine ⟨x, n.le (le3.trans le4), List.mem_flatMap.mpr ⟨.var x, ?_, by simp [termVars]⟩⟩
          have : ∃ k, (k, (.var x : QTerm)) ∈ nZ := by
            rw [← hnZ]
            cases f with
            | var b => exact ⟨.opt b, List.mem_flatMap.mpr ⟨v, hv', by simp [newZ, l, n.val]⟩⟩
            | _ => exact ⟨.opt bi, List.mem_flatMap.mpr ⟨v, hv', by simp [newZ, l, n.val]⟩⟩
          obtain ⟨k, hm⟩ := this
          exact List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hm), rfl⟩
      ext := Ext.append _ _
      cert := by simp
      new := fun v h => by
        obtain ⟨f, h⟩ := has_iff.mp h
        rcases newOf v f h with h | ⟨_, hv', _⟩
        · exact Or.inl (has_iff.mpr ⟨f, h⟩)
        · exact Or.inr (hs v hv')
      fl := fun v b h hno => by
        rcases newOf v _ h with h | ⟨_, hv', h⟩
        · rw [hno] at h; cases h
        · rcases lookup_newF' h with ⟨b', l, e⟩ | ⟨_, e⟩
          · cases e; exact Nat.le_trans h0 (hi v hv' _ l)
          · cases e; exact Nat.le_trans h0 bN }

theorem optionalCore_guard {w : W} (hw : w.Ok) {pre acc qg : List Goal} {fe feP feQ : FEnv} {left N : Nat} {newVs scope : List String}
    (g : GI w pre acc fe) (hP : FeOk w feP) (hPe : ∀ v f, List.lookup v feP = some f → List.lookup v fe = some f)
    (d : Def w left ((pairs w.s feP).map (·.1)))
    (r : GR w [] qg feQ) (hl : callDef left ((pairs w.s feP).map (·.2)) ∈ qg) (hk : Keep feP feQ)
    (hv : newVs.Nodup) (hn : ∀ v ∈ newVs, fe.has v = false) (hs : ∀ v ∈ newVs, v ∈ scope)
    (lo : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    (hi : ∀ v ∈ newVs, ∀ b, List.lookup v feQ = some (.var b) → N ≤ b) (hN : N ≤ w.s.next) {w0 : W} (h0 : w0.s.next ≤ N) :
    Run env w (optionalCore fe acc ((pairs w.s feP).map (·.2)) left newVs qg feQ) fun w1 q => EP w0 w1 pre fe [] scope q :=
  (optionalCore_shape hw g hP hPe d r hl hk hv hn hs lo hi hN h0).post fun _ _ _ _ h => h.1

end Metastrudel.Frontend.Sparql
