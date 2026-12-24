import Metastrudel.Frontend.Sparql.GuardElt

/-!
# `GRAPH` is guarded

`add-query-frontends-proofs` 1.4. The group inside is guarded alone; the scope around it uses
real values only; joined with the goals outside, a variable both sides have is always bound.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

theorem flag_addCertain {fe : FEnv} {vs : List String} {v : String} {b : Nat}
    (h : List.lookup v (addCertain fe vs) = some (.var b)) : List.lookup v fe = some (.var b) := by
  rw [lookup_addCertain] at h
  cases l : List.lookup v fe with
  | some f => rw [l] at h; exact h
  | none =>
    rw [l] at h
    simp only [Option.none_or] at h
    split at h
    · simp [tt] at h
    · cases h

theorem clear_addCertain {fe : FEnv} {vs scope : List String} (h : Clear fe scope) : Clear (addCertain fe vs) scope := by
  intro v hv f l
  rw [lookup_addCertain] at l
  cases e : List.lookup v fe with
  | some f' => rw [e] at l; cases l; exact h v hv _ e
  | none =>
    rw [e] at l
    simp only [Option.none_or] at l
    split at l
    · cases l; rfl
    · cases l

theorem scope_within {w : W} {fe : FEnv} {s : Slot} (h : ∀ x ∈ slotVars s, kap w fe x = .real ∧ VarIn w fe x) :
    ScopeOk w fe fun gs => [.within s (orderGoals gs)] := by
  intro gs
  have e : flatPos [.within s (orderGoals gs)] = .within s [] :: flatPos (orderGoals gs) := by simp [flatPos]
  dsimp only
  rw [e]
  refine ⟨fun g hg => List.mem_cons_of_mem _ ((flatPos_order gs g).mpr hg), fun g hg => ?_⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact Or.inr ⟨s, rfl, h⟩
  · exact Or.inl ((flatPos_order gs g).mp hg)

/-- The goals `hd` before the group and its scope `slot`: the Context the node names. -/
def GraphHead (env : Env) (w w1 : W) (acc hd : List Goal) (slot : Slot) : Node → Prop
  | .iri i _ => ∃ x, ((iriId i).run env).run w.s = (x, w1.s) ∧ hd = acc ++ [elGoal (.const x)] ∧ slot = .const x
  | .var v _ => ∃ x, Named w1 v x ∧ hd = acc ++ [elGoal (.var x), ofGoal (.var x) metaContext] ∧ slot = .var x
  | .lit _ _ => hd = acc ++ [failG] ∧ slot = .const ⟨0⟩

/-- What the translator builds for `GRAPH`: the goals of its head, then the group alone in the scope
of the head, in the same clause or, when it shares a maybe-unbound variable, through `unionCore`. -/
def GraphShape (env : Env) (n : Nat) (w : W) (fe : FEnv) (acc : List Goal) (nd : Node) (g : List Elt) (w3 : W) (r : List Goal × FEnv) : Prop :=
  ∃ (w1 w2 : W) (hd : List Goal) (slot : Slot) (inner : List Goal) (feI : FEnv), (w1.Ok ∧ w2.Ok) ∧ (W.Le w w1 ∧ W.Le w1 w2 ∧ W.Le w2 w3) ∧
    GraphHead env w w1 acc hd slot nd ∧ GI w1 [] hd (addCertain fe (nodeVars nd)) ∧ (((trElts n [] [] g).run env).run w1.s) = ((inner, feI), w2.s) ∧
    TP w1 w2 [] (g.flatMap certE) (g.flatMap scopeE) (inner, feI) ∧
    ((w3 = w2 ∧ r.1 = hd ++ [.within slot (orderGoals inner)] ∧ (∀ v f, (addCertain fe (nodeVars nd)).has v = true → List.lookup v feI = some f → f = tt) ∧
        Ext (addCertain fe (nodeVars nd)) r.2 ∧ Ext feI r.2 ∧
        ∀ v f, List.lookup v r.2 = some f → List.lookup v (addCertain fe (nodeVars nd)) = some f ∨
          ((addCertain fe (nodeVars nd)).has v = false ∧ List.lookup v feI = some f)) ∨
      (∃ v f, (addCertain fe (nodeVars nd)).has v = true ∧ List.lookup v feI = some f ∧ f ≠ tt) ∧
        ∃ d L flagged cls j k, UShape w2 w3 (fun gs => [.within slot (orderGoals gs)]) (addCertain fe (nodeVars nd)) hd [(inner, feI)] d L flagged cls j k r)

theorem elt_graph_shape {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {nd : Node} {g : List Elt} {sp : Span} {mu : List String}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hc : Clear fe (scopeE (.graph nd g sp))) :
    Run env w (trElt (n + 1) fe acc (.graph nd g sp)) fun w1 r =>
      EP w w1 [] fe (certE (.graph nd g sp)) (scopeE (.graph nd g sp)) r ∧ GraphShape env n w fe acc nd g w1 r := by
  have ec : certE (.graph nd g sp) = nodeVars nd ++ (patG g).certain := by simp [certE, patElt, Pat.certain, patG]
  have es : scopeE (.graph nd g sp) = nodeVars nd ++ inScope (patG g) := by simp [scopeE, patElt, inScope, patG]
  rw [es] at hc
  rw [ec, es]
  unfold GraphShape
  simp only [trElt]
  refine Run.bind (Q := fun w1 (q : List Goal × Slot × List String) => q.2.2 = nodeVars nd ∧ GI w1 [] q.1 (addCertain fe q.2.2) ∧
    ScopeOk w1 (addCertain fe q.2.2) (fun gs => [.within q.2.1 (orderGoals gs)]) ∧ (∀ v ∈ q.2.2, ∃ x, Named w1 v x) ∧ GraphHead env w w1 acc q.1 q.2.1 nd) ?_
    fun w1 q h1 le1 hq => ?_
  · cases nd with
    | lit l sp' =>
      exact Run.pure hw _ ⟨rfl, gi.add hw (Ext.refl _) gi.eo (fun _ _ h => h) RG.failG, scope_within (by simp [slotVars]), by simp, rfl, rfl⟩
    | iri i sp' =>
      refine Run.bind (Run.iriId hw i).exact fun w1 c h1 le1 ⟨_, xi⟩ => Run.pure h1 _ ?_
      have g1 := gi.le hw h1 le1
      exact ⟨rfl, g1.add h1 (Ext.refl _) g1.eo (fun _ _ h => h) (RG.elGoal trivial), scope_within (by simp [slotVars]), by simp, c, xi, rfl, rfl⟩
    | var v sp' =>
      refine Run.bind (Run.varOf hw v) fun w1 x h1 le1 nx => Run.pure h1 _ ?_
      have g1 := gi.le hw h1 le1
      have hv : List.lookup v (addCertain fe [v]) = some tt := by
        rw [lookup_addCertain]
        cases l : List.lookup v fe with
        | none => simp
        | some f => rw [hc v (by simp [nodeVars]) f l]; rfl
      have rx : RT w1 (addCertain fe [v]) (.var x) := RT.named h1 nx hv
      have eg : guards fe [v] = [] := guards_nil fun u hu => hc u (by simp at hu; simp [nodeVars, hu])
      have nm : ∀ u ∈ [v], ∃ x, Named w1 u x := by simp; exact ⟨x, nx⟩
      rw [eg, List.append_nil]
      refine ⟨rfl, g1.add h1 (Ext.addCertain _ _) (FeOk.addCertain _ g1.eo nm) (fun _ _ h => flag_addCertain h)
        (RG.cons (RG.elGoal rx) (RG.ofGoal rx _)), scope_within fun y hy => ?_, nm, x, nx, rfl, rfl⟩
      simp [slotVars] at hy; subst hy; exact rx
  obtain ⟨hd, slot, ex⟩ := q
  obtain ⟨ee, gO, oO, nx, gh⟩ := hq
  dsimp only at ee gO oO nx gh ⊢
  subst ee
  refine Run.bind (ih.alone h1 hn ho).exact fun w2 q h2 le2 ⟨t, x2⟩ => ?_
  obtain ⟨inner, feI⟩ := q
  dsimp only
  have g2 := gO.le h1 h2 le2
  have o2 := oO.le h1 h2 le2
  have cO : Clear (addCertain fe (nodeVars nd)) (nodeVars nd ++ inScope (patG g)) := clear_addCertain hc
  have sI : ∀ v, feI.has v = true → v ∈ inScope (patG g) := fun v hv => by
    rw [patG_scope']; exact (t.new v hv).resolve_left (by simp [FEnv.has])
  have cI : ∀ v ∈ (patG g).certain, List.lookup v feI = some tt := fun v hv => t.cert v (by rwa [patG_cert] at hv)
  have eO0 : Ext fe (addCertain fe (nodeVars nd)) := Ext.addCertain _ _
  have exT : ∀ v ∈ nodeVars nd, List.lookup v (addCertain fe (nodeVars nd)) = some tt := fun v hv => by
    rw [lookup_addCertain, if_pos hv]
    cases l : List.lookup v fe with
    | none => rfl
    | some f => rw [hc v (List.mem_append_left _ hv) f l]; rfl
  have eg : guards fe (((feI.filter fun p => (addCertain fe (nodeVars nd)).has p.1).filter (·.2 == tt)).map (·.1)) = [] := by
    refine guards_nil fun v hv => hc v (List.mem_append_right _ (sI v ?_))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact has_of_mem (List.mem_map.mpr ⟨p, (List.mem_filter.mp (List.mem_filter.mp hp).1).1, rfl⟩)
  rw [eg, List.append_nil]
  generalize hO : addCertain fe (nodeVars nd) = feO at *
  split
  · rename_i he
    refine Run.pure h2 _ ?_
    have he' : ∀ v f, feO.has v = true → List.lookup v feI = some f → f = tt := fun v f h l => by
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at he
      have := he (v, f) (List.mem_filter.mpr ⟨lookup_mem _ _ _ l, h⟩)
      rw [l] at this; simpa using this
    have lF : ∀ v, List.lookup v (addCertain (fe ++ feI.filter fun p => !feO.has p.1) (nodeVars nd)) =
        ((List.lookup v fe).or (if (!feO.has v) = true then List.lookup v feI else none)).or (if v ∈ nodeVars nd then some tt else none) := by
      intro v; rw [lookup_addCertain, lookup_append', lookup_filterKey (fun u => !feO.has u)]
    have lO : ∀ v, List.lookup v feO = (List.lookup v fe).or (if v ∈ nodeVars nd then some tt else none) := fun v => by
      rw [← hO, lookup_addCertain]
    have xO : Ext feO (addCertain (fe ++ feI.filter fun p => !feO.has p.1) (nodeVars nd)) := by
      intro v f l
      have hh : feO.has v = true := has_iff.mpr ⟨f, l⟩
      rw [lF, hh, ← l, lO]; simp
    have xI : Ext feI (addCertain (fe ++ feI.filter fun p => !feO.has p.1) (nodeVars nd)) := by
      intro v f l
      cases hh : feO.has v with
      | true =>
        obtain ⟨f', l'⟩ := has_iff.mp hh
        have := cO v (List.mem_append_right _ (sI v (has_iff.mpr ⟨_, l⟩))) f' l'
        rw [he' v f hh l, xO v f' l', this]
      | false =>
        have l0 : List.lookup v fe = none := by
          cases e : List.lookup v fe with
          | none => rfl
          | some f' => have := has_iff.mpr ⟨_, eO0 v f' e⟩; rw [hh] at this; cases this
        rw [lF, l0, hh, l]; rfl
    have sF : ∀ v f, List.lookup v (addCertain (fe ++ feI.filter fun p => !feO.has p.1) (nodeVars nd)) = some f →
        List.lookup v feO = some f ∨ (List.lookup v fe = none ∧ List.lookup v feI = some f) := by
      intro v f l
      cases hh : feO.has v with
      | true => obtain ⟨f', l'⟩ := has_iff.mp hh; rw [xO v f' l'] at l; cases l; exact Or.inl l'
      | false =>
        have h0 := has_false.mp hh
        rw [lO] at h0
        obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp h0
        rw [lF, h1, h2, hh] at l
        exact Or.inr ⟨h1, by simpa using l⟩
    have eo : FeOk w2 (addCertain (fe ++ feI.filter fun p => !feO.has p.1) (nodeVars nd)) := by
      refine FeOk.addCertain _ (FeOk.append (gi.eo.le hw h2 (le1.trans le2)) (t.gr.eo.sub List.filter_sublist) fun p hp => ?_)
        fun v hv => by obtain ⟨x, n⟩ := nx v hv; exact ⟨x, n.le le2⟩
      have := (List.mem_filter.mp hp).2
      cases e : fe.has p.1 with
      | false => rfl
      | true => have := eO0.has e; simp_all
    refine ⟨?_, w1, w2, hd, slot, inner, feI, ⟨h1, h2⟩, ⟨le1, le2, W.Le.refl _⟩, gh, gO, x2, t, Or.inl ⟨rfl, rfl, he', xO, xI, fun v f l => ?_⟩⟩
    rotate_left
    · cases hh : feO.has v with
      | true => obtain ⟨f', l'⟩ := has_iff.mp hh; rw [xO v f' l'] at l; cases l; exact Or.inl l'
      | false =>
        refine (sF v f l).imp id fun h => ⟨rfl, h.2⟩
    refine ⟨GI.join (wrap := fun gs => [.within slot (orderGoals gs)]) (inner := inner) h2 g2 t.gr o2 xO xI eo fun v b l => ?_, eO0.trans xO, fun v hv => ?_, fun v hv => ?_, fun v b l l0 => ?_⟩
    · rcases sF v _ l with l' | ⟨_, l'⟩
      · refine Or.inl ⟨l', ?_⟩
        cases e : feI.has v with
        | false => rfl
        | true => have := cO v (List.mem_append_right _ (sI v e)) _ l'; simp [tt] at this
      · exact Or.inr l'
    · rcases List.mem_append.mp hv with hv | hv
      · exact xO v _ (exT v hv)
      · exact xI v _ (cI v hv)
    · obtain ⟨f, l⟩ := has_iff.mp hv
      rcases sF v f l with l' | ⟨_, l'⟩
      · rw [lO] at l'
        cases e : List.lookup v fe with
        | some f' => exact Or.inl (has_iff.mpr ⟨_, e⟩)
        | none =>
          rw [e] at l'
          simp only [Option.none_or] at l'
          split at l'
          · exact Or.inr (List.mem_append_left _ ‹_›)
          · cases l'
      · exact Or.inr (List.mem_append_right _ (sI v (has_iff.mpr ⟨_, l'⟩)))
    · rcases sF v _ l with l' | ⟨_, l'⟩
      · rw [← hO] at l'; rw [flag_addCertain l'] at l0; cases l0
      · exact Nat.le_trans le1.grows.next ((t.lo v b l').resolve_left (by simp))
  · rename_i hne
    have hm : ∃ v f, feO.has v = true ∧ List.lookup v feI = some f ∧ f ≠ tt := by
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hne
      simp only [Classical.not_forall] at hne
      obtain ⟨⟨v, f⟩, hp, h⟩ := hne
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      obtain ⟨f', l⟩ := has_iff.mp (has_of_mem (fe := feI) (v := v) (List.mem_map.mpr ⟨_, h1, rfl⟩))
      exact ⟨v, f', h2, l, by simpa [l] using h⟩
    refine (unionCore_shape (w0 := w) (cert := (patG g).certain) (scope := nodeVars nd ++ inScope (patG g)) h2 (le1.trans le2).grows.next g2
      (rs := [(inner, feI)]) (by simp; exact t.gr) o2 (by simp) (by simpa using fun v hv => Or.inr (sI v hv)) cO (by simpa using cI)).post
      fun w3 q _ le3 ⟨u, us⟩ => ⟨?_, w1, w2, hd, slot, inner, feI, ⟨h1, h2⟩, ⟨le1, le2, le3⟩, gh, gO, x2, t, Or.inr ⟨hm, us⟩⟩
    refine ⟨u.gi, eO0.trans u.ext, fun v hv => ?_, fun v hv => ?_, fun v b l l0 => ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact u.ext v _ (exT v hv)
      · exact u.cert v hv
    · rcases u.new v hv with h | h
      · obtain ⟨f, l⟩ := has_iff.mp h
        rw [← hO, lookup_addCertain] at l
        cases e : List.lookup v fe with
        | some f' => exact Or.inl (has_iff.mpr ⟨_, e⟩)
        | none =>
          rw [e] at l
          simp only [Option.none_or] at l
          split at l
          · exact Or.inr (List.mem_append_left _ ‹_›)
          · cases l
      · exact Or.inr h
    · refine u.fl v b l ?_
      cases e : List.lookup v feO with
      | none => rfl
      | some f =>
        have h := u.ext v f e; rw [l] at h; cases h
        rw [← hO] at e; rw [flag_addCertain e] at l0; cases l0

theorem elt_graph {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {nd : Node} {g : List Elt} {sp : Span} {mu : List String}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hc : Clear fe (scopeE (.graph nd g sp))) :
    Run env w (trElt (n + 1) fe acc (.graph nd g sp)) fun w1 r =>
      EP w w1 [] fe (certE (.graph nd g sp)) (scopeE (.graph nd g sp)) r :=
  (elt_graph_shape ih hw hn ho gi hc).post fun _ _ _ _ h => h.1

end Metastrudel.Frontend.Sparql
