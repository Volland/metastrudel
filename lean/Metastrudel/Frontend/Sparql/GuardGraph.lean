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

theorem lookup_filterKey (q : String → Bool) (v : String) : ∀ fe : FEnv,
    List.lookup v (fe.filter fun p => q p.1) = if q v = true then List.lookup v fe else none
  | [] => by simp [List.lookup]
  | (u, f) :: fe => by
    have ih := lookup_filterKey q v fe
    rw [List.filter_cons]
    by_cases e : v = u
    · subst e
      split
      · simp [List.lookup, *]
      · rename_i h; dsimp only at h; rw [ih]; simp [h]
    · split
      · simp only [List.lookup, beq_false_of_ne e]; exact ih
      · simp only [List.lookup, beq_false_of_ne e]; exact ih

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

/-- A group joined with another one, evaluated alone and put in a scope. -/
theorem GI.join {w : W} (hw : w.Ok) {pre hd inner : List Goal} {feO feI F : FEnv} {wrap : List Goal → List Goal}
    (g : GI w pre hd feO) (r : GR w [] inner feI) (o : ScopeOk w feO wrap) (eO : Ext feO F) (eI : Ext feI F) (eo : FeOk w F)
    (hs : ∀ v b, List.lookup v F = some (.var b) →
      (List.lookup v feO = some (.var b) ∧ feI.has v = false) ∨ List.lookup v feI = some (.var b)) :
    GI w pre (hd ++ wrap inner) F := by
  have le := W.Le.refl w
  have vW : Vs w F (wrap inner) := fun x hx => by
    obtain ⟨g', hg, hx⟩ := mem_gvars.mp hx
    rcases (o inner).2 g' hg with hg | ⟨s, rfl, k⟩
    · exact (r.vs x (mem_gvars.mpr ⟨g', hg, hx⟩)).ext eI
    · exact (k x hx).2.ext eO
  have inW : ∀ y ∈ flatPos inner, y ∈ flatPos (hd ++ wrap inner) := fun y hy => sub_right _ _ y ((o inner).1 y hy)
  refine ⟨eo, (g.on.up hw hw le eO g.vs (sub_left _ _)).append (o.on hw eO (r.nilOn.up hw hw le eI r.vs inW)),
    g.onp.up hw hw le eO g.vsp fun _ h => h, Vs.append (fun x hx => (g.vs x hx).ext eO) vW, fun x hx => (g.vsp x hx).ext eO,
    fun v b x l n => ?_⟩
  rcases hs v b l with ⟨l', hn⟩ | l'
  · obtain ⟨c1, c2⟩ := g.cov v b x l' n
    refine ⟨fun m => ?_, c2.imp (·.mono (fun _ _ h => h) (sub_left _ _)) id⟩
    rw [gvars_append] at m
    rcases List.mem_append.mp m with m | m
    · exact (c1 m).mono (fun _ _ h => h) (sub_left _ _)
    · obtain ⟨g', hg, hx⟩ := mem_gvars.mp m
      rcases (o inner).2 g' hg with hg | ⟨s, rfl, k⟩
      · have := (r.vs x (mem_gvars.mpr ⟨g', hg, hx⟩)).2 v n
        rw [hn] at this; cases this
      · have := (k x hx).1; rw [kap_opt hw n l'] at this; cases this
  · have c : Carries w.sig (hd ++ wrap inner) b x := (r.cov v b x l' n).mono (fun _ _ h => h) (by simpa using inW)
    exact ⟨fun _ => c, Or.inl c⟩

theorem elt_graph {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) (own : List String) {nd : Node} {g : List Elt} {sp : Span} {mu : List String}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) {pre acc : List Goal} {fe : FEnv} (gi : GI w pre acc fe)
    (hc : Clear fe (scopeE (.graph nd g sp))) :
    Run env w (trElt (n + 1) fe own pre acc (.graph nd g sp)) fun w1 r =>
      EP w w1 pre fe (certE (.graph nd g sp)) (scopeE (.graph nd g sp)) r := by
  have ec : certE (.graph nd g sp) = nodeVars nd ++ (patG g).certain := by simp [certE, patElt, Pat.certain, patG]
  have es : scopeE (.graph nd g sp) = nodeVars nd ++ inScope (patG g) := by simp [scopeE, patElt, inScope, patG]
  rw [es] at hc
  rw [ec, es]
  simp only [trElt]
  refine Run.bind (Q := fun w1 (q : List Goal × Slot × List String) => q.2.2 = nodeVars nd ∧ GI w1 pre q.1 (addCertain fe q.2.2) ∧
    ScopeOk w1 (addCertain fe q.2.2) (fun gs => [.within q.2.1 (orderGoals gs)]) ∧ ∀ v ∈ q.2.2, ∃ x, Named w1 v x) ?_
    fun w1 q h1 le1 hq => ?_
  · cases nd with
    | lit l sp' =>
      exact Run.pure hw _ ⟨rfl, gi.add hw (Ext.refl _) gi.eo (fun _ _ h => h) RG.failG, scope_within (by simp [slotVars]), by simp⟩
    | iri i sp' =>
      refine Run.bind (Run.iriId hw i) fun w1 c h1 le1 _ => Run.pure h1 _ ?_
      have g1 := gi.le hw h1 le1
      exact ⟨rfl, g1.add h1 (Ext.refl _) g1.eo (fun _ _ h => h) (RG.elGoal trivial), scope_within (by simp [slotVars]), by simp⟩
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
        (RG.cons (RG.elGoal rx) (RG.ofGoal rx _)), scope_within fun y hy => ?_, nm⟩
      simp [slotVars] at hy; subst hy; exact rx
  obtain ⟨hd, slot, ex⟩ := q
  obtain ⟨ee, gO, oO, nx⟩ := hq
  dsimp only at ee gO oO nx ⊢
  subst ee
  refine Run.bind (ih.alone h1 [] hn ho) fun w2 q h2 le2 t => ?_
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
      · exact Nat.le_trans le1.grows.next (t.lo v b l' rfl)
  · refine (unionCore_guard (w0 := w) (cert := (patG g).certain) (scope := nodeVars nd ++ inScope (patG g)) h2 (le1.trans le2).grows.next g2
      (rs := [(inner, feI)]) (by simp; exact t.gr) o2 (by simp) (by simpa using fun v hv => Or.inr (sI v hv)) cO (by simpa using cI)).post
      fun w3 q _ _ u => ⟨u.gi, eO0.trans u.ext, fun v hv => ?_, fun v hv => ?_, fun v b l l0 => ?_⟩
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

end Metastrudel.Frontend.Sparql
