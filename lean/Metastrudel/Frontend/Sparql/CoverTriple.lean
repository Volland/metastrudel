import Metastrudel.Frontend.Sparql.CoverEnv

/-!
# Coverage of a triple

Task 3.3, stage 5c (add-query-frontends). The goals of a triple bind the value variable of each
variable the triple mentions, whatever the verb, so `addCertain` may mark them certain.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal)

theorem guards_ok {s : TS} {fe : FEnv} {V : List Nat} (h : EnvOk s fe V) (vs : List String) :
    Each V (guards fe vs) := by
  intro g hg
  simp only [guards, List.mem_filterMap] at hg
  obtain ⟨v, _, hg⟩ := hg
  split at hg
  · rename_i f hf
    split at hg
    · cases hg
    · obtain ⟨h1, h2, _⟩ := h _ (lookup_mem _ _ _ hf)
      simp only [Option.some.injEq] at hg; subst hg
      exact Cover.cmp _ (by decide) f tt h1 trivial (by simpa [tt, termVars] using h2)
  · cases hg

theorem EnvOk.mono {s : TS} {fe : FEnv} {V W : List Nat} (h : EnvOk s fe V) (hs : V ⊆ W) : EnvOk s fe W :=
  fun p hp => by
    obtain ⟨h1, h2, x, h3, h4⟩ := h p hp
    exact ⟨h1, fun v hv => hs (h2 hv), x, h3, hs h4⟩

theorem EnvOk.grows {s t : TS} {fe : FEnv} {V : List Nat} (h : EnvOk s fe V) (hg : Grows s t) : EnvOk t fe V :=
  fun p hp => by
    obtain ⟨h1, h2, x, h3, h4⟩ := h p hp
    exact ⟨h1, h2, x, lookup_of_prefix _ hg.vars h3, h4⟩

/-- The value variable of `v` is known and in `V`. -/
def Bound (s : TS) (V : List Nat) (v : String) : Prop := ∃ x, List.lookup v s.vars = some x ∧ x ∈ V

theorem Bound.grows {s t : TS} {V : List Nat} {v : String} (h : Bound s V v) (hg : Grows s t) : Bound t V v := by
  obtain ⟨x, h1, h2⟩ := h; exact ⟨x, lookup_of_prefix _ hg.vars h1, h2⟩

theorem addCertain_ok {s : TS} {V : List Nat} : ∀ (vs : List String) {fe : FEnv}, EnvOk s fe V →
    (∀ v ∈ vs, Bound s V v) → EnvOk s (addCertain fe vs) V
  | [], fe, h, _ => h
  | v :: vs, fe, h, hv => by
    have : EnvOk s (if fe.has v then fe else fe ++ [(v, tt)]) V := by
      split
      · exact h
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h p hp
        · simp at hp; subst hp
          exact ⟨trivial, by simp [tt, termVars], hv v (by simp)⟩
    exact addCertain_ok vs this fun w hw => hv w (List.mem_cons_of_mem _ hw)

/-! ## Goals for terms -/

theorem elGoal_cover (P : List Nat) (x : QTerm) (hx : isVal x = false) :
    Cover P [elGoal x] ∧ termVars x ⊆ goalsBinds [elGoal x] := by
  have e : goalBinds (elGoal x) = termVars x := by
    simp [elGoal, hx, goalBinds, slotsVars, slotOf_vars]
  have r : goalRank (elGoal x) = 0 := by simp [elGoal, hx, goalRank]
  refine ⟨Cover.pos1 r fun B _ => ⟨_, GOk_elGoal B x hx, fun v hv => by simp [hv], ?_⟩, ?_⟩
  · rw [e]; intro v hv; simp [hv]
  · simp [goalsBinds, e]

theorem failWith_cover (P : List Nat) : ∀ ts : List QTerm,
    Cover P (failWith ts) ∧ tvars ts ⊆ goalsBinds (failWith ts) := by
  intro ts
  have key : ∀ ts : List QTerm, Each P (ts.flatMap fun | .var i => [elGoal (.var i)] | _ => []) ∧
      tvars ts ⊆ goalsBinds (ts.flatMap fun | .var i => [elGoal (.var i)] | _ => []) := by
    intro ts
    induction ts with
    | nil => exact ⟨Each.nil P, by simp [tvars]⟩
    | cons t ts ih =>
      have one : Each P (match t with | .var i => [elGoal (.var i)] | _ => []) ∧
          termVars t ⊆ goalsBinds (match t with | .var i => [elGoal (.var i)] | _ => []) := by
        cases t with
        | var i => exact ⟨Each.one (elGoal_cover P (.var i) rfl).1, (elGoal_cover P (.var i) rfl).2⟩
        | _ => exact ⟨Each.nil P, by simp [termVars]⟩
      rw [List.flatMap_cons]
      refine ⟨one.1.append ih.1, fun v hv => ?_⟩
      rw [goalsBinds_append]
      simp only [tvars, List.flatMap_cons, List.mem_append] at hv ⊢
      exact hv.imp (fun h => one.2 h) (fun h => ih.2 h)
  refine ⟨((Each.one (Cover.failG P)).append (key ts).1).cover, fun v hv => ?_⟩
  have e : failWith ts = [failG] ++ (ts.flatMap fun | .var i => [elGoal (.var i)] | _ => []) := rfl
  rw [e, goalsBinds_append]
  exact List.mem_append_right _ ((key ts).2 hv)

theorem failWith_each (P : List Nat) (ts : List QTerm) : Each P (failWith ts) := by
  intro g hg
  simp only [failWith, List.mem_cons, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨t, _, hg⟩
  · exact Cover.failG P
  · cases t with
    | var i => simp at hg; subst hg; exact (elGoal_cover P (.var i) rfl).1
    | _ => simp at hg

theorem ofGoal_cover (P : List Nat) (x : QTerm) (c : Id) (hx : NoFn x) (hP : termVars x ⊆ P) :
    Cover P [ofGoal x c] ∧ termVars x ⊆ goalsBinds [ofGoal x c] := by
  have hp : isCmpPred Eval.Builtin.of = false := by decide
  have e : goalBinds (ofGoal x c) = tvars [.const Eval.Builtin.here, x, .const c] := by
    simp [ofGoal, goalBinds, hp, tvars]
  refine ⟨Cover.pos1 (by simp [ofGoal, goalRank, hp]) fun B hB =>
    ⟨_, GOk_ofGoal B x c hx (fun v hv => hB (hP hv)), fun v hv => by simp [hv], fun v hv => ?_⟩, fun v hv => ?_⟩
  · rw [e] at hv; exact List.mem_append_right _ hv
  · simp [goalsBinds, e, tvars, hv]

theorem varPred_cover (P : List Nat) (p s o : QTerm) (hs : isVal s = false) :
    Cover P [varPredGoal p s o] ∧ tvars [p, s, o] ⊆ goalsBinds [varPredGoal p s o] := by
  have e : goalBinds (varPredGoal p s o) = tvars [p, s, o] := by
    simp [varPredGoal, hs, goalBinds, slotsVars, slotOf_vars, tvars]
  refine ⟨Cover.pos1 (by simp [varPredGoal, hs, goalRank]) fun B _ => ?_, by simp [goalsBinds, e]⟩
  refine ⟨B ++ tvars [p, s, o], ?_, fun v hv => by simp [hv], fun v hv => by rw [e] at hv; simp [hv]⟩
  have := GOk_match' B ⟨none, none, some (slotOf p), some (slotOf s), some (slotOf o), false, some .link⟩
  simpa [varPredGoal, hs, slotsVars, slotOf_vars, tvars] using this

/-! ## A triple with a state-dependent postcondition -/

/-- From a state with fine definitions satisfying `P`, `m` ends in one satisfying `Q`. -/
def HoareS {α : Type} (P : TS → Prop) (m : TM α) (Q : TS → α → Prop) : Prop :=
  ∀ env s, DefsOk s → P s → DefsOk ((m.run env).run s).2 ∧ Q ((m.run env).run s).2 ((m.run env).run s).1

theorem HoareS.pure {α : Type} {P : TS → Prop} (a : α) {Q : TS → α → Prop} (h : ∀ s, P s → Q s a) :
    HoareS P (pure a : TM α) Q := fun _ s hs hp => ⟨hs, h s hp⟩

theorem HoareS.bind {α β : Type} {P : TS → Prop} {m : TM α} {f : α → TM β} {Q : TS → α → Prop}
    {R : TS → β → Prop} (hm : HoareS P m Q) (hf : ∀ a, HoareS (fun s => Q s a) (f a) R) :
    HoareS P (m >>= f) R := fun env s hs hp => by
  rw [run_bind]
  obtain ⟨h1, h2⟩ := hm env s hs hp
  exact hf _ env _ h1 h2

/-- What stays true as the state grows can be carried past `m`. -/
theorem HoareS.frame {α : Type} {P F : TS → Prop} {m : TM α} {Q : TS → α → Prop} (hm : HoareS P m Q)
    (hg : Preserves m) (hF : ∀ s t, Grows s t → F s → F t) :
    HoareS (fun s => P s ∧ F s) m (fun s a => Q s a ∧ F s) := fun env s hs hp => by
  obtain ⟨h1, h2⟩ := hm env s hs hp.1
  exact ⟨h1, h2, hF _ _ (hg env s) hp.2⟩

theorem HoareS.pre {α : Type} {P P' : TS → Prop} {m : TM α} {Q : TS → α → Prop} (hm : HoareS P m Q)
    (h : ∀ s, P' s → P s) : HoareS P' m Q := fun env s hs hp => hm env s hs (h s hp)

theorem HoareS.post {α : Type} {P : TS → Prop} {m : TM α} {Q Q' : TS → α → Prop} (hm : HoareS P m Q)
    (h : ∀ s a, Q s a → Q' s a) : HoareS P m Q' := fun env s hs hp => by
  obtain ⟨h1, h2⟩ := hm env s hs hp; exact ⟨h1, h _ _ h2⟩

theorem HoareS.of {α : Type} {m : TM α} {Q : α → Prop} (hm : Hoare m Q) :
    HoareS (fun _ => True) m (fun _ => Q) := fun env s hs _ => hm env s hs

theorem HoareS.varOf (v : String) :
    HoareS (fun _ => True) (varOf v) (fun s x => List.lookup v s.vars = some x) := fun env s hs _ => by
  refine ⟨?_, (varOf_run v env s).1⟩
  have : (((Sparql.varOf v).run env).run s).2.defs = s.defs := by
    unfold Sparql.varOf
    simp only [run_bind, run_get]
    cases h : List.lookup v s.vars <;> rfl
  intro d hd; rw [this] at hd; exact hs d hd

/-- `t` is the term of the node `n`: it lowers, and carries the variable of `n`. -/
def TermOf (n : Node) (s : TS) (t : QTerm) : Prop :=
  NoFn t ∧ ∀ v ∈ nodeVars n, Bound s (termVars t) v

theorem TermOf.grows {n : Node} {t : QTerm} : ∀ s s', Grows s s' → TermOf n s t → TermOf n s' t :=
  fun _ _ hg h => ⟨h.1, fun v hv => (h.2 v hv).grows hg⟩

theorem HoareS.nodeTerm : ∀ n : Node, HoareS (fun _ => True) (nodeTerm n) (TermOf n)
  | .var v _ => by
    unfold Sparql.nodeTerm
    refine HoareS.bind (HoareS.varOf v) fun x => HoareS.pure _ fun s h => ⟨trivial, fun w hw => ?_⟩
    simp [nodeVars] at hw; subst hw
    exact ⟨x, h, by simp [termVars]⟩
  | .iri i _ => by
    unfold Sparql.nodeTerm
    exact HoareS.bind (HoareS.of (Hoare.iriId i)) fun x => HoareS.pure _ fun s _ => ⟨trivial, by simp [nodeVars]⟩
  | .lit l _ => by unfold Sparql.nodeTerm; exact HoareS.pure _ fun s _ => ⟨trivial, by simp [nodeVars]⟩

/-- The goals of a group so far, and its environment, are fine after `pre`. -/
structure GroupOk (pre : List Goal) (s : TS) (r : List Goal × FEnv) : Prop where
  cover : Cover (goalsBinds pre) r.1
  env : EnvOk s r.2 (goalsBinds pre ++ goalsBinds r.1)

theorem GroupOk.grows {pre : List Goal} {r : List Goal × FEnv} : ∀ s s', Grows s s' → GroupOk pre s r → GroupOk pre s' r :=
  fun _ _ hg h => ⟨h.cover, h.env.grows hg⟩

/-- Extending a group by goals that are fine anywhere and bind `vs`. -/
theorem GroupOk.extend {pre acc gs : List Goal} {fe : FEnv} {s : TS} (h : GroupOk pre s (acc, fe)) (vs : List String)
    (hg : Cover [] gs) (hv : ∀ v ∈ vs, Bound s (goalsBinds gs) v) :
    GroupOk pre s (acc ++ guards fe vs ++ gs, addCertain fe vs) := by
  have hc : Cover (goalsBinds pre) (acc ++ guards fe vs) := h.cover.append (guards_ok h.env vs).cover
  refine ⟨hc.append (hg.mono (by simp)), addCertain_ok vs (h.env.mono ?_) fun v hm => ?_⟩
  · intro v hv; simp only [goalsBinds_append, List.mem_append] at hv ⊢
    exact hv.imp id fun h => Or.inl (Or.inl h)
  · obtain ⟨x, h1, h2⟩ := hv v hm
    exact ⟨x, h1, List.mem_append_right _ (by rw [goalsBinds_append]; exact List.mem_append_right _ h2)⟩

/-! ## Paths and the triple case -/

/-- Goals fine anywhere that bind the variables of `ts`. -/
def Binds (ts : List QTerm) (gs : List Goal) : Prop := Each [] gs ∧ tvars ts ⊆ goalsBinds gs

theorem Binds.clause {ts : List QTerm} {gs : List Goal} (h : Binds ts gs) (ht : ∀ t ∈ ts, NoFn t) :
    ClauseOk (ts, gs) := by
  obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok ts ht
  obtain ⟨B', h3, _, h5⟩ := h.1.seq [] (by simp)
  exact ⟨as, B', h1, h3, fun v hv => h5 (h.2 (h2 ▸ hv))⟩

theorem trPath_binds : ∀ (p : Path) (a b : QTerm), NoFn a → NoFn b → Hoare (trPath p a b) (Binds [a, b])
  | .iri i _, a, b, ha, hb => by
    unfold Sparql.trPath
    refine Hoare.bind (Hoare.iriId i) fun x _ => Hoare.pure _ ?_
    cases hv : isVal a with
    | true =>
      simp only [ite_true]
      have hta := termVars_of_val a hv
      cases b with
      | var i =>
        refine ⟨(Each.one (Cover.failG [])).append (Each.one (elGoal_cover [] (.var i) rfl).1), fun v hm => ?_⟩
        have e : Sparql.failG :: [elGoal (.var i)] = [Sparql.failG] ++ [elGoal (.var i)] := rfl
        rw [e, goalsBinds_append]
        refine List.mem_append_right _ ((elGoal_cover [] (.var i) rfl).2 ?_)
        simpa [tvars, hta] using hm
      | const c => exact ⟨Each.one (Cover.failG []), fun v hm => by
          have hm : v ∈ termVars a ++ [] := hm
          rw [hta] at hm; cases hm⟩
      | val c => exact ⟨Each.one (Cover.failG []), fun v hm => by
          have hm : v ∈ termVars a ++ [] := hm
          rw [hta] at hm; cases hm⟩
      | app _ _ => exact absurd hb (by simp [NoFn])
      | lam _ _ => exact absurd hb (by simp [NoFn])
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have e : goalBinds (linkGoal x a b) = termVars a ++ termVars b := by
        have c : slotVars (.const x) = [] := rfl
        simp [linkGoal, hv, goalBinds, slotsVars, slotOf_vars, c]
      refine ⟨Each.one (Cover.pos1 (by simp [linkGoal, hv, goalRank]) fun B _ =>
        ⟨_, GOk_linkGoal B x a b hv, fun v hv => by simp [hv], by rw [e]; intro v hv; exact List.mem_append_right _ hv⟩), ?_⟩
      simp [tvars, goalsBinds, e]
  | .inv p, a, b, ha, hb => by
    unfold Sparql.trPath
    exact (trPath_binds p b a hb ha).weaken fun _ h =>
      ⟨h.1, fun v hv => h.2 (by simp only [tvars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hv ⊢; exact hv.symm)⟩
  | .seq p q, a, b, ha, hb => by
    unfold Sparql.trPath
    refine Hoare.bind Hoare.fresh fun z _ => ?_
    refine Hoare.bind (trPath_binds p a (.var z) ha trivial) fun g1 h1 => ?_
    refine Hoare.bind (trPath_binds q (.var z) b trivial hb) fun g2 h2 => ?_
    refine Hoare.pure _ ⟨h1.1.append h2.1, fun v hv => ?_⟩
    rw [goalsBinds_append]
    simp only [tvars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl (h1.2 (by simp [tvars, hv]))
    · exact Or.inr (h2.2 (by simp [tvars, hv]))
  | .alt p q, a, b, ha, hb => by
    unfold Sparql.trPath
    refine Hoare.bind Hoare.fresh fun x _ => ?_
    refine Hoare.bind Hoare.fresh fun y _ => ?_
    refine Hoare.bind (trPath_binds p (.var x) (.var y) trivial trivial) fun g1 h1 => ?_
    refine Hoare.bind (trPath_binds q (.var x) (.var y) trivial trivial) fun g2 h2 => ?_
    have nf : ∀ t ∈ [(.var x : QTerm), .var y], NoFn t := by
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> trivial
    refine Hoare.bind (Hoare.newDef _ _ ?_) fun j _ => Hoare.pure _ ⟨Each.one (Cover.callDef [] j [a, b] ?_), ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h1.clause nf
      · exact h2.clause nf
    · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
    · rw [binds_callDef]; exact fun _ h => h

theorem Bound.sub {s : TS} {V W : List Nat} {v : String} (h : Bound s V v) (hs : V ⊆ W) : Bound s W v := by
  obtain ⟨x, h1, h2⟩ := h; exact ⟨x, h1, hs h2⟩

theorem trElt_triple (n : Nat) (fe : FEnv) (acc : List Goal) (sn : Node) (p : Verb) (o : Node) :
    HoareS (fun s => GroupOk [] s (acc, fe)) (trElt (n + 1) fe acc (.triple sn p o)) (GroupOk []) := by
  have start : HoareS (fun s => GroupOk [] s (acc, fe)) (nodeTerm sn)
      (fun s st => TermOf sn s st ∧ GroupOk [] s (acc, fe)) :=
    ((HoareS.nodeTerm sn).frame (pres_nodeTerm sn) GroupOk.grows).pre fun s h => ⟨trivial, h⟩
  have next : ∀ st, HoareS (fun s => TermOf sn s st ∧ GroupOk [] s (acc, fe)) (nodeTerm o)
      (fun s ot => TermOf o s ot ∧ TermOf sn s st ∧ GroupOk [] s (acc, fe)) := fun st =>
    ((HoareS.nodeTerm o).frame (F := fun s => TermOf sn s st ∧ GroupOk [] s (acc, fe)) (pres_nodeTerm o)
      fun s t hg h => ⟨TermOf.grows s t hg h.1, GroupOk.grows s t hg h.2⟩).pre fun s h => ⟨trivial, h⟩
  have fin : ∀ (st ot : QTerm) (gs : List Goal) (s : TS), TermOf o s ot → TermOf sn s st →
      GroupOk [] s (acc, fe) → Binds [st, ot] gs → (∀ v ∈ verbVars p, Bound s (goalsBinds gs) v) →
      GroupOk [] s (acc ++ guards fe (nodeVars sn ++ verbVars p ++ nodeVars o) ++ gs,
        addCertain fe (nodeVars sn ++ verbVars p ++ nodeVars o)) := by
    intro st ot gs s h1 h2 h3 h4 h5
    refine h3.extend _ h4.1.cover fun v hv => ?_
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact (h2.2 v hv).sub fun w hw => h4.2 (by simp [tvars, hw])
    · exact h5 v hv
    · exact (h1.2 v hv).sub fun w hw => h4.2 (by simp [tvars, hw])
  simp only [trElt]
  refine HoareS.bind start fun st => HoareS.bind (next st) fun ot => ?_
  have frame : ∀ s t, Grows s t → (TermOf o s ot ∧ TermOf sn s st ∧ GroupOk [] s (acc, fe)) →
      (TermOf o t ot ∧ TermOf sn t st ∧ GroupOk [] t (acc, fe)) := fun s t hg h =>
    ⟨TermOf.grows s t hg h.1, TermOf.grows s t hg h.2.1, GroupOk.grows s t hg h.2.2⟩
  have fail : ∀ ts, Binds ts (failWith ts) := fun ts => ⟨failWith_each [] ts, (failWith_cover [] ts).2⟩
  cases p with
  | a sp =>
    have bad : HoareS (fun s => TermOf o s ot ∧ TermOf sn s st ∧ GroupOk [] s (acc, fe))
        (pure (acc ++ guards fe (nodeVars sn ++ verbVars (.a sp) ++ nodeVars o) ++ failWith [st, ot],
          addCertain fe (nodeVars sn ++ verbVars (.a sp) ++ nodeVars o)) : TM _) (GroupOk []) :=
      HoareS.pure _ fun s h => fin st ot _ s h.1 h.2.1 h.2.2 (fail _) (by simp [verbVars])
    cases o with
    | iri c sp' =>
      dsimp only
      refine HoareS.bind (((HoareS.of (Hoare.iriId c)).frame (pres_iriId c) frame).pre fun s h => ⟨trivial, h⟩)
        fun x => HoareS.bind (Q := fun s gs => (Cover [] gs ∧ tvars [st] ⊆ goalsBinds gs) ∧
          TermOf (.iri c sp') s ot ∧ TermOf sn s st ∧ GroupOk [] s (acc, fe)) ?_ fun gs => HoareS.pure _ fun s h => ?_
      · refine HoareS.pure _ fun s h => ⟨?_, h.2⟩
        have hn := h.2.2.1.1
        have h2 := ofGoal_cover (termVars st) st x hn fun _ h => h
        have e : [elGoal st, ofGoal st x] = [elGoal st] ++ [ofGoal st x] := rfl
        refine ⟨?_, fun v hv => ?_⟩
        · rw [e]
          cases hs : isVal st with
          | true =>
            have e0 : termVars st = [] := by cases st <;> simp_all [isVal, termVars]
            exact Cover.append (by simpa [elGoal, hs] using Cover.failG []) (h2.1.mono (by simp [e0]))
          | false =>
            obtain ⟨c1, c2⟩ := elGoal_cover [] st hs
            exact c1.append (h2.1.mono fun v hv => List.mem_append_right _ (c2 hv))
        · rw [e, goalsBinds_append]
          exact List.mem_append_right _ (h2.2 (by simpa [tvars] using hv))
      · refine h.2.2.2.extend _ h.1.1 fun v hv => ?_
        simp only [verbVars, nodeVars, List.append_nil] at hv
        exact (h.2.2.1.2 v hv).sub fun w hw => h.1.2 (by simpa [tvars] using hw)
    | var c sp' => exact bad
    | lit c sp' => exact bad
  | var v sp =>
    dsimp only
    refine HoareS.bind (((HoareS.varOf v).frame (pres_varOf v) frame).pre fun s h => ⟨trivial, h⟩)
      fun x => HoareS.bind (Q := fun s gs => (Binds [st, ot] gs ∧ Bound s (goalsBinds gs) v) ∧
      TermOf o s ot ∧ TermOf sn s st ∧ GroupOk [] s (acc, fe)) ?_ fun gs => HoareS.pure _ fun s h =>
        fin st ot gs s h.2.1 h.2.2.1 h.2.2.2 h.1.1 (by intro w hw; simp [verbVars] at hw; subst hw; exact h.1.2)
    refine HoareS.pure _ fun s h => ⟨?_, h.2⟩
    split
    · rename_i hs
      have hst := termVars_of_val st hs
      have f := fail [.var x, ot]
      refine ⟨⟨f.1, fun w hw => f.2 ?_⟩, x, h.1, f.2 (by simp [tvars, termVars])⟩
      simp only [tvars, List.flatMap_cons, List.flatMap_nil, List.append_nil, hst, List.nil_append] at hw ⊢
      exact List.mem_append_right _ hw
    · rename_i hs
      have c := varPred_cover [] (.var x) st ot (by simpa using hs)
      refine ⟨⟨Each.one c.1, fun w hw => c.2 ?_⟩, x, h.1, c.2 (by simp [tvars, termVars])⟩
      rw [show tvars [.var x, st, ot] = termVars (.var x) ++ tvars [st, ot] from rfl]
      exact List.mem_append_right _ hw
  | path pa =>
    dsimp only
    intro env s hs h
    exact (HoareS.bind (((HoareS.of (trPath_binds pa st ot h.2.1.1 h.1.1)).frame (pres_trPath pa st ot) frame).pre
      fun s h => ⟨trivial, h⟩) fun gs => HoareS.pure _ fun s h =>
        fin st ot gs s h.2.1 h.2.2.1 h.2.2.2 h.1 (by simp [verbVars])) env s hs h

end Metastrudel.Frontend.Sparql
