import Metastrudel.Frontend.Sparql.Translate

/-!
# The translator state only grows

Task 3.3, stage 2a (add-query-frontends). A Hoare-style framework for the translator
monad `TM`: `Preserves m` says that running `m` from any state leaves the earlier
definitions, the fresh-variable counter and the filter atoms as a prefix of the
final ones, so a Call to definition `j < defs.size` stays a call to an earlier
definition. The lemmas for `pure`, `bind`, `for` loops and `mapM` let the
invariants of the later stages follow the shape of the code.
-/
namespace Metastrudel.Frontend.Sparql

/-- `t` extends `s`: earlier definitions and atoms are a prefix, the counter has not gone down. -/
structure Grows (s t : TS) : Prop where
  defs : s.defs.toList <+: t.defs.toList
  next : s.next ≤ t.next
  atoms : s.atoms.toList <+: t.atoms.toList
  vars : s.vars <+: t.vars
  /-- No source variable gets two entries. -/
  table : (s.vars.map (·.1)).Nodup → (t.vars.map (·.1)).Nodup

theorem Grows.refl (s : TS) : Grows s s := ⟨List.prefix_refl _, Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, id⟩

theorem Grows.trans {s t u : TS} (h₁ : Grows s t) (h₂ : Grows t u) : Grows s u :=
  ⟨h₁.defs.trans h₂.defs, Nat.le_trans h₁.next h₂.next, h₁.atoms.trans h₂.atoms,
    h₁.vars.trans h₂.vars, h₂.table ∘ h₁.table⟩

/-- Running `m` from any state and environment only grows the state. -/
def Preserves {α : Type} (m : TM α) : Prop :=
  ∀ env s, Grows s ((m.run env).run s).2

theorem Preserves.pure {α : Type} (a : α) : Preserves (pure a : TM α) := fun _ s => Grows.refl s

theorem Preserves.bind {α β : Type} {m : TM α} {f : α → TM β} (hm : Preserves m)
    (hf : ∀ a, Preserves (f a)) : Preserves (m >>= f) := fun env s =>
  (hm env s).trans (hf _ env _)

theorem Preserves.read : Preserves (read : TM Env) := fun _ s => Grows.refl s

theorem Preserves.get : Preserves (get : TM TS) := fun _ s => Grows.refl s

theorem Preserves.fresh : Preserves fresh := fun _ _ =>
  ⟨List.prefix_refl _, Nat.le_succ _, List.prefix_refl _, List.prefix_refl _, id⟩

theorem Preserves.newDef (cs : List (List QTerm × List Metastrudel.Query.Goal)) (n : Nat) :
    Preserves (newDef cs n) := fun _ s =>
  ⟨by
    show s.defs.toList <+: (s.defs.push ⟨cs, n⟩).toList
    rw [Array.toList_push]; exact List.prefix_append _ _, Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, id⟩

theorem Preserves.forIn {α β : Type} (f : α → β → TM (ForInStep β)) (hf : ∀ a b, Preserves (f a b)) :
    ∀ (xs : List α) (init : β), Preserves (forIn xs init f)
  | [], init => by rw [List.forIn_nil]; exact Preserves.pure _
  | a :: xs, init => by
    rw [List.forIn_cons]
    refine Preserves.bind (hf a init) fun r => ?_
    cases r with
    | done b => exact Preserves.pure _
    | yield b => exact Preserves.forIn f hf xs b

theorem Preserves.mapM {α β : Type} (f : α → TM β) (hf : ∀ a, Preserves (f a)) :
    ∀ xs : List α, Preserves (xs.mapM f)
  | [] => by simpa [List.mapM_nil] using Preserves.pure _
  | a :: xs => by
    rw [List.mapM_cons]
    exact Preserves.bind (hf a) fun b => Preserves.bind (Preserves.mapM f hf xs) fun bs => Preserves.pure _

theorem run_bind {α β : Type} (m : TM α) (f : α → TM β) (env : Env) (s : TS) :
    (((m >>= f).run env).run s) = ((f ((m.run env).run s).1).run env).run ((m.run env).run s).2 := rfl
theorem run_pure {α : Type} (a : α) (env : Env) (s : TS) :
    (((pure a : TM α).run env).run s) = (a, s) := rfl
theorem run_get (env : Env) (s : TS) : (((get : TM TS).run env).run s) = (s, s) := rfl
theorem run_fresh (env : Env) (s : TS) :
    ((fresh.run env).run s) = (s.next, { s with next := s.next + 1 }) := rfl
theorem run_modify (f : TS → TS) (env : Env) (s : TS) :
    (((modify f : TM Unit).run env).run s) = ((), f s) := rfl

theorem Preserves.modify_vars (f : TS → TS) (hf : ∀ s, Grows s (f s)) : Preserves (modify f : TM Unit) :=
  fun _ s => hf s

theorem not_mem_of_lookup_none (v : String) : ∀ l : List (String × Nat), List.lookup v l = none →
    v ∉ l.map (·.1)
  | [], _ => by simp
  | (k, y) :: l, h => by
    simp only [List.lookup] at h
    cases hk : (v == k) with
    | true => simp [hk] at h
    | false =>
      simp only [hk] at h
      have := not_mem_of_lookup_none v l h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨by simpa using hk, this⟩

theorem pres_varOf (v : String) : Preserves (varOf v) := fun env s => by
  have e : ((varOf v).run env).run s = match List.lookup v s.vars with
      | some i => (i, s)
      | none => (s.next, { s with
          next := s.next + 1, vars := s.vars ++ [(v, s.next)],
          display := if isBlank v then s.display else s.display ++ [(s.next, v)] }) := by
    show (((get : TM TS) >>= _).run env).run s = _
    cases h : List.lookup v s.vars <;> simp only [run_bind, run_get, h] <;> rfl
  rw [e]
  cases h : List.lookup v s.vars with
  | some i => exact Grows.refl s
  | none =>
    refine ⟨List.prefix_refl _, Nat.le_succ _, List.prefix_refl _, List.prefix_append _ _, fun hn => ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb hab
    simp at hb; subst hb; subst hab
    exact not_mem_of_lookup_none _ _ h ha

theorem pres_iriId (s : String) : Preserves (iriId s) := by
  unfold Metastrudel.Frontend.Sparql.iriId
  refine Preserves.bind Preserves.read fun env => ?_
  split <;> exact Preserves.pure _

theorem pres_nodeTerm : ∀ n, Preserves (nodeTerm n)
  | .var v _ => by
    unfold Metastrudel.Frontend.Sparql.nodeTerm
    exact Preserves.bind (pres_varOf v) fun _ => Preserves.pure _
  | .iri s _ => by
    unfold Metastrudel.Frontend.Sparql.nodeTerm
    exact Preserves.bind (pres_iriId s) fun _ => Preserves.pure _
  | .lit l _ => by unfold Metastrudel.Frontend.Sparql.nodeTerm; exact Preserves.pure _

theorem pres_valArgs (vs : List String) : Preserves (valArgs vs) := by
  unfold Metastrudel.Frontend.Sparql.valArgs
  exact Preserves.mapM _ (fun v => Preserves.bind (pres_varOf v) fun _ => Preserves.pure _) vs

theorem pres_trPath : ∀ (p : Path) (a b : QTerm), Preserves (trPath p a b)
  | .iri s _, a, b => by
    unfold Metastrudel.Frontend.Sparql.trPath
    exact Preserves.bind (pres_iriId s) fun _ => Preserves.pure _
  | .inv p, a, b => by unfold Metastrudel.Frontend.Sparql.trPath; exact pres_trPath p b a
  | .seq p q, a, b => by
    unfold Metastrudel.Frontend.Sparql.trPath
    refine Preserves.bind Preserves.fresh fun z => ?_
    exact Preserves.bind (pres_trPath p a _) fun _ =>
      Preserves.bind (pres_trPath q _ b) fun _ => Preserves.pure _
  | .alt p q, a, b => by
    unfold Metastrudel.Frontend.Sparql.trPath
    refine Preserves.bind Preserves.fresh fun x => ?_
    refine Preserves.bind Preserves.fresh fun y => ?_
    refine Preserves.bind (pres_trPath p _ _) fun g1 => ?_
    refine Preserves.bind (pres_trPath q _ _) fun g2 => ?_
    exact Preserves.bind (Preserves.newDef _ _) fun j => Preserves.pure _

theorem pres_envArgs (fe : FEnv) : Preserves (envArgs fe) := by
  unfold Metastrudel.Frontend.Sparql.envArgs
  refine Preserves.bind (Preserves.forIn _ (fun a b => ?_) fe []) fun r => Preserves.pure _
  refine Preserves.bind (pres_varOf _) fun x => Preserves.pure _

theorem pres_envArgsOf (fe : FEnv) (vs : List String) : Preserves (envArgsOf fe vs) := by
  unfold Metastrudel.Frontend.Sparql.envArgsOf
  refine Preserves.bind (Preserves.forIn _ (fun a b => ?_) vs []) fun r => Preserves.pure _
  refine Preserves.bind (pres_varOf _) fun x => ?_
  split <;> exact Preserves.pure _

theorem pres_envArgsSub (sub : List (String × Nat)) (fe : FEnv) : Preserves (envArgsSub sub fe) := by
  unfold Metastrudel.Frontend.Sparql.envArgsSub
  refine Preserves.bind (Preserves.forIn _ (fun a b => ?_) fe []) fun r => Preserves.pure _
  exact Preserves.bind (pres_varOf _) fun x => Preserves.pure _

theorem pres_withFresh (fe : FEnv) : Preserves (withFresh fe) := by
  unfold Metastrudel.Frontend.Sparql.withFresh
  exact Preserves.mapM _ (fun _ => Preserves.bind Preserves.fresh fun _ => Preserves.pure _) fe

theorem pres_opOf : ∀ n, Preserves (opOf n)
  | .var v _ => by
    unfold Metastrudel.Frontend.Sparql.opOf
    exact Preserves.bind (pres_varOf v) fun _ => Preserves.pure _
  | .iri s _ => by
    unfold Metastrudel.Frontend.Sparql.opOf
    exact Preserves.bind (pres_iriId s) fun _ => Preserves.pure _
  | .lit l _ => by unfold Metastrudel.Frontend.Sparql.opOf; exact Preserves.pure _

theorem pres_nameOf (i : Nat) : Preserves (nameOf i) := by
  unfold Metastrudel.Frontend.Sparql.nameOf
  exact Preserves.bind Preserves.get fun _ => Preserves.pure _

theorem pres_flagOf (fe : FEnv) (i : Nat) : Preserves (flagOf fe i) := by
  unfold Metastrudel.Frontend.Sparql.flagOf
  refine Preserves.bind (pres_nameOf i) fun n => ?_
  split <;> exact Preserves.pure _

theorem pres_opTerm (fe : FEnv) : ∀ o, Preserves (opTerm fe o)
  | .var i => by
    unfold Metastrudel.Frontend.Sparql.opTerm
    exact Preserves.bind (pres_flagOf fe i) fun _ => Preserves.pure _
  | .term (.ref x) => by unfold Metastrudel.Frontend.Sparql.opTerm; exact Preserves.pure _
  | .term (.val v) => by unfold Metastrudel.Frontend.Sparql.opTerm; exact Preserves.pure _

theorem pres_kgoal (fe : FEnv) : ∀ g, Preserves (kgoal fe g)
  | .flag i b => by
    unfold Metastrudel.Frontend.Sparql.kgoal
    refine Preserves.bind (pres_flagOf fe i) fun f => ?_
    split
    · exact Preserves.pure _
    · split <;> exact Preserves.pure _
  | .cmp op a b => by
    unfold Metastrudel.Frontend.Sparql.kgoal
    exact Preserves.bind (pres_opTerm fe a) fun _ =>
      Preserves.bind (pres_opTerm fe b) fun _ => Preserves.pure _
  | .call j => by
    unfold Metastrudel.Frontend.Sparql.kgoal
    exact Preserves.bind Preserves.get fun _ => Preserves.pure _
  | .ncall j => by
    unfold Metastrudel.Frontend.Sparql.kgoal
    exact Preserves.bind Preserves.get fun _ => Preserves.pure _

theorem pres_kform (fe : FEnv) (bd : Option (Nat × List QTerm)) : ∀ f, Preserves (kform fe bd f)
  | .goal g => by unfold Metastrudel.Frontend.Sparql.kform; exact pres_kgoal fe g
  | .conj a b => by
    unfold Metastrudel.Frontend.Sparql.kform
    exact Preserves.bind (pres_kform fe bd a) fun _ =>
      Preserves.bind (pres_kform fe bd b) fun _ => Preserves.pure _
  | .disj a b => by
    unfold Metastrudel.Frontend.Sparql.kform
    split
    · refine Preserves.bind (pres_kform fe _ a) fun _ => ?_
      refine Preserves.bind (pres_kform fe _ b) fun _ => ?_
      exact Preserves.bind (Preserves.newDef _ _) fun _ => Preserves.pure _
    · exact Preserves.pure _
  | .top => by unfold Metastrudel.Frontend.Sparql.kform; exact Preserves.pure _
  | .bot => by unfold Metastrudel.Frontend.Sparql.kform; exact Preserves.pure _

theorem pres_finishFilter (pre base : List Metastrudel.Query.Goal) (fe : FEnv) :
    ∀ φ, Preserves (finishFilter pre base fe φ)
  | none => by unfold Metastrudel.Frontend.Sparql.finishFilter; exact Preserves.pure _
  | some φ => by
    unfold Metastrudel.Frontend.Sparql.finishFilter
    dsimp only
    split
    · refine Preserves.bind (pres_envArgs fe) fun l => ?_
      refine Preserves.bind (Preserves.newDef _ _) fun b => ?_
      exact Preserves.bind (pres_kform fe _ _) fun _ => Preserves.pure _
    · exact Preserves.bind (pres_kform fe _ _) fun _ => Preserves.pure _

/-- Closes goals `Preserves m` for the monadic code of `Translate.lean`. -/
macro "pres" : tactic => `(tactic| repeat' (first
  | exact Preserves.pure _
  | exact pres_varOf _ | exact pres_iriId _ | exact pres_nodeTerm _ | exact pres_valArgs _
  | exact pres_trPath _ _ _ | exact pres_envArgs _ | exact pres_envArgsOf _ _
  | exact pres_opOf _ | exact pres_kform _ _ _ | exact pres_finishFilter _ _ _ _
  | exact Preserves.fresh | exact Preserves.get | exact Preserves.read
  | exact Preserves.newDef _ _
  | refine Preserves.forIn _ (fun _ _ => ?_) _ _
  | refine Preserves.mapM _ (fun _ => ?_) _
  | refine Preserves.bind ?_ (fun _ => ?_)
  | dsimp only
  | split))

theorem pres_optionalCore (fe : FEnv) (acc : List Metastrudel.Query.Goal) (sArgs : List QTerm) (left : Nat)
    (newVs : List String) (qg : List Metastrudel.Query.Goal) (feQ : FEnv) :
    Preserves (optionalCore fe acc sArgs left newVs qg feQ) := by
  unfold Metastrudel.Frontend.Sparql.optionalCore
  pres

/-- `pres` with every step reducible, for the larger definitions. -/
macro "presR" : tactic => `(tactic| repeat' (first
  | with_reducible exact Preserves.pure _
  | with_reducible exact pres_varOf _ | with_reducible exact pres_envArgsOf _ _
  | with_reducible exact pres_envArgs _ | with_reducible exact pres_envArgsSub _ _ | with_reducible exact pres_withFresh _
  | with_reducible exact Preserves.fresh | with_reducible exact Preserves.newDef _ _
  | with_reducible refine Preserves.forIn _ (fun _ _ => ?_) _ _
  | with_reducible refine Preserves.mapM _ (fun _ => ?_) _
  | with_reducible refine Preserves.bind ?_ (fun _ => ?_)
  | dsimp only
  | split))

theorem pres_unionArgs (fe : FEnv) (flagged newVs : List String) (sArgs : List QTerm) :
    Preserves (unionArgs fe flagged newVs sArgs) := by
  unfold unionArgs
  presR

theorem pres_unionHead (feR : FEnv) (flagged newVs : List String) (sArgs : List QTerm) :
    Preserves (unionHead feR flagged newVs sArgs) := by
  unfold unionHead
  presR

theorem pres_unionClauses (wrap : List Metastrudel.Query.Goal → List Metastrudel.Query.Goal) (d : Bool) (fe : FEnv)
    (acc : List Metastrudel.Query.Goal) (hd : List QTerm) (r : List Metastrudel.Query.Goal × FEnv) :
    Preserves (unionClauses wrap d fe acc hd r) := by
  unfold unionClauses
  presR

theorem pres_unionCore (wrap : List Metastrudel.Query.Goal → List Metastrudel.Query.Goal) (fe : FEnv)
    (acc : List Metastrudel.Query.Goal) (rs : List (List Metastrudel.Query.Goal × FEnv)) :
    Preserves (unionCore wrap fe acc rs) := by
  unfold Metastrudel.Frontend.Sparql.unionCore
  repeat' (first
    | with_reducible exact Preserves.pure _
    | with_reducible exact pres_envArgs _ | with_reducible exact pres_unionArgs _ _ _ _
    | with_reducible exact pres_unionHead _ _ _ _ | with_reducible exact pres_unionClauses _ _ _ _ _ _
    | with_reducible exact Preserves.newDef _ _
    | with_reducible refine Preserves.forIn _ (fun _ _ => ?_) _ _
    | with_reducible refine Preserves.bind ?_ (fun _ => ?_)
    | dsimp only
    | split)

theorem pres_joinLeft (fe : FEnv) (left : Metastrudel.Query.Goal) (r : List Metastrudel.Query.Goal × FEnv) :
    Preserves (joinLeft fe left r) := by
  unfold joinLeft
  split
  · exact Preserves.pure _
  · exact pres_unionCore _ _ _ _

theorem Preserves.modifyGet {α : Type} (f : TS → α × TS) (hf : ∀ s, Grows s (f s).2) :
    Preserves (modifyGet f : TM α) := fun _ s => hf s

set_option hygiene false in
macro "pres2" : tactic => `(tactic| repeat' (first
  | with_reducible exact Preserves.pure _
  | with_reducible exact pres_varOf _ | with_reducible exact pres_iriId _ | with_reducible exact pres_nodeTerm _ | with_reducible exact pres_valArgs _
  | with_reducible exact pres_trPath _ _ _ | with_reducible exact pres_envArgs _ | with_reducible exact pres_envArgsOf _ _
  | with_reducible exact pres_opOf _ | with_reducible exact pres_kform _ _ _ | with_reducible exact pres_finishFilter _ _ _ _
  | with_reducible exact pres_optionalCore _ _ _ _ _ _ _ | with_reducible exact pres_unionCore _ _ _ _ | with_reducible exact pres_joinLeft _ _ _
  | with_reducible exact pres_envArgsSub _ _ | with_reducible exact pres_withFresh _
  | with_reducible exact Preserves.fresh | with_reducible exact Preserves.get | with_reducible exact Preserves.read
  | with_reducible exact Preserves.newDef _ _
  | with_reducible exact hx _ _ _ | with_reducible exact he _ _ _ | with_reducible exact hs _ _ _
  | with_reducible refine Preserves.modifyGet _ (fun s => ?_)
  | exact ⟨List.prefix_refl _, Nat.le_refl _, by rw [Array.toList_push]; exact List.prefix_append _ _, List.prefix_refl _, id⟩
  | with_reducible refine Preserves.forIn _ (fun _ _ => ?_) _ _
  | with_reducible refine Preserves.mapM _ (fun _ => ?_) _
  | with_reducible refine Preserves.bind ?_ (fun _ => ?_)
  | dsimp only
  | split))

theorem pres_translator (n : Nat) :
    (∀ fe base e, Preserves (trExpr n fe base e)) ∧
    (∀ fe acc e, Preserves (trElt n fe acc e)) ∧
    (∀ fe acc es, Preserves (trElts n fe acc es)) := by
  induction n with
  | zero =>
    refine ⟨fun fe base e => ?_, fun fe acc e => ?_, fun fe acc es => ?_⟩ <;>
      first
      | (rw [trExpr]; exact Preserves.pure _)
      | (rw [trElt]; exact Preserves.pure _)
      | (rw [trElts]; exact Preserves.pure _)
  | succ n ih =>
    obtain ⟨hx, he, hs⟩ := ih
    refine ⟨fun fe base e => ?_, fun fe acc e => ?_, fun fe acc es => ?_⟩
    · cases e <;> simp only [trExpr] <;> pres2
    · cases e <;> simp only [trElt] <;> pres2
    · simp only [trElts]
      pres2

/-! ## Running the primitives -/

theorem lookup_append_none (v : String) (x : Nat) :
    ∀ l : List (String × Nat), List.lookup v l = none → List.lookup v (l ++ [(v, x)]) = some x
  | [], _ => by simp [List.lookup]
  | (k, y) :: l, h => by
    simp only [List.lookup, List.cons_append] at h ⊢
    cases hk : (v == k) with
    | true => simp [hk] at h
    | false =>
      simp only [hk] at h ⊢
      exact lookup_append_none v x l h

/-- The value variable of a source variable never changes once assigned: a lookup that
succeeds in a prefix of the table succeeds in the longer table. -/
theorem lookup_of_prefix (v : String) {l₁ l₂ : List (String × Nat)} (h : l₁ <+: l₂) {x : Nat}
    (hl : List.lookup v l₁ = some x) : List.lookup v l₂ = some x := by
  obtain ⟨t, rfl⟩ := h
  induction l₁ with
  | nil => simp [List.lookup] at hl
  | cons p l ih =>
    simp only [List.lookup, List.cons_append] at hl ⊢
    cases hk : (v == p.1) with
    | true => simpa [hk] using hl
    | false => simp only [hk] at hl ⊢; exact ih hl

/-- `varOf v` returns the variable it records, and the one already recorded if there is one. -/
theorem varOf_run (v : String) (env : Env) (s : TS) :
    List.lookup v (((varOf v).run env).run s).2.vars = some (((varOf v).run env).run s).1 ∧
    ∀ y, List.lookup v s.vars = some y → (((varOf v).run env).run s).1 = y := by
  unfold varOf
  simp only [run_bind, run_get]
  cases h : List.lookup v s.vars with
  | some i =>
    simp only [h]
    exact ⟨h, fun y hy => Option.some.inj hy⟩
  | none =>
    simp only [h]
    refine ⟨?_, fun y hy => by cases hy⟩
    show List.lookup v (s.vars ++ [(v, s.next)]) = some s.next
    exact lookup_append_none v s.next s.vars h
end Metastrudel.Frontend.Sparql
