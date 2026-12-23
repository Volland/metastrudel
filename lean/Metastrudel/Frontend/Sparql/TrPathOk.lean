import Metastrudel.Frontend.Sparql.OkGoal
import Metastrudel.Frontend.Sparql.TMGrows

/-!
# Coverage of the goals the translator emits: the building blocks

Task 3.3, stage 5c (add-query-frontends). The goals the translator builds are checked with
`GOk` (`OkGoal.lean`). This file proves the goal-level facts the later cases rest on: a Match
and an ordinary Call bind their variables, `failG` binds nothing, `linkGoal`, `elGoal`,
`ofGoal` and `callDef` bind the variables of their terms. Each builder is a lemma about
`GOk B [g] (B ++ vars)`.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Slot MatchPat)

/-- A term the lowering accepts: not a function application or a lambda. -/
def NoFn : QTerm → Prop
  | .app _ _ => False
  | .lam _ _ => False
  | _ => True

def tvars (ts : List QTerm) : List Nat := ts.flatMap termVars

/-- A predicate `lowerCall` turns into an ordinary Call. -/
def PlainPred (p : Id) : Prop :=
  p ≠ Eval.Builtin.cut ∧ p ∉ Eval.Builtin.arithmetic ∧ isCmpPred p = false

theorem lowerTerm_ok : ∀ t : QTerm, NoFn t → ∃ d, lowerTerm t = .ok d ∧ d.vars = termVars t
  | .var i, _ => ⟨.var i, rfl, rfl⟩
  | .const x, _ => ⟨lowerConst x, rfl, by unfold lowerConst; split <;> rfl⟩
  | .val v, _ => ⟨.val v, rfl, rfl⟩
  | .app _ _, h => absurd h (by simp [NoFn])
  | .lam _ _, h => absurd h (by simp [NoFn])

theorem mapM_lowerTerm_ok : ∀ ts : List QTerm, (∀ t ∈ ts, NoFn t) →
    ∃ as, ts.mapM lowerTerm = .ok as ∧ as.flatMap DTerm.vars = tvars ts
  | [], _ => ⟨[], by simp [List.mapM_nil, pure, Except.pure], by simp [tvars]⟩
  | t :: ts, h => by
    obtain ⟨d, h1, h2⟩ := lowerTerm_ok t (h t (by simp))
    obtain ⟨as, h3, h4⟩ := mapM_lowerTerm_ok ts (fun x hx => h x (by simp [hx]))
    refine ⟨d :: as, ?_, ?_⟩
    · simp [List.mapM_cons, h1, h3, bind, Except.bind, pure, Except.pure]
    · simp [tvars, h2] at h4 ⊢; rw [h4]

theorem callLit_plain (p : Id) (as : List DTerm) (h : isCmpPred p = false) : callLit p as = .call p as := by
  have h' : ¬ (p = Eval.Builtin.eq ∨ p = Eval.Builtin.ne ∨ p = Eval.Builtin.lt ∨ p = Eval.Builtin.le ∨
      p = Eval.Builtin.gt ∨ p = Eval.Builtin.ge) := by
    intro hh
    simp [isCmpPred] at h
    rcases hh with hh | hh | hh | hh | hh | hh <;> subst hh <;> simp_all
  simp only [not_or] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h'
  simp [callLit, a1, a2, a3, a4, a5, a6]

/-- An ordinary Call binds the variables of its arguments. -/
theorem GOk_call (B : List Nat) (p : Id) (args : List QTerm) (hp : PlainPred p)
    (hs : ∀ t ∈ args, NoFn t) (hk : CallOk p) (ho : p = Eval.Builtin.of → tvars args ⊆ B) : GOk B [.call p args] (B ++ tvars args) := by
  obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok args hs
  refine ⟨[.call p as], ?_, ?_, by simpa [CallsOk, goalsCalls, goalCalls] using hk⟩
  · have := lowerCall_of_ok p args as h1
    have hc : ¬ (p = Eval.Builtin.cut) := hp.1
    have ha : ¬ (p ∈ Eval.Builtin.arithmetic) := hp.2.1
    simp only [lowerGoals, lowerGoal, this, hc, ha, ite_false, callLit_plain p as hp.2.2, bind, Except.bind,
      pure, Except.pure]
  · have hn : ¬ (p = Eval.Builtin.of ∧ (as.flatMap DTerm.vars).all B.contains = false) := by
      rintro ⟨e, hf⟩
      have : (as.flatMap DTerm.vars).all B.contains = true := by
        rw [h2, List.all_eq_true]; intro v hv; simpa using ho e hv
      rw [this] at hf; cases hf
    simp only [Lit.okAfterL, Lit.okAfter, if_neg hn]
    rw [h2]

theorem failG_plain : PlainPred Eval.Builtin.fail := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem GOk_failG (B : List Nat) : GOk B [failG] B := by
  simpa [failG, tvars] using GOk_call B Eval.Builtin.fail [] failG_plain (by simp) (Or.inr (by decide)) (fun h => absurd h (by decide))

theorem ph_plain (j : Nat) : PlainPred (ph j) := by
  have hge : 2 ^ 136 ≤ (ph j).raw := by simp [ph, phBase]
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h] at hge; revert hge; decide
  · intro h; simp [Eval.Builtin.arithmetic] at h
    rcases h with h | h | h | h | h | h <;> (rw [h] at hge; revert hge; decide)
  · simp [isCmpPred]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro h <;> (rw [h] at hge; revert hge; decide)

theorem ph_callOk (j : Nat) : CallOk (ph j) := Or.inl (by simp [ph])

theorem GOk_callDef (B : List Nat) (j : Nat) (args : List QTerm) (hs : ∀ t ∈ args, NoFn t) :
    GOk B [callDef j args] (B ++ tvars args) :=
  GOk_call B (ph j) args (ph_plain j) hs (ph_callOk j) fun h => by
    have hge : 2 ^ 136 ≤ (ph j).raw := by simp [ph, phBase]
    rw [h] at hge; exact absurd hge (by decide)


/-! ## Matches -/

theorem lowerSlot_vars (s : Slot) : (lowerSlot s).vars = slotVars s := by
  cases s with
  | var i => rfl
  | const x => simp only [lowerSlot, lowerConst, slotVars]; split <;> rfl
  | val v => rfl

theorem slotOf_vars (t : QTerm) : slotVars (slotOf t) = termVars t := by cases t <;> rfl

theorem optVars_lower (o : Option Slot) : optVars (o.map lowerSlot) = slotsVars [o] := by
  cases o <;> simp [optVars, slotsVars, lowerSlot_vars]

theorem lowerMatch_vars (m : MatchPat) :
    (lowerMatch m).vars = slotsVars [m.id, m.home, m.ty, m.subject, m.object] := by
  simp only [DMatch.vars, lowerMatch, optVars_lower, slotsVars, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem GOk_match' (B : List Nat) (m : MatchPat) :
    GOk B [.match_ m] (B ++ slotsVars [m.id, m.home, m.ty, m.subject, m.object]) := by
  have := GOk_match (B := B) m
  rwa [lowerMatch_vars] at this

/-- `el X _ _`: binds `X` (a Value is never a member: `fail`, binding nothing). -/
theorem GOk_elGoal (B : List Nat) (x : QTerm) (hx : isVal x = false) :
    GOk B [elGoal x] (B ++ termVars x) := by
  have := GOk_match' B ⟨some (slotOf x), none, none, none, none, false, none⟩
  simpa [elGoal, hx, slotsVars, slotOf_vars] using this

/-- `p S O`: binds the variables of both ends (when the subject is not a Value). -/
theorem GOk_linkGoal (B : List Nat) (p : Id) (s o : QTerm) (hs : isVal s = false) :
    GOk B [linkGoal p s o] (B ++ (termVars s ++ termVars o)) := by
  have := GOk_match' B ⟨none, none, some (.const p), some (slotOf s), some (slotOf o), true, none⟩
  have e : slotsVars [none, none, some (.const p), some (slotOf s), some (slotOf o)] =
      termVars s ++ termVars o := by
    unfold slotsVars
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
    rw [slotOf_vars, slotOf_vars]; rfl
  simp only [e] at this
  simpa [linkGoal, hs] using this

theorem GOk_ofGoal (B : List Nat) (x : QTerm) (c : Id) (hx : NoFn x) (hb : termVars x ⊆ B) :
    GOk B [ofGoal x c] (B ++ tvars [.const Eval.Builtin.here, x, .const c]) := by
  refine GOk_call B Eval.Builtin.of _ ⟨?_, ?_, ?_⟩ ?_ (Or.inr (by decide)) fun _ v hv => hb (by simpa [tvars, termVars] using hv)
  · decide
  · decide
  · decide
  · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> first | trivial | exact hx

/-! ## The translator state invariant and a Hoare-style triple -/

/-- A definition clause the translator builds: its head lowers and its body passes the check
with every head variable bound. -/
def ClauseOk (c : List QTerm × List Goal) : Prop :=
  ∃ as B', c.1.mapM lowerTerm = .ok as ∧ GOk [] c.2 B' ∧ ∀ v ∈ as.flatMap DTerm.vars, v ∈ B'

def DefsOk (s : TS) : Prop := ∀ d ∈ s.defs.toList, ∀ c ∈ d.clauses, ClauseOk c

/-- Running `m` from a state whose definitions are all fine leaves them fine, and the result
satisfies `Q`. -/
def Hoare {α : Type} (m : TM α) (Q : α → Prop) : Prop :=
  ∀ env s, DefsOk s → DefsOk ((m.run env).run s).2 ∧ Q ((m.run env).run s).1

theorem Hoare.pure {α : Type} (a : α) {Q : α → Prop} (h : Q a) : Hoare (pure a : TM α) Q :=
  fun _ _ hs => ⟨hs, h⟩

theorem Hoare.bind {α β : Type} {m : TM α} {f : α → TM β} {Q : α → Prop} {R : β → Prop}
    (hm : Hoare m Q) (hf : ∀ a, Q a → Hoare (f a) R) : Hoare (m >>= f) R := fun env s hs => by
  rw [run_bind]
  obtain ⟨h1, h2⟩ := hm env s hs
  exact hf _ h2 env _ h1

theorem Hoare.weaken {α : Type} {m : TM α} {Q R : α → Prop} (hm : Hoare m Q) (h : ∀ a, Q a → R a) :
    Hoare m R := fun env s hs => by
  obtain ⟨h1, h2⟩ := hm env s hs
  exact ⟨h1, h _ h2⟩

theorem Hoare.fresh : Hoare fresh (fun _ => True) := fun _ s hs => ⟨hs, trivial⟩

theorem Hoare.iriId (s : String) : Hoare (iriId s) (fun _ => True) := by
  unfold Metastrudel.Frontend.Sparql.iriId
  refine Hoare.bind (m := (read : TM Env)) (Q := fun _ => True) (fun _ _ hs => ⟨hs, trivial⟩) fun env _ => ?_
  split <;> exact Hoare.pure _ trivial

theorem Hoare.newDef (cs : List (List QTerm × List Goal)) (n : Nat) (h : ∀ c ∈ cs, ClauseOk c) :
    Hoare (newDef cs n) (fun _ => True) := by
  intro env s hs
  refine ⟨?_, trivial⟩
  intro d hd c hc
  have hd' : d ∈ (s.defs.push ⟨cs, n⟩).toList := hd
  rw [Array.toList_push, List.mem_append] at hd'
  rcases hd' with hd' | hd'
  · exact hs d hd' c hc
  · simp at hd'; subst hd'; exact h c hc


/-! ## Paths -/

/-- What a path's goals promise: whatever is bound before them, they pass the check and bind
the variables of both ends. -/
def PathCover (a b : QTerm) (gs : List Goal) : Prop :=
  ∀ B, ∃ B', GOk B gs B' ∧ (∀ v ∈ B, v ∈ B') ∧ ∀ v ∈ termVars a ++ termVars b, v ∈ B'

theorem termVars_of_val (a : QTerm) (h : isVal a = true) : termVars a = [] := by
  cases a <;> simp [isVal] at h <;> rfl

theorem termVars_nonvar (b : QTerm) (h : ∀ i, b ≠ .var i) : termVars b = [] := by
  cases b with
  | var i => exact absurd rfl (h i)
  | _ => rfl

theorem PathCover.swap {a b : QTerm} {gs : List Goal} (h : PathCover b a gs) : PathCover a b gs := by
  intro B
  obtain ⟨B', h1, h2, h3⟩ := h B
  exact ⟨B', h1, h2, fun v hv => h3 v (by simpa [or_comm] using hv)⟩

theorem hoare_trPath : ∀ (p : Path) (a b : QTerm), NoFn a → NoFn b → Hoare (trPath p a b) (PathCover a b)
  | .iri s _, a, b, ha, hb => by
    unfold Metastrudel.Frontend.Sparql.trPath
    refine Hoare.bind (Hoare.iriId s) fun x _ => Hoare.pure _ ?_
    intro B
    cases hv : isVal a with
    | true =>
      simp only [hv, ite_true]
      have hta := termVars_of_val a hv
      cases b with
      | var i =>
        refine ⟨B ++ termVars (.var i), GOk_append (GOk_failG B) (GOk_elGoal B (.var i) rfl), ?_, ?_⟩
        · intro v hv; simp [hv]
        · intro v hv; simp [hta] at hv; simp [hv]
      | const c => exact ⟨B, GOk_append (GOk_failG B) (GOk_nil B), fun v hv => hv, by intro v hv; rw [List.mem_append, hta] at hv; simp [termVars] at hv⟩
      | val c => exact ⟨B, GOk_append (GOk_failG B) (GOk_nil B), fun v hv => hv, by intro v hv; rw [List.mem_append, hta] at hv; simp [termVars] at hv⟩
      | app _ _ => exact absurd hb (by simp [NoFn])
      | lam _ _ => exact absurd hb (by simp [NoFn])
    | false =>
      simp only [hv, Bool.false_eq_true, ite_false]
      refine ⟨B ++ (termVars a ++ termVars b), ?_, ?_, ?_⟩
      · simpa using GOk_linkGoal B x a b hv
      · intro v hv; simp [hv]
      · intro v hv; simp [hv]
  | .inv p, a, b, ha, hb => by
    unfold Metastrudel.Frontend.Sparql.trPath
    exact (hoare_trPath p b a hb ha).weaken fun _ h => h.swap
  | .seq p q, a, b, ha, hb => by
    unfold Metastrudel.Frontend.Sparql.trPath
    refine Hoare.bind Hoare.fresh fun z _ => ?_
    refine Hoare.bind (hoare_trPath p a (.var z) ha trivial) fun g1 h1 => ?_
    refine Hoare.bind (hoare_trPath q (.var z) b trivial hb) fun g2 h2 => ?_
    refine Hoare.pure _ ?_
    intro B
    obtain ⟨B1, k1, m1, c1⟩ := h1 B
    obtain ⟨B2, k2, m2, c2⟩ := h2 B1
    refine ⟨B2, GOk_append k1 k2, fun v hv => m2 v (m1 v hv), ?_⟩
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · exact m2 v (c1 v (by simp [hv]))
    · exact c2 v (by simp [hv])
  | .alt p q, a, b, ha, hb => by
    unfold Metastrudel.Frontend.Sparql.trPath
    refine Hoare.bind Hoare.fresh fun x _ => ?_
    refine Hoare.bind Hoare.fresh fun y _ => ?_
    refine Hoare.bind (hoare_trPath p (.var x) (.var y) trivial trivial) fun g1 h1 => ?_
    refine Hoare.bind (hoare_trPath q (.var x) (.var y) trivial trivial) fun g2 h2 => ?_
    have clause : ∀ g, PathCover (.var x) (.var y) g → ClauseOk ([.var x, .var y], g) := by
      intro g hg
      obtain ⟨B', k, _, c⟩ := hg []
      refine ⟨[.var x, .var y], B', by simp [List.mapM_cons, lowerTerm, bind, Except.bind, pure, Except.pure],
        k, ?_⟩
      intro v hv
      simp [DTerm.vars] at hv
      exact c v (by simp [termVars]; omega)
    refine Hoare.bind (Hoare.newDef _ _ ?_) fun j _ => ?_
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact clause g1 h1
      · exact clause g2 h2
    · refine Hoare.pure _ ?_
      intro B
      exact ⟨B ++ tvars [a, b], GOk_callDef B j [a, b] (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption),
        fun v hv => by simp [hv], fun v hv => by simp only [List.mem_append]; right; simpa [tvars, termVars] using hv⟩

end Metastrudel.Frontend.Sparql
