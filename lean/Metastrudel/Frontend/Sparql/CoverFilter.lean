import Metastrudel.Frontend.Sparql.Cover

/-!
# Coverage of filters

Task 3.3, stage 5c (add-query-frontends). `kform` turns the Kleene form of a filter into goals
that need only the variables of the environment and bind nothing they rely on: each goal is
covered on its own (`Each`), so the clauses of a disjunction, which are not reordered, pass the
check after their binder Call. The state must know every variable of the environment (`EnvOk`)
and every atom of the form (`AtomOk`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Frontend (KForm KGoal Operand)
open Metastrudel.Query (Goal)

/-! ## Goals covered one by one -/

def Each (V : List Nat) (gs : List Goal) : Prop := ∀ g ∈ gs, Cover V [g]

theorem Each.nil (V : List Nat) : Each V [] := by simp [Each]

theorem Each.append {V : List Nat} {a b : List Goal} (ha : Each V a) (hb : Each V b) : Each V (a ++ b) :=
  fun g hg => (List.mem_append.mp hg).elim (ha g) (hb g)

theorem Each.one {V : List Nat} {g : Goal} (h : Cover V [g]) : Each V [g] := by
  intro g' hg; simp at hg; subst hg; exact h

theorem Each.cover {V : List Nat} : ∀ {gs : List Goal}, Each V gs → Cover V gs
  | [], _ => Cover.nil V
  | g :: gs, h => by
    have h1 : Cover V [g] := h g (by simp)
    have h2 : Cover V gs := Each.cover fun x hx => h x (by simp [hx])
    simpa using h1.append (h2.mono (by simp))

theorem orderGoals_one (g : Goal) : orderGoals [g] = [g] := by
  have : goalRank g = 0 ∨ goalRank g = 1 ∨ goalRank g = 2 := by
    cases g <;> simp [goalRank]
    split <;> simp
  rcases this with e | e | e <;> simp [orderGoals, e]

/-- Goals covered one by one pass in the order they are in. -/
theorem Each.seq {V : List Nat} : ∀ {gs : List Goal}, Each V gs → ∀ B, V ⊆ B →
    ∃ B', GOk B gs B' ∧ B ⊆ B' ∧ goalsBinds gs ⊆ B'
  | [], _, B, _ => ⟨B, GOk_nil B, fun _ h => h, by simp [goalsBinds]⟩
  | g :: gs, h, B, hB => by
    obtain ⟨B1, h1, h2, h5⟩ := (h g (by simp)).gok B hB
    rw [orderGoals_one] at h1
    obtain ⟨B2, h3, h4, h6⟩ := Each.seq (gs := gs) (fun x hx => h x (List.mem_cons_of_mem _ hx)) B1 (fun v hv => h2 (hB hv))
    refine ⟨B2, by simpa using GOk_append h1 h3, fun v hv => h4 (h2 hv), fun v hv => ?_⟩
    rw [show g :: gs = [g] ++ gs from rfl, goalsBinds_append] at hv
    exact (List.mem_append.mp hv).elim (fun h => h4 (h5 h)) (fun h => h6 h)

/-! ## What the state must know -/

/-- Every variable of `fe` has a value variable in `V`, and a flag over `V`. -/
def EnvOk (s : TS) (fe : FEnv) (V : List Nat) : Prop :=
  ∀ p ∈ fe, NoFn p.2 ∧ termVars p.2 ⊆ V ∧ ∃ x, List.lookup p.1 s.vars = some x ∧ x ∈ V

def TableOk (s : TS) : Prop := (s.vars.map (·.1)).Nodup

/-- Atom `j` is a Call of a definition over `V`. -/
def AtomOk (s : TS) (V : List Nat) (j : Nat) : Prop :=
  ∃ k args, s.atoms[j]? = some (callDef k args) ∧ (∀ t ∈ args, NoFn t) ∧ tvars args ⊆ V

def _root_.Metastrudel.Frontend.KForm.atomsAll (A : Nat → Prop) : KForm → Prop
  | .goal (.call j) | .goal (.ncall j) => A j
  | .conj a b | .disj a b => a.atomsAll A ∧ b.atomsAll A
  | _ => True

def _root_.Metastrudel.Frontend.Expr.atomsAll (A : Nat → Prop) : Frontend.Expr → Prop
  | .atom j => A j
  | .and a b | .or a b => a.atomsAll A ∧ b.atomsAll A
  | .not a => a.atomsAll A
  | _ => True

theorem atomsAll_TF (A : Nat → Prop) : ∀ e : Frontend.Expr, e.atomsAll A →
    (Frontend.T e).atomsAll A ∧ (Frontend.F e).atomsAll A
  | .cmp op a b, _ => by
    cases op <;> cases a <;> cases b <;>
      simp [Frontend.T, Frontend.F, TF, guarded, guard, cmpT, cmpF, KForm.atomsAll]
  | .bound _, _ => by simp [Frontend.T, Frontend.F, TF, KForm.atomsAll]
  | .not e, h => by
    have := atomsAll_TF A e h
    simpa [Frontend.T, Frontend.F, TF] using this.symm
  | .and a b, h => by
    have h1 := atomsAll_TF A a h.1
    have h2 := atomsAll_TF A b h.2
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  | .or a b, h => by
    have h1 := atomsAll_TF A a h.1
    have h2 := atomsAll_TF A b h.2
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  | .lit b, _ => by cases b <;> simp [Frontend.T, Frontend.F, TF, KForm.atomsAll]
  | .atom j, h => ⟨h, h⟩

/-- `m` keeps the invariant `I` of the state and the definitions fine, and returns a `Q`. -/
def HoareI {α : Type} (I : TS → Prop) (m : TM α) (Q : α → Prop) : Prop :=
  ∀ env s, DefsOk s → I s → DefsOk ((m.run env).run s).2 ∧ I ((m.run env).run s).2 ∧ Q ((m.run env).run s).1

theorem HoareI.pure {α : Type} {I : TS → Prop} (a : α) {Q : α → Prop} (h : Q a) : HoareI I (pure a : TM α) Q :=
  fun _ _ hs hi => ⟨hs, hi, h⟩

theorem HoareI.bind {α β : Type} {I : TS → Prop} {m : TM α} {f : α → TM β} {Q : α → Prop} {R : β → Prop}
    (hm : HoareI I m Q) (hf : ∀ a, Q a → HoareI I (f a) R) : HoareI I (m >>= f) R := fun env s hs hi => by
  rw [run_bind]
  obtain ⟨h1, h2, h3⟩ := hm env s hs hi
  exact hf _ h3 env _ h1 h2

/-- What a filter needs of the state: nothing it says changes when a definition is added. -/
def FilterInv (fe : FEnv) (V : List Nat) (A : Nat → Prop) (s : TS) : Prop :=
  EnvOk s fe V ∧ TableOk s ∧ ∀ j, A j → AtomOk s V j

theorem HoareI.newDef {fe : FEnv} {V : List Nat} {A : Nat → Prop} (cs : List (List QTerm × List Goal)) (n : Nat)
    (h : ∀ c ∈ cs, ClauseOk c) : HoareI (FilterInv fe V A) (newDef cs n) (fun _ => True) :=
  fun env s hs hi => ⟨(Hoare.newDef cs n h env s hs).1, hi, trivial⟩

/-! ## The goals of a form -/

theorem lookup_mem {β : Type} (v : String) (f : β) : ∀ l : List (String × β), List.lookup v l = some f → (v, f) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, y) :: l, h => by
    simp only [List.lookup] at h
    cases hk : (v == k) with
    | true => simp [hk] at h; simp at hk; simp [hk, h]
    | false => simp only [hk] at h; exact List.mem_cons_of_mem _ (lookup_mem v f l h)

theorem lookup_of_mem (v : String) (x : Nat) : ∀ l : List (String × Nat), (l.map (·.1)).Nodup → (v, x) ∈ l →
    List.lookup v l = some x
  | [], _, h => by simp at h
  | (k, y) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [List.lookup]
    · have hne : (v == k) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨(v, x), h, rfl⟩)
      simp only [List.lookup, hne]
      exact lookup_of_mem v x l hn.2 h

theorem flagOf_run (fe : FEnv) (i : Nat) (env : Env) (s : TS) :
    (((flagOf fe i).run env).run s) =
      ((match (s.vars.find? (·.2 == i)).map (·.1) with | some v => List.lookup v fe | none => none), s) := by
  unfold Sparql.flagOf Sparql.nameOf
  simp only [run_bind, run_get, run_pure]
  cases (s.vars.find? (·.2 == i)).map (·.1) <;> rfl

/-- A flag the environment gives is over `V`, and so is the value variable it belongs to. -/
theorem flagOf_ok {fe : FEnv} {V : List Nat} {s : TS} (he : EnvOk s fe V) (ht : TableOk s) (i : Nat) (env : Env)
    {f : QTerm} (h : (((flagOf fe i).run env).run s).1 = some f) : NoFn f ∧ termVars f ⊆ V ∧ i ∈ V := by
  rw [flagOf_run] at h
  cases hf : s.vars.find? (·.2 == i) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some] at h
    obtain ⟨h1, h2, x, h3, h4⟩ := he _ (lookup_mem _ _ _ h)
    have hp : p.2 = i := by simpa using List.find?_some hf
    have := lookup_of_mem p.1 p.2 _ ht (List.mem_of_find?_eq_some hf)
    rw [this] at h3
    exact ⟨h1, h2, by rw [← hp, Option.some.inj h3]; exact h4⟩

theorem HoareI.flagOf {fe : FEnv} {V : List Nat} {A : Nat → Prop} (i : Nat) :
    HoareI (FilterInv fe V A) (flagOf fe i) (fun o => ∀ f, o = some f → NoFn f ∧ termVars f ⊆ V ∧ i ∈ V) :=
  fun env s hs hi => by
    have e : (((Sparql.flagOf fe i).run env).run s).2 = s := by rw [flagOf_run]
    exact ⟨by rwa [e], by rwa [e], fun f hf => flagOf_ok hi.1 hi.2.1 i env hf⟩

theorem HoareI.opTerm {fe : FEnv} {V : List Nat} {A : Nat → Prop} : ∀ o : Operand,
    HoareI (FilterInv fe V A) (opTerm fe o) (fun t => NoFn t ∧ termVars t ⊆ V)
  | .var i => by
    unfold Sparql.opTerm
    refine HoareI.bind (HoareI.flagOf i) fun o ho => HoareI.pure _ ?_
    cases o with
    | none => exact ⟨trivial, by simp [ff, termVars]⟩
    | some f => exact ⟨trivial, by simpa [termVars] using (ho f rfl).2.2⟩
  | .term (.ref x) => by unfold Sparql.opTerm; exact HoareI.pure _ ⟨trivial, by simp [termVars]⟩
  | .term (.val v) => by unfold Sparql.opTerm; exact HoareI.pure _ ⟨trivial, by simp [termVars]⟩

theorem cmpId_cmp (op : Eval.CmpOp) : isCmpPred (cmpId op) = true := by cases op <;> decide

theorem HoareI.kgoal {fe : FEnv} {V : List Nat} {A : Nat → Prop} : ∀ g : KGoal, (KForm.goal g).atomsAll A →
    HoareI (FilterInv fe V A) (kgoal fe g) (Each V)
  | .flag i b, _ => by
    unfold Sparql.kgoal
    refine HoareI.bind (HoareI.flagOf i) fun o ho => ?_
    cases o with
    | none => refine HoareI.pure _ ?_; cases b <;> simp [Each.nil, Each.one (Cover.failG V)]
    | some f =>
      obtain ⟨h1, h2, _⟩ := ho f rfl
      dsimp only
      split
      · refine HoareI.pure _ ?_; cases b <;> simp [Each.nil, Each.one (Cover.failG V)]
      · exact HoareI.pure _ (Each.one (Cover.cmp _ (by decide) f _ h1 trivial (by simpa [termVars] using h2)))
  | .cmp op a b, _ => by
    unfold Sparql.kgoal
    refine HoareI.bind (HoareI.opTerm a) fun x hx => ?_
    refine HoareI.bind (HoareI.opTerm b) fun y hy => HoareI.pure _ (Each.one ?_)
    exact Cover.cmp _ (cmpId_cmp op) x y hx.1 hy.1 (List.append_subset.mpr ⟨hx.2, hy.2⟩)
  | .call j, h => fun env s hs hi => by
    obtain ⟨k, args, h1, h2, h3⟩ := hi.2.2 j h
    refine ⟨hs, hi, ?_⟩
    show Each V [s.atoms.getD j Sparql.failG]
    rw [Array.getD_eq_getD_getElem?, h1]
    exact Each.one (Cover.callDef V k args h2)
  | .ncall j, h => fun env s hs hi => by
    obtain ⟨k, args, h1, h2, h3⟩ := hi.2.2 j h
    refine ⟨hs, hi, ?_⟩
    show Each V [.not [s.atoms.getD j Sparql.failG]]
    rw [Array.getD_eq_getD_getElem?, h1]
    exact Each.one (Cover.not_callDef k args h2 h3)

/-- A binder Call binds everything a form needs. -/
def BinderOk (V : List Nat) (b : Option (Nat × List QTerm)) : Prop :=
  ∀ bj l, b = some (bj, l) → (∀ t ∈ l, NoFn t) ∧ V ⊆ tvars l

theorem HoareI.kform {fe : FEnv} {V : List Nat} {A : Nat → Prop} {bd : Option (Nat × List QTerm)}
    (hb : BinderOk V bd) : ∀ f : KForm, f.atomsAll A → HoareI (FilterInv fe V A) (kform fe bd f) (Each V)
  | .goal g, h => by unfold Sparql.kform; exact HoareI.kgoal g h
  | .conj a b, h => by
    unfold Sparql.kform
    refine HoareI.bind (HoareI.kform hb a h.1) fun x hx => ?_
    exact HoareI.bind (HoareI.kform hb b h.2) fun y hy => HoareI.pure _ (hx.append hy)
  | .top, _ => by unfold Sparql.kform; exact HoareI.pure _ (Each.nil V)
  | .bot, _ => by unfold Sparql.kform; exact HoareI.pure _ (Each.one (Cover.failG V))
  | .disj a b, h => by
    unfold Sparql.kform
    split
    · rename_i bj l
      obtain ⟨h1, h2⟩ := hb bj l rfl
      have clause : ∀ gs, Each V gs → ClauseOk (l, Sparql.callDef bj l :: gs) := by
        intro gs hg
        obtain ⟨as, h3, h4⟩ := mapM_lowerTerm_ok l h1
        have h5 := GOk_callDef [] bj l h1
        obtain ⟨B', h6, h7, _⟩ := hg.seq ([] ++ tvars l) (by simpa using h2)
        refine ⟨as, B', h3, by simpa using GOk_append h5 h6, fun v hv => h7 ?_⟩
        rw [h4] at hv; simpa using hv
      refine HoareI.bind (HoareI.kform hb a h.1) fun x hx => ?_
      refine HoareI.bind (HoareI.kform hb b h.2) fun y hy => ?_
      refine HoareI.bind (HoareI.newDef _ _ ?_) fun j _ => HoareI.pure _ (Each.one (Cover.callDef V j l h1))
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact clause x hx
      · exact clause y hy
    · exact HoareI.pure _ (Each.one (Cover.failG V))

end Metastrudel.Frontend.Sparql
