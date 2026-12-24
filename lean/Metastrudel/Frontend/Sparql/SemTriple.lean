import Metastrudel.Frontend.Sparql.SemRep

/-!
# A triple pattern extends the solutions of its group

Task 4.1 (add-query-frontends-proofs), part B. The goals a triple pattern adds to a group hold
of exactly the solutions the reference extends by it (`triple_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

/-! ## Names -/

/-- The IRI denotes an Element, or the literal a Value. -/
def NodeOk (nt : Query.NameTable) : Node → Prop
  | .var _ _ => True
  | .iri s _ => ∃ x, resolveIri nt s = .ok x
  | .lit l _ => ∃ v, sparqlLiteral l = .ok v

/-- The names of a triple pattern resolve, and a class pattern names a class of the query. -/
def TripleOk (nt : Query.NameTable) (classes : List Id) (s : Node) (vb : Verb) (o : Node) : Prop :=
  NodeOk nt s ∧ NodeOk nt o ∧ match vb with
    | .a _ => ∃ i sp x, o = .iri i sp ∧ resolveIri nt i = .ok x ∧ x ∈ classes
    | .var _ _ => True
    | .path p => PathOk nt p

variable {env : Sparql.Env}

theorem trPath_names (env : Sparql.Env) : ∀ (p : Path) (a b : QTerm) (st : TS), (((trPath p a b).run env).run st).2.vars = st.vars
  | .iri n _, a, b, st => by
    simp only [trPath, run_bind, run_pure, iriId]
    show (((match resolveIri env.nt n with | .ok x => pure x | .error _ => pure 0 : TM Id).run env).run st).2.vars = _
    split <;> rfl
  | .inv p, a, b, st => trPath_names env p b a st
  | .seq p q, a, b, st => by
    simp only [trPath, run_bind, run_fresh, run_pure]
    rw [trPath_names env q, trPath_names env p]
  | .alt p q, a, b, st => by
    simp only [trPath, run_bind, run_fresh, run_pure]
    show (((trPath q _ _).run env).run _).2.vars = _
    rw [trPath_names env q, trPath_names env p]

/-- What a node's Term is, in the state after it. -/
def nodeT (w : W) (nt : Query.NameTable) : Node → QTerm → Prop
  | .var v _, t => ∃ x, t = .var x ∧ Named w v x
  | .iri s _, t => ∃ x, t = .const x ∧ resolveIri nt s = .ok x
  | .lit l _, t => ∃ v, t = .val v ∧ sparqlLiteral l = .ok v

theorem nodeT.le {w w' : W} (h : W.Le w w') {nt : Query.NameTable} : ∀ {n : Node} {t : QTerm}, nodeT w nt n t → nodeT w' nt n t
  | .var _ _, _, ⟨x, e, n⟩ => ⟨x, e, n.le h⟩
  | .iri _ _, _, k | .lit _ _, _, k => k

theorem iriId_run {s : String} {x : Id} (h : resolveIri env.nt s = .ok x) (st : TS) : ((iriId s).run env).run st = (x, st) := by
  simp only [iriId, run_bind]
  show (((match resolveIri env.nt s with | .ok x => pure x | .error _ => pure 0 : TM Id).run env).run st) = _
  rw [h]; rfl

theorem Run.nodeTerm {w : W} (hw : w.Ok) : ∀ n : Node, NodeOk env.nt n → Run env w (nodeTerm n) fun w1 t => nodeT w1 env.nt n t
  | .var v _, _ => by unfold Sparql.nodeTerm; exact Run.bind (Run.varOf hw v) fun w1 x h1 _ n => Run.pure h1 _ ⟨x, rfl, n⟩
  | .iri s _, ⟨x, hx⟩ => by
    unfold Sparql.nodeTerm
    exact Run.bind (Run.same hw (iriId_run hx w.s)) fun w1 y h1 _ q => Run.pure h1 _ ⟨x, by rw [q.2], hx⟩
  | .lit l _, ⟨v, hv⟩ => by unfold Sparql.nodeTerm; exact Run.pure hw _ ⟨v, by simp [litValue, hv], hv⟩

theorem nodeT.arg {w : W} {nt : Query.NameTable} : ∀ {n : Node} {t : QTerm}, nodeT w nt n t → Arg t
  | .var _ _, _, ⟨_, rfl, _⟩ => trivial
  | .iri _ _, _, ⟨_, rfl, h⟩ => resolveIri_ne_here h
  | .lit _ _, _, ⟨_, rfl, _⟩ => trivial

theorem nodeT.below {w : W} (hw : w.Ok) {nt : Query.NameTable} : ∀ {n : Node} {t : QTerm}, nodeT w nt n t → Below w.s.next t
  | .var _ _, _, ⟨_, rfl, n⟩ => .var (hw.bnd _ _ n)
  | .iri _ _, _, ⟨_, rfl, _⟩ | .lit _ _, _, ⟨_, rfl, _⟩ => fun v h => by simp [termVars] at h

/-- The solution `ν` has the values of `ρ` for the variables `vs`. -/
def Reads (w : W) (ρ : Nat → Term) (ν : Sol) (vs : List String) : Prop := ∀ v ∈ vs, ∀ x, Named w v x → at_ ν v = some (ρ x)

theorem nodeT.val {w : W} {c : Ctx} {n : Node} {t : QTerm} (h : nodeT w c.nt n t) {ρ : Nat → Term} {ν : Sol}
    (hr : Reads w ρ ν (nodeVars n)) : nodeVal c ν n = some (tval ρ t) := by
  cases n with
  | var v sp => obtain ⟨x, rfl, n⟩ := h; exact hr v (by simp [nodeVars]) x n
  | iri s sp => obtain ⟨x, rfl, h⟩ := h; simp [nodeVal, h, tval]
  | lit l sp => obtain ⟨x, rfl, h⟩ := h; simp [nodeVal, litTerm, h, tval]

/-- A pattern that holds binds all its variables. -/
theorem TripleHolds.bound {c : Ctx} {g : List Triple} {ν : Sol} {s : Node} {vb : Verb} {o : Node} (h : TripleHolds c g ν s vb o) :
    ∀ v ∈ nodeVars s ++ verbVars vb ++ nodeVars o, ∃ t, at_ ν v = some t := by
  have nd : ∀ {n : Node} {t : Term}, nodeVal c ν n = some t → ∀ v ∈ nodeVars n, ∃ t, at_ ν v = some t := by
    intro n t h v hv
    cases n with
    | var u sp => simp only [nodeVars, List.mem_singleton] at hv; subst hv; exact ⟨t, h⟩
    | _ => simp [nodeVars] at hv
  intro v hv
  simp only [List.mem_append] at hv
  cases vb with
  | a sp =>
    obtain ⟨_, _, _, h1, h2⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nd h1 v hv
    · simp [verbVars] at hv
    · exact nd h2 v hv
  | var u sp =>
    obtain ⟨_, _, _, _, h1, h2, h3⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nd h1 v hv
    · simp only [verbVars, List.mem_singleton] at hv; subst hv; exact ⟨_, h2⟩
    · exact nd h3 v hv
  | path p =>
    obtain ⟨_, _, _, h1, h2⟩ := h
    rcases hv with (hv | hv) | hv
    · exact nd h1 v hv
    · simp [verbVars] at hv
    · exact nd h2 v hv

/-! ## The goals of a pattern -/

/-- The goals of a pattern hold under some valuation that keeps the named variables and those made
before exactly when the solution with its values satisfies the pattern. -/
def GoalsMean (V : List Element) (D : Den) (sc : Scope) (c : Ctx) (g : List Triple) (N : Nat) (w : W) (s : Node) (vb : Verb) (o : Node)
    (gs : List Goal) : Prop :=
  ∀ (ρ : Nat → Term) (ν : Sol), Reads w ρ ν (nodeVars s ++ verbVars vb ++ nodeVars o) →
    ((∃ ρ', (∀ x, x < N ∨ (∃ v, Named w v x) → ρ' x = ρ x) ∧ GSatL V D sc ρ' gs) ↔ TripleHolds c g ν s vb o)

section
variable {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {c : Ctx} {classes : List Id}

theorem linkTriples_typ {t : Triple} (h : t ∈ linkTriples V sc) : t.p ≠ .typ := fun e => by
  obtain ⟨_, _, _, _, h⟩ := mem_linkTriples.mp h; rw [h] at e; cases e

theorem goals_typing (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) {w : W} {s : Node} {sp sp' : Span} {i : String}
    {st : QTerm} {x : Id} (hs : nodeT w env.nt s st) (hx : resolveIri env.nt i = .ok x) (hm : x ∈ classes) {N : Nat} :
    GoalsMean V D sc c (Metastrudel.Frontend.triples V sc classes) N w s (.a sp) (.iri i sp') [elGoal st, ofGoal st x] := by
  intro ρ ν hr
  have e1 : nodeVal c ν s = some (tval ρ st) := nodeT.val (by rw [hc.nt]; exact hs) fun v hv => hr v (by simp [hv])
  have e2 : nodeVal c ν (.iri i sp') = some (.ref x) := by simp [nodeVal, hc.nt, hx]
  have key : ∀ ρ', tval ρ' st = tval ρ st → (GSatL V D sc ρ' [elGoal st, ofGoal st x] ↔
      TripleHolds c (Metastrudel.Frontend.triples V sc classes) ν s (.a sp) (.iri i sp')) := fun ρ' h => by
    rw [typing_sat hf hs.arg (resolveIri_ne_here hx) hm, h]
    simp only [TripleHolds, e1, e2, Option.some.injEq]
    exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  constructor
  · rintro ⟨ρ', h1, h2⟩
    refine (key ρ' ?_).mp h2
    cases s with
    | var v sp => obtain ⟨y, rfl, n⟩ := hs; exact h1 y (Or.inr ⟨v, n⟩)
    | iri _ _ => obtain ⟨_, rfl, _⟩ := hs; rfl
    | lit _ _ => obtain ⟨_, rfl, _⟩ := hs; rfl
  · intro h; exact ⟨ρ, fun _ _ => rfl, (key ρ rfl).mpr h⟩

theorem nodeT.same {w : W} {nt : Query.NameTable} {n : Node} {t : QTerm} (h : nodeT w nt n t) {ρ ρ' : Nat → Term}
    (he : ∀ x, (∃ v, Named w v x) → ρ' x = ρ x) : tval ρ' t = tval ρ t := by
  cases n with
  | var v sp => obtain ⟨y, rfl, n⟩ := h; exact he y ⟨v, n⟩
  | iri _ _ => obtain ⟨_, rfl, _⟩ := h; rfl
  | lit _ _ => obtain ⟨_, rfl, _⟩ := h; rfl

theorem goals_varPred (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) {w : W} {s o : Node} {sp : Span} {v : String}
    {st ot : QTerm} {x : Nat} (hs : nodeT w env.nt s st) (ho : nodeT w env.nt o ot) (hx : Named w v x) {N : Nat} :
    GoalsMean V D sc c (Metastrudel.Frontend.triples V sc classes) N w s (.var v sp) o
      (if isVal st then failWith [.var x, ot] else [varPredGoal (.var x) st ot]) := by
  intro ρ ν hr
  have e1 : nodeVal c ν s = some (tval ρ st) := nodeT.val (by rw [hc.nt]; exact hs) fun v hv => hr v (by simp [hv])
  have e2 : nodeVal c ν o = some (tval ρ ot) := nodeT.val (by rw [hc.nt]; exact ho) fun v hv => hr v (by simp [hv])
  have e3 : at_ ν v = some (ρ x) := hr v (by simp [verbVars]) x hx
  split
  · rename_i hv
    refine iff_of_false (fun ⟨ρ', _, h⟩ => fail_sat hf h.1) ?_
    rintro ⟨t, _, _, _, h, _⟩
    rw [e1] at h
    cases st <;> simp_all [isVal, tval]
  · have key : ∀ ρ', (∀ y, y < N ∨ (∃ v, Named w v y) → ρ' y = ρ y) → (GSatL V D sc ρ' [varPredGoal (.var x) st ot] ↔
        TripleHolds c (Metastrudel.Frontend.triples V sc classes) ν s (.var v sp) o) := fun ρ' h => by
      have h' := fun y hy => h y (Or.inr hy)
      simp only [GSatL, and_true]
      rw [varPredGoal_sat hf (show Arg (.var x) from trivial) hs.arg ho.arg, hs.same h', ho.same h', show tval ρ' (.var x) = ρ x from h' x ⟨v, hx⟩]
      simp only [TripleHolds, e1, e2, e3, Option.some.injEq, Metastrudel.Frontend.triples, List.mem_append]
      constructor
      · rintro ⟨t, ht, ty, h1, h2, h3, h4⟩; exact ⟨t, Or.inl ht, ty, h1, h3, h2, h4⟩
      · rintro ⟨t, ht, ty, h1, h2, h3, h4⟩
        rcases ht with ht | ht
        · exact ⟨t, ht, ty, h1, h3, h2, h4⟩
        · simp only [typeTriples, List.mem_flatMap, List.mem_map] at ht
          obtain ⟨_, _, _, _, rfl⟩ := ht; cases h1
    exact ⟨fun ⟨ρ', h1, h2⟩ => (key ρ' h1).mp h2, fun h => ⟨ρ, fun _ _ => rfl, (key ρ fun _ _ => rfl).mpr h⟩⟩

theorem goals_path (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hsc : isContextB V sc = true) (hc : CtxOk V env c)
    {w w' : W} (hw : w.Ok) {s o : Node} {p : Path} (hp : PathOk env.nt p) {st ot : QTerm} (hs : nodeT w env.nt s st) (ho : nodeT w env.nt o ot)
    {gs : List Goal} (e : ((trPath p st ot).run env).run w.s = (gs, w'.s)) (hF : w'.s.defs.toList <+: F) :
    GoalsMean V D sc c (Metastrudel.Frontend.triples V sc classes) w.s.next w' s (.path p) o gs := by
  intro ρ ν hr
  have nm : ∀ v x, Named w' v x ↔ Named w v x := fun v x => by
    have := trPath_names env p st ot w.s; rw [e] at this; unfold Named; rw [this]
  have hr' : Reads w ρ ν (nodeVars s ++ verbVars (.path p) ++ nodeVars o) := fun v hv x n => hr v hv x ((nm v x).mpr n)
  have e1 : nodeVal c ν s = some (tval ρ st) := nodeT.val (by rw [hc.nt]; exact hs) fun v hv => hr' v (by simp [hv])
  have e2 : nodeVal c ν o = some (tval ρ ot) := nodeT.val (by rw [hc.nt]; exact ho) fun v hv => hr' v (by simp [hv])
  have key := trPath_sat hD hf hsc hc (classes := classes) p st ot w.s hp hs.arg ho.arg (hs.below hw) (ho.below hw) (by rw [e]; exact hF) ρ
  rw [e] at key
  have r : TripleHolds c (Metastrudel.Frontend.triples V sc classes) ν s (.path p) o ↔
      (tval ρ st, tval ρ ot) ∈ pathPairs c (Metastrudel.Frontend.triples V sc classes) p := by
    simp only [TripleHolds, e1, e2, Option.some.injEq]
    exact ⟨fun ⟨_, _, h, h1, h2⟩ => by rw [h1, h2]; exact h, fun h => ⟨_, _, h, rfl, rfl⟩⟩
  rw [r, ← key]
  refine exists_congr fun ρ' => and_congr_left fun _ => ⟨fun h x hx => h x (Or.inl hx), fun h x hx => ?_⟩
  rcases hx with hx | ⟨v, n⟩
  · exact h x hx
  · exact h x (hw.bnd v x ((nm v x).mp n))

/-! ## The element -/

theorem lookup_tab (f : String → Term) (v : String) : ∀ vs : List String,
    List.lookup v (vs.map fun v => (v, f v)) = if v ∈ vs then some (f v) else none
  | [] => by simp
  | u :: vs => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : v = u
    · subst e; simp
    · simp only [beq_eq_false_iff_ne.mpr e, lookup_tab f v vs, List.mem_cons, e, false_or]

theorem named_ext {w : W} (hw : w.Ok) (ρ : Nat → Term) (μ : Sol) (vs : List String) :
    ∃ ρ' : Nat → Term, (∀ v ∈ vs, ∀ x, Named w v x → ρ' x = hold μ v) ∧ ∀ x, (∀ v ∈ vs, ¬ Named w v x) → ρ' x = ρ x := by
  refine ⟨fun x => match nm w.s x with
    | some v => if v ∈ vs then hold μ v else ρ x
    | none => ρ x, fun v hv x n => ?_, fun x h => ?_⟩
  · simp only [(nm_iff hw).mpr n, hv, ite_true]
  · dsimp only
    split
    · rename_i v e
      split
      · rename_i hv; exact absurd ((nm_iff hw).mp e) (h v hv)
      · rfl
    · rfl

/-- **Adding goals that mean `P`** to a group whose solutions `G'` extends by `P`: `P` speaks of the
variables `vs`, which are bound in every new solution. -/
theorem GS.extend {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (le : W.Le w w') {acc gs : List Goal} {fe : FEnv} {G G' : List Sol}
    (h : GS V D sc w acc fe G) (hf : FeOk w fe) (hu : ∀ x ∈ goalsV acc, VarIn w fe x) {vs : List String} {N : Nat} (hN : w.s.next ≤ N)
    (hc : Clear fe vs) (hn : ∀ v ∈ vs, ∃ x, Named w' v x) {P : Sol → Prop}
    (m : ∀ (ρ : Nat → Term) (ν : Sol), Reads w' ρ ν vs → ((∃ ρ', (∀ x, x < N ∨ (∃ v, Named w' v x) → ρ' x = ρ x) ∧ GSatL V D sc ρ' gs) ↔ P ν))
    (h1 : ∀ μ ∈ G, ∀ ν, SolLe μ ν → P ν → ∃ μ' ∈ G', SolLe μ' ν ∧ Extends μ μ' vs ∧ ∀ v ∈ vs, ∃ t, at_ μ' v = some t)
    (h2 : ∀ μ' ∈ G', ∃ μ ∈ G, Extends μ μ' vs ∧ (∀ v ∈ vs, ∃ t, at_ μ' v = some t) ∧ P μ') :
    GS V D sc w' (acc ++ gs) (addCertain fe vs) G' := by
  have look : ∀ v f, List.lookup v (addCertain fe vs) = some f → (List.lookup v fe = some f) ∨ (f = tt ∧ v ∈ vs ∧ List.lookup v fe = none) := by
    intro v f l
    rw [lookup_addCertain] at l
    cases e : List.lookup v fe with
    | some f' => rw [e] at l; exact Or.inl l
    | none =>
      rw [e, Option.none_or] at l
      split at l
      · rename_i hv; cases l; exact Or.inr ⟨rfl, hv, rfl⟩
      · cases l
  have hout : ∀ v, (addCertain fe vs).has v = false → fe.has v = false ∧ v ∉ vs := fun v hv => by
    rw [has_false, lookup_addCertain] at hv
    cases e : List.lookup v fe with
    | some f' => rw [e] at hv; simp at hv
    | none =>
      rw [e, Option.none_or] at hv
      exact ⟨has_false.mpr e, fun hm => by rw [ite_eq_left hm] at hv; cases hv⟩
  -- a triple variable the group already has is bound
  have bnd : ∀ {ρ μ}, Rep w fe ρ μ → ∀ v ∈ vs, fe.has v = true → ∃ t, at_ μ v = some t := fun r v hv hh => by
    obtain ⟨f, l⟩ := has_iff.mp hh
    have := hc v hv f l; subst this; exact r.sure l
  refine ⟨fun ρ hρ => ?_, fun μ' hm => ?_, fun μ' hm => ?_⟩
  · rw [gsatL_append] at hρ
    obtain ⟨μ, hμ, r⟩ := h.sound ρ hρ.1
    let ν : Sol := μ ++ vs.map fun v => (v, ρ (valOf w'.s v))
    have atν : ∀ v, at_ ν v = (at_ μ v).or (if v ∈ vs then some (ρ (valOf w'.s v)) else none) := fun v => by
      show List.lookup v (μ ++ _) = _; rw [lookup_append, lookup_tab]
    have rd : Reads w' ρ ν vs := fun v hv x n => by
      rw [atν, ite_eq_left hv, n.val]
      cases e : at_ μ v with
      | none => rfl
      | some t =>
        have hh : fe.has v = true := by
          cases hh : fe.has v with
          | true => rfl
          | false => rw [r.out v hh] at e; cases e
        have := (r.le le).val hh n
        rw [this]; simp [hold, e]
    have th := (m ρ ν rd).mp ⟨ρ, fun _ _ => rfl, hρ.2⟩
    obtain ⟨μ', hm, hle, ex, bd⟩ := h1 μ hμ ν (fun v u hu => by rw [atν, hu]; rfl) th
    have atμ' : ∀ v ∈ vs, ∀ x, Named w' v x → at_ μ' v = some (ρ x) := fun v hv x n => by
      obtain ⟨t, ht⟩ := bd v hv
      have := hle v t ht; rw [rd v hv x n] at this; rw [ht, this]
    refine ⟨μ', hm, fun v hv => ?_, fun v f l => ?_⟩
    · obtain ⟨o1, o2⟩ := hout v hv
      rw [ex.same v o2]; exact r.out v o1
    · by_cases hv : v ∈ vs
      · obtain ⟨x, n⟩ := hn v hv
        have a := atμ' v hv x n
        refine ⟨x, n, by simp [hold, a], ?_⟩
        rcases look v f l with l' | ⟨rfl, _, _⟩
        · rw [hc v hv f l']; exact mark_tt.mpr ⟨_, a⟩
        · exact mark_tt.mpr ⟨_, a⟩
      · rcases look v f l with l' | ⟨_, o2, _⟩
        · obtain ⟨x, n, k1, k2⟩ := (r.le le).ent v f l'
          have := ex.same v hv
          exact ⟨x, n, by rw [k1]; simp only [hold, this], by rw [k2]; simp only [mark, this]⟩
        · exact absurd o2 hv
  · obtain ⟨μ, hμ, ex, bd, th⟩ := h2 μ' hm
    obtain ⟨ρ0, h0, r0⟩ := h.compl μ hμ
    obtain ⟨ρ1, e1, e2⟩ := named_ext hw' ρ0 μ' vs
    have rd : Reads w' ρ1 μ' vs := fun v hv x n => by
      obtain ⟨t, ht⟩ := bd v hv
      rw [e1 v hv x n, ht]; simp [hold, ht]
    obtain ⟨ρ2, e3, g2⟩ := (m ρ1 μ' rd).mpr th
    have old : ∀ x, VarIn w fe x → ρ2 x = ρ0 x := fun x hx => by
      rw [e3 x (Or.inl (Nat.lt_of_lt_of_le hx.1 hN))]
      by_cases k : ∃ v ∈ vs, Named w' v x
      · obtain ⟨v, hv, n⟩ := k
        have n0 := le.old v x n hx.1
        have hh := hx.2 v n0
        obtain ⟨t, ht⟩ := bnd r0 v hv hh
        rw [e1 v hv x n, r0.val hh n0]; simp only [hold, ex.le v t ht, ht]
      · exact e2 x fun v hv n => k ⟨v, hv, n⟩
    refine ⟨ρ2, ?_, fun v hv => ?_, fun v f l => ?_⟩
    · rw [gsatL_append]
      exact ⟨(gsatL_congr acc sc fun x hx => old x (hu x hx)).mpr h0, g2⟩
    · obtain ⟨o1, o2⟩ := hout v hv
      rw [ex.same v o2]; exact r0.out v o1
    · by_cases hv : v ∈ vs
      · obtain ⟨x, n⟩ := hn v hv
        have a := rd v hv x n
        refine ⟨x, n, by rw [e3 x (Or.inr ⟨v, n⟩)]; simp [hold, a], ?_⟩
        rcases look v f l with l' | ⟨rfl, _, _⟩
        · rw [hc v hv f l']; exact mark_tt.mpr ⟨_, a⟩
        · exact mark_tt.mpr ⟨_, a⟩
      · rcases look v f l with l' | ⟨_, o2, _⟩
        · have hh := has_iff.mpr ⟨f, l'⟩
          obtain ⟨x, n, k1, k2⟩ := r0.ent v f l'
          have := ex.same v hv
          refine ⟨x, n.le le, by rw [old x (VarIn.named hw n hh), k1]; simp only [hold, this], ?_⟩
          rw [show mark μ' v = mark μ v by simp only [mark, this], ← k2]
          rcases hf.flag l' with rfl | ⟨b, rfl⟩
          · rfl
          · obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hf.look l'
            · simp [tt] at e
            · cases e; exact old b (VarIn.fr hw k)
        · exact absurd o2 hv
  · obtain ⟨μ, hμ, ex, _⟩ := h2 μ' hm
    exact ex.func (h.func μ hμ)
/-- **Adding goals that mean a triple pattern** to a group extends its solutions by the pattern. -/
theorem GS.triple {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (le : W.Le w w') {acc gs : List Goal} {fe : FEnv} {G : List Sol}
    (h : GS V D sc w acc fe G) (hf : FeOk w fe) {pre : List Goal} (gi : GI w pre acc fe) {s o : Node} {vb : Verb} {N : Nat} (hN : w.s.next ≤ N)
    (hc : Clear fe (nodeVars s ++ verbVars vb ++ nodeVars o)) (hn : ∀ v ∈ nodeVars s ++ verbVars vb ++ nodeVars o, ∃ x, Named w' v x)
    {g : List Triple} (m : GoalsMean V D sc c g N w' s vb o gs) :
    GS V D sc w' (acc ++ gs) (addCertain fe (nodeVars s ++ verbVars vb ++ nodeVars o)) (G.flatMap fun μ => evalTriple c g μ s vb o) := by
  refine h.extend hw hw' le hf (fun x hx => gi.vs x (on_goalsV gi.on x hx)) hN hc hn m (fun μ hμ ν hle th => ?_) fun μ' hm => ?_
  · obtain ⟨μ', hm, hle⟩ := evalTriple_complete hle th
    obtain ⟨ex, th'⟩ := evalTriple_sound hm
    exact ⟨μ', List.mem_flatMap.mpr ⟨μ, hμ, hm⟩, hle, ex, th'.bound⟩
  · obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨ex, th⟩ := evalTriple_sound hm
    exact ⟨μ, hμ, ex, th.bound, th⟩
end

end Metastrudel.Frontend.Sparql
