import Metastrudel.Frontend.Sparql.SemCall
import Metastrudel.Frontend.Sparql.Ref

/-!
# Triple patterns mean what the reference says

Task 4.1 (add-query-frontends-proofs), part B: the goals of a Link pattern, a variable
predicate and a typing pattern hold exactly when the RDF projection of the scope has the
triple.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Query (Goal Clause Slot)

theorem end_get {s : Scope} {ρ : Nat → Term} {t : QTerm} (h : Arg t) :
    (lowerSlot (slotOf t)).get s (tot ρ) = some (tval ρ t) := by
  cases t with
  | var i => rfl
  | val v => rfl
  | const x => simp only [slotOf, lowerSlot, lowerConst, ite_eq_right h, DTerm.get, tval]
  | _ => exact h.elim

theorem end_opt {s : Scope} {ρ : Nat → Term} {t : QTerm} (h : Arg t) (u : Term) :
    optSat s (tot ρ) (some (lowerSlot (slotOf t))) u ↔ tval ρ t = u := by
  simp only [optSat, Option.some.injEq, forall_eq', end_get h]

theorem optSat_none {s : Scope} {τ : Eval.Subst} {u : Term} : optSat s τ none u ↔ True := by simp [optSat]

theorem fail_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) :
    ¬ GSat V D s ρ failG := by
  simp only [failG, GSat, not_exists, not_and]
  intro l hl
  have : l = .call Eval.Builtin.fail [] := by
    have : lowerCall Eval.Builtin.fail [] = .ok (.call Eval.Builtin.fail []) := by rfl
    rw [this] at hl; exact (Except.ok.inj hl).symm
  subst this
  simp only [LeafSat]
  rw [ite_eq_right (by decide)]
  rintro ⟨ts, h, _⟩; exact hf _ _ h

theorem mem_linkTriples {V : List Element} {s : Scope} {t : Triple} :
    t ∈ linkTriples V s ↔ ∃ e ∈ V, Metastrudel.inScope V s e.id = true ∧ e.link = some (t.s, t.o) ∧ t.p = .link e.type := by
  simp only [linkTriples, List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split
  · rename_i h
    simp only [Option.map_eq_some_iff, h, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, h1, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, by cases t; simp_all⟩
  · rename_i h; simp [h]

/-- A Link pattern with a constant type reads the Links of the scope, subtypes included. -/
theorem linkGoal_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts)
    {p : Id} (hp : p ≠ Eval.Builtin.here) {a b : QTerm} (ha : Arg a) (hb : Arg b) :
    GSat V D s ρ (linkGoal p a b) ↔ ∃ t ∈ linkTriples V s, ∃ ty, t.p = .link ty ∧ p ∈ PS.supers V ty ∧
      tval ρ a = .ref t.s ∧ tval ρ b = t.o := by
  unfold linkGoal
  split
  · rename_i hv
    refine iff_of_false (fail_sat hf) ?_
    rintro ⟨t, _, _, _, _, h, _⟩
    cases a <;> simp_all [isVal, tval]
  · simp only [GSat, LeafSat, lowerMatch, Option.map_none, Option.map_some, MatchSat, optSat_none, true_and, ite_true,
      factsV, List.mem_filter, Bool.and_true, Option.some.injEq, forall_eq', mem_linkTriples]
    constructor
    · rintro ⟨e, ⟨he, hs⟩, hl, x, hx, h⟩
      cases hk : e.link with
      | none => simp [hk] at hl
      | some k =>
        obtain ⟨sub, ob⟩ := k
        simp only [hk, end_opt ha, end_opt hb] at hl
        have : x = p := by simpa [lowerSlot, lowerConst, hp, DTerm.get] using h.symm
        exact ⟨⟨sub, .link e.type, ob⟩, ⟨e, he, hs, hk, rfl⟩, _, rfl, this ▸ hx, hl⟩
    · rintro ⟨t, ⟨e, he, hs, hk, hp'⟩, ty, h1, h2, h3⟩
      rw [hp'] at h1; cases h1
      refine ⟨e, ⟨he, hs⟩, ?_, p, h2, by simp [lowerSlot, lowerConst, hp, DTerm.get]⟩
      simp only [hk, end_opt ha, end_opt hb]; exact h3

/-- A Link pattern with a variable type binds the declared type. -/
theorem varPredGoal_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts)
    {p a b : QTerm} (hp : Arg p) (ha : Arg a) (hb : Arg b) :
    GSat V D s ρ (varPredGoal p a b) ↔ ∃ t ∈ linkTriples V s, ∃ ty, t.p = .link ty ∧ tval ρ p = .ref ty ∧
      tval ρ a = .ref t.s ∧ tval ρ b = t.o := by
  unfold varPredGoal
  split
  · rename_i hv
    refine iff_of_false (fail_sat hf) ?_
    rintro ⟨t, _, _, _, _, h, _⟩
    cases a <;> simp_all [isVal, tval]
  · simp only [GSat, LeafSat, lowerMatch, Option.map_none, Option.map_some, MatchSat, optSat_none, true_and, Bool.false_eq_true,
      ite_false, factsV, List.mem_filter, Bool.and_eq_true, end_opt hp, mem_linkTriples]
    constructor
    · rintro ⟨e, ⟨he, hs, _⟩, hl, h⟩
      cases hk : e.link with
      | none => simp [hk] at hl
      | some k =>
        obtain ⟨sub, ob⟩ := k
        simp only [hk, end_opt ha, end_opt hb] at hl
        exact ⟨⟨sub, .link e.type, ob⟩, ⟨e, he, hs, hk, rfl⟩, _, rfl, h, hl⟩
    · rintro ⟨t, ⟨e, he, hs, hk, hp'⟩, ty, h1, h2, h3⟩
      rw [hp'] at h1; cases h1
      refine ⟨e, ⟨he, hs, by simp [Element.isLink, hk]⟩, ?_, h2⟩
      simp only [hk, end_opt ha, end_opt hb]; exact h3

/-- A member of the scope. -/
theorem elGoal_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts)
    {a : QTerm} (ha : Arg a) :
    GSat V D s ρ (elGoal a) ↔ ∃ e ∈ V, Metastrudel.inScope V s e.id = true ∧ tval ρ a = .ref e.id := by
  unfold elGoal
  split
  · rename_i hv
    refine iff_of_false (fail_sat hf) ?_
    rintro ⟨t, _, _, h⟩
    cases a <;> simp_all [isVal, tval]
  · simp only [GSat, LeafSat, lowerMatch, Option.map_none, Option.map_some, MatchSat, optSat_none, true_and, Bool.false_eq_true,
      ite_false, factsV, List.mem_filter, Bool.and_true, end_opt ha, and_true]
    constructor
    · rintro ⟨e, ⟨he, hs⟩, h, _⟩; exact ⟨e, he, hs, h⟩
    · rintro ⟨e, he, hs, h⟩; exact ⟨e, ⟨he, hs⟩, h, by split <;> simp⟩

theorem arg_lower {t : QTerm} (h : Arg t) (s : Scope) (ρ : Nat → Term) :
    ∃ d, lowerTerm t = .ok d ∧ d.get s (tot ρ) = some (tval ρ t) := by
  cases t with
  | var i => exact ⟨_, rfl, rfl⟩
  | val v => exact ⟨_, rfl, rfl⟩
  | const x => exact ⟨.ref x, by simp only [lowerTerm, lowerConst, ite_eq_right (show ¬ x = Eval.Builtin.here from h)]; rfl, rfl⟩
  | _ => exact h.elim

/-- The typing goal is derived typing in the scope. -/
theorem ofGoal_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} {a : QTerm} (ha : Arg a) {c : Id}
    (hc : c ≠ Eval.Builtin.here) : GSat V D s ρ (ofGoal a c) ↔ ofBV V s (tval ρ a) c = true := by
  obtain ⟨d, h1, h2⟩ := arg_lower ha s ρ
  have hm : [Query.Term.const Eval.Builtin.here, a, .const c].mapM lowerTerm = .ok [.here, d, .ref c] := by
    have e1 : lowerTerm (.const Eval.Builtin.here) = .ok .here := rfl
    have e2 : lowerTerm (.const c) = .ok (.ref c) := by simp only [lowerTerm, lowerConst, ite_eq_right hc]; rfl
    simp only [List.mapM_cons, List.mapM_nil, e1, e2, h1]; rfl
  have hl : lowerCall Eval.Builtin.of [Query.Term.const Eval.Builtin.here, a, .const c] = .ok (.call Eval.Builtin.of [.here, d, .ref c]) := by
    rw [lowerCall_of_ok _ _ _ hm, ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
  simp only [ofGoal, GSat, hl, Except.ok.injEq, exists_eq_left', LeafSat, ite_true, OfSat, h2, Option.some.injEq]
  constructor
  · rintro ⟨_, _, ty, rfl, rfl, h3, h4⟩
    simp only [DTerm.get, Option.some.injEq, Term.ref.injEq] at h3
    exact h3 ▸ h4
  · intro h; exact ⟨s, _, c, rfl, rfl, rfl, h⟩

/-- A class pattern reads the typing triples of the projection. -/
theorem typing_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts)
    {a : QTerm} (ha : Arg a) {c : Id} (hc : c ≠ Eval.Builtin.here) {classes : List Id} (hm : c ∈ classes) :
    GSatL V D s ρ [elGoal a, ofGoal a c] ↔
      ∃ t ∈ Metastrudel.Frontend.triples V s classes, t.p = .typ ∧ tval ρ a = .ref t.s ∧ t.o = .ref c := by
  simp only [GSatL, and_true, elGoal_sat hf ha, ofGoal_sat ha hc, Metastrudel.Frontend.triples, List.mem_append]
  constructor
  · rintro ⟨⟨e, he, hs, h1⟩, h2⟩
    refine ⟨⟨e.id, .typ, .ref c⟩, Or.inr ?_, rfl, h1, rfl⟩
    simp only [typeTriples, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true]
    exact ⟨c, hm, e, ⟨he, hs, h1 ▸ h2⟩, rfl⟩
  · rintro ⟨t, h | h, h1, h2, h3⟩
    · obtain ⟨e, _, _, _, h4⟩ := mem_linkTriples.mp h
      rw [h4] at h1; cases h1
    · simp only [typeTriples, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true] at h
      obtain ⟨c', _, e, ⟨he, hs, ho⟩, rfl⟩ := h
      simp only [Term.ref.injEq] at h3; subst h3
      exact ⟨⟨e, he, hs, h2⟩, h2 ▸ ho⟩

/-! ## Paths -/

/-- Every IRI of a path denotes an Element. -/
def PathOk (nt : Query.NameTable) : Path → Prop
  | .iri s _ => ∃ x, resolveIri nt s = .ok x
  | .inv p => PathOk nt p
  | .seq p q | .alt p q => PathOk nt p ∧ PathOk nt q

/-- The reference reads the same names and supertypes. -/
structure CtxOk (V : List Element) (env : Sparql.Env) (c : Ref.Ctx) : Prop where
  nt : c.nt = env.nt
  supers : ∀ t, c.supers t = PS.supers V t

theorem mem_pairs_iri {V : List Element} {env : Sparql.Env} {c : Ref.Ctx} (hc : CtxOk V env c) {s : Scope} {classes : List Id}
    {n : String} {sp : Span} {p : Id} (hp : resolveIri env.nt n = .ok p) {x y : Term} :
    (x, y) ∈ Ref.pathPairs c (Metastrudel.Frontend.triples V s classes) (.iri n sp) ↔
      ∃ t ∈ linkTriples V s, ∃ ty, t.p = .link ty ∧ p ∈ PS.supers V ty ∧ x = .ref t.s ∧ y = t.o := by
  simp only [Ref.pathPairs, hc.nt, hp, List.mem_filterMap, Metastrudel.Frontend.triples, List.mem_append, or_and_right, exists_or, hc.supers]
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · split at h
      · rename_i ty hty
        split at h
        · rename_i hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨t, ht, ty, hty, by simpa using hm, h.1.symm, h.2.symm⟩
        · cases h
      · cases h
    · simp only [typeTriples, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨_, _, _, _, rfl⟩ := ht
      cases h
  · rintro ⟨t, ht, ty, h1, h2, rfl, rfl⟩
    exact Or.inl ⟨t, ht, by simp [h1, h2]⟩

/-- Every variable of `t` was made before `n`. -/
def Below (n : Nat) (t : QTerm) : Prop := ∀ v ∈ termVars t, v < n

theorem Below.mono {n m : Nat} {t : QTerm} (h : Below n t) (hm : n ≤ m) : Below m t := fun v hv => Nat.lt_of_lt_of_le (h v hv) hm
theorem Below.var {n i : Nat} (h : i < n) : Below n (.var i) := fun v hv => by
  simp only [termVars, List.mem_singleton] at hv; exact hv ▸ h

theorem tval_congr {ρ ρ' : Nat → Term} {n : Nat} {t : QTerm} (h : Below n t) (he : ∀ v < n, ρ' v = ρ v) : tval ρ' t = tval ρ t := by
  cases t with
  | var i => exact he i (h i (by simp [termVars]))
  | _ => rfl

theorem goalsV_link (p : Id) (a b : QTerm) : ∀ v ∈ goalsV [linkGoal p a b], v ∈ termVars a ∨ v ∈ termVars b := by
  intro v hv
  unfold linkGoal at hv
  split at hv
  · simp [failG, goalsV, goalV] at hv
  · cases a <;> cases b <;> simp_all [goalsV, goalV, slotsVars, slotVars, slotOf, termVars]

/-- The variables of a path's goals: those of its ends, and new ones. -/
theorem trPath_vars (env : Sparql.Env) : ∀ (p : Path) (a b : QTerm) (st : TS), Below st.next a → Below st.next b →
    ∀ v ∈ goalsV (((trPath p a b).run env).run st).1, (v ∈ termVars a ∨ v ∈ termVars b) ∨
      (st.next ≤ v ∧ v < (((trPath p a b).run env).run st).2.next)
  | .iri n _, a, b, st, _, _, v, hv => by
    left
    simp only [trPath, run_bind, run_pure] at hv
    split at hv
    · cases b <;> simp [failG, goalsV, goalV, elGoal, isVal, slotsVars, slotVars, slotOf, termVars] at hv ⊢
      exact Or.inr hv
    · exact goalsV_link _ _ _ v hv
  | .inv p, a, b, st, ha, hb, v, hv => (trPath_vars env p b a st hb ha v hv).imp Or.symm id
  | .seq p q, a, b, st, ha, hb, v, hv => by
    simp only [trPath, run_bind, run_fresh, run_pure, goalsV_append, List.mem_append] at hv ⊢
    have g1 := (pres_trPath p a (.var st.next) env { st with next := st.next + 1 }).next
    have g2 := (pres_trPath q (.var st.next) b env (((trPath p a (.var st.next)).run env).run { st with next := st.next + 1 }).2).next
    simp only at g1
    rcases hv with hv | hv
    · rcases trPath_vars env p a (.var st.next) { st with next := st.next + 1 } (ha.mono (Nat.le_succ _)) (.var (Nat.lt_succ_self _)) v hv
        with (h | h) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h)
      · simp only [termVars, List.mem_singleton] at h; subst h; right; omega
      · simp only at h1; right; omega
    · rcases trPath_vars env q (.var st.next) b _ (.var (by omega)) (hb.mono (by omega)) v hv with (h | h) | ⟨h1, h2⟩
      · simp only [termVars, List.mem_singleton] at h; subst h; right; omega
      · exact Or.inl (Or.inr h)
      · right; omega
  | .alt p q, a, b, st, _, _, v, hv => by
    left
    simp only [trPath, run_bind, run_pure, callDef, goalsV, goalV, List.append_nil, List.flatMap_cons, List.flatMap_nil,
      List.mem_append] at hv
    exact hv

theorem defs_at {st st' : TS} {F : List PDef} {d : PDef} (h : st'.defs = st.defs.push d) (hF : st'.defs.toList <+: F) :
    F[st.defs.size]? = some d := by
  obtain ⟨l, rfl⟩ := hF
  rw [h, Array.toList_push, List.append_assoc, List.getElem?_append_right (by simp)]
  simp

/-- **A path** has a valuation for its goals exactly when the reference has its ends as a pair. -/
theorem trPath_sat {V : List Element} {D : Den} {F : List PDef} (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts)
    {s : Scope} (hs : isContextB V s = true) {env : Sparql.Env} {c : Ref.Ctx} (hc : CtxOk V env c) {classes : List Id} :
    ∀ (p : Path) (a b : QTerm) (st : TS), PathOk env.nt p → Arg a → Arg b → Below st.next a → Below st.next b →
      (((trPath p a b).run env).run st).2.defs.toList <+: F → ∀ ρ : Nat → Term,
      ((∃ ρ', (∀ v < st.next, ρ' v = ρ v) ∧ GSatL V D s ρ' (((trPath p a b).run env).run st).1) ↔
        (tval ρ a, tval ρ b) ∈ Ref.pathPairs c (Metastrudel.Frontend.triples V s classes) p)
  | .iri n sp, a, b, st, ⟨x, hx⟩, ha, hb, la, lb, _, ρ => by
    have hid : ((iriId n).run env).run st = (x, st) := by simp only [iriId, run_bind]; show (((match resolveIri env.nt n with | .ok x => pure x | .error _ => pure 0 : TM Id).run env).run st) = _; rw [hx]; rfl
    rw [mem_pairs_iri hc hx]
    simp only [trPath, run_bind, hid, run_pure]
    split
    · rename_i hv
      refine iff_of_false (fun ⟨ρ', _, h⟩ => fail_sat hf h.1) ?_
      rintro ⟨t, _, _, _, _, h, _⟩
      cases a <;> simp_all [isVal, tval]
    · simp only [GSatL, and_true, linkGoal_sat hf (resolveIri_ne_here hx) ha hb]
      constructor
      · rintro ⟨ρ', he, h⟩; rwa [tval_congr la he, tval_congr lb he] at h
      · intro h; exact ⟨ρ, fun _ _ => rfl, h⟩
  | .inv p, a, b, st, hp, ha, hb, la, lb, hF, ρ => by
    simp only [Ref.pathPairs, List.mem_map, Prod.mk.injEq, Prod.exists]
    refine (trPath_sat hD hf hs hc (classes := classes) p b a st hp hb ha lb la hF ρ).trans ?_
    constructor
    · intro h; exact ⟨_, _, h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩; exact h
  | .seq p q, a, b, st, ⟨hp, hq⟩, ha, hb, la, lb, hF, ρ => by
    simp only [trPath, run_bind, run_fresh, run_pure] at hF ⊢
    have g1 := (pres_trPath p a (.var st.next) env { st with next := st.next + 1 }).next
    simp only at g1
    have g2 := (pres_trPath q (.var st.next) b env (((trPath p a (.var st.next)).run env).run { st with next := st.next + 1 }).2).defs
    have v1 := trPath_vars env p a (.var st.next) { st with next := st.next + 1 } (la.mono (Nat.le_succ _)) (.var (Nat.lt_succ_self _))
    have v2 := trPath_vars env q (.var st.next) b (((trPath p a (.var st.next)).run env).run { st with next := st.next + 1 }).2
      (.var (by omega)) (lb.mono (by omega))
    have i1 := trPath_sat hD hf hs hc (classes := classes) p a (.var st.next) { st with next := st.next + 1 } hp ha trivial
      (la.mono (Nat.le_succ _)) (.var (Nat.lt_succ_self _)) (g2.trans hF)
    have i2 := trPath_sat hD hf hs hc (classes := classes) q (.var st.next) b
      (((trPath p a (.var st.next)).run env).run { st with next := st.next + 1 }).2 hq trivial hb (.var (by omega)) (lb.mono (by omega)) hF
    generalize ((trPath p a (.var st.next)).run env).run { st with next := st.next + 1 } = r1 at *
    generalize ((trPath q (.var st.next) b).run env).run r1.2 = r2 at *
    simp only [Ref.pathPairs, List.mem_flatMap, List.mem_filterMap, Prod.exists, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq, beq_iff_eq]
    constructor
    · rintro ⟨ρ', he, h⟩
      rw [gsatL_append] at h
      have h1 := (i1 ρ').mp ⟨ρ', fun _ _ => rfl, h.1⟩
      have h2 := (i2 ρ').mp ⟨ρ', fun _ _ => rfl, h.2⟩
      rw [tval_congr la he] at h1; rw [tval_congr lb he] at h2
      exact ⟨_, _, h1, _, _, h2, rfl, rfl, rfl⟩
    · rintro ⟨x, z, h1, z', y, h2, rfl, rfl, rfl⟩
      have e : ∀ v < st.next, (fun v => if v = st.next then z else ρ v) v = ρ v := fun v hv => ite_eq_right (Nat.ne_of_lt hv)
      have ez : tval (fun v => if v = st.next then z else ρ v) (.var st.next) = z := ite_eq_left rfl
      obtain ⟨ρ1, e1, s1⟩ := (i1 fun v => if v = st.next then z else ρ v).mpr (by rw [tval_congr la e, ez]; exact h1)
      obtain ⟨ρ2, e2, s2⟩ := (i2 fun v => if v = st.next then z else ρ v).mpr (by rw [tval_congr lb e, ez]; exact h2)
      simp only at e1
      obtain ⟨τ, hτ, _, _, ho⟩ := gsatL_glue s1 s2 fun v m1 m2 => by
        have : v < st.next + 1 := by
          rcases v2 v m2 with (h | h) | h
          · simp only [termVars, List.mem_singleton] at h; omega
          · have := lb v h; omega
          · rcases v1 v m1 with (h' | h') | h'
            · have := la v h'; omega
            · simp only [termVars, List.mem_singleton] at h'; omega
            · omega
        rw [e1 v this, e2 v (by omega)]
      refine ⟨τ, fun v hv => ?_, hτ⟩
      rcases ho v with h | h
      · rw [h, e1 v (by omega)]; exact e v hv
      · rw [h, e2 v (by omega)]; exact e v hv
  | .alt p q, a, b, st, ⟨hp, hq⟩, ha, hb, la, lb, hF, ρ => by
    simp only [trPath, run_bind, run_fresh, run_pure] at hF ⊢
    have g1 := (pres_trPath p (.var st.next) (.var (st.next + 1)) env { st with next := st.next + 1 + 1 }).next
    simp only at g1
    have g2 := (pres_trPath q (.var st.next) (.var (st.next + 1)) env
      (((trPath p (.var st.next) (.var (st.next + 1))).run env).run { st with next := st.next + 1 + 1 }).2).defs
    have i1 := trPath_sat hD hf hs hc (classes := classes) p (.var st.next) (.var (st.next + 1)) { st with next := st.next + 1 + 1 } hp
      trivial trivial (.var (by simp only; omega)) (.var (by simp only; omega))
    have i2 := trPath_sat hD hf hs hc (classes := classes) q (.var st.next) (.var (st.next + 1))
      (((trPath p (.var st.next) (.var (st.next + 1))).run env).run { st with next := st.next + 1 + 1 }).2 hq trivial trivial
      (.var (by omega)) (.var (by omega))
    generalize ((trPath p (.var st.next) (.var (st.next + 1))).run env).run { st with next := st.next + 1 + 1 } = r1 at *
    generalize ((trPath q (.var st.next) (.var (st.next + 1))).run env).run r1.2 = r2 at *
    have hF' : r2.2.defs.toList <+: F := (Preserves.newDef _ 2 env r2.2).defs.trans hF
    have i1 := i1 (g2.trans hF')
    have i2 := i2 hF'
    have hj := defs_at (st := r2.2) (d := ⟨[([.var st.next, .var (st.next + 1)], r1.1), ([.var st.next, .var (st.next + 1)], r2.1)], 2⟩) rfl hF
    have side : ∀ (n : Nat) (gs : List Goal) (P : List (Term × Term)), st.next + 1 < n →
        (∀ ρ : Nat → Term, (∃ ρ', (∀ v < n, ρ' v = ρ v) ∧ GSatL V D s ρ' gs) ↔ (ρ st.next, ρ (st.next + 1)) ∈ P) → ∀ x y,
        ((∃ ρ', GSatL V D s ρ' gs ∧ ρ' st.next = x ∧ ρ' (st.next + 1) = y) ↔ (x, y) ∈ P) := by
      intro n gs P hn h x y
      constructor
      · rintro ⟨ρ', h1, rfl, rfl⟩; exact (h ρ').mp ⟨ρ', fun _ _ => rfl, h1⟩
      · intro hm
        obtain ⟨ρ', e, h1⟩ := (h fun v => if v = st.next then x else y).mpr (by simpa using hm)
        exact ⟨ρ', h1, by rw [e _ (by omega)]; simp, by rw [e _ hn]; simp⟩
    have s1 := side _ r1.1 _ (by simp only; omega) i1 (tval ρ a) (tval ρ b)
    have s2 := side _ r2.1 _ (by omega) i2 (tval ρ a) (tval ρ b)
    have call : ∀ ρ', (∀ v < st.next, ρ' v = ρ v) → (GSat V D s ρ' (callDef r2.2.defs.size [a, b]) ↔
        (tval ρ a, tval ρ b) ∈ Ref.pathPairs c (Metastrudel.Frontend.triples V s classes) (.alt p q)) := fun ρ' he => by
      rw [callDef_sat hD hs hj (by simp [ha, hb]) (by simp [Arg])]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, List.map_cons, List.map_nil,
        List.cons.injEq, and_true, tval_congr la he, tval_congr lb he]
      simp only [tval, Ref.pathPairs, List.mem_append]
      exact or_congr s1 s2
    simp only [GSatL, and_true]
    constructor
    · rintro ⟨ρ', he, h⟩; exact (call ρ' he).mp h
    · intro h; exact ⟨ρ, fun _ _ => rfl, (call ρ fun _ _ => rfl).mpr h⟩

end Metastrudel.Frontend.Sparql
