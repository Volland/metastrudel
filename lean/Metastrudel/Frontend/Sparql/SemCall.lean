import Metastrudel.Frontend.Sparql.SemDefs

/-!
# Valuations and Calls

Task 4.1 (add-query-frontends-proofs), part B. Goals depend only on their variables
(`gsatL_congr`), so valuations of goals that share no other variable can be joined
(`gsatL_glue`), and a Call of a definition holds exactly when one of its clauses derives the
arguments (`callDef_sat`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Query (Goal Clause Slot)

/-! ## The variables a goal depends on -/

mutual
/-- Every variable of a goal, also under negations and in scopes. -/
def goalV : Goal → List Nat
  | .match_ m => slotsVars [m.id, m.home, m.ty, m.subject, m.object]
  | .call _ args => args.flatMap termVars
  | .or a b => goalsV a ++ goalsV b
  | .not b => goalsV b
  | .within s b => slotVars s ++ goalsV b
  | _ => []
def goalsV : List Goal → List Nat
  | [] => []
  | g :: gs => goalV g ++ goalsV gs
end

theorem goalsV_append : ∀ a b : List Goal, goalsV (a ++ b) = goalsV a ++ goalsV b
  | [], _ => rfl
  | g :: a, b => by simp [goalsV, goalsV_append a b]

section
variable {V : List Element} {D : Den} {ρ ρ' : Nat → Term}

theorem get_congr {s : Scope} {x : DTerm} (h : ∀ v ∈ x.vars, ρ v = ρ' v) : x.get s (tot ρ) = x.get s (tot ρ') := by
  cases x with
  | var i => simp only [DTerm.get, tot]; rw [h i (by simp [DTerm.vars])]
  | _ => rfl

theorem optSat_congr {s : Scope} {o : Option DTerm} {t : Term} (h : ∀ v ∈ optVars o, ρ v = ρ' v) :
    optSat s (tot ρ) o t ↔ optSat s (tot ρ') o t := by
  cases o with
  | none => simp [optSat]
  | some x => simp only [optSat, Option.some.injEq, forall_eq']; rw [get_congr h]

theorem mapM_get_congr {s : Scope} : ∀ {as : List DTerm}, (∀ v ∈ as.flatMap DTerm.vars, ρ v = ρ' v) →
    as.mapM (·.get s (tot ρ)) = as.mapM (·.get s (tot ρ'))
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    rw [List.mapM_cons, List.mapM_cons, get_congr fun v hv => h v (Or.inl hv), mapM_get_congr fun v hv => h v (Or.inr hv)]

theorem scopeOf_congr {s : Scope} {x : DTerm} (h : ∀ v ∈ x.vars, ρ v = ρ' v) : scopeOf s (tot ρ) x = scopeOf s (tot ρ') x := by
  cases x with
  | var i => simp only [scopeOf, tot]; rw [h i (by simp [DTerm.vars])]
  | _ => rfl

theorem matchSat_congr {s : Scope} {m : DMatch} {e : Element} (h : ∀ v ∈ m.vars, ρ v = ρ' v) :
    MatchSat V s (tot ρ) m e ↔ MatchSat V s (tot ρ') m e := by
  simp only [DMatch.vars, List.mem_append, or_imp, forall_and] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [MatchSat]
  rw [optSat_congr h1, optSat_congr h2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · split
    · exact Iff.rfl
    · rw [optSat_congr h4, optSat_congr h5]
  · split
    · refine forall_congr' fun x => forall_congr' fun hx => ?_
      rw [get_congr (x := x) fun v hv => h3 v (by simpa [optVars, hx] using hv)]
    · exact optSat_congr h3

theorem ofSat_congr {s : Scope} {as : List DTerm} (h : ∀ v ∈ as.flatMap DTerm.vars, ρ v = ρ' v) :
    OfSat V s (tot ρ) as ↔ OfSat V s (tot ρ') as := by
  match as, h with
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => exact Iff.rfl
  | [sc, x, t], h =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, or_imp, forall_and] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [OfSat, get_congr h2, get_congr h3]
    cases sc with
    | here => exact Iff.rfl
    | _ => simp only [get_congr h1]

theorem leaf_congr {s : Scope} {p : Id} {args : List QTerm} {l : Lit} (hl : lowerCall p args = .ok l)
    (h : ∀ v ∈ args.flatMap termVars, ρ v = ρ' v) : LeafSat V D s (tot ρ) l ↔ LeafSat V D s (tot ρ') l := by
  obtain ⟨as, hm, rfl⟩ := lowerCall_eq p args l hl
  rw [← lowerTerms_vars _ _ hm] at h
  have call : ∀ q, LeafSat V D s (tot ρ) (.call q as) ↔ LeafSat V D s (tot ρ') (.call q as) := fun q => by
    simp only [LeafSat, mapM_get_congr h, ofSat_congr h]
  unfold callLit
  dsimp only
  repeat' split
  all_goals first
    | exact call _
    | (simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, or_imp, forall_and] at h
       simp only [LeafSat, get_congr h.1, get_congr h.2])

mutual
theorem gsat_congr : ∀ (g : Goal) (s : Scope), (∀ v ∈ goalV g, ρ v = ρ' v) → (GSat V D s ρ g ↔ GSat V D s ρ' g)
  | .match_ m, s, h => by
    simp only [GSat, LeafSat]
    exact exists_congr fun e => and_congr_right fun _ => matchSat_congr (by rw [lowerMatch_vars]; exact h)
  | .call p args, s, h => by
    simp only [GSat]
    exact exists_congr fun l => and_congr_right fun hl => leaf_congr hl h
  | .or a b, s, h => by
    simp only [goalV, List.mem_append, or_imp, forall_and] at h
    simp only [GSat, gsatL_congr a s h.1, gsatL_congr b s h.2]
  | .not a, s, h => by simp only [GSat, gsatL_congr a s h]
  | .within m a, s, h => by
    simp only [goalV, List.mem_append, or_imp, forall_and] at h
    simp only [GSat, scopeOf_congr (x := lowerSlot m) (by rw [lowerSlot_vars]; exact h.1)]
    exact exists_congr fun s' => and_congr_right fun _ => and_congr_right fun _ => gsatL_congr a s' h.2
  | .pi _ _, _, _ | .sigma _ _, _, _ | .hyp _ _, _, _ => Iff.rfl
theorem gsatL_congr : ∀ (gs : List Goal) (s : Scope), (∀ v ∈ goalsV gs, ρ v = ρ' v) → (GSatL V D s ρ gs ↔ GSatL V D s ρ' gs)
  | [], _, _ => Iff.rfl
  | g :: gs, s, h => by
    simp only [goalsV, List.mem_append, or_imp, forall_and] at h
    simp only [GSatL, gsat_congr g s h.1, gsatL_congr gs s h.2]
end

/-- Two valuations that agree on the variables both lists use are parts of one. -/
theorem gsatL_glue {s : Scope} {a b : List Goal} (ha : GSatL V D s ρ a) (hb : GSatL V D s ρ' b)
    (h : ∀ v ∈ goalsV a, v ∈ goalsV b → ρ v = ρ' v) :
    ∃ τ, GSatL V D s τ (a ++ b) ∧ (∀ v ∈ goalsV a, τ v = ρ v) ∧ (∀ v ∈ goalsV b, τ v = ρ' v) ∧ ∀ v, τ v = ρ v ∨ τ v = ρ' v := by
  refine ⟨fun v => if v ∈ goalsV a then ρ v else ρ' v, ?_, fun v hv => ite_eq_left hv, fun v hv => ?_, fun v => ?_⟩
  · rw [gsatL_append]
    refine ⟨(gsatL_congr a s fun v hv => ite_eq_left hv).mpr ha, (gsatL_congr b s fun v hv => ?_).mpr hb⟩
    split
    · exact h v ‹_› hv
    · rfl
  · dsimp only; split
    · exact h v ‹_› hv
    · rfl
  · dsimp only; split <;> simp
end

/-! ## Values of arguments -/

/-- What an argument is under a valuation. The translator writes no other term. -/
def tval (ρ : Nat → Term) : QTerm → Term
  | .var i => ρ i
  | .const x => .ref x
  | .val v => .val v
  | _ => .val (.bool false)

/-- An argument or an end of a pattern, as the translator writes it: a variable, a Value, or an
Element other than `q.here`. -/
def Arg : QTerm → Prop
  | .var _ | .val _ => True
  | .const x => x ≠ Eval.Builtin.here
  | _ => False

theorem arg_vals {s : Scope} {ρ : Nat → Term} : ∀ {args : List QTerm}, (∀ t ∈ args, Arg t) → ∀ ts,
    ArgVals s ρ args ts ↔ ts = args.map (tval ρ)
  | [], _, ts => by
    simp only [ArgVals, List.mapM_nil, pure, Except.pure, Except.ok.injEq, exists_eq_left', List.map_nil, Option.some.injEq]
    exact eq_comm
  | t :: args, h, ts => by
    have ih := arg_vals (s := s) (ρ := ρ) (args := args) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t (by simp)
    obtain ⟨d, hd, hg⟩ : ∃ d, lowerTerm t = .ok d ∧ d.get s (tot ρ) = some (tval ρ t) := by
      cases t with
      | var i => exact ⟨_, rfl, rfl⟩
      | val v => exact ⟨_, rfl, rfl⟩
      | const x => exact ⟨.ref x, by simp only [lowerTerm, lowerConst, ite_eq_right (show ¬ x = Eval.Builtin.here from ht)]; rfl, rfl⟩
      | _ => exact ht.elim
    simp only [ArgVals] at ih ⊢
    constructor
    · rintro ⟨as, h1, h2⟩
      simp only [List.mapM_cons, hd, bind, Except.bind, pure, Except.pure] at h1
      split at h1
      · cases h1
      · rename_i as' h'
        cases h1
        rw [List.mapM_cons, hg] at h2
        cases h3 : as'.mapM (·.get s (tot ρ)) with
        | none => simp [h3] at h2
        | some us =>
          simp [h3] at h2
          rw [← h2, List.map_cons, (ih us).mp ⟨as', h', h3⟩]
    · rintro rfl
      obtain ⟨as, h1, h2⟩ := (ih _).mpr rfl
      refine ⟨d :: as, ?_, ?_⟩
      · simp [List.mapM_cons, hd, h1, bind, Except.bind, pure, Except.pure]
      · rw [List.mapM_cons, hg, h2]; rfl

theorem ph_not_builtin (j : Nat) : ¬ isBuiltin (ph j) := fun h => by
  have e : (ph j).raw = phBase + j := rfl
  have : (2 : Nat) ^ 127 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
  unfold isBuiltin at h; omega

/-- **A Call of a definition** holds exactly when a clause of it derives the arguments. -/
theorem callDef_sat {V : List Element} {D : Den} {F : List PDef} (hD : DefEq V D F) {s : Scope} (hs : isContextB V s = true)
    {j : Nat} {d : PDef} (hj : F[j]? = some d) {ρ : Nat → Term} {args : List QTerm} (ha : ∀ t ∈ args, Arg t)
    (hc : ∀ c ∈ d.clauses, ∀ t ∈ c.1, Arg t) :
    GSat V D s ρ (callDef j args) ↔ ∃ c ∈ d.clauses, ∃ ρ', GSatL V D s ρ' c.2 ∧ c.1.map (tval ρ') = args.map (tval ρ) := by
  unfold callDef
  rw [call_sat (ph_not_builtin j)]
  constructor
  · rintro ⟨as, ts, h1, h2, h3⟩
    obtain ⟨_, c, hcm, ρ', h4, h5⟩ := (hD j d hj s ts).mp h2
    refine ⟨c, hcm, ρ', h4, ?_⟩
    rw [← (arg_vals (hc c hcm) ts).mp h5, ← (arg_vals ha ts).mp ⟨as, h1, h3⟩]
  · rintro ⟨c, hcm, ρ', h4, h5⟩
    obtain ⟨as, h1, h2⟩ := (arg_vals (s := s) (ρ := ρ) ha _).mpr rfl
    refine ⟨as, _, h1, (hD j d hj s _).mpr ⟨hs, c, hcm, ρ', h4, (arg_vals (hc c hcm) _).mpr h5.symm⟩, h2⟩

end Metastrudel.Frontend.Sparql
