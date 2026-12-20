import Metastrudel.Datalog

/-!
# Ordered safety of a body ordered by `orderGoals`

Task 3.3, stage 1 (add-query-frontends). `Translate.orderGoals` puts the positive
goals (Matches and Calls) first, then the comparisons, then the negations. This
file proves the Datalog side of that: a body of positive literals followed by
comparisons and negations whose variables the positive literals bind has no
unsafe variable, and binds exactly the variables of its positive part. The
translator-side invariant (every variable a comparison or a negation uses is
bound by an earlier goal) is the next stage.
-/
namespace Metastrudel.Datalog

/-- A literal that binds every variable it mentions. -/
def Lit.Pos : Lit → Prop
  | .match_ _ => True
  | .call _ _ => True
  | _ => False

/-- A literal that binds nothing and is safe once the variables of `B` are bound: a
comparison over `B`, or a negation of positive literals over `B`. -/
def Lit.Inert (B : List Nat) : Lit → Prop
  | .cmp _ x y => ∀ v ∈ x.vars ++ y.vars, v ∈ B
  | .neg body => (∀ l ∈ body, l.Pos) ∧ ∀ v ∈ Lit.varsL body, v ∈ B
  | _ => False

theorem walk_pos (o b : List Nat) (l : Lit) (h : l.Pos) : Lit.walk o b l = (b ++ l.vars, []) := by
  cases l <;> simp_all [Lit.Pos, Lit.walk, Lit.vars]

theorem walkL_pos_aux (outer : List Nat) :
    ∀ (ls : List Lit) (pre b : List Nat), (∀ l ∈ ls, l.Pos) →
      Lit.walkL outer pre b ls = (b ++ Lit.varsL ls, [])
  | [], _, _, _ => by simp [Lit.walkL, Lit.varsL]
  | l :: ls, pre, b, h => by
    have hl : l.Pos := h l (by simp)
    have ih := walkL_pos_aux outer ls (pre ++ Lit.vars l) (b ++ Lit.vars l)
      (fun x hx => h x (by simp [hx]))
    simp only [Lit.walkL, walk_pos _ _ _ hl, ih, Lit.varsL, List.append_assoc, List.append_nil]

theorem walk_inert (o b : List Nat) (l : Lit) (h : l.Inert b) : Lit.walk o b l = (b, []) := by
  cases l with
  | cmp op x y =>
    simp only [Lit.Inert] at h
    have hu : unbound b (x.vars ++ y.vars) = [] := by
      simp only [unbound, List.filter_eq_nil_iff, Bool.not_eq_true']
      intro v hv; simpa using h v hv
    cases op <;> simp [Lit.walk, hu] <;> (cases x <;> cases y <;> simp_all [eqStep, DTerm.boundIn,
      DTerm.vars, unbound])
  | neg body =>
    obtain ⟨hp, hv⟩ := h
    have h1 : unbound b ((Lit.varsL body).filter o.contains) = [] := by
      simp only [unbound, List.filter_eq_nil_iff, Bool.not_eq_true', List.mem_filter]
      intro v ⟨hm, _⟩; simpa using hv v hm
    have h2 : Lit.walkL o [] b body = (b ++ Lit.varsL body, []) := walkL_pos_aux o body [] b hp
    simp [Lit.walk, h1, h2]
  | _ => simp [Lit.Inert] at h

theorem walkL_inert (outer : List Nat) :
    ∀ (ls : List Lit) (pre b : List Nat), (∀ l ∈ ls, l.Inert b) →
      Lit.walkL outer pre b ls = (b, [])
  | [], _, _, _ => by simp [Lit.walkL]
  | l :: ls, pre, b, h => by
    have hl : l.Inert b := h l (by simp)
    have ih := walkL_inert outer ls (pre ++ Lit.vars l) b (fun x hx => h x (by simp [hx]))
    simp only [Lit.walkL, walk_inert _ _ _ hl, ih, List.nil_append]

/-- The walk over positive literals followed by inert ones. -/
theorem walkL_pos_append (outer : List Nat) :
    ∀ (ps : List Lit) (pre b : List Nat) (is : List Lit), (∀ l ∈ ps, l.Pos) →
      Lit.walkL outer pre b (ps ++ is) =
        Lit.walkL outer (pre ++ Lit.varsL ps) (b ++ Lit.varsL ps) is
  | [], pre, b, is, _ => by simp [Lit.varsL]
  | l :: ps, pre, b, is, h => by
    have hl : l.Pos := h l (by simp)
    have ih := walkL_pos_append outer ps (pre ++ Lit.vars l) (b ++ Lit.vars l) is
      (fun x hx => h x (by simp [hx]))
    simp only [List.cons_append, Lit.walkL, walk_pos _ _ _ hl, ih, Lit.varsL, List.append_assoc,
      List.nil_append]

/-- A clause whose body is positive literals followed by inert ones (over the variables
the positive ones bind) has no unsafe variable and binds exactly those variables. -/
theorem walkBody_ordered (c : DClause) (ps is : List Lit) (hb : c.body = ps ++ is)
    (hp : ∀ l ∈ ps, l.Pos) (hi : ∀ l ∈ is, l.Inert (Lit.varsL ps)) :
    walkBody c = (Lit.varsL ps, []) := by
  have h1 := walkL_pos_append c.headVars ps [] [] is hp
  have h2 := walkL_inert c.headVars is (Lit.varsL ps) (Lit.varsL ps) (by simpa using hi)
  simp only [walkBody, hb, h1, List.nil_append, h2]

/-- Ordered safety of such a clause: every head variable is bound by the positive part. -/
theorem orderedSafe_of_ordered (c : DClause) (ps is : List Lit) (hb : c.body = ps ++ is)
    (hp : ∀ l ∈ ps, l.Pos) (hi : ∀ l ∈ is, l.Inert (Lit.varsL ps))
    (hh : ∀ v ∈ c.headVars, v ∈ Lit.varsL ps) : OrderedSafe c := by
  have := walkBody_ordered c ps is hb hp hi
  exact ⟨by simp [this], fun v hv => by simpa [this] using hh v hv⟩

end Metastrudel.Datalog
