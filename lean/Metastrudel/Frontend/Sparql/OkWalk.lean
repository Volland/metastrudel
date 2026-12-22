import Metastrudel.Frontend.Sparql.Safety

/-!
# A checkable sufficient condition for ordered safety, with scopes

Task 3.3, stage 5a (add-query-frontends). `Safety.lean` covers a body of positive literals
followed by comparisons and negations. The translator also emits `within` (a `GRAPH`), whose
body binds variables for the literals after it. `Lit.okAfter B l` is `some B'` when the
literal `l` is safe with the variables `B` bound before it, and `B'` are the variables bound
after it: a Match or a Call binds its variables; a comparison needs all its variables in `B`;
a negation of positive literals needs all its variables in `B`; a scope needs its scope term
bound and its body is checked in turn. A body that passes is ordered-safe whatever the rest
of the clause holds, because every variable a negation or comparison uses is already bound.
-/
namespace Metastrudel.Datalog

def Lit.isPos : Lit → Bool
  | .match_ _ => true
  | .call _ _ => true
  | _ => false

mutual
def Lit.okAfter (B : List Nat) : Lit → Option (List Nat)
  | .match_ m => some (B ++ m.vars)
  | .call _ as => some (B ++ as.flatMap DTerm.vars)
  | .cmp _ x y => if (x.vars ++ y.vars).all B.contains then some B else none
  | .neg body => if body.all Lit.isPos && (Lit.varsL body).all B.contains then some B else none
  | .or _ _ => none
  | .scoped m body => if m.vars.all B.contains then Lit.okAfterL B body else none
def Lit.okAfterL (B : List Nat) : List Lit → Option (List Nat)
  | [] => some B
  | l :: ls =>
    match Lit.okAfter B l with
    | none => none
    | some B' => Lit.okAfterL B' ls
end

theorem isPos_pos (l : Lit) (h : l.isPos = true) : l.Pos := by
  cases l <;> simp_all [Lit.isPos, Lit.Pos]

mutual
theorem walk_ok (outer : List Nat) : ∀ (l : Lit) (B B' : List Nat),
    Lit.okAfter B l = some B' → Lit.walk outer B l = (B', [])
  | .match_ m, B, B', h => by
    simp only [Lit.okAfter, Option.some.injEq] at h
    subst h; exact walk_pos outer B _ trivial
  | .call p as, B, B', h => by
    simp only [Lit.okAfter, Option.some.injEq] at h
    subst h; exact walk_pos outer B (.call p as) trivial
  | .cmp op x y, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      apply walk_inert
      intro v hv
      simpa using List.all_eq_true.mp hc v hv
    · simp at h
  | .neg body, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      apply walk_inert
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      exact ⟨fun l hl => isPos_pos l (hc.1 l hl), fun v hv => by simpa using hc.2 v hv⟩
    · simp at h
  | .or _ _, B, B', h => by simp [Lit.okAfter] at h
  | .scoped m body, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hc
      have h1 := walkL_ok outer body [] B B' h
      have h2 : unbound B m.vars = [] := by
        simp only [unbound, List.filter_eq_nil_iff, Bool.not_eq_true']
        intro v hv; simpa using List.all_eq_true.mp hc v hv
      simp [Lit.walk, h1, h2]
    · simp at h
theorem walkL_ok (outer : List Nat) : ∀ (ls : List Lit) (pre B B' : List Nat),
    Lit.okAfterL B ls = some B' → Lit.walkL outer pre B ls = (B', [])
  | [], pre, B, B', h => by
    simp only [Lit.okAfterL, Option.some.injEq] at h
    subst h; simp [Lit.walkL]
  | l :: ls, pre, B, B', h => by
    simp only [Lit.okAfterL] at h
    cases hl : Lit.okAfter B l with
    | none => simp [hl] at h
    | some B1 =>
      simp only [hl] at h
      have h1 := walk_ok (outer ++ pre ++ Lit.varsL ls) l B B1 hl
      have h2 := walkL_ok outer ls (pre ++ Lit.vars l) B1 B' h
      simp only [Lit.walkL, h1, h2, List.append_nil]
end

/-- A body that passes `okAfterL` whose result binds every head variable is ordered-safe. -/
theorem orderedSafe_of_okAfter (c : DClause) (B' : List Nat) (h : Lit.okAfterL [] c.body = some B')
    (hh : ∀ v ∈ c.headVars, v ∈ B') : OrderedSafe c := by
  have := walkL_ok c.headVars c.body [] [] B' h
  exact ⟨by simp [walkBody, this], fun v hv => by simpa [walkBody, this] using hh v hv⟩

end Metastrudel.Datalog
