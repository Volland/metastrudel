import Metastrudel.Frontend.Common

/-!
# Well-designed patterns

The spec requirement Optional patterns are well-designed and
[[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]]. `Pat` is the
pattern structure both front-ends reduce to before translation: the SPARQL
algebra of a group (§18.2: a left fold of joins, `LeftJoin` for `OPTIONAL`,
`Minus`, `Union`, `Graph`, and the group's filters applied last), and a Cypher
query (each `OPTIONAL MATCH` a left join, `WHERE` a filter, a path predicate an
`exists`). Only what the check needs is kept: the variables of each triple
pattern, path or `GRAPH` term, and the span to blame.

`WellDesigned` is the definition of Pérez, Arenas and Gutierrez with safe
filters: for every optional part `P1 OPTIONAL P2` and every variable of `P2`
that occurs outside it, the variable occurs in `P1`. Occurrences in filters,
in `EXISTS` / `NOT EXISTS` patterns and on the right of `MINUS` do not count.
For a `UNION`, each branch is checked with the context of the union, as in
their union normal form. In addition (`AbsOk`), a variable that may be
unbound at a point never occurs in an `EXISTS`, `NOT EXISTS` or `MINUS`
pattern or a Cypher path predicate there, so a filler never joins with a
stored Bool.

`faults` lists the violations, each with its error kind, variable and span;
`wellDesigned.check` is `faults = []`, and `wellDesigned_check_iff` proves it
decides `WellDesigned`.
-/
namespace Metastrudel.Frontend

abbrev Var := String

/-- The pattern structure the check reads. -/
inductive Pat
  /-- A triple pattern, path or Cypher relationship pattern: its variables. -/
  | triple (vs : List Var) (sp : Span)
  | empty
  | join (a b : Pat)
  /-- `a OPTIONAL b`, `sp` the `OPTIONAL` keyword. -/
  | opt (a b : Pat) (sp : Span)
  | union (a b : Pat)
  /-- `GRAPH g { p }`: the variables of the graph term, and its span. -/
  | graph (g : List Var) (sp : Span) (p : Pat)
  /-- `a MINUS b` -/
  | minus (a b : Pat) (sp : Span)
  /-- `p FILTER f`, `uses` the variables `f` reads outside existence patterns. -/
  | filter (p : Pat) (uses : List Var)
  /-- `p FILTER [NOT] EXISTS q`, or a Cypher path predicate `q` on `p`. -/
  | exists (p q : Pat) (sp : Span)
  deriving DecidableEq, Repr, Inhabited

namespace Pat

/-- Counted occurrences (triple patterns, paths, `GRAPH` terms; not filters,
existence patterns or `MINUS`), each with the span an error blames: an
occurrence inside an optional part blames its `OPTIONAL`. -/
def occ : Pat → List (Var × Span)
  | .triple vs sp => vs.map (·, sp)
  | .empty => []
  | .join a b => occ a ++ occ b
  | .opt a b sp => occ a ++ (occ b).map (fun x => (x.1, sp))
  | .union a b => occ a ++ occ b
  | .graph g sp p => g.map (·, sp) ++ occ p
  | .minus a _ _ => occ a
  | .filter p _ => occ p
  | .exists p _ _ => occ p

/-- Variables certainly bound by every solution. -/
def certain : Pat → List Var
  | .triple vs _ => vs
  | .empty => []
  | .join a b => certain a ++ certain b
  | .opt a _ _ => certain a
  | .union a b => (certain a).filter (· ∈ certain b)
  | .graph g _ p => g ++ certain p
  | .minus a _ _ => certain a
  | .filter p _ => certain p
  | .exists p _ _ => certain p

/-- Every variable a pattern mentions, filters and nested patterns included. -/
def allVars : Pat → List Var
  | .triple vs _ => vs
  | .empty => []
  | .join a b | .opt a b _ | .union a b | .minus a b _ | .exists a b _ => allVars a ++ allVars b
  | .graph g _ p => g ++ allVars p
  | .filter p uses => allVars p ++ uses

end Pat

def names (o : List (Var × Span)) : List Var := o.map (·.1)

/-- The variables that may be unbound after `p`, given those `mu` that may be
unbound around it: they occur, but not certainly. -/
def maybeAfter (mu : List Var) (p : Pat) : List Var :=
  (mu ++ names p.occ).filter (· ∉ p.certain)

-- @tg: implements:: [[openspec:frontends#Optional patterns are well-designed]]
-- @tg: implements:: [[openspec:frontends#Occurrences that count]]
/-- Pérez et al. with safe filters; `o` holds the counted occurrences outside
the current sub-pattern. -/
def WD : List (Var × Span) → Pat → Prop
  | _, .triple _ _ => True
  | _, .empty => True
  | o, .join a b => WD (o ++ b.occ) a ∧ WD (o ++ a.occ) b
  | o, .opt a b sp =>
    (∀ x ∈ b.occ, x.1 ∈ names o → x.1 ∈ names a.occ) ∧
      WD (o ++ b.occ.map (fun x => (x.1, sp))) a ∧ WD (o ++ a.occ) b
  | o, .union a b => WD o a ∧ WD o b
  | o, .graph g sp p => WD (o ++ g.map (·, sp)) p
  | o, .minus a b _ => WD o a ∧ WD (o ++ a.occ) b
  | o, .filter p _ => WD o p
  | o, .exists p q _ => WD o p ∧ WD (o ++ p.occ) q

-- @tg: implements:: [[openspec:frontends#Possibly unbound variables stay out of absence patterns]]
/-- No variable that may be unbound reaches an existence or `MINUS` pattern. -/
def AbsOk : List Var → Pat → Prop
  | _, .triple _ _ => True
  | _, .empty => True
  | mu, .join a b => AbsOk mu a ∧ AbsOk mu b
  | mu, .opt a b _ => AbsOk mu a ∧ AbsOk (maybeAfter mu a) b
  | mu, .union a b => AbsOk mu a ∧ AbsOk mu b
  | mu, .graph _ _ p => AbsOk mu p
  | mu, .minus a b _ =>
    AbsOk mu a ∧ (∀ v ∈ b.allVars, v ∉ maybeAfter mu a) ∧ AbsOk (maybeAfter mu a) b
  | mu, .filter p _ => AbsOk mu p
  | mu, .exists p q _ =>
    AbsOk mu p ∧ (∀ v ∈ q.allVars, v ∉ maybeAfter mu p) ∧ AbsOk (maybeAfter mu p) q

-- @tg: implements:: [[openspec:frontends#Optional patterns are well-designed]]
/-- A pattern is well-designed, and no possibly unbound variable occurs in an
`EXISTS`, `NOT EXISTS`, `MINUS` or path-predicate pattern. -/
def WellDesigned (p : Pat) : Prop := WD [] p ∧ AbsOk [] p

/-! ## Faults and the check -/

/-- One violation: `not-well-designed` or `optional-var-in-absence`, the
variable and the span to blame. -/
structure WdFault where
  kind : ErrorKind
  var : Var
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- The violations of `WD o`: a variable of an optional part that occurs
outside it, but not on its left, blamed at its outside occurrence. -/
def wdFaults : List (Var × Span) → Pat → List WdFault
  | _, .triple _ _ => []
  | _, .empty => []
  | o, .join a b => wdFaults (o ++ b.occ) a ++ wdFaults (o ++ a.occ) b
  | o, .opt a b sp =>
    b.occ.filterMap (fun x =>
      match o.find? (·.1 == x.1) with
      | some y => if x.1 ∈ names a.occ then none else some ⟨.notWellDesigned, x.1, y.2⟩
      | none => none) ++
    wdFaults (o ++ b.occ.map (fun x => (x.1, sp))) a ++ wdFaults (o ++ a.occ) b
  | o, .union a b => wdFaults o a ++ wdFaults o b
  | o, .graph g sp p => wdFaults (o ++ g.map (·, sp)) p
  | o, .minus a b _ => wdFaults o a ++ wdFaults (o ++ a.occ) b
  | o, .filter p _ => wdFaults o p
  | o, .exists p q _ => wdFaults o p ++ wdFaults (o ++ p.occ) q

/-- Possibly unbound variables of `vs`, blamed at the absence pattern. -/
def absHits (sp : Span) (bad : List Var) (vs : List Var) : List WdFault :=
  vs.filterMap fun v => if v ∈ bad then some ⟨.optionalVarInAbsence, v, sp⟩ else none

def absFaults : List Var → Pat → List WdFault
  | _, .triple _ _ => []
  | _, .empty => []
  | mu, .join a b => absFaults mu a ++ absFaults mu b
  | mu, .opt a b _ => absFaults mu a ++ absFaults (maybeAfter mu a) b
  | mu, .union a b => absFaults mu a ++ absFaults mu b
  | mu, .graph _ _ p => absFaults mu p
  | mu, .minus a b sp =>
    absFaults mu a ++ absHits sp (maybeAfter mu a) b.allVars ++ absFaults (maybeAfter mu a) b
  | mu, .filter p _ => absFaults mu p
  | mu, .exists p q sp =>
    absFaults mu p ++ absHits sp (maybeAfter mu p) q.allVars ++ absFaults (maybeAfter mu p) q

/-- Every violation of a pattern. -/
def wdAllFaults (p : Pat) : List WdFault := wdFaults [] p ++ absFaults [] p

-- @tg: implements:: [[openspec:frontends#Optional patterns are well-designed]]
def wellDesigned.check (p : Pat) : Bool := (wdAllFaults p).isEmpty

theorem wdFaults_nil_iff : ∀ (o : List (Var × Span)) (p : Pat), wdFaults o p = [] ↔ WD o p
  | _, .triple _ _ => by simp [wdFaults, WD]
  | _, .empty => by simp [wdFaults, WD]
  | o, .join a b => by
    simp [wdFaults, WD, wdFaults_nil_iff (o ++ b.occ) a, wdFaults_nil_iff (o ++ a.occ) b]
  | o, .opt a b sp => by
    simp only [wdFaults, WD, List.append_eq_nil_iff,
      wdFaults_nil_iff (o ++ b.occ.map (fun x => (x.1, sp))) a,
      wdFaults_nil_iff (o ++ a.occ) b, List.filterMap_eq_nil_iff, and_assoc]
    apply and_congr_left'
    constructor
    · intro h x hx ho
      have := h x hx
      cases hf : o.find? (·.1 == x.1) with
      | none =>
        exfalso
        simp only [names, List.mem_map] at ho
        obtain ⟨y, hy, hyx⟩ := ho
        have := List.find?_eq_none.mp hf y hy
        simp [hyx] at this
      | some y =>
        rw [hf] at this
        by_cases hn : x.1 ∈ names a.occ
        · exact hn
        · simp [hn] at this
    · intro h x hx
      cases hf : o.find? (·.1 == x.1) with
      | none => rfl
      | some y =>
        have hy := List.mem_of_find?_eq_some hf
        have hyx : y.1 = x.1 := by simpa using List.find?_some hf
        have := h x hx (by simp only [names, List.mem_map]; exact ⟨y, hy, hyx⟩)
        simp [this]
  | o, .union a b => by simp [wdFaults, WD, wdFaults_nil_iff o a, wdFaults_nil_iff o b]
  | o, .graph g sp p => by simp [wdFaults, WD, wdFaults_nil_iff (o ++ g.map (·, sp)) p]
  | o, .minus a b _ => by simp [wdFaults, WD, wdFaults_nil_iff o a, wdFaults_nil_iff (o ++ a.occ) b]
  | o, .filter p _ => by simp [wdFaults, WD, wdFaults_nil_iff o p]
  | o, .exists p q _ => by
    simp [wdFaults, WD, wdFaults_nil_iff o p, wdFaults_nil_iff (o ++ p.occ) q]

theorem absHits_nil_iff (sp : Span) (bad vs : List Var) :
    absHits sp bad vs = [] ↔ ∀ v ∈ vs, v ∉ bad := by
  simp only [absHits, List.filterMap_eq_nil_iff]
  constructor
  · intro h v hv hb; have := h v hv; simp [hb] at this
  · intro h v hv; simp [h v hv]

theorem absFaults_nil_iff : ∀ (mu : List Var) (p : Pat), absFaults mu p = [] ↔ AbsOk mu p
  | _, .triple _ _ => by simp [absFaults, AbsOk]
  | _, .empty => by simp [absFaults, AbsOk]
  | mu, .join a b => by simp [absFaults, AbsOk, absFaults_nil_iff mu a, absFaults_nil_iff mu b]
  | mu, .opt a b _ => by
    simp [absFaults, AbsOk, absFaults_nil_iff mu a, absFaults_nil_iff (maybeAfter mu a) b]
  | mu, .union a b => by simp [absFaults, AbsOk, absFaults_nil_iff mu a, absFaults_nil_iff mu b]
  | mu, .graph _ _ p => by simp [absFaults, AbsOk, absFaults_nil_iff mu p]
  | mu, .minus a b sp => by
    simp only [absFaults, AbsOk, List.append_eq_nil_iff, absFaults_nil_iff mu a,
      absHits_nil_iff, absFaults_nil_iff (maybeAfter mu a) b, and_assoc]
  | mu, .filter p _ => by simp [absFaults, AbsOk, absFaults_nil_iff mu p]
  | mu, .exists p q sp => by
    simp only [absFaults, AbsOk, List.append_eq_nil_iff, absFaults_nil_iff mu p,
      absHits_nil_iff, absFaults_nil_iff (maybeAfter mu p) q, and_assoc]

-- @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed]] {level: proof}
-- @tg: verifies:: [[openspec:frontends#Occurrences that count]] {level: proof}
-- @tg: verifies:: [[openspec:frontends#Possibly unbound variables stay out of absence patterns]] {level: proof}
/-- The check finds no fault exactly when the pattern is well-designed and no
possibly unbound variable reaches an absence or existence pattern. -/
theorem wellDesigned_check_iff (p : Pat) : wellDesigned.check p = true ↔ WellDesigned p := by
  simp only [wellDesigned.check, wdAllFaults, List.isEmpty_iff, List.append_eq_nil_iff,
    wdFaults_nil_iff, absFaults_nil_iff, WellDesigned]

instance (p : Pat) : Decidable (WellDesigned p) :=
  decidable_of_iff _ (wellDesigned_check_iff p)

/-! ## Examples (spec scenarios) -/

namespace WdExamples

def sp (c : Nat) : Span := ⟨⟨1, c⟩, ⟨1, c + 1⟩⟩
def t (vs : List Var) (c : Nat) : Pat := .triple vs (sp c)

-- Not well-designed: `{ ?x p ?y OPTIONAL { ?y q ?z } OPTIONAL { ?z r ?w } }` names ?z
-- and the span of the second OPTIONAL (column 40 here).
def notWd : Pat := .opt (.opt (t ["x", "y"] 10) (t ["y", "z"] 30) (sp 20)) (t ["z", "w"] 50) (sp 40)
#guard !wellDesigned.check notWd
#guard wdAllFaults notWd == [⟨.notWellDesigned, "z", sp 40⟩]

-- Unbound test after OPTIONAL is accepted: `{ ?x a Person OPTIONAL { ?x age ?a } FILTER(!BOUND(?a)) }`.
def unboundTest : Pat := .filter (.opt (t ["x"] 10) (t ["x", "a"] 30) (sp 20)) ["a"]
#guard wellDesigned.check unboundTest

-- Optional variable in an absence pattern:
-- `{ ?x a Person OPTIONAL { ?x flag ?f } FILTER NOT EXISTS { ?y flag ?f } }` names ?f.
def absence : Pat := .exists (.opt (t ["x"] 10) (t ["x", "f"] 30) (sp 20)) (t ["y", "f"] 60) (sp 50)
#guard !wellDesigned.check absence
#guard wdAllFaults absence == [⟨.optionalVarInAbsence, "f", sp 50⟩]
-- The same in MINUS.
def absMinus : Pat := .minus (.opt (t ["x"] 10) (t ["x", "f"] 30) (sp 20)) (t ["y", "f"] 60) (sp 50)
#guard wdAllFaults absMinus == [⟨.optionalVarInAbsence, "f", sp 50⟩]
-- A certainly bound variable may be shared with an absence pattern.
#guard wellDesigned.check (.exists (.opt (t ["x"] 10) (t ["x", "f"] 30) (sp 20)) (t ["x", "m"] 60) (sp 50))
-- An optional inside EXISTS whose variable a filter there reads is fine.
#guard wellDesigned.check (.exists (t ["x"] 10)
  (.filter (.opt (t ["a"] 30) (t ["a", "u"] 40) (sp 35)) ["u"]) (sp 20))

-- Three well-designed nestings.
-- 1. `{ ?x p ?y OPTIONAL { ?y q ?z OPTIONAL { ?z r ?w } } }`
#guard wellDesigned.check (.opt (t ["x", "y"] 1) (.opt (t ["y", "z"] 3) (t ["z", "w"] 5) (sp 4)) (sp 2))
-- 2. `{ ?x p ?y OPTIONAL { ?x q ?z } OPTIONAL { ?x r ?w } }`: siblings share only ?x.
#guard wellDesigned.check (.opt (.opt (t ["x", "y"] 1) (t ["x", "z"] 3) (sp 2)) (t ["x", "w"] 5) (sp 4))
-- 3. `{ ?x p ?y OPTIONAL { ?y q ?z FILTER(?z > ?y) } } UNION { ?z r ?w }`: union branches apart.
#guard wellDesigned.check (.union
  (.opt (t ["x", "y"] 1) (.filter (t ["y", "z"] 3) ["z", "y"]) (sp 2)) (t ["z", "w"] 5))
-- A variable of an optional part used later in a join is not well-designed.
#guard !wellDesigned.check (.join (.opt (t ["x"] 1) (t ["x", "z"] 3) (sp 2)) (t ["z"] 5))
-- A Cypher OPTIONAL MATCH using a variable only an earlier OPTIONAL MATCH binds.
#guard !wellDesigned.check (.opt (.opt (t ["a"] 1) (t ["a", "b"] 3) (sp 2)) (t ["b", "c"] 5) (sp 4))

end WdExamples

end Metastrudel.Frontend
