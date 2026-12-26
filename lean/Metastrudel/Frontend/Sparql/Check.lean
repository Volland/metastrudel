import Metastrudel.Frontend.Sparql.Print
import Metastrudel.Frontend.WellDesigned
import Metastrudel.Typing

/-!
# The SPARQL subset: the five fault phases

Design D3: faults are found in five phases, (1) syntax, (2) constructs,
(3) literals, (4) names, (5) structure, and a phase runs only when every
earlier phase found nothing. `faults ph src env` lists the faults phase `ph`
finds (computed only from the results of the earlier phases), `firstFaultyPhase`
is the first phase that finds any, and `check` reports the fault of that phase
whose span starts first. `firstError_min` proves exactly that.

* Phase 1 is `parse`'s error (syntax, or the source-size or depth limit).
* Phase 2 is the construct faults the parser recorded.
* Phase 3 runs the SPARQL literal table on every literal.
* Phase 4 resolves every IRI through the name table, and rejects a value class.
* Phase 5 checks well-designedness (task 2.5), `order-by-unprojected`, and the
  optional-part and union-branch limits, which it measures.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend

/-- What a compilation reads besides the source: the name table of interface A3,
the classes the caller knows to be value classes (refined value types; every
Primitive is one), and the limits. -/
structure Env where
  nt : Query.NameTable := []
  valueClasses : List Id := []
  limits : Limits := {}

def Env.isValueClass (env : Env) (x : Id) : Bool := Typing.isPrimitive x || env.valueClasses.contains x

/-- A leaf of the AST that a later phase inspects, in source order. -/
inductive Leaf
  /-- A subject, object, filter operand or graph name. -/
  | node (n : Node)
  /-- The class of `?x a C`. -/
  | cls (n : Node)
  /-- An IRI in a path. -/
  | pathIri (s : String) (sp : Span)
  /-- A variable in a verb or `BOUND`. -/
  | var (v : String) (sp : Span)
  deriving DecidableEq, Repr, Inhabited

def pathLeaves : Path → List Leaf
  | .iri s sp => [.pathIri s sp]
  | .inv p => pathLeaves p
  | .seq a b | .alt a b => pathLeaves a ++ pathLeaves b

def verbLeaves : Verb → List Leaf
  | .var v sp => [.var v sp]
  | .a _ => []
  | .path p => pathLeaves p

mutual
def leavesE : Expr → List Leaf
  | .or a b => leavesE a ++ leavesE b
  | .and a b => leavesE a ++ leavesE b
  | .not e => leavesE e
  | .cmp _ a b _ => [.node a, .node b]
  | .bound v sp => [.var v sp]
  | .exists _ g _ => leavesG g
def leavesElt : Elt → List Leaf
  | .triple s v o =>
    .node s :: verbLeaves v ++ [match v with | .a _ => .cls o | _ => .node o]
  | .union gs => leavesGs gs
  | .optional g _ => leavesG g
  | .minus g _ => leavesG g
  | .graph n g _ => .node n :: leavesG g
  | .filter e => leavesE e
def leavesG : List Elt → List Leaf
  | [] => []
  | e :: es => leavesElt e ++ leavesG es
def leavesGs : List (List Elt) → List Leaf
  | [] => []
  | g :: gs => leavesG g ++ leavesGs gs
end

/-! ## Phase 3: literals -/

def litFault (l : LitForm) (sp : Span) : List FrontendError :=
  match sparqlLiteral l with
  | .ok _ => []
  | .error f => [{ lang := .sparql, kind := f.kind, span := sp,
                   message := s!"literal {litText l}" }]

def leafLitFaults : Leaf → List FrontendError
  | .node (.lit l sp) | .cls (.lit l sp) => litFault l sp
  | _ => []

/-! ## Phase 4: names -/

def nameFault (env : Env) (s : String) (sp : Span) : List FrontendError :=
  match resolveIri env.nt s with
  | .ok _ => []
  | .error f => [{ lang := .sparql, kind := f.kind, span := sp, subject := some s,
                   message := s!"name {iriText s}" }]

def valueClassFault (sp : Span) (s : String) : FrontendError :=
  { lang := .sparql, kind := .valueClass, span := sp, subject := some (iriName s),
    message := s!"value class {iriName s}" }

def leafNameFaults (env : Env) : Leaf → List FrontendError
  | .node (.iri s sp) | .pathIri s sp => nameFault env s sp
  | .cls (.iri s sp) =>
    match resolveIri env.nt s with
    | .ok x => if env.isValueClass x then [valueClassFault sp s] else []
    | .error _ => nameFault env s sp
  | .cls (.lit l sp) => [valueClassFault sp (litText l)]
  | _ => []

/-! ## Phase 5: structure -/

def nodeVars : Node → List String
  | .var v _ => [v]
  | _ => []

def verbVars : Verb → List String
  | .var v _ => [v]
  | _ => []

def nodeSpan : Node → Span
  | .var _ sp | .iri _ sp | .lit _ sp => sp

/-- The variables a filter uses outside its `EXISTS` groups. -/
def exprVars : Expr → List String
  | .or a b => exprVars a ++ exprVars b
  | .and a b => exprVars a ++ exprVars b
  | .not e => exprVars e
  | .cmp _ a b _ => nodeVars a ++ nodeVars b
  | .bound v _ => [v]
  | .exists _ _ _ => []

mutual
/-- Wrap `acc` in one `exists` per `EXISTS` group of a filter. -/
def patExists (acc : Pat) : Expr → Pat
  | .or a b => patExists (patExists acc a) b
  | .and a b => patExists (patExists acc a) b
  | .not e => patExists acc e
  | .exists _ g sp => .exists acc (patFilters (patSeq .empty g) g) sp
  | .cmp _ _ _ _ => acc
  | .bound _ _ => acc
def patElt (acc : Pat) : Elt → Pat
  | .triple s v o => .join acc (.triple (nodeVars s ++ verbVars v ++ nodeVars o) (nodeSpan s))
  | .union gs => .join acc (patU gs)
  | .optional g sp => .opt acc (patFilters (patSeq .empty g) g) sp
  | .minus g sp => .minus acc (patFilters (patSeq .empty g) g) sp
  | .graph n g sp => .join acc (.graph (nodeVars n) sp (patFilters (patSeq .empty g) g))
  | .filter _ => acc
/-- The patterns of a group, joined left to right (`OPTIONAL` and `MINUS` take
everything before them as their left side). -/
def patSeq (acc : Pat) : List Elt → Pat
  | [] => acc
  | e :: es => patSeq (patElt acc e) es
/-- The group's filters, which scope over the whole group. -/
def patFilters (acc : Pat) : List Elt → Pat
  | [] => acc
  | .filter e :: es => patFilters (.filter (patExists acc e) (exprVars e)) es
  | _ :: es => patFilters acc es
def patU : List (List Elt) → Pat
  | [] => .empty
  | [g] => patFilters (patSeq .empty g) g
  | g :: gs => .union (patFilters (patSeq .empty g) g) (patU gs)
end

/-- The well-designedness pattern of a group (task 2.5's algebra). -/
def patG (g : List Elt) : Pat := patFilters (patSeq .empty g) g

/-- The in-scope variables of a pattern, in order of first occurrence (SPARQL
§18.2.1: not those only in `MINUS` or `EXISTS`). -/
def inScope : Pat → List String
  | .triple vs _ => vs
  | .empty => []
  | .join a b | .opt a b _ | .union a b => inScope a ++ inScope b
  | .graph g _ p => g ++ inScope p
  | .minus a _ _ => inScope a
  | .filter p _ => inScope p
  | .exists p _ _ => inScope p

/-- The projected variables: the listed ones, or for `*` the in-scope ones
without blank nodes (design D4). -/
def projected (q : Query) : List String :=
  match q.form with
  | .select _ (some vs) => vs.map (·.1)
  | .select _ none => ((inScope (patG q.where_)).filter (!isBlank ·)).eraseDups
  | .ask => []

mutual
/-- Every element, nested ones included, in source order. -/
def allElts : List Elt → List Elt
  | [] => []
  | e :: es => e :: eltChildren e ++ allElts es
def eltChildren : Elt → List Elt
  | .union gs => allEltsL gs
  | .optional g _ => allElts g
  | .minus g _ => allElts g
  | .graph _ g _ => allElts g
  | .filter e => exprElts e
  | .triple _ _ _ => []
def allEltsL : List (List Elt) → List Elt
  | [] => []
  | g :: gs => allElts g ++ allEltsL gs
def exprElts : Expr → List Elt
  | .or a b => exprElts a ++ exprElts b
  | .and a b => exprElts a ++ exprElts b
  | .not e => exprElts e
  | .exists _ g _ => allElts g
  | .cmp _ _ _ _ => []
  | .bound _ _ => []
end

def optionalSpans (q : Query) : List Span :=
  (allElts q.where_).filterMap fun | .optional _ sp => some sp | _ => none

def unionBranches (q : Query) : Nat :=
  ((allElts q.where_).map fun | .union gs => (if gs.length ≥ 2 then gs.length else 0) | _ => 0).sum

def wdError (f : WdFault) : FrontendError :=
  { lang := .sparql, kind := f.kind, span := f.span, subject := some f.var,
    message := s!"{f.kind.name} ?{f.var}" }

-- @tg: implements:: [[openspec:frontends#Sort keys are projected columns]]
def structFaults (env : Env) (q : Query) : List FrontendError :=
  let wd := (wdAllFaults (patG q.where_)).map wdError
  let proj := projected q
  let ord := q.order.filterMap fun k =>
    if proj.contains k.var then none
    else some { lang := .sparql, kind := .orderByUnprojected, span := k.span, subject := some k.var,
                message := s!"sort key ?{k.var} is not projected" }
  let opts := optionalSpans q
  let lo := match opts.drop env.limits.optionals with
    | sp :: _ => [limitErr "optional-parts" env.limits.optionals sp]
    | [] => []
  let lu := if unionBranches q > env.limits.unions then
      [limitErr "union-branches" env.limits.unions ((opts.head?).getD default)]
    else []
  wd ++ ord ++ lo ++ lu

/-! ## The phases and the first fault -/

def phases : List Phase := [.syntax, .constructs, .literals, .names, .structure_]

/-- The faults phase `ph` finds. Each phase reads only `parse`'s result, so it
is defined whether or not an earlier phase found a fault; `check` looks at a
phase only when every earlier one found nothing. -/
def faults (env : Env) (src : String) : Phase → List FrontendError
  | .syntax =>
    match parse src env.limits with
    | .error e => [e]
    | .ok ⟨none, []⟩ => [synErr (srcSpan src) "no query"]
    | .ok _ => []
  | .constructs =>
    match parse src env.limits with
    | .ok p => p.constructs
    | .error _ => []
  | .literals =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => (leavesG q.where_).flatMap leafLitFaults
    | _ => []
  | .names =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => (leavesG q.where_).flatMap (leafNameFaults env)
    | _ => []
  | .structure_ =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => structFaults env q
    | _ => []

-- @tg: implements:: [[openspec:frontends#Compile phases]]
/-- The first phase that finds a fault (the last phase when none does). -/
def firstFaultyPhase (env : Env) (src : String) : Phase :=
  (phases.find? fun ph => !(faults env src ph).isEmpty).getD .structure_

/-- The fault whose span starts first (the first such in the list on a tie). -/
def earliest : List FrontendError → Option FrontendError
  | [] => none
  | e :: es =>
    match earliest es with
    | none => some e
    | some m => if m.span.start < e.span.start then some m else some e

-- @tg: implements:: [[openspec:frontends#First fault is reported]]
-- @tg: implements:: [[openspec:frontends#Compile errors]]
/-- Phases 1–5: the query, or the first fault of the first faulty phase. -/
def check (env : Env) (src : String) : Except FrontendError Query :=
  match earliest (faults env src (firstFaultyPhase env src)) with
  | some e => .error e
  | none =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => .ok q
    | _ => .error (synErr (srcSpan src) "no query")

/-! ## `firstError_min` -/

theorem Pos.lt_iff {a b : Pos} : a < b ↔ a.line < b.line ∨ (a.line = b.line ∧ a.col < b.col) :=
  Iff.rfl

theorem Pos.le_iff {a b : Pos} : a ≤ b ↔ a.line < b.line ∨ (a.line = b.line ∧ a.col ≤ b.col) :=
  Iff.rfl

theorem Pos.le_of_not_lt {a b : Pos} (h : ¬ a < b) : b ≤ a := by
  rw [Pos.lt_iff] at h; rw [Pos.le_iff]; omega

theorem Pos.le_refl (a : Pos) : a ≤ a := by
  rw [Pos.le_iff]; omega

theorem Pos.le_trans {a b c : Pos} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  rw [Pos.le_iff] at *; omega

theorem Pos.le_of_lt {a b : Pos} (h : a < b) : a ≤ b := by
  rw [Pos.lt_iff] at h; rw [Pos.le_iff]; omega

theorem earliest_none : ∀ {l : List FrontendError}, earliest l = none → l = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [earliest] at h
    split at h
    · simp at h
    · split at h <;> simp at h

theorem earliest_spec : ∀ {l : List FrontendError} {e : FrontendError}, earliest l = some e →
    e ∈ l ∧ ∀ e' ∈ l, e.span.start ≤ e'.span.start
  | [], _, h => by simp [earliest] at h
  | x :: xs, e, h => by
    simp only [earliest] at h
    cases hm : earliest xs with
    | none =>
      rw [hm] at h
      cases h
      have := earliest_none hm
      subst this
      simp [Pos.le_refl]
    | some m =>
      rw [hm] at h
      obtain ⟨hmem, hmin⟩ := earliest_spec hm
      by_cases hlt : m.span.start < x.span.start
      · simp only [hlt, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Pos.le_of_lt hlt
        · exact hmin e' he'
      · simp only [hlt, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, ?_⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Pos.le_refl _
        · exact Pos.le_trans (Pos.le_of_not_lt hlt) (hmin e' he')

-- @tg: verifies:: [[openspec:frontends#First fault is reported]] {level: proof}
/-- A compile error is a fault of the first phase that finds any, and no fault
of that phase starts before it; every earlier phase found nothing. -/
theorem firstError_min (env : Env) (src : String) (e : FrontendError)
    (h : check env src = .error e) :
    let ph := firstFaultyPhase env src
    (e ∈ faults env src ph ∧ ∀ e' ∈ faults env src ph, e.span.start ≤ e'.span.start) := by
  intro ph
  unfold check at h
  cases he : earliest (faults env src (firstFaultyPhase env src)) with
  | some m =>
    rw [he] at h
    cases h
    exact earliest_spec he
  | none =>
    exfalso
    have hnil := earliest_none he
    -- no phase finds a fault, so the parse produced a query
    have hall : ∀ p ∈ phases, (faults env src p).isEmpty = true := by
      intro p hp
      unfold firstFaultyPhase at hnil
      cases hf : phases.find? (fun ph => !(faults env src ph).isEmpty) with
      | none =>
        have := List.find?_eq_none.mp hf p hp
        simpa using this
      | some q =>
        have hq := List.find?_some hf
        rw [hf] at hnil
        simp only [Option.getD_some] at hnil
        simp [hnil] at hq
    have h1 := hall .syntax (by simp [phases])
    have h2 := hall .constructs (by simp [phases])
    rw [he] at h
    simp only [faults] at h1 h2
    revert h h1 h2
    cases parse src env.limits with
    | error _ => simp
    | ok p =>
      rcases p with ⟨q, cs⟩
      cases q <;> cases cs <;> simp

end Metastrudel.Frontend.Sparql
