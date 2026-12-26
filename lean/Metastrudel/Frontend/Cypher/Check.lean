import Metastrudel.Frontend.Cypher.Print
import Metastrudel.Frontend.Sparql.Check

/-!
# The Cypher subset: the phases after parsing

Phases 3 to 5 of design D3 for Cypher, and the first fault of the first faulty
phase.

* Phase 3, literals: the Cypher literal table of ADR 0068 (`unsupported-literal`,
  `literal-out-of-bounds`).
* Phase 4, names: labels, relationship types and property keys resolve in the
  name table (`unknown-name`, `ambiguous-name`); a label that is a value class is
  `value-class`.
* Phase 5, structure: `undefined-variable` (including a new variable in a path
  predicate), well-designedness and `optional-var-in-absence` through the shared
  `Pat` check, `order-by-unprojected`, and the optional-part and union-branch limits.

`Env`, the phase order and `earliest` are the SPARQL ones.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend
open Metastrudel.Frontend.Sparql (Env earliest phases Pos.lt_iff Pos.le_iff Pos.le_of_not_lt Pos.le_refl
  Pos.le_trans Pos.le_of_lt earliest_none earliest_spec)

/-! ## The leaves of a query -/

def propLits (ps : List PropEntry) : List (LitForm × Span) := ps.map fun p => (p.value, p.span)

def pathLits (p : PathPat) : List (LitForm × Span) :=
  propLits p.head.props ++ p.steps.flatMap fun (r, n) => propLits r.props ++ propLits n.props

def operandLits : Operand → List (LitForm × Span)
  | .lit l sp => [(l, sp)]
  | _ => []

def exprLits : Expr → List (LitForm × Span)
  | .or a b | .and a b => exprLits a ++ exprLits b
  | .not e => exprLits e
  | .bool _ _ => []
  | .cmp _ a b _ => operandLits a ++ operandLits b
  | .isNull _ a _ => operandLits a
  | .path p => pathLits p

def clauseLits (m : MatchClause) : List (LitForm × Span) :=
  m.pats.flatMap pathLits ++ (m.cond.map exprLits).getD []

def singleLits (s : Single) : List (LitForm × Span) := s.clauses.flatMap clauseLits

def queryLits (q : Query) : List (LitForm × Span) := singleLits q.first ++ q.rest.flatMap (singleLits ·.2)

/-- A name that must resolve: a label, a relationship type or a property key. -/
inductive NameLeaf
  | label (i : Ident)
  | other (i : Ident)
  deriving DecidableEq, Repr, Inhabited

def propKeys (ps : List PropEntry) : List NameLeaf := ps.map fun p => .other p.key

def nodeNames (n : NodePat) : List NameLeaf := n.labels.map .label ++ propKeys n.props

def pathNames (p : PathPat) : List NameLeaf :=
  nodeNames p.head ++ p.steps.flatMap fun (r, n) => r.types.map .other ++ propKeys r.props ++ nodeNames n

def operandNames : Operand → List NameLeaf
  | .prop _ k => [.other k]
  | _ => []

def exprNames : Expr → List NameLeaf
  | .or a b | .and a b => exprNames a ++ exprNames b
  | .not e => exprNames e
  | .bool _ _ => []
  | .cmp _ a b _ => operandNames a ++ operandNames b
  | .isNull _ a _ => operandNames a
  | .path p => pathNames p

def itemNames (s : Single) : List NameLeaf :=
  s.items.flatMap (operandNames ·.e) ++ s.order.flatMap (operandNames ·.e)

def clauseNames (m : MatchClause) : List NameLeaf :=
  m.pats.flatMap pathNames ++ (m.cond.map exprNames).getD []

def singleNames (s : Single) : List NameLeaf := s.clauses.flatMap clauseNames ++ itemNames s

def queryNames (q : Query) : List NameLeaf := singleNames q.first ++ q.rest.flatMap (singleNames ·.2)

/-! ## Phase 3: literals -/

def litFault (l : LitForm) (sp : Span) : List FrontendError :=
  match cypherLiteral l with
  | .ok _ => []
  | .error f => [{ lang := .cypher, kind := f.kind, span := sp, message := s!"literal {litText l}" }]

/-! ## Phase 4: names -/

def nameFault (env : Env) (i : Ident) : List FrontendError :=
  match resolveIri env.nt i.name with
  | .ok _ => []
  | .error f => [{ lang := .cypher, kind := f.kind, span := i.span, subject := some i.name,
                   message := s!"name {i.name}" }]

def leafNameFaults (env : Env) : NameLeaf → List FrontendError
  | .other i => nameFault env i
  | .label i =>
    match resolveIri env.nt i.name with
    | .ok x =>
      if env.isValueClass x then
        [{ lang := .cypher, kind := .valueClass, span := i.span, subject := some i.name,
           message := s!"value class {i.name}" }]
      else []
    | .error _ => nameFault env i

/-! ## Phase 5: structure -/

def pathVars (p : PathPat) : List Ident :=
  (p.head.var.toList) ++ p.steps.flatMap fun (r, n) => r.var.toList ++ n.var.toList

def operandVar : Operand → List Ident
  | .var v | .prop v _ => [v]
  | .lit .. => []

/-- The variables a filter reads outside path predicates. -/
def exprVars : Expr → List Ident
  | .or a b | .and a b => exprVars a ++ exprVars b
  | .not e => exprVars e
  | .bool _ _ => []
  | .cmp _ a b _ => operandVar a ++ operandVar b
  | .isNull _ a _ => operandVar a
  | .path _ => []

/-- The path predicates of a filter. -/
def exprPaths : Expr → List PathPat
  | .or a b | .and a b => exprPaths a ++ exprPaths b
  | .not e => exprPaths e
  | .path p => [p]
  | _ => []

def names (is : List Ident) : List String := is.map (·.name)

/-- The well-designedness pattern of a clause's patterns. -/
def patOfPaths (ps : List PathPat) : Pat :=
  ps.foldl (fun acc p => .join acc (.triple (names (pathVars p)) p.head.span)) .empty

/-- A filter: its path predicates are existence patterns on the filtered pattern. -/
def patFilter (p : Pat) (e : Expr) : Pat :=
  let withPaths := (exprPaths e).foldl
    (fun acc q => .exists acc (.triple (names (pathVars q)) q.head.span) q.head.span) p
  .filter withPaths (names (exprVars e))

def patOfClause (acc : Pat) (m : MatchClause) : Pat :=
  let pc := patOfPaths m.pats
  if m.optional then
    .opt acc (match m.cond with | some e => patFilter pc e | none => pc) m.span
  else
    match m.cond with
    | some e => patFilter (.join acc pc) e
    | none => .join acc pc

def patOfSingle (s : Single) : Pat := s.clauses.foldl patOfClause .empty

def wdError (f : WdFault) : FrontendError :=
  { lang := .cypher, kind := f.kind, span := f.span, subject := some f.var,
    message := s!"{f.kind.name} {f.var}" }

def undefinedVar (i : Ident) : FrontendError :=
  { lang := .cypher, kind := .undefinedVariable, span := i.span, subject := some i.name,
    message := s!"undefined variable {i.name}" }

/-- Undefined variables, clause by clause: a `WHERE` reads the variables bound so far,
this clause's included, and a path predicate binds nothing. Returns the variables bound
after the clauses. -/
def clauseUndefined (bound : List String) (m : MatchClause) : List String × List FrontendError :=
  let bound' := bound ++ names (m.pats.flatMap pathVars)
  let used := (match m.cond with
    | some e => exprVars e ++ (exprPaths e).flatMap pathVars
    | none => [])
  (bound', (used.filter fun i => !bound'.contains i.name).map undefinedVar)

def boundAfter (s : Single) : List String × List FrontendError :=
  s.clauses.foldl (fun (b, es) m =>
    let (b', es') := clauseUndefined b m
    (b', es ++ es')) ([], [])

/-- The variables `RETURN *` projects, in order of first occurrence. -/
def starVars (bound : List String) : List String := bound.eraseDups

/-- Does the projection hold this sort key? -/
def projectedKey (s : Single) (bound : List String) (k : Operand) : Bool :=
  match k with
  | .var v =>
    (s.items.any fun it => (match it.alias with
        | some a => a.name == v.name
        | none => (match it.e with | .var w => w.name == v.name | _ => false))) ||
    (s.star && (starVars bound).contains v.name)
  | .prop v key =>
    s.items.any fun it => it.alias.isNone && (match it.e with
      | .prop w k' => w.name == v.name && k'.name == key.name
      | _ => false)
  | .lit .. => false

-- @tg: implements:: [[openspec:frontends#Sort keys are projected columns]]
def singleStructFaults (s : Single) : List FrontendError :=
  let (bound, undefs) := boundAfter s
  let wd := (wdAllFaults (patOfSingle s)).map wdError
  let itemUndef := (s.items.flatMap (operandVar ·.e)).filter (fun i => !bound.contains i.name)
  let ord := s.order.flatMap fun k =>
    match operandVar k.e with
    | [v] =>
      if projectedKey s bound k.e then []
      else if bound.contains v.name then
        [{ lang := .cypher, kind := .orderByUnprojected, span := k.span, subject := some v.name,
           message := s!"sort key {v.name} is not projected" }]
      else
        -- an alias of a returned item is projected; any other unbound name is undefined
        [undefinedVar v]
    | _ => []
  undefs ++ wd ++ itemUndef.map undefinedVar ++ ord

def operandProps : Operand → List Span
  | .prop _ k => [k.span]
  | _ => []

def exprProps : Expr → List Span
  | .or a b | .and a b => exprProps a ++ exprProps b
  | .not e => exprProps e
  | .cmp _ a b _ => operandProps a ++ operandProps b
  | .isNull _ a _ => operandProps a
  | .bool .. | .path _ => []

/-- The optional parts of one part of a query: each `OPTIONAL MATCH`, and each property
access (an implicit optional part, design D5). -/
def singleOptionalSpans (s : Single) : List Span :=
  (s.clauses.filter (·.optional)).map (·.span) ++
  s.clauses.flatMap (fun m => (m.cond.map exprProps).getD []) ++
  s.items.flatMap (operandProps ·.e) ++ s.order.flatMap (operandProps ·.e)

def optionalSpans (q : Query) : List Span :=
  (q.first :: q.rest.map (·.2)).flatMap singleOptionalSpans

def unionBranches (q : Query) : Nat := q.rest.length

def structFaults (env : Env) (q : Query) : List FrontendError :=
  let per := (q.first :: q.rest.map (·.2)).flatMap singleStructFaults
  let opts := optionalSpans q
  let lo := match opts.drop env.limits.optionals with
    | sp :: _ => [limitErr "optional-parts" env.limits.optionals sp]
    | [] => []
  let lu := if unionBranches q + 1 > env.limits.unions then
      [limitErr "union-branches" env.limits.unions ((opts.head?).getD default)]
    else []
  per ++ lo ++ lu

/-! ## The phases and the first fault -/

/-- The faults phase `ph` finds. Each phase reads only `parse`'s result, so it is defined
whether or not an earlier phase found a fault; `check` looks at a phase only when every
earlier one found nothing. -/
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
    | .ok ⟨some q, _⟩ => (queryLits q).flatMap fun (l, sp) => litFault l sp
    | _ => []
  | .names =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => (queryNames q).flatMap (leafNameFaults env)
    | _ => []
  | .structure_ =>
    match parse src env.limits with
    | .ok ⟨some q, _⟩ => structFaults env q
    | _ => []

-- @tg: implements:: [[openspec:frontends#Compile phases]]
/-- The first phase that finds a fault (the last phase when none does). -/
def firstFaultyPhase (env : Env) (src : String) : Phase :=
  (phases.find? fun ph => !(faults env src ph).isEmpty).getD .structure_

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

end Metastrudel.Frontend.Cypher
