import Metastrudel.Frontend.Cypher.Check
import Metastrudel.Frontend.Sparql.Translate

/-!
# The Cypher front-end: translation into a DSL program

Design D4–D6 and D8 of `add-query-frontends`, on the machinery of the SPARQL
translation (`Sparql.Translate`): the same state, flags, optional part
(`left_i`, `opt_i`, `ex_i`), Kleene filters and hashed predicate names.

* A node is `q.atom X _ _` (a member Atom of the scope), then one typing atom
  per label and one `k X lit` per property-map entry.
* A relationship is `q.match R _ _ T A B link`; an undirected one, or one with
  several types, is an auxiliary predicate with a clause per direction and type.
  Within one `MATCH`, two relationship variables differ (`R1 != R2`).
* `OPTIONAL MATCH` is an optional part. A property access `v.k` is an implicit
  optional part `k V K, K =< K`, guarded by `v`'s flag when `v` may be unbound,
  and shared by every use of `v.k` in the query.
* `WHERE` is the Kleene filter of `Filter.lean`; a path predicate is an `ex_j`
  Call over the outer variables it uses.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend
open Metastrudel.Frontend.Sparql (TS TM FEnv fresh varOf newDef callDef tt ff failG slotOf isVal linkGoal
  ofGoal elGoal guards addCertain envArgsOf valArgs optionalCore orderGoals finishFilter nameDefs
  modifiersOf isBlank)
open Metastrudel.Query (Goal Clause)

abbrev QTerm := Metastrudel.Query.Term

/-- The Element a Cypher name denotes (labels, relationship types, property keys). -/
def nameId (s : String) : TM Id := do
  match resolveIri (← read).nt s with
  | .ok x => return x
  | .error _ => return 0

def cyLitValue (l : LitForm) : Value :=
  match cypherLiteral l with
  | .ok v => v
  | .error _ => .bool false

/-! ## Keys

The environment and the state know a variable, an anonymous element and the value of a property
access by a string key. A backtick-quoted name may hold any character, so the three kinds of key
are kept apart: `_:` starts the key of an anonymous element, U+0001 that of a property value, and
a variable whose name starts like one of them has U+0002 in front. -/

/-- Does a name start like the key of something else? -/
def reservedName : List Char → Bool
  | '_' :: ':' :: _ => true
  | '\x01' :: _ | '\x02' :: _ => true
  | _ => false

/-- The key of the variable `s`. -/
def varKey (s : String) : String := if reservedName s.toList then "\x02" ++ s else s

/-- The name of the variable with key `s`. -/
def keyName (s : String) : String :=
  match s.toList with
  | '\x02' :: cs => String.ofList cs
  | _ => s

/-- An anonymous node or relationship is named by its position. -/
def anonName (sp : Span) : String := s!"_:#{sp.start.line}.{sp.start.col}"

def nodeName (n : NodePat) : String := match n.var with | some v => varKey v.name | none => anonName n.span
def relName (r : RelPat) : String := match r.var with | some v => varKey v.name | none => anonName r.span

/-- The names a path binds, anonymous ones included. -/
def pathNames' (p : PathPat) : List String :=
  nodeName p.head :: p.steps.flatMap fun (r, n) => [relName r, nodeName n]

/-- The key of the value of `v.k`, for the variable with key `v`. The run of U+0001 is one longer
than `v`, so the two names can be told apart whatever characters they hold. -/
def propKey (v k : String) : String :=
  String.ofList (List.replicate (v.length + 1) '\x01' ++ '\x02' :: (v.toList ++ k.toList))

/-- `q.atom X _ _`: an Atom that is a member of the scope. -/
def atomGoal (x : QTerm) : Goal :=
  if isVal x then failG else .match_ ⟨some (slotOf x), none, none, none, none, false, some .atom⟩

/-! ## Patterns -/

-- @tg: implements:: [[openspec:frontends#Class and label patterns are derived typing]]
-- @tg: implements:: [[openspec:frontends#Cypher node patterns]]
def trNode (n : NodePat) : TM (List Goal) := do
  let x ← varOf (nodeName n)
  let mut gs : List Goal := [atomGoal (.var x)]
  for l in n.labels do
    gs := gs ++ [ofGoal (.var x) (← nameId l.name)]
  for p in n.props do
    gs := gs ++ [linkGoal (← nameId p.key.name) (.var x) (.val (cyLitValue p.value))]
  return gs

/-- The ends a relationship may have, for the direction it is written in. -/
def relEnds (d : Direction) (a b : Nat) : List (Nat × Nat) :=
  match d with
  | .out => [(a, b)]
  | .inc => [(b, a)]
  | .either => [(a, b), (b, a)]

/-- One alternative per type and direction. -/
def relAlts (d : Direction) (a b : Nat) (tys : List Id) : List (Option Id × (Nat × Nat)) :=
  (if tys.isEmpty then [none] else tys.map some).flatMap fun t => (relEnds d a b).map fun e => (t, e)

-- @tg: implements:: [[openspec:frontends#Patterns map to Links]]
/-- A relationship between the node variables `a` and `b`: a Match on `link`, or an
auxiliary predicate with a clause per direction and type. Returns its goals and the
relationship variable. -/
def trRel (r : RelPat) (a b : Nat) : TM (List Goal × Nat) := do
  let rx ← varOf (relName r)
  let tys ← r.types.mapM fun t => nameId t.name
  let alts := relAlts r.dir a b tys
  let mk (t : Option Id) (e : Nat × Nat) : Goal :=
    .match_ ⟨some (.var rx), none, t.map .const, some (.var e.1), some (.var e.2), true, some .link⟩
  let mut gs : List Goal := []
  match alts with
  | [(t, e)] => gs := [mk t e]
  | _ =>
    let j ← newDef (alts.map fun (t, e) => ([.var rx, .var a, .var b], [mk t e])) 3
    gs := [callDef j [.var rx, .var a, .var b]]
  for p in r.props do
    gs := gs ++ [linkGoal (← nameId p.key.name) (.var rx) (.val (cyLitValue p.value))]
  return (gs, rx)

/-- A path pattern: its goals and its relationship variables. -/
def trPath (p : PathPat) : TM (List Goal × List Nat) := do
  let hx ← varOf (nodeName p.head)
  let mut gs ← trNode p.head
  let mut prev := hx
  let mut rels : List Nat := []
  for (r, n) in p.steps do
    let nx ← varOf (nodeName n)
    let (rg, rx) ← trRel r prev nx
    let ng ← trNode n
    gs := gs ++ rg ++ ng
    rels := rels ++ [rx]
    prev := nx
  return (gs, rels)

-- @tg: implements:: [[openspec:frontends#Cypher relationship patterns]]
/-- Two relationship variables of one `MATCH` never bind the same Link. -/
def uniqueness : List Nat → List Goal
  | [] => []
  | r :: rs => rs.map (fun s => (.call Eval.Builtin.ne [.var r, .var s] : Goal)) ++ uniqueness rs

/-! ## Filters -/

def trOperand : Operand → TM Frontend.Operand
  | .var v => do return .var (← varOf (varKey v.name))
  | .prop v k => do return .var (← varOf (propKey (varKey v.name) k.name))
  | .lit l _ => return .term (.val (cyLitValue l))

/-- The property access of an operand: the key of its variable, and the property. -/
def operandAccess : Operand → List (String × String)
  | .prop v k => [(varKey v.name, k.name)]
  | _ => []

/-- The property accesses of an expression. -/
def exprAccesses : Expr → List (String × String)
  | .or a b | .and a b => exprAccesses a ++ exprAccesses b
  | .not e => exprAccesses e
  | .cmp _ a b _ => (operandAccess a ++ operandAccess b)
  | .isNull _ a _ => operandAccess a
  | .bool .. | .path _ => []

-- @tg: implements:: [[openspec:frontends#Cypher properties are Attribute links]]
/-- The implicit optional part of `v.k` (design D5): `left_i(S)`, `opt_i`, `ex_i` over
`k V K, K =< K`, guarded by `v`'s flag. A repeated access reuses the first. -/
def access (fe : FEnv) (pre acc : List Goal) (v k : String) : TM (List Goal × FEnv) := do
  let pseudo := propKey v k
  if fe.has pseudo || !fe.has v then return (acc, fe)
  let xv ← varOf v
  let xk ← varOf pseudo
  let kid ← nameId k
  let qg := guards fe [v] ++
    [linkGoal kid (.var xv) (.var xk), .call Eval.Builtin.le [.var xk, .var xk]]
  let feIn : FEnv := (List.lookup v fe).toList.map (v, ·)
  let sArgs ← envArgsOf fe [v]
  -- the outer binding goals go in only when the group's own goals do not stand alone
  let left ← newDef [(sArgs, orderGoals (Sparql.closeWith pre sArgs acc))] sArgs.length
  optionalCore fe acc sArgs left [pseudo] (callDef left sArgs :: qg) (feIn ++ [(pseudo, tt)])

def accessAll (fe : FEnv) (pre acc : List Goal) (as : List (String × String)) : TM (List Goal × FEnv) := do
  let mut acc := acc
  let mut fe := fe
  for (v, k) in as.eraseDups do
    let (a, f) ← access fe pre acc v k
    acc := a
    fe := f
  return (acc, fe)

/-- A filter as the `Frontend.Expr` of `Filter.lean`; a path predicate becomes an `ex_j`
definition over the outer variables it uses, and an atom standing for its Call. -/
def trExpr (fe : FEnv) : Expr → TM Frontend.Expr
  | .or a b => do return .or (← trExpr fe a) (← trExpr fe b)
  | .and a b => do return .and (← trExpr fe a) (← trExpr fe b)
  | .not e => do return .not (← trExpr fe e)
  | .bool b _ => return .lit b
  | .cmp op a b _ => do return .cmp op (← trOperand a) (← trOperand b)
  | .isNull neg a _ => do
    match ← trOperand a with
    | .var i => return if neg then .bound i else .not (.bound i)
    | .term _ => return .lit neg
  | .path p => do
    let s := (pathNames' p).filter fe.has |>.eraseDups
    let sArgs ← valArgs s
    let (gs, rels) ← trPath p
    let j ← newDef [(sArgs, orderGoals (gs ++ uniqueness rels))] sArgs.length
    let a ← modifyGet fun st => (st.atoms.size, { st with atoms := st.atoms.push (callDef j sArgs) })
    return .atom a

-- @tg: implements:: [[openspec:frontends#Absence patterns]]
-- @tg: implements:: [[openspec:frontends#Existence patterns]]
/-- The `WHERE` of a clause over the goals so far: the property accesses first, then the
Kleene filter. -/
def applyCond (fe : FEnv) (pre acc : List Goal) (e : Expr) : TM (List Goal × FEnv) := do
  let (acc', fe') ← accessAll fe pre acc (exprAccesses e)
  let φ ← trExpr fe' e
  let goals ← finishFilter pre acc' fe' (some φ)
  return (orderGoals goals, fe')

/-! ## Clauses -/

/-- The variables a clause mentions: its patterns' and its filter's. -/
def clauseVars (m : MatchClause) : List String :=
  (m.pats.flatMap pathNames') ++
    (match m.cond with
      | some e => (exprVars e).map (varKey ·.name) ++ ((exprPaths e).flatMap pathNames')
      | none => [])

/-- A `MATCH` over the goals so far, as a plain conjunction (its `WHERE` included). -/
def trMatchPlain (fe : FEnv) (pre acc : List Goal) (m : MatchClause) : TM (List Goal × FEnv) := do
  let mut gs : List Goal := []
  let mut rels : List Nat := []
  for p in m.pats do
    let (g, r) ← trPath p
    gs := gs ++ g
    rels := rels ++ r
  let vs := m.pats.flatMap pathNames'
  let acc' := acc ++ guards fe vs ++ gs ++ uniqueness rels
  let fe' := addCertain fe vs
  match m.cond with
  | some e => applyCond fe' pre acc' e
  | none => return (orderGoals acc', fe')

-- @tg: implements:: [[openspec:frontends#Optional patterns compile to presence masks]]
-- @tg: implements:: [[openspec:frontends#Filters inside optional parts]]
-- @tg: implements:: [[openspec:frontends#Possibly unbound variables are guarded]]
def trClause (fe : FEnv) (acc : List Goal) (m : MatchClause) : TM (List Goal × FEnv) := do
  if !m.optional then trMatchPlain fe [] acc m
  else
    let used := clauseVars m
    let s := (fe.map (·.1)).filter used.contains
    let newVs := (m.pats.flatMap pathNames').eraseDups.filter fun v => !fe.has v
    let feIn : FEnv := s.filterMap fun v => (List.lookup v fe).map (v, ·)
    let sArgs ← envArgsOf fe s
    let left ← newDef [(sArgs, orderGoals acc)] sArgs.length
    let (qg, feQ) ← trMatchPlain feIn [callDef left sArgs] [] m
    optionalCore fe acc sArgs left newVs (callDef left sArgs :: qg) feQ

/-! ## Return -/

/-- A returned column: its name, the key its value is kept under, and whether it is aliased. -/
structure Col where
  name : String
  key : String
  aliased : Bool

def itemCol (i : Item) : Col :=
  match i.e with
  | .var v => { name := (i.alias.map (·.name)).getD v.name, key := varKey v.name, aliased := i.alias.isSome }
  | .prop v k =>
    { name := (i.alias.map (·.name)).getD (v.name ++ "." ++ k.name), key := propKey (varKey v.name) k.name,
      aliased := i.alias.isSome }
  | .lit .. => { name := "", key := "\x01", aliased := false }

def isPropKey (s : String) : Bool := s.toList.head? == some '\x01'

/-- The columns of a part whose clauses leave the environment `fe`. -/
def colsOf (s : Single) (fe : FEnv) : List Col :=
  if s.star then
    ((fe.map (·.1)).filter fun v => !isBlank v && !isPropKey v).map fun v =>
      { name := keyName v, key := v, aliased := false }
  else s.items.map itemCol

/-- The clauses of a part, then the property accesses of its columns and sort keys. -/
def trBody (s : Single) : TM (List Goal × FEnv) := do
  let mut acc : List Goal := []
  let mut fe : FEnv := []
  for m in s.clauses do
    let (a, f) ← trClause fe acc m
    acc := a
    fe := f
  accessAll fe [] acc ((s.items.flatMap (operandAccess ·.e)) ++ s.order.flatMap (operandAccess ·.e))

/-- The entry's arguments, a flag and a term per key, and the value variables of the keys. -/
def entryArgs (fe : FEnv) (keys : List String) : TM (List QTerm × List Nat) := do
  let mut args : List QTerm := []
  let mut xs : List Nat := []
  for k in keys do
    let x ← varOf k
    xs := xs ++ [x]
    match List.lookup k fe with
    | some f => args := args ++ [f, .var x]
    | none => args := args ++ [ff, ff]
  return (args, xs)

/-- One part of the query: its entry clause, the columns and their value variables. -/
def trSingle (s : Single) : TM (List QTerm × List Goal × List Col × List Nat) := do
  let (acc, fe) ← trBody s
  let cols := colsOf s fe
  let (args, xs) ← entryArgs fe (cols.map (·.key))
  return (args, orderGoals acc, cols, xs)

/-- The request modifiers of a single-part query: sort keys as column positions. -/
def modifiers (s : Single) (cols : List Col) : Modifiers :=
  { order := s.order.filterMap fun k =>
      let idx? := match k.e with
        | .var v => cols.findIdx? (fun (c : Col) => if c.aliased then c.name == v.name else c.key == varKey v.name)
        | .prop v key => cols.findIdx? (fun (c : Col) => c.key == propKey (varKey v.name) key.name && !c.aliased)
        | .lit .. => none
      idx?.map (·, k.dir)
    offset := (s.skip.map (·.1)).getD 0
    limit := s.limit.map (·.1) }

/-- The columns and the modifiers of a query: those of its first part. -/
def firstPart : List Single → List (List QTerm × List Goal × List Col × List Nat) → List (Name × Nat) × Modifiers
  | p :: _, (_, _, cols, _) :: _ => ((cols.map (·.name)).zipIdx, modifiers p cols)
  | _, _ => ([], {})

/-- The parts of a query: a clause of the entry per part, with the columns and the modifiers of
the first. -/
def trParts (ps : List Single) : TM (List (List QTerm × List Goal) × List (Name × Nat) × Modifiers) := do
  let rs ← ps.mapM trSingle
  let (shape, mods) := firstPart ps rs
  return (rs.map fun r => (r.1, r.2.1), shape, mods)

-- @tg: implements:: [[openspec:frontends#Cypher semantic preservation]]
-- @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
/-- A checked Cypher query as a Compiled query (design D1, D4–D6, D8). The hash `H` and
the home `h` fix the ids of the entry and the auxiliary predicates. -/
def translate (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) :
    Except FrontendError Compiled :=
  let m : TM (Id × ResultShape × Modifiers × List Clause × List Query.Local) := do
    let (cls, shape, mods) ← trParts (q.first :: q.rest.map (·.2))
    let arity := (cls.head?.map (·.1.length)).getD 0
    let _ ← newDef cls arity
    let st ← get
    let (clauses, ids, ls) := nameDefs H h st.display st.defs
    return (ids.back?.getD 0, ⟨shape, .cypher⟩, mods, clauses, ls)
  let ((entry, shape, mods, clauses, ls), _) := (m.run env).run {}
  if clauses.length > env.limits.clauses then
    .error { lang := .cypher, kind := .limit, limit := some ("program-clauses", env.limits.clauses),
             span := default }
  else .ok { program := ⟨clauses⟩, entry, shape, modifiers := mods, locals := ls }

end Metastrudel.Frontend.Cypher
