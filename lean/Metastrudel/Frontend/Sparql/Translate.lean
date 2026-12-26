import Metastrudel.Frontend.Sparql.Check
import Metastrudel.Frontend.AuxName
import Metastrudel.Normalize
import Metastrudel.Surface
import Metastrudel.Frontend.Sparql.OkAfter

/-!
# The SPARQL front-end: translation into a DSL program

Design D4–D6 and D8 of `add-query-frontends`. `translate` turns a checked query
into a `Compiled`: a canonical `Query.Program`, its entry, the result shape and
the request modifiers.

* Each source variable has one value variable; a variable that may be unbound
  also has a Bool flag (design D5). A flag that is always `true` is the
  constant `true` and is left out of argument lists.
* Patterns map onto Elements per D4: a link Match with `q:isa`, a variable
  predicate with `q:type` and shape `q.link`, `el X _ _, C X` for a class,
  `el c _ _, c |- P` for `GRAPH`.
* `P OPTIONAL { Q FILTER f }` becomes `left_i`, `opt_i`, `ex_i` (D5).
  `MINUS` and `[NOT] EXISTS` become `ex_j` Calls; filters use the Kleene
  translation of `Filter.lean`, a disjunction becoming one clause per branch of
  an auxiliary predicate over a binder predicate.
* Auxiliary predicates are built with placeholder ids and named bottom-up by
  `auxName` (D8), each clause renumbered by binding order (`canonClause`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Slot MatchPat Goal Clause Program)

abbrev QTerm := Metastrudel.Query.Term

/-- An auxiliary definition under construction: clauses (head arguments, body)
that Call earlier definitions through placeholder ids, and the arity. -/
structure PDef where
  clauses : List (List QTerm × List Goal)
  arity : Nat
  deriving Repr, Inhabited

structure TS where
  defs : Array PDef := #[]
  next : Nat := 0
  /-- Source variable ↦ its value variable. -/
  vars : List (String × Nat) := []
  /-- Display names of value variables (the `q:hints`, design D8). -/
  display : List (Nat × String) := []
  /-- The goal each filter atom (an `ex_j` Call) stands for. -/
  atoms : Array Goal := #[]
  deriving Inhabited

abbrev TM := ReaderT Env (StateM TS)

/-- Placeholder ids for definitions under construction, above every real id. -/
def phBase : Nat := 2 ^ 136
def ph (j : Nat) : Id := ⟨phBase + j⟩

def tt : QTerm := .val (.bool true)
def ff : QTerm := .val (.bool false)
def failG : Goal := .call Eval.Builtin.fail []

def fresh : TM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

-- @tg: implements:: [[openspec:frontends#Variable names do not change identity]]
/-- The value variable of a source variable. -/
def varOf (v : String) : TM Nat := do
  match List.lookup v (← get).vars with
  | some i => return i
  | none =>
    let i ← fresh
    modify fun s => { s with vars := s.vars ++ [(v, i)],
                             display := if isBlank v then s.display else s.display ++ [(i, v)] }
    return i

def newDef (cs : List (List QTerm × List Goal)) (arity : Nat) : TM Nat :=
  modifyGet fun s => (s.defs.size, { s with defs := s.defs.push ⟨cs, arity⟩ })

def callDef (j : Nat) (args : List QTerm) : Goal := .call (ph j) args

def iriId (s : String) : TM Id := do
  match resolveIri (← read).nt s with
  | .ok x => return x
  | .error _ => return 0

def litValue (l : LitForm) : Value :=
  match sparqlLiteral l with
  | .ok v => v
  | .error _ => .bool false

def nodeTerm : Node → TM QTerm
  | .var v _ => return .var (← varOf v)
  | .iri s _ => return .const (← iriId s)
  | .lit l _ => return .val (litValue l)

def slotOf : QTerm → Slot
  | .var i => .var i
  | .const x => .const x
  | .val v => .val v
  | _ => .const 0

def isVal : QTerm → Bool
  | .val _ => true
  | _ => false

-- @tg: implements:: [[openspec:frontends#Patterns map to Links]]
/-- `p S O`: a Link of type p or a subtype from S to O (a Value is never a subject). -/
def linkGoal (p : Id) (s o : QTerm) : Goal :=
  if isVal s then failG
  else .match_ ⟨none, none, some (.const p), some (slotOf s), some (slotOf o), true, none⟩

-- @tg: implements:: [[openspec:frontends#Patterns map to Links]]
/-- `q.match _ _ P _ S O q.link`: P binds the declared type. -/
def varPredGoal (p s o : QTerm) : Goal :=
  if isVal s then failG
  else .match_ ⟨none, none, some (slotOf p), some (slotOf s), some (slotOf o), false, some .link⟩

/-- `el X _ _`: X is a member of the scope. -/
def elGoal (x : QTerm) : Goal :=
  if isVal x then failG else .match_ ⟨some (slotOf x), none, none, none, none, false, none⟩

-- @tg: implements:: [[openspec:frontends#Class and label patterns are derived typing]]
/-- `C X`: the typing atom, the Call `of q.here X C`. -/
def ofGoal (x : QTerm) (c : Id) : Goal := .call Eval.Builtin.of [.const Eval.Builtin.here, x, .const c]

/-- No solution, with every variable of `ts` still bound, so that a clause that uses them stays
safe. -/
def failWith (ts : List QTerm) : List Goal :=
  failG :: ts.flatMap fun | .var i => [elGoal (.var i)] | _ => []

def metaContext : Id := (List.lookup "meta.context" Query.shippedNames).getD 0

/-! ## Paths and flags -/

-- @tg: implements:: [[openspec:frontends#Property paths expand into patterns]]
/-- A path between two terms (design D4): a sequence joins on a fresh variable,
`^p` swaps the ends, and `p1|p2` is an auxiliary predicate with one clause per side. -/
def trPath : Path → QTerm → QTerm → TM (List Goal)
  | .iri s _, a, b => do
    let p ← iriId s
    -- a Value is never a subject: `?x ^p "a"` has no solution, but the goal list must still
    -- bind `?x` (the clause stays safe), so the other end gets a membership goal
    return if isVal a then failG :: (match b with | .var _ => [elGoal b] | _ => [])
      else [linkGoal p a b]
  | .inv p, a, b => trPath p b a
  | .seq p q, a, b => do
    let z ← fresh
    return (← trPath p a (.var z)) ++ (← trPath q (.var z) b)
  | .alt p q, a, b => do
    let x ← fresh
    let y ← fresh
    let g1 ← trPath p (.var x) (.var y)
    let g2 ← trPath q (.var x) (.var y)
    let j ← newDef [([.var x, .var y], g1), ([.var x, .var y], g2)] 2
    return [callDef j [a, b]]

/-- The in-scope variables of a pattern, each with its flag (`true` when it is
always bound). -/
abbrev FEnv := List (String × QTerm)

def FEnv.has (fe : FEnv) (v : String) : Bool := fe.any (·.1 == v)

def addCertain (fe : FEnv) (vs : List String) : FEnv :=
  vs.foldl (fun fe v => if fe.has v then fe else fe ++ [(v, tt)]) fe

/-- The guards `B = true` of the variables of `vs` that may be unbound. -/
def guards (fe : FEnv) (vs : List String) : List Goal :=
  vs.eraseDups.filterMap fun v =>
    match List.lookup v fe with
    | some f => if f == tt then none else some (.call Eval.Builtin.eq [f, tt])
    | none => none

/-- The arguments that carry an environment: each variable's flag (unless it is
`true`) and its value variable. -/
def envArgs (fe : FEnv) : TM (List QTerm) := do
  let mut out := []
  for (v, f) in fe do
    let x ← varOf v
    out := out ++ (if f == tt then [] else [f]) ++ [.var x]
  return out

/-- The arguments of a variable list: the value variables. -/
def valArgs (vs : List String) : TM (List QTerm) := vs.mapM fun v => do return .var (← varOf v)

/-! ## Filters -/

def opOf : Node → TM Operand
  | .var v _ => do return .var (← varOf v)
  | .iri s _ => do return .term (.ref (← iriId s))
  | .lit l _ => return .term (.val (litValue l))

def nameOf (i : Nat) : TM (Option String) := do
  return ((← get).vars.find? (·.2 == i)).map (·.1)

def flagOf (fe : FEnv) (i : Nat) : TM (Option QTerm) := do
  match ← nameOf i with
  | some v => return List.lookup v fe
  | none => return none

def opTerm (fe : FEnv) : Operand → TM QTerm
  | .var i => do return if (← flagOf fe i).isSome then .var i else ff
  | .term (.ref x) => return .const x
  | .term (.val v) => return .val v

def cmpId : Eval.CmpOp → Id
  | .eq => Eval.Builtin.eq | .ne => Eval.Builtin.ne | .lt => Eval.Builtin.lt | .le => Eval.Builtin.le

def kgoal (fe : FEnv) : KGoal → TM (List Goal)
  | .flag i b => do
    match ← flagOf fe i with
    | none => return if b then [failG] else []
    | some f =>
      if f == tt then return if b then [] else [failG]
      else return [.call Eval.Builtin.eq [f, .val (.bool b)]]
  | .cmp op a b => do return [.call (cmpId op) [← opTerm fe a, ← opTerm fe b]]
  | .call j => do return [(← get).atoms.getD j failG]
  | .ncall j => do return [.not [(← get).atoms.getD j failG]]

def _root_.Metastrudel.Frontend.KForm.hasDisj : KForm → Bool
  | .disj _ _ => true
  | .conj a b => a.hasDisj || b.hasDisj
  | _ => false

/-- The goals of a negation-free form; a disjunction is an auxiliary predicate
whose clauses each start with the binder Call. -/
def kform (fe : FEnv) (bind : Option (Nat × List QTerm)) : KForm → TM (List Goal)
  | .goal g => kgoal fe g
  | .conj a b => do return (← kform fe bind a) ++ (← kform fe bind b)
  | .disj a b => do
    match bind with
    | some (bj, l) =>
      let ga ← kform fe bind a
      let gb ← kform fe bind b
      let j ← newDef [(l, callDef bj l :: ga), (l, callDef bj l :: gb)] l.length
      return [callDef j l]
    | none => return [failG]
  | .top => return []
  | .bot => return [failG]

def isCmpPred (p : Id) : Bool :=
  p == Eval.Builtin.eq || p == Eval.Builtin.ne || p == Eval.Builtin.lt ||
  p == Eval.Builtin.le || p == Eval.Builtin.gt || p == Eval.Builtin.ge

def _root_.Metastrudel.Frontend.KForm.hasAtom : KForm → Bool
  | .goal (.call _) | .goal (.ncall _) => true
  | .conj a b | .disj a b => a.hasAtom || b.hasAtom
  | _ => false

def termVars : QTerm → List Nat
  | .var i => [i]
  | _ => []

def slotVars : Slot → List Nat
  | .var i => [i]
  | _ => []

def slotsVars (xs : List (Option Slot)) : List Nat := xs.flatMap fun | some x => slotVars x | none => []

mutual
/-- The value variables a goal binds: those of a Match, of a Call that is not a comparison, and
of the body of a scope. -/
def goalBinds : Goal → List Nat
  | .match_ m => slotsVars [m.id, m.home, m.ty, m.subject, m.object]
  | .call p args => if isCmpPred p then [] else args.flatMap termVars
  | .within s b => slotVars s ++ goalsBinds b
  | _ => []
def goalsBinds : List Goal → List Nat
  | [] => []
  | g :: gs => goalBinds g ++ goalsBinds gs
end

/-! ## Goal order -/

/-- 0: a positive goal, 1: a comparison, 2: a negation. -/
def goalRank : Goal → Nat
  | .not _ => 2
  | .call p _ => if isCmpPred p then 1 else 0
  | _ => 0

-- @tg: implements:: [[openspec:frontends#Translations are safe Datalog]]
/-- Positive goals first, then comparisons, then negations (design D5), so that
ordered safety (A8) holds by construction. -/
def orderGoals (gs : List Goal) : List Goal :=
  gs.filter (goalRank · == 0) ++ gs.filter (goalRank · == 1) ++ gs.filter (goalRank · == 2)

/-- A definition with head `args` and body `gs` stands alone: the ordered goals pass the
left-to-right binding check from nothing and bind every variable of `args`. -/
def standsAlone (args : List QTerm) (gs : List Goal) : Bool :=
  match Metastrudel.Datalog.lowerGoals (orderGoals gs) with
  | .ok ls =>
    match Metastrudel.Datalog.Lit.okAfterL [] ls with
    | some B => (args.flatMap termVars).all B.contains
    | none => false
  | .error _ => false

/-- The body of a definition with head `args` made from the goals `gs` of a group: `gs` when
they stand alone, and otherwise after `pre`, the goals that bind the group's outside variables. -/
def closeWith (pre : List Goal) (args : List QTerm) (gs : List Goal) : List Goal :=
  if standsAlone args gs then gs else pre ++ gs

/-- A pattern's goals followed by its filter: `T φ` (design D5), over a binder
predicate when `T φ` has a disjunction. The binder is `b(l) :- base`, with `pre` (the goals
that bind the group's outside variables, as in an `OPTIONAL`) in front when `base` does not
stand alone, or the clause of `b` would be unsafe. -/
def finishFilter (pre base : List Goal) (fe : FEnv) : Option Frontend.Expr → TM (List Goal)
  | none => return base
  | some φ => do
    let f := T φ
    if f.hasDisj then
      let l ← envArgs fe
      let b ← newDef [(l, orderGoals (closeWith pre l base))] l.length
      return callDef b l :: (← kform fe (some (b, l)) f)
    else return base ++ (← kform fe none f)

/-! ## Variables of a group -/

def leafVars : Leaf → List String
  | .node (.var v _) | .cls (.var v _) | .var v _ => [v]
  | _ => []

/-- Every variable a group mentions, nested patterns and filters included. -/
def groupVars (g : List Elt) : List String := ((leavesG g).flatMap leafVars).eraseDups

def envArgsOf (fe : FEnv) (vs : List String) : TM (List QTerm) := do
  let mut out := []
  for v in vs do
    let x ← varOf v
    match List.lookup v fe with
    | some f => out := out ++ (if f == tt then [] else [f]) ++ [.var x]
    | none => out := out ++ [.var x]
  return out

/-- `dropOptionals` after the elements `before`, `used` being the variables of the filters. -/
def dropFrom (used : List String) (before : List Elt) : List Elt → List Elt
  | [] => []
  | e :: es =>
    let later := groupVars es
    let sure := (patG before).certain
    let keep := match e with
      | .optional gp _ => (groupVars gp).any fun v => used.contains v || later.contains v && !sure.contains v
      | _ => true
    if keep then e :: dropFrom used (before ++ [e]) es else dropFrom used before es

-- @tg: implements:: [[openspec:frontends#Existence patterns]]
/-- The optional parts of an `EXISTS` group that cannot change whether the group has a solution
are dropped (design D5): no filter of the group mentions a variable of the part (nested `EXISTS`
groups included), and a later element mentions one only if it is certain to be bound before. -/
def dropOptionals (g : List Elt) : List Elt :=
  dropFrom ((g.filterMap fun | .filter e => some e | _ => none).flatMap fun e => (leavesE e).flatMap leafVars) [] g

/-- The variables of `fe` that `g` mentions, in `fe` order. -/
def sharedVars (fe : FEnv) (g : List Elt) : List String :=
  let gv := groupVars g
  (fe.map (·.1)).filter (gv.contains ·)

/-- The variables of `fe` that the patterns of `g` bind, in `fe` order. -/
def sharedBound (fe : FEnv) (g : List Elt) : List String :=
  let gv := (inScope (patG g)).eraseDups
  (fe.map (·.1)).filter (gv.contains ·)

def Elt.isFilter : Elt → Bool
  | .filter _ => true
  | _ => false

/-- An `EXISTS` group starts from the solution it is tested on. A group of triple patterns and
filters that is certain to bind every variable they share can be a definition of its own instead;
the order of any other element and that solution matters. -/
def readsOuter (fe : FEnv) (g : List Elt) : Bool :=
  let gc := (patG g).certain
  (sharedVars fe g).any (!gc.contains ·) || g.any fun | .triple _ _ _ | .filter _ => false | _ => true

/-- The flags of `vs`, in `vs` order. -/
def FEnv.pick (fe : FEnv) (vs : List String) : FEnv :=
  vs.filterMap fun v => (List.lookup v fe).map (v, ·)

/-- `envArgs fe` with the value variable of each `v` of `sub` replaced: a Call with these
arguments reads the filler of an unbound `v` into a variable nothing else uses. -/
def envArgsSub (sub : List (String × Nat)) (fe : FEnv) : TM (List QTerm) := do
  let mut out := []
  for (v, f) in fe do
    let x ← varOf v
    out := out ++ (if f == tt then [] else [f]) ++ [.var ((List.lookup v sub).getD x)]
  return out

/-- For each way the variables of `ps` (each with a fresh variable and its flag) can be bound
or not: the unbound ones with their fresh variables, and the goals that test the flags. -/
def presence : List (String × Nat × QTerm) → List (List (String × Nat) × List Goal)
  | [] => [([], [])]
  | (v, x', f) :: ps => (presence ps).flatMap fun (sub, gs) =>
    [(sub, .call Eval.Builtin.eq [f, tt] :: gs), ((v, x') :: sub, .call Eval.Builtin.eq [f, ff] :: gs)]

/-- The variables of `fe` with a flag, each with a fresh variable. -/
def withFresh (fe : FEnv) : TM (List (String × Nat × QTerm)) :=
  fe.mapM fun (v, f) => do return (v, (← fresh), f)

/-! ## Patterns -/

-- @tg: implements:: [[openspec:frontends#Optional patterns compile to presence masks]]
-- @tg: implements:: [[openspec:frontends#Filters inside optional parts]]
-- @tg: implements:: [[openspec:frontends#Possibly unbound variables are guarded]]
/-- An optional part over the goals `acc` (design D5): `S` the shared variables, `newVs` the
variables the part binds, `qg` its goals (with its filter, over the rows of `left`) and `feQ` their flags. Adds
`left_i`, `ex_i` and `opt_i`, and gives each new variable the flag of the part. -/
def optionalCore (fe : FEnv) (acc : List Goal) (sArgs : List QTerm) (left : Nat) (newVs : List String)
    (qg : List Goal) (feQ : FEnv) : TM (List Goal × FEnv) := do
  let bi ← fresh
  let mut nTrue : List QTerm := []
  let mut nFalse : List QTerm := []
  let mut outFe := fe
  for v in newVs do
    let x ← varOf v
    match List.lookup v feQ with
    | some f =>
      if f == tt then
        nTrue := nTrue ++ [.var x]; nFalse := nFalse ++ [ff]
        outFe := outFe ++ [(v, .var bi)]
      else
        nTrue := nTrue ++ [f, .var x]; nFalse := nFalse ++ [ff, ff]
        outFe := outFe ++ [(v, f)]
    -- the part's environment has every variable the part binds
    | none => pure ()
  let ex ← newDef [(sArgs, orderGoals qg)] sArgs.length
  let opt ← newDef
    [(sArgs ++ [tt] ++ nTrue, orderGoals qg),
     (sArgs ++ [ff] ++ nFalse, [callDef left sArgs, .not [callDef ex sArgs]])]
    (sArgs.length + 1 + nTrue.length)
  return (acc ++ [callDef opt (sArgs ++ [.var bi] ++ nTrue)], outFe)

/-- The variables some branch of a union leaves unbound or maybe unbound: they carry a flag. -/
def unionFlagged (rs : List (List Goal × FEnv)) (vs : List String) : List String :=
  vs.filter fun v => rs.any fun r =>
    match List.lookup v r.2 with
    | some f => !(f == tt)
    | none => true

/-- The arguments of a union's Call: `sArgs`, then each of `newVs`, with a flag when a branch
may leave it unbound; and the environment after the Call. -/
def unionArgs (fe : FEnv) (flagged newVs : List String) (sArgs : List QTerm) : TM (List QTerm × FEnv) := do
  let mut outFe := fe
  let mut outerArgs : List QTerm := sArgs
  for v in newVs do
    let x ← varOf v
    if flagged.contains v then
      let b ← match List.lookup v fe with
        | some f => pure f
        | none => do pure (.var (← fresh) : QTerm)
      outerArgs := outerArgs ++ [b, .var x]
      if !fe.has v then outFe := outFe ++ [(v, b)]
    else
      outerArgs := outerArgs ++ [.var x]
      if !fe.has v then outFe := outFe ++ [(v, tt)]
  return (outerArgs, outFe)

/-- The head of a branch with environment `feR`. -/
def unionHead (feR : FEnv) (flagged newVs : List String) (sArgs : List QTerm) : TM (List QTerm) := do
  let mut hd : List QTerm := sArgs
  for v in newVs do
    let x ← varOf v
    if flagged.contains v then
      match List.lookup v feR with
      | some f => hd := hd ++ [if f == tt then tt else f, .var x]
      | none => hd := hd ++ [ff, ff]
    else hd := hd ++ [.var x]
  return hd

/-- The clauses of a branch. A variable of the outside that the branch itself may leave unbound
joins only when the branch binds it: the branch becomes a definition, and each way to bind those
variables is a clause that calls it, with a variable of its own for each unbound one. -/
def unionClauses (wrap : List Goal → List Goal) (distribute : Bool) (fe : FEnv) (acc : List Goal)
    (hd : List QTerm) (r : List Goal × FEnv) : TM (List (List QTerm × List Goal)) := do
  let maybe := if distribute then r.2.filter fun p => fe.has p.1 && !(p.2 == tt) else []
  if maybe.isEmpty then
    return [(hd, orderGoals (if distribute then acc ++ wrap r.1 else wrap r.1))]
  else
    let rArgs ← envArgs r.2
    let rj ← newDef [(rArgs, orderGoals r.1)] rArgs.length
    (presence (← withFresh maybe)).mapM fun (sub, gs) => do
      let args ← envArgsSub sub r.2
      return (hd, orderGoals (acc ++ wrap [callDef rj args] ++ gs))

/-- The branches `rs` of a union, joined with the goals `acc` (environment `fe`): one clause
per branch, a variable some branch leaves unbound carrying a flag. `wrap` puts a branch's goals
in their scope (`GRAPH`). -/
def unionCore (wrap : List Goal → List Goal) (fe : FEnv) (acc : List Goal) (rs : List (List Goal × FEnv)) :
    TM (List Goal × FEnv) := do
  let vs := (rs.flatMap fun r => r.2.map (·.1)).eraseDups
  let flagged := unionFlagged rs vs
  -- a variable the outside binds that some branch leaves unbound does not join
  -- as an equality: the left side goes into every branch (SPARQL's compatibility)
  let distribute := vs.any fun v => fe.has v && flagged.contains v
  let newVs := if distribute then vs.filter fun v => !fe.has v else vs
  let sArgs ← if distribute then envArgs fe else pure []
  let (outerArgs, outFe) ← unionArgs fe flagged newVs sArgs
  let mut cls : List (List QTerm × List Goal) := []
  for r in rs do
    let hd ← unionHead r.2 flagged newVs sArgs
    cls := cls ++ (← unionClauses wrap distribute fe acc hd r)
  let j ← newDef cls outerArgs.length
  return ((if distribute then [] else acc) ++ [callDef j outerArgs], outFe)

/-- The goals `gs` with the goal `c` among them. -/
def startWith (c : Goal) (gs : List Goal) : List Goal := if gs.contains c then gs else c :: gs

/-- The goals of an optional part's patterns, translated alone, joined with the Call `left` that
binds the rows on the left (environment `fe`). -/
def joinLeft (fe : FEnv) (left : Goal) (r : List Goal × FEnv) : TM (List Goal × FEnv) :=
  if r.2.all fun p => p.2 == tt || !fe.has p.1 then
    return (left :: r.1, fe ++ r.2.filter fun p => !fe.has p.1)
  else unionCore id fe [left] [r]

/-- The variables an element binds that may be unbound before it. -/
def maybeBefore (fe : FEnv) (e : Elt) : FEnv :=
  let vs := inScope (patSeq .empty [e])
  fe.filter fun p => !(p.2 == tt) && vs.contains p.1

-- @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
mutual
/-- A filter expression of the source, as the `Frontend.Expr` of `Filter.lean`;
an `EXISTS` group becomes the definition `ex_j(S)` and an atom standing for its
Call (design D5). `base` are the goals that bind the variables of `fe`. -/
def trExpr : Nat → FEnv → List Goal → Sparql.Expr → TM Frontend.Expr
  | 0, _, _, _ => return .lit false
  | n + 1, fe, base, e =>
    match e with
    | .or a b => do return .or (← trExpr n fe base a) (← trExpr n fe base b)
    | .and a b => do return .and (← trExpr n fe base a) (← trExpr n fe base b)
    | .not e => do return .not (← trExpr n fe base e)
    | .cmp op a b _ => do return .cmp op (← opOf a) (← opOf b)
    | .bound v _ => do return .bound (← varOf v)
    | .exists neg g0 _ => do
      let g := dropOptionals g0
      let call ← if readsOuter fe g then do
          let s := sharedVars fe g
          let sArgs ← envArgsOf fe s
          let left ← newDef [(sArgs, orderGoals base)] sArgs.length
          let (qg, _) ← trElts n (fe.pick s) [callDef left sArgs] g
          let j ← newDef [(sArgs, orderGoals (startWith (callDef left sArgs) qg))] sArgs.length
          pure (callDef j sArgs)
        else do
          let (qg, feQ) ← trElts n [] [] g
          let sArgs ← valArgs ((sharedBound fe g).filter feQ.has)
          let j ← newDef [(sArgs, orderGoals qg)] sArgs.length
          pure (callDef j sArgs)
      let a ← modifyGet fun st => (st.atoms.size, { st with atoms := st.atoms.push call })
      return if neg then .not (.atom a) else .atom a

-- @tg: implements:: [[openspec:frontends#GRAPH is a scope]]
-- @tg: implements:: [[openspec:frontends#Absence patterns]]
-- @tg: implements:: [[openspec:frontends#Existence patterns]]
/-- One non-filter element: the goals of the group so far, extended, and the environment. -/
def trElt : Nat → FEnv → List Goal → Elt → TM (List Goal × FEnv)
  | 0, fe, acc, _ => return (acc ++ [failG], fe)
  | n + 1, fe, acc, e =>
    match e with
    | .filter _ => return (acc, fe)
    | .triple s p o => do
      let st ← nodeTerm s
      let ot ← nodeTerm o
      let gs ← match p with
        | .a _ =>
          match o with
          | .iri c _ => do pure [elGoal st, ofGoal st (← iriId c)]
          | _ => pure (failWith [st, ot])
        | .var v _ => do
          let x ← varOf v
          pure (if isVal st then failWith [.var x, ot] else [varPredGoal (.var x) st ot])
        | .path pa => trPath pa st ot
      let vs := nodeVars s ++ verbVars p ++ nodeVars o
      return (acc ++ guards fe vs ++ gs, addCertain fe vs)
    | .union brs => do
      let mut rs : List (List Goal × FEnv) := []
      for br in brs do
        rs := rs ++ [← trElts n [] [] br]
      unionCore id fe acc rs
    | .optional g _ => do
      let s := sharedVars fe g
      let newVs := ((inScope (patG g)).eraseDups).filter fun v => !fe.has v
      let sArgs ← envArgsOf fe s
      let left ← newDef [(sArgs, orderGoals acc)] sArgs.length
      -- the patterns are evaluated alone, then joined with the rows on the left; the filters of
      -- the part read the joined rows (SPARQL's `LeftJoin`)
      let r ← trElts n [] [] (g.filter (!·.isFilter))
      let (jg, feJ) ← joinLeft (fe.pick s) (callDef left sArgs) r
      let (qg, feQ) ← trElts n feJ jg (g.filter (·.isFilter))
      optionalCore fe acc sArgs left newVs (startWith (callDef left sArgs) qg) feQ
    | .minus g _ => do
      let s := sharedBound fe g
      if s.isEmpty then return (acc, fe)
      else
        let sArgs ← valArgs s
        let (qg, feQ) ← trElts n [] [] g
        -- a solution of the group removes a row when they agree on the shared variables the
        -- solution binds, at least one: a definition per way the maybe-unbound ones are bound
        let nots ← (presence (← withFresh (feQ.filter fun p => s.contains p.1 && !(p.2 == tt)))).mapM
            fun (sub, gs) => do
          let args ← valArgs (s.filter fun v => feQ.has v && (List.lookup v sub).isNone)
          if args.isEmpty then return []
          else
            let j ← newDef [(args, orderGoals (qg ++ gs))] args.length
            return [Goal.not [callDef j args]]
        return (acc ++ nots.flatten, fe)
    | .graph nd g _ => do
      -- the group is evaluated alone in the named scope and joined with the goals outside by
      -- the variables both bind; nothing outside is visible in it (SPARQL evaluates `GRAPH`
      -- bottom-up), so no definition made inside needs a goal of an enclosing scope
      let (hd, slot, extra) ← (match nd with
          | .iri s _ => do
            let c ← iriId s
            pure (acc ++ [elGoal (.const c)], (Slot.const c), ([] : List String))
          | .var v _ => do
            let x ← varOf v
            pure (acc ++ guards fe [v] ++ [elGoal (.var x), ofGoal (.var x) metaContext], (Slot.var x), [v])
          -- no source has this: the parser takes a variable or an IRI
          | .lit _ _ => pure (acc ++ [failG], Slot.const ⟨0⟩, []))
      let (inner, feI) ← trElts n [] [] g
      let feO := addCertain fe extra
      let outFe := addCertain (fe ++ feI.filter fun p => !feO.has p.1) extra
      let shared := feI.filter fun p => feO.has p.1
      let certain := (shared.filter (·.2 == tt)).map (·.1)
      let hd' := hd ++ guards fe certain
      let maybe := shared.filter fun p => !((List.lookup p.1 feI).all (· == tt))
      if maybe.isEmpty then return (hd' ++ [.within slot (orderGoals inner)], outFe)
      else unionCore (fun gs => [.within slot (orderGoals gs)]) feO hd' [(inner, feI)]

/-- A group: its patterns left to right, then its filters over the whole group. It starts from
the goals `acc0` with environment `fe0`: none, or for an `EXISTS` group the solution it is
tested on. -/
def trElts : Nat → FEnv → List Goal → List Elt → TM (List Goal × FEnv)
  | 0, fe, acc, _ => return (acc ++ [failG], fe)
  | n + 1, fe0, acc0, es => do
    let mut acc := acc0
    let mut fe := fe0
    for e in es do
      match e with
      | .filter _ => pure ()
      | _ => do
        let maybe := maybeBefore fe e
        let (a, f) ← if maybe.isEmpty then trElt n fe acc e
          else do
            -- the element binds a variable that may be unbound here: the goals so far become a
            -- definition, and the element is translated once per way to bind those variables
            let args ← envArgs fe
            let aj ← newDef [(args, orderGoals acc)] args.length
            let rs ← (presence (← withFresh maybe)).mapM fun (sub, gs) => do
              let gone := sub.map (·.1)
              let fe' := (fe.filter fun p => !gone.contains p.1).map fun p =>
                if maybe.has p.1 then (p.1, tt) else p
              trElt n fe' (callDef aj (← envArgsSub sub fe) :: gs) e
            unionCore id [] [] rs
        acc := a
        fe := f
    let mut phi : Option Frontend.Expr := none
    for e in es do
      match e with
      | .filter x => do
        let y ← trExpr n fe acc x
        phi := some (match phi with | none => y | some p => .and p y)
      | _ => pure ()
    let goals ← finishFilter [] acc fe phi
    return (orderGoals goals, fe)
end

/-! ## Entry predicate, naming and `translate` -/

mutual
/-- The fuel a filter, an element and a group need: one per call on the way down. -/
def needE : Expr → Nat
  | .or a b | .and a b => max (needE a) (needE b) + 1
  | .not e => needE e + 1
  | .cmp _ _ _ _ | .bound _ _ => 1
  | .exists _ g _ => needG g + 1
def needElt : Elt → Nat
  | .triple _ _ _ => 1
  | .union gs => needGs gs + 1
  | .optional g _ | .minus g _ | .graph _ g _ => needG g + 1
  | .filter e => needE e + 1
def needG : List Elt → Nat
  | [] => 1
  | e :: es => max (needElt e + 1) (needG es)
def needGs : List (List Elt) → Nat
  | [] => 0
  | g :: gs => max (needG g) (needGs gs)
end

/-- Fuel for the recursion over groups: what the query needs, so it never runs out. -/
def fuelOf (q : Sparql.Query) : Nat := needG q.where_

mutual
/-- Replace the predicate ids of a goal. -/
def substG (f : Id → Id) : Goal → Goal
  | .match_ m => .match_ m
  | .call p a => .call (f p) a
  | .or l r => .or (substL f l) (substL f r)
  | .not b => .not (substL f b)
  | .pi n b => .pi n (substL f b)
  | .sigma n b => .sigma n (substL f b)
  | .hyp cs b => .hyp cs (substL f b)
  | .within s b => .within s (substL f b)
def substL (f : Id → Id) : List Goal → List Goal
  | [] => []
  | g :: gs => substG f g :: substL f gs
end

/-- Name the definitions bottom-up (design D8). Every definition calls only
earlier ones, so its placeholders are replaced by the ids already assigned; its
clauses are renumbered by binding order, hashed, and the hash names it.
Returns the clauses of every definition in order, and each definition's id. -/
def nameDefs (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef) :
    List Clause × Array Id × List Query.Local :=
  defs.foldl (init := ([], #[], [])) fun (cls, ids, ls) d =>
    let sub : Id → Id := fun p => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p
    -- identical clauses mean one clause (answers are sets)
    let canon : AuxDef := (d.clauses.map fun (args, body) =>
      match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args (substL sub body))).1 with
      | .mk _ a b => (a, b)).eraseDups
    let pid := auxPred H h canon d.arity
    -- a definition equal to an earlier one is not added again
    if ids.contains pid then (cls, ids.push pid, ls)
    else (cls ++ auxClauses H h canon d.arity, ids.push pid, ls ++ [.pred (auxName H canon) d.arity])

/-- The entry arguments of a query's projection, and its columns, each with its position. -/
def entryOf (q : Sparql.Query) (fe : FEnv) : TM (List QTerm × List (Name × Nat)) := do
  let mut args : List QTerm := []
  let mut cols : List (Name × Nat) := []
  for v in projected q do
    let x ← varOf v
    cols := cols ++ [(v, cols.length)]
    match List.lookup v fe with
    | some f => args := args ++ [f, .var x]
    | none => args := args ++ [ff, ff]
  return (args, cols)

def modifiersOf (q : Sparql.Query) : Modifiers :=
  let names := projected q
  { order := q.order.filterMap fun k => (names.idxOf? k.var).map (·, k.dir)
    offset := q.offset.getD 0
    limit := q.limit }

-- @tg: implements:: [[openspec:frontends#SPARQL semantic preservation]]
-- @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
/-- A checked SPARQL query as a Compiled query (design D1, D4–D6, D8). The hash
`H` and the home `h` fix the ids of the entry and the auxiliary predicates. -/
def translate (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) :
    Except FrontendError Compiled :=
  let m : TM (Id × ResultShape × Modifiers × List Clause × List Query.Local) := do
    let (goals, fe) ← trElts (fuelOf q) [] [] q.where_
    let (args, cols) ← entryOf q fe
    let _ ← newDef [(args, orderGoals goals)] args.length
    let st ← get
    let (cls, ids, ls) := nameDefs H h st.display st.defs
    return (ids.back?.getD 0, ⟨cols, .sparql⟩, modifiersOf q, cls, ls)
  let ((entry, shape, mods, cls, ls), _) := (m.run env).run {}
  if cls.length > env.limits.clauses then
    .error { lang := .sparql, kind := .limit, limit := some ("program-clauses", env.limits.clauses),
             span := default }
  else .ok { program := ⟨cls⟩, entry, shape, modifiers := mods, locals := ls }

-- @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
/-- The Elements of a Compiled query in home `h`: the M2 encoder applied to its
program and locals, nothing else (design D1). -/
def compile (H : Bytes → Bytes) (h : Id) (c : Compiled) : List NewElement :=
  Query.encode H h c.program c.locals

-- @tg: verifies:: [[openspec:frontends#Front-ends translate into the DSL]] {level: proof}
theorem compile_eq_encode (H : Bytes → Bytes) (h : Id) (c : Compiled) :
    compile H h c = Query.encode H h c.program c.locals := rfl

end Metastrudel.Frontend.Sparql
