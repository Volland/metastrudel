import Metastrudel.Frontend.Sparql.Lift
import Metastrudel.Frontend.Cypher.Translate

/-!
# Printing back: lifting a Compiled Cypher query to source

Design D9 of `add-query-frontends`, for Cypher. `lift` reads a Compiled query back as a
Cypher query whose translation is the same program (see `Sparql.Lift`). Cypher has no literal
for an Element, so a label, relationship type or property key is printed under the name `i` plus
the hex of its id, and `lift` returns the name table that resolves those names.

It recognises nodes (`q.atom`, typing atoms, property-map links), relationships (a `link` Match,
or an auxiliary predicate for an undirected or multi-type one), the implicit property parts,
`OPTIONAL MATCH` parts, path predicates, Kleene filters (a disjunction over a binder is `OR`)
and the columns and modifiers. A program with an access between two plain `MATCH` patterns is
read as separate `MATCH` clauses. The `WHERE` is attached to the last plain clause.
-/
namespace Metastrudel.Frontend.Cypher.Lift

open Metastrudel Metastrudel.Frontend
open Metastrudel.Frontend.Sparql.Lift
open Metastrudel.Query (Goal Slot MatchPat)

/-- The name of an Element in the lifted source, remembered for the name table. -/
def idNameM (x : Id) : LM String := do
  let s ← get
  let n := s.idName x
  set { s with used := if s.used.any (·.1 == n) then s.used else s.used ++ [(n, x)] }
  return n

def identOf (t : QTerm) : LM Ident := do
  match t with
  | .var i => return ⟨← nameOf i, default⟩
  | _ => fail

def idIdent (x : Id) : LM Ident := do return ⟨← idNameM x, default⟩

def cyLit : Value → Option LitForm
  | .time t => (dateTimeText t).map fun l => .call "datetime" l
  | .duration d => some (.call "duration" (durationText d))
  | v => litOfValue v

/-! ## Pattern events -/

inductive Ev
  | node (x : QTerm)
  | label (x : QTerm) (c : Id)
  | prop (x : QTerm) (k : Id) (v : Value)
  /-- A relationship variable, its types, and its ends: one Match, or the arguments of an auxiliary. -/
  | rel (r : QTerm) (tys : List Id) (dirs : List Bool) (a b : QTerm) (direct : Bool)

def atomOf (m : MatchPat) : Option QTerm :=
  match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
  | some x, none, none, none, none, false, some .atom => some (slotTerm x)
  | _, _, _, _, _, _, _ => none

def propOf (m : MatchPat) : Option (QTerm × Id × Value) :=
  match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
  | none, none, some (.const k), some s, some (.val v), true, none => some (slotTerm s, k, v)
  | _, _, _, _, _, _, _ => none

/-- A relationship Match: its variable, its type if any, its ends. -/
def relOf (m : MatchPat) : Option (QTerm × Option Id × QTerm × QTerm) :=
  match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
  | some r, none, ty, some s, some o, true, some .link =>
    match ty with
    | none => some (slotTerm r, none, slotTerm s, slotTerm o)
    | some (.const t) => some (slotTerm r, some t, slotTerm s, slotTerm o)
    | some _ => none
  | _, _, _, _, _, _, _ => none

/-- The alternatives of a relationship definition: type, subject, object of each clause. -/
def relAlts (d : DefC) (args : List QTerm) : LM (List (Option Id × QTerm × QTerm)) := do
  let mut out := []
  for (hs, body) in d do
    let goals ← inst hs body args
    match goals with
    | [.match_ m] =>
      match relOf m with
      | some (r, t, s, o) => if r == args.getD 0 ff then out := out ++ [(t, s, o)] else fail
      | none => fail
    | _ => fail
  return out

/-- The relationship a Call stands for: types and directions, from its clauses. -/
def relFromAux (p : Id) (args : List QTerm) : LM Ev := do
  let d ← defOf p
  match args with
  | [r, a, b] =>
    let alts ← relAlts d args
    let tys := (alts.filterMap (·.1)).eraseDups
    let anyTy := alts.any (·.1.isNone)
    if anyTy && !tys.isEmpty then fail
    let hasOut := alts.any fun (_, s, o) => s == a && o == b
    let hasInc := alts.any fun (_, s, o) => s == b && o == a
    let dirs := if hasOut && hasInc then [true, false] else if hasOut then [true] else [false]
    -- the clauses must be exactly the alternatives of the translation
    let ties : List (Option Id) := if tys.isEmpty then [none] else tys.map some
    let expected := ties.flatMap fun t => dirs.map fun out => (t, if out then a else b, if out then b else a)
    if expected != alts then fail
    return .rel r tys dirs a b false
  | _ => fail

/-- Is a Call of a relationship definition? -/
def isRelCall (p : Id) (args : List QTerm) : LM Bool := do
  match args with
  | [_, _, _] =>
    match (← get).defs.lookup p with
    | some [(_, [.match_ m]), (_, _)] => return (relOf m).isSome
    | some ((_, [.match_ m]) :: _) => return (relOf m).isSome
    | _ => return false
  | _ => return false

/-! ## Paths from events -/

structure PB where
  paths : List PathPat := []
  head : Option NodePat := none
  steps : List (RelPat × NodePat) := []
  /-- A relationship waiting for its node: its end variable. -/
  pending : Option (QTerm × RelPat) := none
  last : Option (QTerm × Bool) := none   -- the last node or rel, and whether it is a node

def PB.flush (b : PB) : PB :=
  match b.head with
  | some h => { b with paths := b.paths ++ [{ head := h, steps := b.steps }], head := none, steps := [], last := none }
  | none => b

def dirOf (out inc : Bool) : Direction :=
  if out && inc then .either else if out then .out else .inc

def addProp (ps : List PropEntry) (k : Id) (v : Value) : LM (List PropEntry) := do
  match cyLit v with
  | some l => return ps ++ [⟨← idIdent k, l, default⟩]
  | none => fail

/-- Assemble path patterns from the events, in order. -/
def buildPaths (evs : List Ev) : LM (List PathPat) := do
  let mut b : PB := {}
  let mut lastVar : Option QTerm := none
  for e in evs do
    match e with
    | .node x =>
      let id ← identOf x
      match b.pending with
      | some (nx, r) =>
        if nx != x then fail
        b := { b with steps := b.steps ++ [(r, { var := some id, span := default })], pending := none }
      | none =>
        b := b.flush
        b := { b with head := some { var := some id, span := default } }
      lastVar := some x
      b := { b with last := some (x, true) }
    | .label x c =>
      let id ← idIdent c
      match b.last with
      | some (y, true) =>
        if y != x then fail
        match b.steps.getLast? with
        | some (r, n) => b := { b with steps := b.steps.dropLast ++ [(r, { n with labels := n.labels ++ [id] })] }
        | none =>
          match b.head with
          | some h => b := { b with head := some { h with labels := h.labels ++ [id] } }
          | none => fail
      | _ => fail
    | .prop x k v =>
      match b.last with
      | some (y, true) =>
        if y != x then fail
        match b.steps.getLast? with
        | some (r, n) =>
          b := { b with steps := b.steps.dropLast ++ [(r, { n with props := ← addProp n.props k v })] }
        | none =>
          match b.head with
          | some h => b := { b with head := some { h with props := ← addProp h.props k v } }
          | none => fail
      | some (y, false) =>
        if y != x then fail
        match b.pending with
        | some (nx, rp) => b := { b with pending := some (nx, { rp with props := ← addProp rp.props k v }) }
        | none => fail
      | none => fail
    | .rel r tys dirs a bb direct =>
      let some prev := lastVar | fail
      -- the next node is the other end
      let (next, out, inc) :=
        if direct then
          (if a == prev then (bb, true, false) else (a, false, true))
        else (bb, dirs.contains true, dirs.contains false)
      if direct && a != prev && bb != prev then fail
      if !direct && a != prev then fail
      let tyIds ← tys.mapM idIdent
      let rid ← identOf r
      let rp : RelPat := { var := some rid, types := tyIds, dir := dirOf out inc, span := default }
      -- the step is completed when the atom of its node arrives
      b := { b with pending := some (next, rp), last := some (r, false) }
  b := b.flush
  return b.paths


/-! ## Groups -/

def operandOf (t : QTerm) : LM Operand := do
  match t with
  | .var i =>
    match (← get).accesses.find? (·.1 == i) with
    | some (_, v, k) => return .prop ⟨← nameOf v, default⟩ (← idIdent k)
    | none => return .var ⟨← nameOf i, default⟩
  | .val v =>
    match cyLit v with
    | some l => return .lit l default
    | none => fail
  | _ => fail

/-- Is this definition the implicit part of a property access? Returns the owner argument, the
key, the flag argument and the value argument of a Call. -/
def accessOf (p : Id) (args : List QTerm) : LM (Option (QTerm × Id × QTerm × QTerm)) := do
  match (← get).defs.lookup p with
  | some [(h1, b1), (_, b2)] =>
    let isOpt := match b2 with | [.call _ _, .not [.call _ _]] => true | _ => false
    if !isOpt then return none else
    let k := h1.length - 2
    if h1.getD k (.var 0) != tt || args.length != h1.length then return none else
    let goals ← inst h1 b1 args
    match goals with
    | _ :: rest =>
      -- guards `B = true` for a variable that may be unbound, then the link and the order test
      let body := rest.filter fun
        | .call q [_, t] => !(q == Eval.Builtin.eq && t == tt)
        | _ => true
      match body with
      | [.match_ m, .call le [kv, kv']] =>
        match propOf m with
        | some (owner, key, _) => return none
        | none =>
          match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
          | none, none, some (.const key), some s, some o, true, none =>
            if le == Eval.Builtin.le && kv == kv' && slotTerm o == kv then
              return some (slotTerm s, key, args.getD k ff, kv)
            else return none
          | _, _, _, _, _, _, _ => return none
      | _ => return none
    | [] => return none
  | _ => return none

/-- The access index of a term: the position of its property access, or none. -/
def accessIdx (t : QTerm) : LM Nat := do
  match t with
  | .var i =>
    match (← get).accesses.findIdx? (·.1 == i) with
    | some k => return k
    | none => return 1000000
  | _ => return 1000000

/-- Merge the three classes of conjuncts, each in its own order, taking next the head whose
property access came first, so that the accesses of the lifted filter are created in the order
they were. -/
def mergeItems : Nat → List (Nat × Expr) → List (Nat × Expr) → List (Nat × Expr) → List Expr
  | 0, _, _, _ => []
  | f + 1, a, b, c =>
    let ha := (a.head?.map (·.1)).getD 2000000
    let hb := (b.head?.map (·.1)).getD 2000000
    let hc := (c.head?.map (·.1)).getD 2000000
    match a, b, c with
    | [], [], [] => []
    | x :: xs, _, _ =>
      if ha ≤ hb && ha ≤ hc then x.2 :: mergeItems f xs b c
      else if hb ≤ hc && !b.isEmpty then (b.head!).2 :: mergeItems f a b.tail c
      else if !c.isEmpty then (c.head!).2 :: mergeItems f a b c.tail
      else x.2 :: mergeItems f xs b c
    | [], y :: ys, _ =>
      if hb ≤ hc || c.isEmpty then y.2 :: mergeItems f [] ys c else (c.head!).2 :: mergeItems f [] b c.tail
    | [], [], z :: zs => z.2 :: mergeItems f [] [] zs

mutual
/-- The conjuncts of a group's goals as one `WHERE` expression: positive existence tests and
disjunctions, then the comparisons, then the negations. -/
def liftItems : Nat → List Goal → LM (List Expr)
  | 0, _ => fail
  | n + 1, gs => do
    let mut posI : List (Nat × Expr) := []
    let mut cmpI : List (Nat × Expr) := []
    let mut negI : List (Nat × Expr) := []
    let mut pend : List QTerm := []
    for g in gs.filter (Sparql.goalRank · == 0) do
      match g with
      | .call p args =>
        if p == Eval.Builtin.fail then posI := posI ++ [(1000000, .bool false default)]
        else posI := posI ++ [(← liftPosItem n p args)]
      | _ => fail
    for g in gs.filter (Sparql.goalRank · == 1) do
      match g with
      | .call p [a, b] =>
        if p == Eval.Builtin.eq && b == tt && (← isFlagTerm a) then pend := pend ++ [a]
        else if p == Eval.Builtin.eq && b == ff && (← isFlagTerm a) then
          let v := .var (← valueOfFlag a)
          cmpI := cmpI ++ [(← accessIdx v, .isNull false (← operandOf v) default)]
        else
          match cmpOp p with
          | some op =>
            let ga ← flagOfVar a
            let gb ← flagOfVar b
            let expected := ga.toList ++ gb.toList
            if pend.length < expected.length || pend.drop (pend.length - expected.length) != expected then fail
            for f in pend.take (pend.length - expected.length) do
              let v := .var (← valueOfFlag f)
              cmpI := cmpI ++ [(← accessIdx v, .isNull true (← operandOf v) default)]
            pend := []
            let pr := min (← accessIdx a) (← accessIdx b)
            cmpI := cmpI ++ [(pr, .cmp op (← operandOf a) (← operandOf b) default)]
          | none => fail
      | _ => fail
    for f in pend do
      let v := .var (← valueOfFlag f)
      cmpI := cmpI ++ [(← accessIdx v, .isNull true (← operandOf v) default)]
    for g in gs.filter (Sparql.goalRank · == 2) do
      match g with
      | .not [.call p args] =>
        let (pr, e) ← liftPosItem n p args
        negI := negI ++ [(pr, .not e)]
      | _ => fail
    return mergeItems (posI.length + cmpI.length + negI.length + 1) posI cmpI negI

/-- A positive Call among the conditions: a disjunction over a binder, or a path predicate;
with the index of the first property access it reads. -/
def liftPosItem : Nat → Id → List QTerm → LM (Nat × Expr)
  | 0, _, _ => fail
  | n + 1, p, args => do
    let d ← defOf p
    let isDisj := match d with
      | (_, .call b _ :: _) :: rest => rest.all fun (_, bd) => match bd with
          | .call b' _ :: _ => b' == b
          | _ => false
      | _ => false
    if isDisj && d.length ≥ 2 then
      let mut es : List Expr := []
      let mut pr := 1000000
      for (hs, body) in d do
        let goals ← inst hs body args
        let rest := goals.drop 1
        let items ← liftItems n rest
        for t in rest.flatMap fun | .call _ ts => ts | _ => [] do
          pr := min pr (← accessIdx t)
        match items with
        | [] => es := es ++ [.bool true default]
        | e :: more => es := es ++ [more.foldl (fun a b => .and a b) e]
      match es with
      | e :: rest => return (pr, rest.foldl (fun a b => .or a b) e)
      | [] => fail
    else
      match d with
      | [(hs, body)] =>
        let goals ← inst hs body args
        let evs ← hide (argVars args) (patternEvents n goals)
        let ps ← buildPaths evs
        -- a path predicate binds no new variable: only the variables it shares are named
        let keep ← (argVars args).mapM nameOf
        let anon (v : Option Ident) : Option Ident := v.bind fun i => if keep.contains i.name then some i else none
        match ps with
        | [pp] =>
          let pp' : PathPat :=
            { head := { pp.head with var := anon pp.head.var },
              steps := pp.steps.map fun (r, nd) => ({ r with var := anon r.var }, { nd with var := anon nd.var }) }
          return (1000000, .path pp')
        | _ => fail
      | _ => fail

/-- The pattern events of a group's positive goals (nodes, labels, properties, relationships). -/
def patternEvents : Nat → List Goal → LM (List Ev)
  | 0, _ => fail
  | n + 1, gs => do
    let mut out : List Ev := []
    for g in gs.filter (Sparql.goalRank · == 0) do
      match g with
      | .match_ m =>
        match atomOf m with
        | some x => out := out ++ [.node x]
        | none =>
          match relOf m with
          | some (r, t, s, o) => out := out ++ [.rel r t.toList [true] s o true]
          | none =>
            match propOf m with
            | some (x, k, v) => out := out ++ [.prop x k v]
            | none => fail
      | .call p args =>
        match isOf g with
        | some (x, c) => out := out ++ [.label x c]
        | none =>
          if (← isRelCall p args) then out := out ++ [← relFromAux p args] else fail
      | _ => fail
    return out
end


/-- Is this a Call of an optional-part definition (`left(S), not ex(S)` in its second clause)? -/
def isOptCall (p : Id) : LM Bool := do
  match (← get).defs.lookup p with
  | some [_, (_, [.call _ _, .not [.call _ _]])] => return true
  | _ => return false

/-- A binder Call (the left side moved into a definition for a disjunction) is replaced by its body. -/
def expandBinder (gs : List Goal) : LM (List Goal) := do
  let pos := gs.filter (Sparql.goalRank · == 0)
  let st ← get
  let isDisjDef (j : Id) (b : Id) : Bool :=
    match st.defs.lookup j with
    | some d => d.length ≥ 2 && d.all fun (_, bd) => match bd with
        | .call b' _ :: _ => b' == b
        | _ => false
    | none => false
  let binder := pos.find? fun
    | .call b _ => (st.defs.lookup b).any (·.length == 1) &&
        pos.any fun | .call j _ => j != b && isDisjDef j b | _ => false
    | _ => false
  match binder with
  | some (.call b args) =>
    match st.defs.lookup b with
    | some [(hs, body)] =>
      let inner ← inst hs body args
      let (before, after) := (gs.splitAt (gs.findIdx fun g => g == .call b args))
      return before ++ inner ++ after.drop 1
    | _ => fail
  | _ => return gs

/-- The relationship variable a pattern goal introduces, if it is one. -/
def relVarOf (g : Goal) : LM (Option QTerm) := do
  match g with
  | .match_ m => return (relOf m).map (·.1)
  | .call p args => if (← isRelCall p args) then return args.head? else return none
  | _ => return none

def isAtomG : Goal → Bool
  | .match_ m => (atomOf m).isSome
  | _ => false

/-- Split a run of pattern goals into plain clauses: two relationships share a clause exactly
when the program says they differ (`ne`), so a relationship with no such link starts a new one,
at the node pattern before it. -/
def splitBuf (buf : List Goal) (ne : List (QTerm × QTerm)) : LM (List (List Goal)) := do
  let linked (a b : QTerm) : Bool := ne.contains (a, b) || ne.contains (b, a)
  let mut groups : List (List Goal) := []
  let mut cur : List Goal := []
  let mut curRels : List QTerm := []
  for g in buf do
    match ← relVarOf g with
    | some r =>
      if !curRels.isEmpty && !(curRels.any (linked r ·)) then
        match (cur.zipIdx.filter fun (x, _) => isAtomG x).getLast? with
        | some (_, i) =>
          groups := groups ++ [cur.take i]
          cur := cur.drop i
          curRels := []
        | none => fail
      curRels := curRels ++ [r]
      cur := cur ++ [g]
    | none => cur := cur ++ [g]
  if !cur.isEmpty then groups := groups ++ [cur]
  return groups

mutual
/-- A group of goals as `MATCH` clauses: runs of patterns, `OPTIONAL MATCH` parts, and the
`WHERE`, which goes on the clause the first property access follows (else the last plain clause). -/
def liftBody : Nat → List Goal → LM (List MatchClause)
  | 0, _ => fail
  | n + 1, gs0 => do
    let gs ← expandBinder gs0
    let neSet := (gs.filter (Sparql.goalRank · == 1)).filterMap fun
      | .call p [a, b] => if p == Eval.Builtin.ne then some (a, b) else none
      | _ => none
    let mut clauses : List MatchClause := []
    let mut buf : List Goal := []
    let mut condPos : List Goal := []
    let mut relVars : List QTerm := []
    let mut firstAccess : Option Nat := none
    for g in gs.filter (Sparql.goalRank · == 0) do
      match g with
      | .call p args =>
        if p == Eval.Builtin.fail then condPos := condPos ++ [g]
        else
          match ← accessOf p args with
          | some (owner, key, flag, kv) =>
            if !buf.isEmpty then
              for grp in ← splitBuf buf neSet do
                let ps ← buildPaths (← patternEvents n grp)
                clauses := clauses ++ [{ optional := false, pats := ps, span := default }]
              buf := []
            if firstAccess.isNone then
              firstAccess := (clauses.zipIdx.filter fun (c, _) => !c.optional).map (·.2) |>.getLast?
            match owner, kv with
            | .var o, .var k =>
              modify fun s => { s with accesses := s.accesses ++ [(k, o, key)] }
              setFlag k flag
            | _, _ => fail
          | none =>
            if (← isOptCall p) then
              if !buf.isEmpty then
                for grp in ← splitBuf buf neSet do
                  let ps ← buildPaths (← patternEvents n grp)
                  clauses := clauses ++ [{ optional := false, pats := ps, span := default }]
                buf := []
              clauses := clauses ++ [← liftOptional n p args]
            else if (isOf g).isSome || (← isRelCall p args) then
              buf := buf ++ [g]
              if (← isRelCall p args) then
                if let some r := args.head? then relVars := relVars ++ [r]
            else condPos := condPos ++ [g]
      | .match_ m =>
        if let some (r, _, _, _) := relOf m then relVars := relVars ++ [r]
        buf := buf ++ [g]
      | _ => fail
    if !buf.isEmpty then
      for grp in ← splitBuf buf neSet do
        let ps ← buildPaths (← patternEvents n grp)
        clauses := clauses ++ [{ optional := false, pats := ps, span := default }]
    -- relationship uniqueness is the translation's own: leave its goals out of the filter
    let cmps := (gs.filter (Sparql.goalRank · == 1)).filter fun
      | .call p [a, b] => !(p == Eval.Builtin.ne && relVars.contains a && relVars.contains b)
      | _ => true
    let negs := gs.filter (Sparql.goalRank · == 2)
    let items ← liftItems n (condPos ++ cmps ++ negs)
    match items with
    | [] => return clauses
    | e :: es =>
      let cond := es.foldl (fun a b => .and a b) e
      let lastPlain := (clauses.zipIdx.filter fun (c, _) => !c.optional).map (·.2) |>.getLast?
      match firstAccess.orElse fun _ => lastPlain with
      | some i => return clauses.zipIdx.map fun (c, j) => if j == i then { c with cond := some cond } else c
      | none => fail

/-- An `OPTIONAL MATCH`: the part of an optional definition. -/
def liftOptional : Nat → Id → List QTerm → LM MatchClause
  | 0, _, _ => fail
  | n + 1, p, args => do
    let d ← defOf p
    match d with
    | [(h1, b1), (h2, _)] =>
      let k := (h2.findIdx? (· == ff)).getD 0
      if h1.getD k (.var 0) != tt then fail else
      let tail := args.drop (k + 1)
      let goals ← inst h1 b1 args
      match goals with
      | _ :: qg =>
        let tailVars := argVars tail
        let st0 ← get
        modify fun s => { s with flagFor := s.flagFor.filter fun (v, _) => !tailVars.contains v }
        let cls ← liftBody n qg
        let bi := args.getD k ff
        let nested := (← get).flagFor.filter fun (v, _) => tailVars.contains v
        let fresh := tailVars.filter fun x => !nested.any (·.1 == x)
        modify fun s => { s with flagFor :=
          (st0.flagFor.filter fun (v, _) => !tailVars.contains v) ++ nested ++ fresh.map (·, bi) }
        match cls with
        | [c] => return { c with optional := true }
        | _ => fail
      | [] => fail
    | _ => fail
end

/-! ## The query -/

def itemOf (cn : String) (t : QTerm) (named : List (Nat × String)) : LM Item := do
  match t with
  | .var k =>
    match (← get).accesses.find? (·.1 == k) with
    | some (_, o, key) =>
      let oi : Ident := ⟨← nameOf o, default⟩
      let ki ← idIdent key
      let dflt := oi.name ++ "." ++ ki.name
      return { e := .prop oi ki, alias := if cn == dflt then none else some ⟨cn, default⟩ }
    | none =>
      let vn ← nameOf k
      return { e := .var ⟨vn, default⟩, alias := if vn == cn then none else some ⟨cn, default⟩ }
  | _ => let _ := named; fail

/-- One part of a query from one entry clause. -/
def liftPart (cols : List String) (args : List QTerm) (body : List Goal) : LM Single := do
  let n := cols.length
  if args.length != 2 * n then fail
  modify fun s => { s with names := [], flagFor := [], accesses := [] }
  let mut seen : List Nat := []
  for i in List.range n do
    match args[2 * i]?, args[2 * i + 1]?, cols[i]? with
    | some f, some (.var k), some name =>
      if !seen.contains k then
        modify fun s => { s with names := (k, name) :: s.names }
        seen := seen ++ [k]
      if f != tt then setFlag k f
    | _, _, _ => fail
  let clauses ← liftBody 4096 body
  let mut items : List Item := []
  for i in List.range n do
    items := items ++ [← itemOf (cols.getD i "") (args.getD (2 * i + 1) ff) []]
  return { clauses, items, span := default }

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The Cypher query whose translation is `c`, with the name table that resolves its names,
if `c` is in the image of the translation. `nm` names an Element. -/
def lift (nm : Id → String) (c : Compiled) : Option (Query × Query.NameTable) :=
  let defs := Sparql.Lift.groupDefs c
  match defs.lookup c.entry with
  | some entry =>
    let vars := (entry.flatMap fun (a, b) => varsL b ++ argVars a).eraseDups
    let st : LS := { defs, next := (vars.foldl max 0) + 1, names := [], flagFor := [], idName := nm }
    let cols := c.shape.columns.map (·.1)
    let m : LM (List Single) := entry.mapM fun (args, body) => liftPart cols args body
    match m.run st with
    | some (parts, s) =>
      match parts with
      | [] => none
      | first :: rest =>
        let sortKey (i : Nat) (d : Dir) : Option SortKey :=
          (first.items[i]?).map fun it =>
            { e := (match it.e, it.alias with
                    | .prop v k, none => Operand.prop v k
                    | _, _ => Operand.var ⟨cols.getD i "", default⟩),
              dir := d, span := default }
        let order := c.modifiers.order.filterMap fun (i, d) => sortKey i d
        let first' := { first with
          order,
          skip := if c.modifiers.offset == 0 then none else some (c.modifiers.offset, default),
          limit := c.modifiers.limit.map (·, default) }
        if !rest.isEmpty && (!first'.order.isEmpty || first'.skip.isSome || first'.limit.isSome) then none
        else some ({ first := first', rest := rest.map (false, ·) }, s.used.map fun (n, x) => (n, x, ⟨0⟩))
    | none => none
  | none => none

/-- Two Compiled queries are the same query when program, entry, locals, modifiers and column
names agree (the variable index of a column is the parse order of the source). -/
def sameCompiled (a b : Compiled) : Bool := Sparql.Lift.sameCompiled a b

end Metastrudel.Frontend.Cypher.Lift
