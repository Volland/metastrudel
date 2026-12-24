import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Cypher.Print
import Metastrudel.Frontend.Sparql.Decompile

/-!
# Reading a translated program back as Cypher

Task 3.2 (add-query-frontends-proofs, design D9), on the scheme of `Sparql.Decompile`: every
definition of the program has one of a few shapes, and `readQuery` writes the clause, pattern or
condition each stands for. `liftFor` accepts a reading only if it compiles to the very query it was
read from (`liftFor_sound`).
-/
namespace Metastrudel.Frontend.Cypher.Decompile

open Metastrudel.Frontend Metastrudel.Frontend.Cypher
open Metastrudel.Frontend.Sparql (tt ff goalRank liftValue liftCmp)
open Metastrudel.Frontend.Sparql.Decompile
open Metastrudel.Query (Slot Goal Clause)

/-- The property accesses a definition makes: the place of the value among its head arguments, that
of the element, and the property. -/
abbrev Access := Nat × Nat × Id

/-- `opt_i` of a property access: the element, the value and the property, as variables of the head
of its first clause. -/
def accessOf? (d : Def) : Option (Nat × Nat × Id) := do
  let (l, _, b) ← optLeft? d
  match (dropLeft (some l) b).filter (goalRank · == 0) with
  | [.match_ ⟨none, none, some (.const k), some (.var v), some (.var x), true, none⟩] => some (v, x, k)
  | _ => none

/-- The accesses of a body, by the accesses of the definitions it Calls. -/
def bodyAccesses (ac : List (Id × List Access)) (body : List Goal) : List (Nat × Nat × Id) :=
  body.flatMap fun g => match g with
    | .call p args => ((ac.lookup p).getD []).filterMap fun (x, v, k) => match args[x]?, args[v]? with
      | some (.var i), some (.var j) => some (i, j, k)
      | _, _ => none
    | _ => []

def accessesOf (P : Prog) : List (Id × List Access) :=
  P.defs.foldl (init := []) fun ac (p, d) => match d with
    | [] => ac
    | (h, b) :: _ =>
      let own := match accessOf? d with | some (v, x, k) => [(x, v, k)] | none => []
      let place := fun (i : Nat) => h.findIdx? (· == Metastrudel.Query.Term.var i)
      ac ++ [(p, (own ++ bodyAccesses ac b).filterMap fun (x, v, k) => (place x).bind fun a => (place v).map fun e => (a, e, k))]

/-- What reading needs: the program, its accesses, and how to write the name of an Element. -/
structure Ctx where
  P : Prog
  ac : List (Id × List Access)
  sym : Id → String
  /-- Nothing is returned, so every element is anonymous. -/
  anon : Bool := false
  /-- Neighbouring patterns that could stand in one `MATCH` or in two stand in one. -/
  merge : Bool := true

/-- The names of a body, and for a value read from a property its element and property. -/
structure CNames extends Names where
  props : List (Nat × String × String) := []

def namesOf (C : Ctx) (known : List (Nat × String)) (body : List Goal) : RM CNames := do
  let ns ← nameBody C.P known body
  let props := (bodyAccesses C.ac body).filterMap fun (x, v, k) => (ns.vals.lookup v).map fun n => (x, n, C.sym k)
  return { ns with props }

def ident (s : String) : Ident := ⟨s, default⟩

/-- A literal Cypher reads as `v`. -/
def cyLit (v : Value) : Option LitForm := do
  let l ← liftValue v
  let more := match l with
    | .typed s _ => [.decimal s, .decimal (s ++ ".0"), .double s] ++ ["datetime", "date", "duration"].map (LitForm.call · s)
    | _ => []
  (l :: more).find? fun l => match cypherLiteral l with | .ok w => w == v | .error _ => false

def CNames.operand (ns : CNames) : QTerm → Option Operand
  | .var i => match ns.props.lookup i with
    | some (v, k) => some (.prop (ident v) (ident k))
    | none => (ns.vals.lookup i).map fun v => .var (ident v)
  | .val v => (cyLit v).map (.lit · default)
  | _ => none

/-- The operand a flag tells about. -/
def CNames.owner (ns : CNames) (f : Nat) : Option Operand := do
  let v ← ns.flags.lookup f
  let (i, _) ← ns.vals.find? (·.2 == v)
  ns.operand (.var i)

/-! ## Patterns -/

/-- The variable a pattern element is written with; one that nothing else may name is anonymous. -/
def nameVar (names : List (Nat × String)) (i : Nat) : Option Ident := (names.lookup i).map ident

/-- A position of its own for an anonymous element, whose key is its position. -/
def freshSpan : RM Span := fun n => some (⟨⟨n, 0⟩, ⟨n, 0⟩⟩, n + 1)

/-- The entries `k x lit` at the start of a list of goals. -/
def takeProps (C : Ctx) (x : Nat) : List Goal → List PropEntry × List Goal
  | .match_ ⟨none, none, some (.const k), some (.var y), some (.val v), true, none⟩ :: gs =>
    if x == y then match cyLit v with
      | some l => let (ps, rest) := takeProps C x gs; (⟨ident (C.sym k), l, default⟩ :: ps, rest)
      | none => ([], .match_ ⟨none, none, some (.const k), some (.var y), some (.val v), true, none⟩ :: gs)
    else ([], .match_ ⟨none, none, some (.const k), some (.var y), some (.val v), true, none⟩ :: gs)
  | gs => ([], gs)

def takeLabels (C : Ctx) (x : Nat) : List Goal → List Ident × List Goal
  | .call p [h, .var y, .const c] :: gs =>
    if p == Eval.Builtin.of && x == y then let (ls, rest) := takeLabels C x gs; (ident (C.sym c) :: ls, rest)
    else ([], .call p [h, .var y, .const c] :: gs)
  | gs => ([], gs)

/-- `q.atom X`: the start of a node. -/
def atomVar? : Goal → Option Nat
  | .match_ ⟨some (.var x), none, none, none, none, false, some .atom⟩ => some x
  | _ => none

def takeNode (C : Ctx) (names : List (Nat × String)) : List Goal → RM (Option (Nat × NodePat × List Goal))
  | g :: gs => do
    let some x := atomVar? g | return none
    let (labels, gs) := takeLabels C x gs
    let (props, gs) := takeProps C x gs
    return some (x, { var := nameVar names x, labels, props, span := ← freshSpan }, gs)
  | [] => return none

/-- One alternative of a relationship: its variable, type and ends. -/
def relMatch? : Goal → Option (Nat × Option Id × Nat × Nat)
  | .match_ ⟨some (.var r), none, t, some (.var a), some (.var b), true, some .link⟩ => match t with
    | none => some (r, none, a, b)
    | some (.const c) => some (r, some c, a, b)
    | _ => none
  | _ => none

/-- A relationship goal: its variable, types, ends, and whether it is read both ways. -/
def rel? (P : Prog) (g : Goal) : Option (Nat × List Id × Nat × Nat × Bool) :=
  match relMatch? g with
  | some (r, t, a, b) => some (r, t.toList, a, b, false)
  | none => match g with
    | .call p [.var r, .var a, .var b] => do
      let d ← P.def? p
      let alts ← d.mapM fun (h, body) => match h, body with
        | [.var r', .var a', .var b'], [g] => (relMatch? g).bind fun (r'', t, s, o) =>
          if r'' == r' && s == a' && o == b' then some (t, true, a' == b')
          else if r'' == r' && s == b' && o == a' then some (t, false, a' == b') else none
        | _, _ => none
      let tys := (alts.filterMap (·.1)).eraseDups
      if alts.all (·.2.1) && !alts.all (·.2.2) then some (r, tys, a, b, false)
      else if alts.all (!·.2.1) then some (r, tys, b, a, false)
      else some (r, tys, a, b, true)
    | _ => none

/-- The steps of a path after the node `prev`, with their relationship variables. -/
def takeSteps (C : Ctx) (names : List (Nat × String)) : Nat → Nat → List Goal → RM (List (RelPat × NodePat) × List Nat × List Goal)
  | 0, _, _ => failure
  | n + 1, prev, gs => match gs with
    | [] => return ([], [], [])
    | g :: gs' => match rel? C.P g with
      | none => return ([], [], g :: gs')
      | some (r, tys, a, b, both) => do
        let (props, rest) := takeProps C r gs'
        let sp ← freshSpan
        let some (y, node, rest) ← takeNode C names rest | failure
        let dir ← if both then pure Direction.either
          else if a == prev && b == y then pure .out else if b == prev && a == y then pure .inc else failure
        let (more, rs, rest) ← takeSteps C names n y rest
        return (({ var := nameVar names r, types := tys.map (ident <| C.sym ·), props, dir, span := sp }, node) :: more, r :: rs, rest)

/-- A path pattern at the start of a list of goals. -/
def takePath (C : Ctx) (names : List (Nat × String)) (gs : List Goal) : RM (Option (PathPat × List Nat × List Goal)) := do
  let some (x, head, rest) ← takeNode C names gs | return none
  let (steps, rs, rest) ← takeSteps C names (rest.length + 1) x rest
  return some ({ head, steps }, rs, rest)

/-! ## Clauses -/

/-- A clause while it is read: `binds` are the variables it brings. -/
structure Part where
  optional : Bool := false
  pats : List PathPat := []
  rels : List Nat := []
  binds : List Nat := []
  conds : List (Nat × Expr) := []
  /-- The place of the last definition its patterns made. -/
  low : Nat := 0
  /-- Nothing may join its patterns any more. -/
  closed : Bool := false

def andE : List Expr → Option Expr
  | [] => none
  | e :: es => some (es.foldl .and e)

def Part.clause (p : Part) : MatchClause :=
  { optional := p.optional, pats := p.pats, cond := andE (p.conds.map (·.2)), span := default }

def insertCond (x : Nat × Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertCond x ys

/-- Change the `i`th part. -/
def onPart (ps : List Part) (i : Nat) (f : Part → Part) : List Part := ps.zipIdx.map fun (p, j) => if i == j then f p else p

def addCond (ps : List Part) (i : Nat) (x : Nat × Expr) : List Part :=
  onPart ps i fun p => { p with conds := if x.1 == 0 then p.conds ++ [x] else insertCond x p.conds, closed := true }

def goalVars : Goal → List Nat := varsG

/-- The first part that has every variable of `vs`. -/
def needs (ps : List Part) (vs : List Nat) : Nat :=
  (vs.map fun v => (ps.findIdx? (·.binds.contains v)).getD 0).foldl max 0

def relPairs : List Nat → List (Nat × Nat)
  | [] => []
  | r :: rs => rs.map (r, ·) ++ relPairs rs

/-- Order the comparisons `a` and the other conditions `b` so that the properties are first read in
the order `order`. -/
def arrange (order done : List (String × String)) : Nat → List (Nat × Expr) → List (Nat × Expr) → List (Nat × Expr)
  | 0, a, b => a ++ b
  | n + 1, a, b =>
    let news := fun (x : Nat × Expr) => ((exprAccesses x.2).map fun (v, k) => (keyName v, k)).eraseDups.filter fun k => !done.contains k
    let left := order.filter fun k => !done.contains k
    let fits := fun x => (news x).isPrefixOf left
    match a, b with
    | [], b => b
    | a, [] => a
    | x :: a, y :: b =>
      if fits x || !fits y then x :: arrange order (done ++ news x) n a (y :: b)
      else y :: arrange order (done ++ news y) n (x :: a) b

/-- The variables among `vs` a clause does not mention, mentioned by a condition that is always true. -/
def Part.mention (q : Part) (vs : List String) : Part :=
  let used := clauseVars q.clause
  { q with conds := q.conds ++ (vs.filter fun v => !used.contains (varKey v)).map fun v => (0, .isNull true (.var (ident v)) default) }

/-- Tests of flags with no comparison after them: a variable a later clause joins on, or a condition.
`inner` says the clauses are an optional part, whose outside variables are `known`. -/
def flush (_C : Ctx) (ns : CNames) (inner : Bool) (known : List (Nat × String)) (parts : List Part) (cur : Nat)
    (seen fs : List Nat) : RM (List Part × Nat × List Nat) := do
  let mut parts := parts
  let mut cur := cur
  let mut seen := seen
  for f in fs do
    let some o := ns.owner f | failure
    let at_ := needs parts [f]
    let joined := match o with
      | .var v => !seen.contains f && parts.zipIdx.any fun (q, i) =>
          (i > at_ && !q.optional || inner && known.any (·.2 == v.name)) && (q.pats.flatMap pathNames').contains (varKey v.name)
      | _ => false
    if joined then seen := f :: seen
    else
      cur := max cur at_
      parts := addCond parts cur (0, .isNull true o default)
  return (parts, cur, seen)

mutual
/-- The clauses of a body. `left` is the definition of the rows an optional part starts from. -/
def readBody (C : Ctx) : Nat → Option Id → List (Nat × String) → List Goal → RM (List Part × CNames)
  | 0, _, _, _ => failure
  | n + 1, left, known, body => do
    let ns ← namesOf C known body
    let body := dropLeft left body
    let mut pos := body.filter (goalRank · == 0)
    let mut parts : List Part := []
    let mut base : Option Id := none
    let mut early := 0
    -- the comparisons and negations before each optional part, and the last clause they may be in
    let mut bounds : List (Nat × Nat × Nat) := []
    -- the rows a filter with a disjunction starts from
    if let .call b args :: rest := pos then
      if let some (h, bb) := C.P.one? b then
        if (rel? C.P (.call b args)).isNone then
          let (ps, _) ← readBody C n left (bindHead C.P b ns.toNames h args) bb
          let there := fun (i : Nat) => (h.zip args).findSome? fun (x, a) => match x, a with
            | .var k, .var j => if k == i then some j else none
            | _, _ => none
          parts := ps.map fun p => { p with binds := p.binds.filterMap there, rels := p.rels.filterMap there, closed := true }
          base := some b
          early := ps.length
          pos := rest
    let ne := fun (r s : Nat) => body.contains (.call Eval.Builtin.ne [.var r, .var s])
    -- patterns, optional parts, accesses and positive conditions
    for _ in List.range (pos.length + 1) do
      match pos with
      | [] => break
      | g :: rest =>
        match ← takePath C (if C.anon then [] else ns.vals) pos with
        | some (p, rs, rest') =>
          let used := pos.take (pos.length - rest'.length)
          let vs := used.flatMap goalVars
          let joins := match parts.getLast? with
            | some q => !q.optional && !q.closed && (left.isSome ||
                if q.rels.isEmpty || rs.isEmpty then C.merge else q.rels.all fun r => rs.all (ne r))
            | none => false
          if joins then
            parts := onPart parts (parts.length - 1) fun q => { q with pats := q.pats ++ [p], rels := q.rels ++ rs, binds := q.binds ++ vs, low := max q.low (place C.P used) }
          else parts := parts ++ [{ pats := [p], rels := rs, binds := vs, low := place C.P used }]
          pos := rest'
        | none =>
          pos := rest
          let last := parts.length - 1
          match g with
          | .call p args =>
            if p == Eval.Builtin.fail then parts := addCond parts last (0, .bool false default)
            else
            let some d := C.P.def? p | failure
            if let some (l, _) := optLeft? d then
              if let some (_, lb) := C.P.one? l then
                bounds := bounds ++ [((lb.filter (goalRank · == 1)).length, (lb.filter (goalRank · == 2)).length,
                  if (accessOf? d).isSome then last - 1 else last)]
            match accessOf? d, optLeft? d with
            | some (_, x, _), _ =>
              let own := ((d.head?.map (·.1)).getD []).findIdx? (· == Metastrudel.Query.Term.var x)
              let vs := match own.bind (args[·]?) with | some (.var i) => [i] | _ => []
              let fl := match own.bind (fun i => args[i - 1]?) with | some (.var i) => [i] | _ => []
              parts := onPart parts last fun q => { q with binds := q.binds ++ vs ++ fl, closed := true }
            | none, some (l, h, b) =>
              let (ps, _) ← readBody C n (some l) (bindHead C.P p ns.toNames h args) b
              let q : Part := { optional := true, pats := ps.flatMap (·.pats), conds := ps.flatMap (·.conds),
                                binds := args.flatMap Sparql.termVars, low := C.P.idx p, closed := true }
              -- the variables of the rows it starts from, which the source mentions
              let s := ((h.zip args).takeWhile (·.1 != tt)).filterMap fun (_, a) => match a with
                | .var i => if (ns.flags.lookup i).isSome then none else ns.vals.lookup i
                | _ => none
              parts := parts ++ [q.mention s]
            | none, none =>
              let c ← readCall C n ns base false p args
              parts := addCond parts last c
          | _ => failure
    -- guards, distinct relationships and comparisons, clause by clause
    let mut cur := 0
    let mut pending : List Nat := []
    let mut seen : List Nat := []
    let mut distinct := parts.zipIdx.flatMap fun (q, i) => (relPairs q.rels).map (·, i)
    if base.isSome then cur := early - 1
    -- the last clause the comparison (or negation) at a place may be in
    let upTo := fun (sel : Nat × Nat × Nat → Nat) (t : Nat) =>
      ((bounds.filter fun b => sel b > t).map (·.2.2)).foldl min (parts.length - 1)
    let mut nth := 0
    for g in body.filter (goalRank · == 1) do
      let ub := upTo (·.1) nth
      nth := nth + 1
      match g with
      | .call p [x, y] =>
        let some op := liftCmp p | failure
        match x, y with
        | .var r, .var s =>
          if p == Eval.Builtin.ne then
            if let some (pr, i) := distinct.find? fun x => x.1 == (r, s) then
              distinct := distinct.erase (pr, i)
              if i > cur then
                (parts, cur, seen) ← flush C ns left.isSome known parts cur seen pending
                pending := []
              cur := max cur i
              continue
        | .var f, .val (.bool v) =>
          if p == Eval.Builtin.eq && (ns.flags.lookup f).isSome then
            if v then pending := pending ++ [f]
            else
              (parts, cur, seen) ← flush C ns left.isSome known parts cur seen pending
              pending := []
              cur := max cur (needs parts [f])
              parts := addCond parts cur (0, .isNull false (← ns.owner f) default)
            continue
        | _, _ => pure ()
        let fl := fun (t : QTerm) => match t with
          | .var i => match ns.vals.lookup i with
            | some v => ((ns.flags.find? (·.2 == v)).map (·.1)).toList
            | none => []
          | _ => []
        let g1 := fl x ++ fl y
        let g2 := fl y ++ fl x
        let k := pending.length - g1.length
        let swap := pending.drop k != g1 && pending.drop k == g2
        (parts, cur, seen) ← flush C ns left.isSome known parts cur seen (pending.take k)
        pending := []
        cur := max cur (needs parts (goalVars g))
        let a ← ns.operand x
        let c ← ns.operand y
        let e := if swap then match op with
            | .lt => Expr.cmp .gt c a default
            | .le => .cmp .ge c a default
            | op => .cmp op c a default
          else .cmp op a c default
        -- a condition on a variable only one clause brings, read before the next optional part
        cur := if ub < cur && needs parts (goalVars g) ≤ ub then ub else cur
        parts := addCond parts cur (0, e)
      | _ => failure
    (parts, cur, seen) ← flush C ns left.isSome known parts cur seen pending
    nth := 0
    let mut neg := 0
    for g in body.filter (goalRank · == 2) do
      match g with
      | .not [.call p args] =>
        let i := max (max neg (if base.isSome then early - 1 else 0)) (needs parts (args.flatMap Sparql.termVars))
        -- its definition was made after those of the patterns of its clause
        let i := ((parts.zipIdx.filter fun (q, _) => 0 < q.low && q.low < C.P.idx p).map (·.2)).foldl max i
        let ub := upTo (·.2.1) nth
        let i := if needs parts (args.flatMap Sparql.termVars) ≤ ub then min i ub else i
        neg := i
        nth := nth + 1
        parts := addCond parts i (← readCall C n ns base true p args)
      | _ => failure
    let order := ns.props.map (·.2)
    return (parts.map fun q => { q with conds := arrange order [] (q.conds.length + 1) (q.conds.filter (·.1 == 0)) (q.conds.filter (·.1 != 0)) }, ns)

/-- The conjuncts of one side of a disjunction. -/
def readItems (C : Ctx) : Nat → CNames → Option Id → List Goal → RM (List (Nat × Expr))
  | 0, _, _, _ => failure
  | n + 1, ns, b, gs => do
    let mut out : List (Nat × Expr) := []
    let mut pending : List Nat := []
    for g in gs do
      match g with
      | .call p [] => if p == Eval.Builtin.fail then out := out ++ [(0, .bool false default)] else out := insertCond (← readCall C n ns b false p []) out
      | .call p [x, y] =>
        match liftCmp p with
        | some op =>
          match x, y with
          | .var f, .val (.bool v) =>
            if p == Eval.Builtin.eq && (ns.flags.lookup f).isSome then
              if v then pending := pending ++ [f]
              else
                for f in pending do out := out ++ [(0, .isNull true (← ns.owner f) default)]
                pending := []
                out := out ++ [(0, .isNull false (← ns.owner f) default)]
              continue
          | _, _ => pure ()
          let fl := fun (t : QTerm) => match t with
            | .var i => match ns.vals.lookup i with
              | some v => ((ns.flags.find? (·.2 == v)).map (·.1)).toList
              | none => []
            | _ => []
          let g1 := fl x ++ fl y
          let g2 := fl y ++ fl x
          let k := pending.length - g1.length
          let swap := pending.drop k != g1 && pending.drop k == g2
          for f in pending.take k do out := out ++ [(0, .isNull true (← ns.owner f) default)]
          pending := []
          let a ← ns.operand x
          let c ← ns.operand y
          out := out ++ [(0, if swap then match op with
              | .lt => Expr.cmp .gt c a default
              | .le => .cmp .ge c a default
              | op => .cmp op c a default
            else .cmp op a c default)]
        | none => out := insertCond (← readCall C n ns b false p [x, y]) out
      | .call p args => out := insertCond (← readCall C n ns b false p args) out
      | .not [.call p args] => out := insertCond (← readCall C n ns b true p args) out
      | _ => failure
    for f in pending do out := out ++ [(0, .isNull true (← ns.owner f) default)]
    return out

/-- A Call in a condition: a disjunction over the rows `b`, or a path. -/
def readCall (C : Ctx) : Nat → CNames → Option Id → Bool → Id → List QTerm → RM (Nat × Expr)
  | 0, _, _, _, _, _ => failure
  | n + 1, ns, b, neg, p, args => do
    let some d := C.P.def? p | failure
    let disj := match b with
      | some b => d.all fun c => match c.2 with | .call b' _ :: _ => b' == b | _ => false
      | none => false
    if disj && !neg then
      let sides ← d.mapM fun (h, body) => do
        let ns' ← namesOf C (bindHead C.P p ns.toNames h args) body
        let its ← readItems C n ns' b (body.drop 1)
        return (((its.map (·.1)).filter (· > 0)).foldl min (C.P.idx p), (andE (its.map (·.2))).getD (.bool true default))
      match sides with
      | [(i, x)] => return (i, .or x x)
      | [(i, x), (j, y)] => return (min i j, .or x y)
      | _ => failure
    else
      let [(h, body)] := d | failure
      let some (path, _, rest) ← takePath C (bindHead C.P p ns.toNames h args) (body.filter (goalRank · == 0)) | failure
      if !rest.isEmpty then failure
      let e := Expr.path path
      return (C.P.idx p, if neg then .not e else e)
end

/-! ## The query -/

/-- One part of the query from its clause of the entry. -/
def readSingle (C : Ctx) (cols : List Name) (args : List QTerm) (body : List Goal) (m : Modifiers) : RM Single := do
  let ac := bodyAccesses C.ac body
  -- a column gives its variable its name, and `v.k` names `v`
  let known := cols.zipIdx.foldl (init := []) fun kn (n, i) => match args[2 * i + 1]? with
    | some (.var k) => match ac.lookup k with
      | none => if (kn.lookup k).isNone && !kn.any (·.2 == n) then kn ++ [(k, n)] else kn
      | some _ => kn
    | _ => kn
  let known := cols.zipIdx.foldl (init := known) fun kn (n, i) => match args[2 * i + 1]? with
    | some (.var k) => match ac.lookup k with
      | some (v, _) => match n.splitOn "." with
        | [a, _] => if (kn.lookup v).isNone && !cols.contains a && !kn.any (·.2 == a) && !a.isEmpty then kn ++ [(v, a)] else kn
        | _ => kn
      | none => kn
    | _ => kn
  let (parts, ns) ← readBody C (4 * C.P.defs.length + 50) none known body
  let items ← cols.zipIdx.mapM fun (n, i) => do
    let some t := args[2 * i + 1]? | failure
    let some e := ns.operand t | failure
    let plain := match e with | .var v => v.name | .prop v k => v.name ++ "." ++ k.name | _ => ""
    return ({ e, alias := if plain == n then none else some (ident n) } : Item)
  let order ← m.order.mapM fun (i, dir) => do
    let some it := items[i]? | failure
    return ({ e := match it.alias with | some a => .var a | none => it.e, dir, span := default } : SortKey)
  return { clauses := parts.map (·.clause), star := cols.isEmpty, items, order, span := default,
           skip := if m.offset == 0 then none else some (m.offset, default), limit := m.limit.map (·, default) }

/-- The query a Compiled query reads as, `sym` being the name of an Element. -/
def readQuery (sym : Id → String) (merge : Bool) (c : Compiled) : Option Query := do
  let P := progOf c.program.clauses
  let C : Ctx := { P, ac := accessesOf P, sym, anon := c.shape.columns.isEmpty, merge }
  let d ← P.def? c.entry
  let cols := c.shape.columns.map (·.1)
  let (parts, _) ← (d.zipIdx.mapM fun ((args, body), i) =>
    readSingle C cols args body (if i == 0 then c.modifiers else {})).run (firstFresh cols)
  match parts with
  | p :: ps => some { first := p, rest := ps.map (false, ·) }
  | [] => none

/-- The query a Compiled query reads as, if it compiles to that very query. -/
def liftFor (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (sym : Id → String) (c : Compiled) : Option Query :=
  [true, false].findSome? fun m => (readQuery sym m c).bind fun q => match translate H h env q with
    | .ok c' => if c' = c then some q else none
    | .error _ => none

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: proof}
/-- What `liftFor` returns compiles to the query it was given. -/
theorem liftFor_sound {H : Bytes → Bytes} {h : Id} {env : Sparql.Env} {sym : Id → String} {c : Compiled} {q : Query}
    (hl : liftFor H h env sym c = some q) : translate H h env q = .ok c := by
  obtain ⟨_, _, hm⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨q', _, hq⟩ := Option.bind_eq_some_iff.mp hm
  split at hq
  · rename_i c' e; split at hq
    · rename_i hc; cases hq; rw [e, hc]
    · cases hq
  · cases hq

/-- A symbol of the name table for an Element, its id IRI when it has none. -/
def symbol (nt : Query.NameTable) (x : Id) : String :=
  ((nt.filter (·.2.1 == x)).map (·.1) ++ (Query.shippedNames.filter (·.2 == x)).map (·.1)).find? (fun n =>
    !n.isEmpty && match resolveIri nt n with | .ok y => y == x | .error _ => false) |>.getD (idIri x)

end Metastrudel.Frontend.Cypher.Decompile
