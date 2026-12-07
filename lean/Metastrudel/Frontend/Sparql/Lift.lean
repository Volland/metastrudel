import Metastrudel.Frontend.Sparql.Translate

/-!
# Printing back: lifting a Compiled SPARQL query to source

Design D9 of `add-query-frontends`. `lift` reads a Compiled query back as a SPARQL query
whose translation is the same Compiled query: the same program, so the same root id, the
same result shape and the same request modifiers. It recognises the shapes `translate`
produces (entry with flags, `left_i` / `opt_i` / `ex_i`, union and path definitions,
Kleene filters) and returns `none` for a program outside that image.

The lifted query need not be the one that was translated, only one that translates to the
same program: a distributed union is a union whose branches repeat the left side, and
`MINUS` and `FILTER NOT EXISTS` give the same goal, so a negated call is read as
`NOT EXISTS`. IRIs are printed as `urn:metastrudel:id:` IRIs, which resolve without a
name table, and variables the program does not name are `_v<n>`.
-/
namespace Metastrudel.Frontend.Sparql.Lift

open Metastrudel Metastrudel.Frontend
open Metastrudel.Query (Goal Clause Slot MatchPat)

abbrev QTerm := Metastrudel.Query.Term

/-- Clauses of a definition: head arguments and body. -/
abbrev DefC := List (List QTerm × List Goal)

structure LS where
  defs : List (Id × DefC)
  next : Nat
  names : List (Nat × String)
  /-- value variable ↦ the flag term that says whether it is bound -/
  flagFor : List (Nat × QTerm)
  /-- Cypher property accesses: the value variable, the owner variable and the key. -/
  accesses : List (Nat × Nat × Id) := []
  /-- How an Element is named in the lifted source (Cypher has no id literal). -/
  idName : Id → String := fun x => "i" ++ Query.idHex x
  /-- The names handed out, with the Elements they stand for (the name table to translate with). -/
  used : List (String × Id) := []

abbrev LM := StateT LS Option

def fail {α} : LM α := fun _ => none

def tt : QTerm := .val (.bool true)
def ff : QTerm := .val (.bool false)

/-! ## Substitution -/

def substT (ρ : Nat → QTerm) : QTerm → QTerm
  | .var i => ρ i
  | t => t

def substSlot (ρ : Nat → QTerm) : Slot → Slot
  | .var i =>
    match ρ i with
    | .var j => .var j
    | .const x => .const x
    | .val v => .val v
    | _ => .var i
  | s => s

def substMatch (ρ : Nat → QTerm) (m : MatchPat) : MatchPat :=
  { m with id := m.id.map (substSlot ρ), home := m.home.map (substSlot ρ), ty := m.ty.map (substSlot ρ),
           subject := m.subject.map (substSlot ρ), object := m.object.map (substSlot ρ) }

mutual
def substG (ρ : Nat → QTerm) : Goal → Goal
  | .match_ m => .match_ (substMatch ρ m)
  | .call p as => .call p (as.map (substT ρ))
  | .or l r => .or (substL ρ l) (substL ρ r)
  | .not b => .not (substL ρ b)
  | .pi n b => .pi n (substL ρ b)
  | .sigma n b => .sigma n (substL ρ b)
  | .hyp cs b => .hyp cs (substL ρ b)
  | .within s b => .within (substSlot ρ s) (substL ρ b)
def substL (ρ : Nat → QTerm) : List Goal → List Goal
  | [] => []
  | g :: gs => substG ρ g :: substL ρ gs
end

def slotVars : Option Slot → List Nat
  | some (.var i) => [i]
  | _ => []

mutual
def varsG : Goal → List Nat
  | .match_ m => slotVars m.id ++ slotVars m.home ++ slotVars m.ty ++ slotVars m.subject ++ slotVars m.object
  | .call _ as => as.flatMap fun | .var i => [i] | _ => []
  | .or l r => varsL l ++ varsL r
  | .not b | .pi _ b | .sigma _ b | .hyp _ b => varsL b
  | .within s b => slotVars (some s) ++ varsL b
def varsL : List Goal → List Nat
  | [] => []
  | g :: gs => varsG g ++ varsL gs
end

/-- Instantiate a clause for a call: head variables take the actual arguments, constants in
the head (flags) are skipped, and every other variable is fresh. -/
def inst (heads : List QTerm) (body : List Goal) (actuals : List QTerm) : LM (List Goal) := do
  if heads.length != actuals.length then fail
  let mut m : List (Nat × QTerm) := []
  for (h, a) in heads.zip actuals do
    match h with
    | .var k =>
      match m.lookup k with
      | some b => if b == a then pure () else fail
      | none => m := m ++ [(k, a)]
    | _ => pure ()
  for k in (varsL body).eraseDups do
    if (m.lookup k).isNone then
      let s ← get
      set { s with next := s.next + 1 }
      m := m ++ [(k, .var s.next)]
  return substL (fun i => (m.lookup i).getD (.var i)) body

/-! ## Source pieces -/

def pad (n : Nat) (width : Nat) : String :=
  let t := toString n
  String.ofList (List.replicate (width - t.length) '0') ++ t

/-- The proleptic Gregorian date of a day count from 1970-01-01. -/
def civilFromDays (z0 : Int) : Int × Nat × Nat :=
  let z := z0 + 719468
  let era : Int := z / 146097
  let doe : Int := z - era * 146097
  let yoe : Int := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := yoe + era * 400
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Int := (5 * doy + 2) / 153
  let d : Int := doy - (153 * mp + 2) / 5 + 1
  let m : Int := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m.toNat, d.toNat)

/-- Microseconds as `.ffffff`, without trailing zeros, or nothing. -/
def fracText (us : Nat) : String :=
  if us == 0 then "" else
  "." ++ String.ofList ((pad us 6).toList.reverse.dropWhile (· == '0')).reverse

def dateTimeText (us : Int) : Option String :=
  let secs : Int := us / 1000000
  let frac : Nat := (us % 1000000).toNat
  let days : Int := secs / 86400
  let sod : Nat := (secs % 86400).toNat
  let (y, m, d) := civilFromDays days
  if y < 0 || y > 9999 then none else
  some (pad y.toNat 4 ++ "-" ++ pad m 2 ++ "-" ++ pad d 2 ++ "T" ++ pad (sod / 3600) 2 ++ ":" ++
    pad (sod % 3600 / 60) 2 ++ ":" ++ pad (sod % 60) 2 ++ fracText frac ++ "Z")

def durationText (us : Int) : String :=
  let neg := us < 0
  let a : Nat := us.natAbs
  let day := 86400000000
  let days := a / day
  let r := a % day
  let h := r / 3600000000
  let mi := r % 3600000000 / 60000000
  let sus := r % 60000000
  let tpart :=
    (if h > 0 then s!"{h}H" else "") ++ (if mi > 0 then s!"{mi}M" else "") ++
    (if sus > 0 then s!"{sus / 1000000}" ++ fracText (sus % 1000000) ++ "S" else "")
  (if neg then "-" else "") ++ "P" ++ (if days > 0 then s!"{days}D" else "") ++
    (if tpart.isEmpty then (if days > 0 then "" else "T0S") else "T" ++ tpart)

def decText (m : Int) (scale : Nat) : String :=
  let a := m.natAbs
  let p := 10 ^ scale
  (if m < 0 then "-" else "") ++ toString (a / p) ++ (if scale == 0 then ".0" else "." ++ pad (a % p) scale)

/-- A literal that the literal table maps to this Value. -/
def litOfValue : Value → Option LitForm
  | .int i => some (.integer (toString i))
  | .bool b => some (.bool b)
  | .str bs => (String.fromUTF8? ⟨bs.toArray⟩).map .string
  | .dec m s => some (.decimal (decText m s))
  | .time t => (dateTimeText t).map fun l => .typed l (xsd "dateTime")
  | .duration d => some (.typed (durationText d) (xsd "dayTimeDuration"))
  | .iri bs => (String.fromUTF8? ⟨bs.toArray⟩).map fun l => .typed l (xsd "anyURI")
  | .bytes _ => none

def nameOf (i : Nat) : LM String := do
  match (← get).names.lookup i with
  | some n => return n
  | none => return s!"_v{i}"

def nodeOf : QTerm → LM Node
  | .var i => do return .var (← nameOf i) default
  | .const x => return .iri (idIri x) default
  | .val v => do
    match litOfValue v with
    | some l => return .lit l default
    | none => fail
  | _ => fail

def slotTerm : Slot → QTerm
  | .var i => .var i
  | .const x => .const x
  | .val v => .val v

/-- `q.match _ _ _ _ _` with only the id slot: `el X _ _`. -/
def isEl (m : MatchPat) : Option Slot :=
  match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
  | some x, none, none, none, none, false, none => some x
  | _, _, _, _, _, _, _ => none

def isOf (g : Goal) : Option (QTerm × Id) :=
  match g with
  | .call p [.const h, x, .const c] =>
    if p == Eval.Builtin.of && h == Eval.Builtin.here then some (x, c) else none
  | _ => none

def isCmp (p : Id) : Bool :=
  p == Eval.Builtin.eq || p == Eval.Builtin.ne || p == Eval.Builtin.lt || p == Eval.Builtin.le

def defOf (p : Id) : LM DefC := do
  match (← get).defs.lookup p with
  | some d => return d
  | none => fail

/-! ## Paths -/

/-- A path atom of a definition body: a link Match between two terms. -/
def linkEnds (m : MatchPat) : Option (Id × QTerm × QTerm) :=
  match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
  | none, none, some (.const p), some s, some o, true, none => some (p, slotTerm s, slotTerm o)
  | _, _, _, _, _, _, _ => none

mutual
/-- The path a definition body is, from `x` to `y`. -/
def pathOfBody : Nat → QTerm → QTerm → List Goal → LM Path
  | 0, _, _, _ => fail
  | n + 1, x, y, body =>
    match body with
    | [g] => pathAtom n x y g
    | g :: rest => do
      -- the first step leads from x to a middle term z, or from z back to x
      match g with
      | .match_ m =>
        match linkEnds m with
        | some (p, s, o) =>
          if s == x && o != y && o != x then
            return .seq (.iri (idIri p) default) (← pathOfBody n o y rest)
          else if o == x && s != y && s != x then
            return .seq (.inv (.iri (idIri p) default)) (← pathOfBody n s y rest)
          else fail
        | none => fail
      | .call j [a, b] =>
        if a == x && b != y && b != x then
          return .seq (← pathOfDef n j) (← pathOfBody n b y rest)
        else if b == x && a != y && a != x then
          return .seq (.inv (← pathOfDef n j)) (← pathOfBody n a y rest)
        else fail
      | _ => fail
    | [] => fail

def pathAtom : Nat → QTerm → QTerm → Goal → LM Path
  | 0, _, _, _ => fail
  | n + 1, x, y, g =>
    match g with
    | .match_ m =>
      match linkEnds m with
      | some (p, s, o) =>
        if s == x && o == y then return .iri (idIri p) default
        else if s == y && o == x then return .inv (.iri (idIri p) default)
        else fail
      | none => fail
    | .call j [a, b] =>
      if a == x && b == y then pathOfDef n j
      else if a == y && b == x then return .inv (← pathOfDef n j)
      else fail
    | _ => fail

/-- A path definition: two clauses of arity two, each a path between its head variables. -/
def pathOfDef : Nat → Id → LM Path
  | 0, _ => fail
  | n + 1, j => do
    let d ← defOf j
    match d with
    | (hs₁, b₁) :: (hs₂, b₂) :: more =>
      if more.isEmpty && hs₁ == hs₂ then
        match hs₁ with
        | [x, y] => return .alt (← pathOfBody n x y b₁) (← pathOfBody n x y b₂)
        | _ => fail
      else fail
    | _ => fail
end


/-! ## Groups -/

/-- Try `a`; if it fails, `b` from the same state. -/
def orElseM {α} (a b : LM α) : LM α := fun st =>
  match a st with
  | some r => some r
  | none => b st

def setFlag (v : Nat) (f : QTerm) : LM Unit :=
  modify fun s => { s with flagFor := (v, f) :: s.flagFor }

/-- Run `act` with the flags of the variables `vs` forgotten (inside a part that binds them
they are certain), then restore them. -/
def hide {α} (vs : List Nat) (act : LM α) : LM α := do
  let saved := (← get).flagFor
  modify fun s => { s with flagFor := s.flagFor.filter fun (v, _) => !vs.contains v }
  let r ← act
  modify fun s => { s with flagFor := saved }
  return r

def argVars (args : List QTerm) : List Nat := args.flatMap fun | .var i => [i] | _ => []

def isFlagTerm (f : QTerm) : LM Bool := do
  return (← get).flagFor.any (·.2 == f)

/-- The value variable a flag term flags. -/
def valueOfFlag (f : QTerm) : LM Nat := do
  match (← get).flagFor.find? (·.2 == f) with
  | some (v, _) => return v
  | none => fail

def flagOfVar (t : QTerm) : LM (Option QTerm) := do
  match t with
  | .var v =>
    match (← get).flagFor.lookup v with
    | some f => return if f == tt then none else some f
    | none => return none
  | _ => return none

def cmpOp : Id → Option SrcCmp
  | p => if p == Eval.Builtin.eq then some .eq else if p == Eval.Builtin.ne then some .ne
    else if p == Eval.Builtin.lt then some .lt else if p == Eval.Builtin.le then some .le else none

/-- A union definition's flags: a constant in a head position flags the value after it. -/
def registerHeadFlags (d : DefC) (actuals : List QTerm) : LM Unit := do
  let n := actuals.length
  for i in List.range n do
    if (d.any fun (hs, _) => (hs.getD i ff) == tt || (hs.getD i tt) == ff) &&
        (d.any fun (hs, _) => (hs.getD i (.var 0)) matches (.val _)) then
      match actuals[i]?, actuals[i + 1]? with
      | some f, some (.var x) => setFlag x f
      | _, _ => pure ()

mutual
/-- A group of goals as source elements: the positive goals as patterns, the comparisons and
negations as filters. -/
def liftGroup : Nat → List Goal → LM (List Elt)
  | 0, _ => fail
  | n + 1, gs => do
    let pos := gs.filter (Sparql.goalRank · == 0)
    let cmps := gs.filter (Sparql.goalRank · == 1)
    let negs := gs.filter (Sparql.goalRank · == 2)
    let elts ← liftPos n (varsL gs).eraseDups pos
    let filts ← liftFilters n cmps negs
    return elts ++ filts

def liftPos : Nat → List Nat → List Goal → LM (List Elt)
  | 0, _, _ => fail
  | _, _, [] => return []
  | n + 1, av, g :: rest => do
    match g with
    | .match_ m =>
      match isEl m with
      | some x =>
        match rest with
        | g2 :: rest' =>
          match isOf g2 with
          | some (xt, c) =>
            if xt != slotTerm x then fail
            else if c == metaContext then
              match rest' with
              | .within s inner :: rest'' =>
                if slotTerm s != xt then fail else
                let gn ← nodeOf xt
                let body ← liftGroup n inner
                return .graph gn body default :: (← liftPos n av rest'')
              | _ => fail
            else
              return .triple (← nodeOf xt) (.a default) (.iri (idIri c) default) :: (← liftPos n av rest')
          | none =>
            match g2 with
            | .within s inner =>
              if slotTerm s != slotTerm x then fail else
              let gn ← nodeOf (slotTerm x)
              let body ← liftGroup n inner
              return .graph gn body default :: (← liftPos n av rest')
            | _ => fail
        | [] => fail
      | none =>
        match m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape with
        | none, none, some (.const p), some s, some o, true, none =>
          return .triple (← nodeOf (slotTerm s)) (.path (.iri (idIri p) default)) (← nodeOf (slotTerm o))
            :: (← liftPos n av rest)
        | none, none, some (.var pv), some s, some o, false, some .link =>
          return .triple (← nodeOf (slotTerm s)) (.var (← nameOf pv) default) (← nodeOf (slotTerm o))
            :: (← liftPos n av rest)
        | _, _, _, _, _, _, _ => fail
    | .call p args =>
      if p == Eval.Builtin.fail then
        -- `!BOUND(?v)` of a variable that is always bound
        let st ← get
        match av.find? (fun v => !st.flagFor.any (·.1 == v)) with
        | some v => return .filter (.not (.bound (← nameOf v) default)) :: (← liftPos n av rest)
        | none => fail
      else
        return (← liftCall n p args) :: (← liftPos n av rest)
    | _ => fail

/-- A positive Call of an auxiliary definition: a path, an optional part, a union, or an
existence test. -/
def liftCall : Nat → Id → List QTerm → LM Elt
  | 0, _, _ => fail
  | n + 1, p, args => do
    let d ← defOf p
    -- a path between two terms
    match args with
    | [a, b] =>
      let viaPath : LM Elt := do
        let path ← pathOfDef n p
        return .triple (← nodeOf a) (.path path) (← nodeOf b)
      orElseM viaPath (liftCallOther n p d args)
    | _ => liftCallOther n p d args

def liftCallOther : Nat → Id → DefC → List QTerm → LM Elt
  | 0, _, _, _ => fail
  | n + 1, p, d, args => do
    match d with
    | [(h1, b1), (h2, b2)] =>
      -- an optional part: the second clause reads `left(S), not ex(S)`
      let isOpt := match b2 with
        | [.call _ _, .not [.call _ _]] => true
        | _ => false
      if isOpt then
        let k := (h2.findIdx? (· == ff)).getD 0
        if h1.getD k (.var 0) != tt then fail else
        let sAct := args.take k
        let tail := args.drop (k + 1)
        let goals ← inst h1 b1 args
        match goals with
        | _ :: qg =>
          let tailVars := argVars tail
          let st0 ← get
          modify fun s => { s with flagFor := s.flagFor.filter fun (v, _) => !tailVars.contains v }
          let q ← liftGroup n qg
          -- tail variables the part itself did not flag are bound exactly when the part matched
          let bi := args.getD k ff
          let nested := (← get).flagFor.filter fun (v, _) => tailVars.contains v
          let fresh := tailVars.filter fun x => !nested.any (·.1 == x)
          modify fun s => { s with flagFor :=
            (st0.flagFor.filter fun (v, _) => !tailVars.contains v) ++ nested ++ fresh.map (·, bi) }
          let _ := sAct
          return .optional q default
        | [] => fail
      else liftUnion n p d args
    | _ => liftUnion n p d args

def liftUnion : Nat → Id → DefC → List QTerm → LM Elt
  | 0, _, _, _ => fail
  | n + 1, p, d, args => do
    match d with
    | [(hs, body)] =>
      let goals ← inst hs body args
      let q ← hide (argVars args) (liftGroup n goals)
      -- a body whose variables are all in the head is a group `{ … }`; otherwise an existence test
      let local' := (varsL body).eraseDups.any fun v => !(argVars hs).contains v
      if local' then return .filter (.exists false q default)
      else return .union [q]
    | _ =>
      let mut branches : List (List Elt) := []
      for (hs, body) in d do
        let goals ← inst hs body args
        branches := branches ++ [← hide (argVars args) (liftGroup n goals)]
      registerHeadFlags d args
      return .union branches

/-- The comparisons and negations of a group as `FILTER`s. -/
def liftFilters : Nat → List Goal → List Goal → LM (List Elt)
  | 0, _, _ => fail
  | n + 1, cmps, negs => do
    let mut items : List Sparql.Expr := []
    let mut pend : List QTerm := []
    for g in cmps do
      match g with
      | .call p [a, b] =>
        if p == Eval.Builtin.eq && b == tt && (← isFlagTerm a) then pend := pend ++ [a]
        else if p == Eval.Builtin.eq && b == ff && (← isFlagTerm a) then
          items := items ++ [.not (.bound (← nameOf (← valueOfFlag a)) default)]
        else
          match cmpOp p with
          | some op =>
            let ga ← flagOfVar a
            let gb ← flagOfVar b
            let expected := ga.toList ++ gb.toList
            if pend.length < expected.length || pend.drop (pend.length - expected.length) != expected then fail
            for f in pend.take (pend.length - expected.length) do
              items := items ++ [.bound (← nameOf (← valueOfFlag f)) default]
            pend := []
            items := items ++ [.cmp op (← nodeOf a) (← nodeOf b) default]
          | none => fail
      | _ => fail
    for f in pend do
      items := items ++ [.bound (← nameOf (← valueOfFlag f)) default]
    for g in negs do
      match g with
      | .not [.call p args] =>
        let d ← defOf p
        match d with
        | [(hs, body)] =>
          let goals ← inst hs body args
          items := items ++ [.exists true (← hide (argVars args) (liftGroup n goals)) default]
        | _ => fail
      | _ => fail
    match items with
    | [] => return []
    | e :: es => return [.filter (es.foldl (fun a b => .and a b) e)]
end

/-! ## The query -/

def groupDefs (c : Compiled) : List (Id × DefC) :=
  c.program.clauses.foldl (fun acc cl =>
    match cl with
    | .mk p args body =>
      match acc.lookup p with
      | some d => acc.map fun (q, e) => if q == p then (q, e ++ [(args, body)]) else (q, e)
      | none => acc ++ [(p, [(args, body)])]) []

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The source query whose translation is `c`, if `c` is in the image of the translation. -/
def lift (c : Compiled) : Option Sparql.Query :=
  let defs := groupDefs c
  match defs.lookup c.entry with
  | some [(args, body)] =>
    let n := c.shape.columns.length
    if args.length != 2 * n then none else
    let vars := (varsL body ++ (args.flatMap fun | .var i => [i] | _ => [])).eraseDups
    let st : LS := { defs, next := (vars.foldl max 0) + 1, names := [], flagFor := [] }
    let m : LM (List Elt) := do
      for i in List.range n do
        match args[2 * i]?, args[2 * i + 1]?, c.shape.columns[i]? with
        | some f, some (.var k), some (name, _) =>
          modify fun s => { s with names := (k, name) :: s.names }
          if f != tt then setFlag k f
        | _, _, _ => pure ()
      liftGroup 4096 body
    match m.run st with
    | some (elts, _) =>
      let cols := c.shape.columns.map (·.1)
      some { form := if n == 0 then .ask else .select false (some (cols.map (·, default))),
             where_ := elts,
             order := c.modifiers.order.filterMap fun (i, d) =>
               (cols[i]?).map fun v => ({ var := v, dir := d, span := default } : OrderKey),
             limit := c.modifiers.limit,
             offset := if c.modifiers.offset == 0 then none else some c.modifiers.offset }
    | none => none
  | _ => none

/-- Two Compiled queries are the same query when program, entry, locals, modifiers and column
names agree. The variable index of a column is the parse order of the source, which a lifted
text need not share, so it is not compared. -/
def sameCompiled (a b : Compiled) : Bool :=
  a.program == b.program && a.entry == b.entry && a.locals == b.locals &&
  a.modifiers == b.modifiers && a.shape.lang == b.shape.lang &&
  a.shape.columns.map (·.1) == b.shape.columns.map (·.1)

end Metastrudel.Frontend.Sparql.Lift
