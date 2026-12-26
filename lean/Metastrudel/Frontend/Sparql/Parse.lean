import Metastrudel.Frontend.Sparql.Lex

/-!
# The SPARQL subset: parser

A recursive-descent parser for the grammar of the spec requirement SPARQL
subset (design D3). It is total: every function takes a fuel that starts at a
fixed multiple of the number of tokens and shrinks on every call, and running
out is the `depth` limit.

* The parser stops at the first syntax fault (phase 1).
* A construct of the full language that the subset excludes is recorded as an
  `unsupported` or `read-only` fault with its construct name (phase 2). Where
  the parser can step over it (a path modifier, `FROM`, a variable class,
  `OPTIONAL` in `MINUS`) it records the fault and goes on; elsewhere it stops
  there, and the result is that construct fault, never `syntax`.
* `ms:`, `xsd:` and `rdf:` are predeclared prefixes; a `PREFIX` line may
  rebind them.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend

def predeclared : List (String × String) :=
  [("ms", "urn:metastrudel:name:"), ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#")]

def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

structure PS where
  toks : List PTok
  /-- Construct faults recorded so far, in source order. -/
  cf : Array FrontendError := #[]
  pre : List (String × String) := []
  base : String := ""
  depth : Nat := 0
  /-- Where the source ends (the span of an end-of-input fault). -/
  eof : Span := default
  limits : Limits := {}

/-- A parser failure: a phase-1 fault, or a stop at an excluded construct with
every construct fault recorded up to it. -/
inductive PErr
  | fault (e : FrontendError)
  | stopped (cf : List FrontendError)

abbrev P := StateT PS (Except PErr)

def synErr (sp : Span) (msg : String) : FrontendError :=
  { lang := .sparql, kind := .syntax, span := sp, message := msg }

def conErr (c : Construct) (sp : Span) : FrontendError :=
  { lang := .sparql, construct := some c, span := sp, message := c.name,
    kind := if (constructTable .sparql .readOnly).contains c then .readOnly else .unsupported }

def limitErr (name : String) (n : Nat) (sp : Span) : FrontendError :=
  { lang := .sparql, kind := .limit, limit := some (name, n), span := sp,
    message := s!"limit {name} ({n})" }

def peek : P (Option PTok) := do return (← get).toks.head?

def peekTok : P (Option Tok) := do return (← peek).map (·.tok)

def peek2 : P (Option Tok) := do return ((← get).toks.drop 1).head?.map (·.tok)

def here : P Span := do
  match ← peek with
  | some t => return t.span
  | none => return (← get).eof

def advance : P PTok := do
  let s ← get
  match s.toks with
  | t :: r => set { s with toks := r }; return t
  | [] => throw (.fault <| synErr s.eof "unexpected end of query")

def unexpected {α} (what : String) : P α := do
  match ← peek with
  | some t => throw (.fault <| synErr t.span s!"expected {what}")
  | none => throw (.fault <| synErr (← get).eof s!"expected {what}, found end of query")

/-- Record a construct fault and go on. -/
def note (c : Construct) (sp : Span) : P Unit :=
  modify fun s => { s with cf := s.cf.push (conErr c sp) }

/-- Stop at an excluded construct. -/
def stop {α} (c : Construct) (sp : Span) : P α := do
  throw (.stopped ((← get).cf.toList ++ [conErr c sp]))

def upper (w : String) : String := w.map Char.toUpper

def isKw (t : Option Tok) (k : String) : Bool :=
  match t with
  | some (.word w) => upper w == k
  | _ => false

def isSym (t : Option Tok) (s : String) : Bool := t == some (.sym s)

def atKw (k : String) : P Bool := do return isKw (← peekTok) k
def atSym (s : String) : P Bool := do return isSym (← peekTok) s

def expectSym (s : String) : P PTok := do
  if ← atSym s then advance else unexpected s!"'{s}'"

def expectKw (k : String) : P PTok := do
  if ← atKw k then advance else unexpected k

def eatSym (s : String) : P Bool := do
  if ← atSym s then let _ ← advance; return true else return false

def eatKw (k : String) : P Bool := do
  if ← atKw k then let _ ← advance; return true else return false

-- @tg: implements:: [[openspec:frontends#Front-ends are read-only]]
/-- Keywords that start an excluded construct, wherever they appear. -/
def kwConstruct : String → Option Construct
  | "INSERT" => some .insert_ | "DELETE" => some .delete_ | "LOAD" => some .load
  | "CLEAR" => some .clear | "CREATE" => some .create | "DROP" => some .drop
  | "COPY" => some .copy | "MOVE" => some .move | "ADD" => some .add
  | "CONSTRUCT" => some .construct_ | "DESCRIBE" => some .describe
  | "BIND" => some .bind | "VALUES" => some .values | "SERVICE" => some .service
  | "HAVING" => some .having
  | _ => none

-- @tg: implements:: [[openspec:frontends#Aggregation is rejected]]
def aggregates : List String := ["COUNT", "SUM", "MIN", "MAX", "AVG", "SAMPLE", "GROUP_CONCAT"]

/-- Expand a prefixed name. -/
def expand (sp : Span) (pfx loc : String) : P String := do
  let s ← get
  match List.lookup pfx (s.pre ++ predeclared) with
  | some ns => return ns ++ loc
  | none => throw (.fault <| synErr sp s!"undeclared prefix '{pfx}:'")

/-- Resolve an `IRIREF` against `BASE` when it has no scheme. -/
def resolveRef (r : String) : P String := do
  let s ← get
  return if r.contains ':' || s.base.isEmpty then r else s.base ++ r

/-- An IRI token, if the next token is one. -/
def iri? : P (Option (String × Span)) := do
  match ← peek with
  | some ⟨.iri r, sp⟩ => let _ ← advance; return some (← resolveRef r, sp)
  | some ⟨.pname p l, sp⟩ => let _ ← advance; return some (← expand sp p l, sp)
  | _ => return none

def iriP : P (String × Span) := do
  match ← iri? with
  | some x => return x
  | none => unexpected "an IRI"

def join (a b : Span) : Span := ⟨a.start, b.stop⟩

/-- A literal, if one starts here: a string with an optional language tag or
datatype, a number, or `true` / `false`. -/
def literal? : P (Option (LitForm × Span)) := do
  match ← peek with
  | some ⟨.str s, sp⟩ =>
    let _ ← advance
    match ← peek with
    | some ⟨.langTag t, sp'⟩ => let _ ← advance; return some (.langString s t, join sp sp')
    | some ⟨.sym "^^", _⟩ =>
      let _ ← advance
      let (d, sp') ← iriP
      return some (.typed s d, join sp sp')
    | _ => return some (.string s, sp)
  | some ⟨.num l, sp⟩ => let _ ← advance; return some (l, sp)
  | some ⟨.word w, sp⟩ =>
    if w == "true" then let _ ← advance; return some (.bool true, sp)
    else if w == "false" then let _ ← advance; return some (.bool false, sp)
    else return none
  | _ => return none

/-- A fresh blank-node variable for `[]`, named by its position. -/
def anonVar (sp : Span) : String := s!"_:#{sp.start.line}.{sp.start.col}"

/-- A subject: a variable, an IRI, a blank node or `[]`. -/
def subject : P Node := do
  match ← peek with
  | some ⟨.var v, sp⟩ => let _ ← advance; return .var v sp
  | some ⟨.blank l, sp⟩ => let _ ← advance; return .var ("_:" ++ l) sp
  | some ⟨.sym "[", sp⟩ =>
    let _ ← advance
    match ← peek with
    | some ⟨.sym "]", sp'⟩ => let _ ← advance; return .var (anonVar sp) (join sp sp')
    | _ => stop .blankPropertyList sp
  | some ⟨.sym "(", sp⟩ => stop .collection sp
  | some ⟨.sym "<<", sp⟩ => stop .quotedTriple sp
  | _ =>
    match ← iri? with
    | some (i, sp) => return .iri i sp
    | none => unexpected "a subject"

/-- An object or a filter operand: a subject or a literal. A sign before
anything but a number is `unary-minus`. -/
def object : P Node := do
  match ← literal? with
  | some (l, sp) => return .lit l sp
  | none =>
    match ← peek with
    | some ⟨.sym "-", sp⟩ => stop .unaryMinus sp
    | some ⟨.sym "+", sp⟩ => stop .unaryMinus sp
    | _ => subject

/-- Is the next token a variable class (`?x a ?c`)? -/
def checkClass (v : Verb) (o : Node) : P Unit := do
  let isType := match v with
    | .a _ => true
    | .path (.iri i _) => i == rdfType
    | _ => false
  match o with
  | .var _ sp => if isType then note .variableClass sp
  | _ => pure ()

def outOfFuel {α} : P α := do
  let s ← get
  throw (.fault <| limitErr "depth" s.limits.depth (← here))

/-- Enter one nesting level (a group, a parenthesised path or expression). -/
def enter : P Unit := do
  let s ← get
  if s.depth + 1 > s.limits.depth then throw (.fault <| limitErr "depth" s.limits.depth (← here))
  set { s with depth := s.depth + 1 }

def leave : P Unit := modify fun s => { s with depth := s.depth - 1 }

/-- A path modifier after a primary: recorded as `path-*`, `path-+` or `path-?`. -/
def pathMod : P Unit := do
  match ← peek with
  | some ⟨.sym "*", sp⟩ => let _ ← advance; note .pathStar sp
  | some ⟨.sym "+", sp⟩ => let _ ← advance; note .pathPlus sp
  | some ⟨.sym "?", sp⟩ => let _ ← advance; note .pathOpt sp
  | _ => pure ()

mutual
def pathAlt : Nat → P Path
  | 0 => outOfFuel
  | n + 1 => do
    let a ← pathSeq n
    pathAltRest n a
def pathAltRest : Nat → Path → P Path
  | 0, _ => outOfFuel
  | n + 1, a => do
    if ← eatSym "|" then pathAltRest n (.alt a (← pathSeq n)) else return a
def pathSeq : Nat → P Path
  | 0 => outOfFuel
  | n + 1 => do
    let a ← pathElt n
    pathSeqRest n a
def pathSeqRest : Nat → Path → P Path
  | 0, _ => outOfFuel
  | n + 1, a => do
    if ← eatSym "/" then pathSeqRest n (.seq a (← pathElt n)) else return a
def pathElt : Nat → P Path
  | 0 => outOfFuel
  | n + 1 => do
    if ← eatSym "^" then return .inv (← pathElt n)
    let p ← pathPrimary n
    pathMod
    return p
def pathPrimary : Nat → P Path
  | 0 => outOfFuel
  | n + 1 => do
    match ← peek with
    | some ⟨.sym "(", _⟩ =>
      let _ ← advance
      enter
      let p ← pathAlt n
      let _ ← expectSym ")"
      leave
      return p
    | some ⟨.sym "!", sp⟩ => stop .pathNeg sp
    | some ⟨.word w, sp⟩ =>
      if w == "a" then let _ ← advance; return .iri rdfType sp else unexpected "a path"
    | _ => let (i, sp) ← iriP; return .iri i sp
end

/-- A verb: a variable, `a`, or a path. -/
def verb (fuel : Nat) : P Verb := do
  match ← peek with
  | some ⟨.var v, sp⟩ => let _ ← advance; return .var v sp
  | some ⟨.word "a", sp⟩ =>
    let _ ← advance
    if (← atSym "/") || (← atSym "|") || (← atSym "*") || (← atSym "+") || (← atSym "?") then
      -- `a` inside a longer path: continue the path from rdf:type
      pathMod
      let p ← pathSeqRest fuel (.iri rdfType sp)
      return .path (← pathAltRest fuel p)
    else return .a sp
  | _ =>
    match ← pathAlt fuel with
    | .iri i sp => return if i == rdfType then .a sp else .path (.iri i sp)
    | p => return .path p

/-- `ObjList`: objects separated by `,`, each a triple with subject `s` and verb `v`. -/
def objList (s : Node) (v : Verb) : Nat → P (List Elt)
  | 0 => outOfFuel
  | n + 1 => do
    let o ← object
    checkClass v o
    if ← eatSym "," then return .triple s v o :: (← objList s v n) else return [.triple s v o]

/-- `PropList`: verb-object lists separated by `;` (a trailing `;` is allowed). -/
def propList (s : Node) : Nat → P (List Elt)
  | 0 => outOfFuel
  | n + 1 => do
    let v ← verb n
    let ts ← objList s v n
    if ← eatSym ";" then
      let t ← peekTok
      if isSym t ";" || isSym t "." || isSym t "}" || t.isNone || isKw t "FILTER" ||
         isKw t "OPTIONAL" || isKw t "MINUS" || isKw t "GRAPH" || isSym t "{" then
        let _ ← eatSym ";"
        return ts
      else return ts ++ (← propList s n)
    else return ts

def cmpOp? (t : Option Tok) : Option SrcCmp :=
  match t with
  | some (.sym "=") => some .eq | some (.sym "!=") => some .ne
  | some (.sym "<") => some .lt | some (.sym "<=") => some .le
  | some (.sym ">") => some .gt | some (.sym ">=") => some .ge
  | _ => none

/-- After an operand: arithmetic and `IN` are excluded constructs. -/
def afterOperand : P Unit := do
  match ← peek with
  | some ⟨.sym s, sp⟩ => if ["+", "-", "*", "/"].contains s then stop .arithmetic sp
  | some ⟨.num l, sp⟩ =>
    -- `?x -1` lexes as a signed number: in an expression it is arithmetic
    match l with
    | .integer t | .decimal t | .double t => if "-".isPrefixOf t || "+".isPrefixOf t then stop .arithmetic sp
    | _ => pure ()
  | some ⟨.word w, sp⟩ =>
    if upper w == "IN" then stop .in_ sp
    else if upper w == "NOT" && isKw (← peek2) "IN" then stop .in_ sp
  | _ => pure ()

/-- A function call or aggregate where an operand or constraint was expected. -/
def callConstruct? : P Unit := do
  match ← peek with
  | some ⟨.word w, sp⟩ =>
    if isSym (← peek2) "(" then
      let u := upper w
      if aggregates.contains u then stop .aggregate sp
      else if u != "BOUND" && u != "EXISTS" && u != "NOT" then stop .function sp
  | some ⟨.iri _, sp⟩ | some ⟨.pname _ _, sp⟩ =>
    if isSym (← peek2) "(" then stop .function sp
  | _ => pure ()

mutual
/-- The `OPTIONAL` parts directly in a group or its union branches. -/
def optSpans : List Elt → List Span
  | [] => []
  | .optional _ sp :: r => sp :: optSpans r
  | .union gs :: r => optSpansL gs ++ optSpans r
  | _ :: r => optSpans r
def optSpansL : List (List Elt) → List Span
  | [] => []
  | g :: gs => optSpans g ++ optSpansL gs
end

/-- `Term op Term`; comparisons do not associate. -/
def comparison : P Expr := do
  callConstruct?
  let a ← object
  afterOperand
  match cmpOp? (← peekTok) with
  | none => unexpected "a comparison operator"
  | some op =>
    let _ ← advance
    callConstruct?
    let b ← object
    afterOperand
    let spA := match a with | .var _ s | .iri _ s | .lit _ s => s
    let spB := match b with | .var _ s | .iri _ s | .lit _ s => s
    if (cmpOp? (← peekTok)).isSome then unexpected "no second comparison (comparisons do not associate)"
    return .cmp op a b (join spA spB)

mutual
/-- `Group`: `{`, elements, `}`. -/
def group : Nat → P (List Elt)
  | 0 => outOfFuel
  | n + 1 => do
    let _ ← expectSym "{"
    if (← atKw "SELECT") then stop .subquery (← here)
    enter
    let es ← groupBody n
    let _ ← expectSym "}"
    leave
    return es

/-- The elements of a group up to its `}`. -/
def groupBody : Nat → P (List Elt)
  | 0 => outOfFuel
  | n + 1 => do
    match ← peek with
    | none => unexpected "'}'"
    | some ⟨.sym "}", _⟩ => return []
    | some ⟨.sym ".", _⟩ => let _ ← advance; groupBody n
    | some ⟨t, sp⟩ =>
      let es ← element n t sp
      return es ++ (← groupBody n)

/-- One element (or one subject's triples). -/
def element : Nat → Tok → Span → P (List Elt)
  | 0, _, _ => outOfFuel
  | n + 1, t, sp => do
    if isSym (some t) "{" then
      let g ← group n
      return [.union (g :: (← unionRest n))]
    match t with
    | .word w =>
      match upper w with
      | "OPTIONAL" => let _ ← advance; return [.optional (← group n) sp]
      | "MINUS" =>
        let _ ← advance
        let g ← group n
        for o in optSpans g do note .optionalInMinus o
        return [.minus g sp]
      | "GRAPH" =>
        let _ ← advance
        let g ← (match ← peek with
          | some ⟨.var v, vsp⟩ => do let _ ← advance; pure (Node.var v vsp)
          | _ => do let (i, isp) ← iriP; pure (Node.iri i isp))
        return [.graph g (← group n) sp]
      | "FILTER" => let _ ← advance; return [.filter (← constraint n)]
      | u =>
        match kwConstruct u with
        | some c => stop c sp
        | none => triples n
    | _ => triples n

/-- `( "UNION" Group )*` -/
def unionRest : Nat → P (List (List Elt))
  | 0 => outOfFuel
  | n + 1 => do
    if ← eatKw "UNION" then
      let g ← group n
      return g :: (← unionRest n)
    else return []

/-- One subject with its property list. -/
def triples : Nat → P (List Elt)
  | 0 => outOfFuel
  | n + 1 => do
    let s ← subject
    propList s n

/-- `FILTER`'s argument: `( Expr )`, `BOUND(?v)` or `[NOT] EXISTS Group`. -/
def constraint : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    callConstruct?
    if ← atSym "(" then
      let _ ← advance
      enter
      let e ← orE n
      let _ ← expectSym ")"
      leave
      return e
    else primary n

-- @tg: implements:: [[openspec:frontends#SPARQL operator precedence]]
def orE : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do orRest n (← andE n)
def orRest : Nat → Expr → P Expr
  | 0, _ => outOfFuel
  | n + 1, a => do if ← eatSym "||" then orRest n (.or a (← andE n)) else return a
def andE : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do andRest n (← notE n)
def andRest : Nat → Expr → P Expr
  | 0, _ => outOfFuel
  | n + 1, a => do if ← eatSym "&&" then andRest n (.and a (← notE n)) else return a
def notE : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    if ← eatSym "!" then
      enter
      let e ← notE n
      leave
      return .not e
    else primary n

/-- A primary: a parenthesised expression, `[NOT] EXISTS`, `BOUND`, or a comparison. -/
def primary : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    callConstruct?
    match ← peek with
    | some ⟨.sym "(", _⟩ =>
      let _ ← advance
      enter
      let e ← orE n
      let _ ← expectSym ")"
      leave
      return e
    | some ⟨.word w, sp⟩ =>
      match upper w with
      | "EXISTS" => let _ ← advance; return .exists false (← group n) sp
      | "NOT" =>
        let _ ← advance
        let _ ← expectKw "EXISTS"
        return .exists true (← group n) sp
      | "BOUND" =>
        let _ ← advance
        let _ ← expectSym "("
        match ← peek with
        | some ⟨.var v, _⟩ =>
          let _ ← advance
          let e ← expectSym ")"
          return .bound v (join sp e.span)
        | _ => unexpected "a variable"
      | _ => comparison
    | _ => comparison
end

/-- `PREFIX` and `BASE` lines. -/
def prologue : Nat → P Unit
  | 0 => outOfFuel
  | n + 1 => do
    if ← eatKw "PREFIX" then
      match ← peek with
      | some ⟨.pname p "", _⟩ =>
        let _ ← advance
        match ← peek with
        | some ⟨.iri r, _⟩ =>
          let _ ← advance
          let ns ← resolveRef r
          modify fun s => { s with pre := (p, ns) :: s.pre }
          prologue n
        | _ => unexpected "an IRIREF"
      | _ => unexpected "a prefix name"
    else if ← eatKw "BASE" then
      match ← peek with
      | some ⟨.iri r, _⟩ => let _ ← advance; modify (fun s => { s with base := r }); prologue n
      | _ => unexpected "an IRIREF"
    else return ()

/-- `Var+` of `SELECT`; a `(` is a select expression, an aggregate name too. -/
def projVars : Nat → P (List (String × Span))
  | 0 => outOfFuel
  | n + 1 => do
    match ← peek with
    | some ⟨.var v, sp⟩ => let _ ← advance; return (v, sp) :: (← projVars n)
    | some ⟨.sym "(", sp⟩ => stop .selectExpression sp
    | some ⟨.word w, sp⟩ => if aggregates.contains (upper w) then stop .aggregate sp else return []
    | _ => return []

/-- `FROM` and `FROM NAMED` clauses: recorded, then stepped over. -/
def dataset : Nat → P Unit
  | 0 => outOfFuel
  | n + 1 => do
    match ← peek with
    | some ⟨.word w, sp⟩ =>
      if upper w == "FROM" then
        let _ ← advance
        if ← eatKw "NAMED" then note .fromNamed sp else note .from_ sp
        let _ ← iriP
        dataset n
    | _ => pure ()

/-- `ORDER BY` keys. -/
def orderKeys : Nat → P (List OrderKey)
  | 0 => outOfFuel
  | n + 1 => do
    match ← peek with
    | some ⟨.var v, sp⟩ => let _ ← advance; return ⟨v, .asc, sp⟩ :: (← orderKeys n)
    | some ⟨.word w, sp⟩ =>
      let u := upper w
      if u == "ASC" || u == "DESC" then
        let _ ← advance
        let _ ← expectSym "("
        match ← peek with
        | some ⟨.var v, _⟩ =>
          let _ ← advance
          let e ← expectSym ")"
          return ⟨v, if u == "ASC" then .asc else .desc, join sp e.span⟩ :: (← orderKeys n)
        | _ => stop .orderExpression (← here)
      else if isSym (← peek2) "(" then stop .orderExpression sp
      else return []
    | some ⟨.sym "(", sp⟩ => stop .orderExpression sp
    | _ => return []

def integerP : P Nat := do
  match ← peek with
  | some ⟨.num (.integer t), _⟩ =>
    if t.all Char.isDigit && !t.isEmpty then let _ ← advance; return t.toNat!
    else unexpected "an unsigned integer"
  | _ => unexpected "an integer"

/-- `LIMIT` and `OFFSET`, in either order. -/
def slice : P (Option Nat × Option Nat) := do
  if ← eatKw "LIMIT" then
    let l ← integerP
    let o ← if ← eatKw "OFFSET" then some <$> integerP else pure none
    return (some l, o)
  else if ← eatKw "OFFSET" then
    let o ← integerP
    let l ← if ← eatKw "LIMIT" then some <$> integerP else pure none
    return (l, some o)
  else return (none, none)

/-- `Query ::= Prologue ( Select | Ask )`, then the end of input. -/
def queryP (fuel : Nat) : P Query := do
  prologue fuel
  let t ← peek
  let form ← (match t with
    | some ⟨.word w, sp⟩ =>
      match upper w with
      | "SELECT" => do
        let _ ← advance
        let d ← (do if ← eatKw "DISTINCT" then pure true else eatKw "REDUCED")
        if ← eatSym "*" then pure (Form.select d none)
        else
          let vs ← projVars fuel
          if vs.isEmpty then unexpected "a variable or '*'" else pure (Form.select d (some vs))
      | "ASK" => do let _ ← advance; pure Form.ask
      | u =>
        match kwConstruct u with
        | some c => stop c sp
        | none => unexpected "SELECT or ASK"
    | _ => unexpected "SELECT or ASK")
  dataset fuel
  let _ ← eatKw "WHERE"
  let w ← group fuel
  let mut order := []
  match ← peek with
  | some ⟨.word g, sp⟩ =>
    if upper g == "GROUP" && isKw (← peek2) "BY" then stop .groupBy sp
    if upper g == "HAVING" then stop .having sp
  | _ => pure ()
  if form != .ask then
    if ← atKw "ORDER" then
      let _ ← advance
      let _ ← expectKw "BY"
      order ← orderKeys fuel
      if order.isEmpty then unexpected "a sort key"
  let (limit, offset) ← if form != .ask then slice else pure (none, none)
  match ← peek with
  | none => pure ()
  | some ⟨.word v, sp⟩ => if upper v == "VALUES" then stop .values sp else unexpected "end of query"
  | some _ => unexpected "end of query"
  return { form, where_ := w, order, limit, offset }

/-- The result of phases 1 and 2 of the parser: the query (absent when the
parser stopped at an excluded construct) and the construct faults in source order. -/
structure Parsed where
  query : Option Query
  constructs : List FrontendError

/-- The span of the whole source. -/
def srcSpan (src : String) : Span :=
  let cs := withPos src.toList ⟨1, 1⟩
  ⟨⟨1, 1⟩, endPos ⟨1, 1⟩ cs⟩

-- @tg: implements:: [[openspec:frontends#SPARQL subset]]
/-- Parse a source text: `.error` is a phase-1 fault (syntax, or the source-size
or depth limit); otherwise the query and the construct faults. -/
def parse (src : String) (lim : Limits := {}) : Except FrontendError Parsed := do
  if src.utf8ByteSize > lim.sourceBytes then
    throw (limitErr "source-size" lim.sourceBytes ⟨⟨1, 1⟩, ⟨1, 1⟩⟩)
  let toks ← lex src
  let sp := srcSpan src
  let st : PS := { toks, eof := ⟨sp.stop, sp.stop⟩, limits := lim }
  match (queryP (8 * toks.length + 8)).run st with
  | .ok (q, s) => return ⟨some q, s.cf.toList⟩
  | .error (.stopped cf) => return ⟨none, cf⟩
  | .error (.fault e) => throw e

end Metastrudel.Frontend.Sparql
