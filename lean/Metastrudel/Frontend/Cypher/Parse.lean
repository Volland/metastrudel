import Metastrudel.Frontend.Cypher.Lex

/-!
# The Cypher subset: parser

A recursive-descent parser for the grammar of the spec requirement Cypher
subset (design D3). It is total: every recursive function takes a fuel that
starts at a fixed multiple of the number of tokens and shrinks on every call,
and running out is the `depth` limit.

* The parser stops at the first syntax fault (phase 1).
* A construct of the full language that the subset excludes is recorded as an
  `unsupported` or `read-only` fault with its construct name (phase 2). The
  parser stops at it, so the result is that construct fault, never `syntax`.
* A parenthesis in a `WHERE` expression is tried first as a path predicate
  (it must contain a relationship), and otherwise as a grouped expression.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend

structure PS where
  toks : List PTok
  /-- Construct faults recorded so far, in source order. -/
  cf : Array FrontendError := #[]
  /-- Nesting of parenthesised expressions and `NOT`s. -/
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
  { lang := .cypher, kind := .syntax, span := sp, message := msg }

def conErr (c : Construct) (sp : Span) : FrontendError :=
  { lang := .cypher, construct := some c, span := sp, message := c.name,
    kind := if (constructTable .cypher .readOnly).contains c then .readOnly else .unsupported }

def limitErr (name : String) (n : Nat) (sp : Span) : FrontendError :=
  { lang := .cypher, kind := .limit, limit := some (name, n), span := sp,
    message := s!"limit {name} ({n})" }

def peekN (k : Nat) : P (Option PTok) := do return ((← get).toks.drop k).head?

def peek : P (Option PTok) := peekN 0

def peekTok : P (Option Tok) := do return (← peek).map (·.tok)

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

/-- Stop at an excluded construct. -/
def stop {α} (c : Construct) (sp : Span) : P α := do
  throw (.stopped ((← get).cf.toList ++ [conErr c sp]))

def upper (w : String) : String := w.map Char.toUpper

/-- Is this token the unquoted keyword `k` (compared case-insensitively)? -/
def isKwTok (t : Option Tok) (k : String) : Bool :=
  match t with
  | some (.word w false) => upper w == k
  | _ => false

def isSymTok (t : Option Tok) (s : String) : Bool := t == some (.sym s)

def atKw (k : String) : P Bool := do return isKwTok (← peekTok) k
def atSym (s : String) : P Bool := do return isSymTok (← peekTok) s

def expectSym (s : String) : P PTok := do
  if ← atSym s then advance else unexpected s!"'{s}'"

def expectKw (k : String) : P PTok := do
  if ← atKw k then advance else unexpected k

def eatSym (s : String) : P Bool := do
  if ← atSym s then let _ ← advance; return true else return false

def eatKw (k : String) : P Bool := do
  if ← atKw k then let _ ← advance; return true else return false

def join (a b : Span) : Span := ⟨a.start, b.stop⟩

def outOfFuel {α} : P α := do
  let s ← get
  throw (.fault <| limitErr "depth" s.limits.depth (← here))

/-- Run `act` one nesting level deeper; going past the depth limit is the `depth` limit. -/
def nest {α} (act : P α) : P α := do
  let s ← get
  if s.depth + 1 > s.limits.depth then
    throw (.fault <| limitErr "depth" s.limits.depth (← here))
  set { s with depth := s.depth + 1 }
  let r ← act
  modify fun t => { t with depth := s.depth }
  return r

-- @tg: implements:: [[openspec:frontends#Front-ends are read-only]]
/-- Keywords that start an excluded clause. -/
def clauseConstruct : String → Option Construct
  | "WITH" => some .with_ | "UNWIND" => some .unwind | "CALL" => some .call
  | "USE" => some .use | "EXPLAIN" => some .explain | "PROFILE" => some .profile
  | "CREATE" => some .create | "MERGE" => some .merge | "SET" => some .set
  | "DELETE" => some .delete_ | "DETACH" => some .detach | "REMOVE" => some .remove
  | "FOREACH" => some .foreach
  | _ => none

-- @tg: implements:: [[openspec:frontends#Aggregation is rejected]]
/-- Function names that are their own construct. -/
def aggregateConstruct : String → Option Construct
  | "COUNT" => some .count | "COLLECT" => some .collect | "SUM" => some .sum
  | "AVG" => some .avg | "MIN" => some .min | "MAX" => some .max
  | "SHORTESTPATH" => some .shortestPath | "ALLSHORTESTPATHS" => some .shortestPath
  | _ => none

/-- A name: a variable, label, relationship type or property key. -/
def identP : P Ident := do
  match ← peek with
  | some ⟨.word w _, sp⟩ => let _ ← advance; return ⟨w, sp⟩
  | _ => unexpected "a name"

/-- A literal, if one starts here: a string, a number, `true`, `false`, `null`, or
`datetime("…")` / `duration("…")` with one string literal. -/
def literal? : P (Option (LitForm × Span)) := do
  match ← peek with
  | some ⟨.str s, sp⟩ => let _ ← advance; return some (.string s, sp)
  | some ⟨.num l, sp⟩ => let _ ← advance; return some (l, sp)
  | some ⟨.word w false, sp⟩ =>
    let u := upper w
    if u == "TRUE" then let _ ← advance; return some (.bool true, sp)
    else if u == "FALSE" then let _ ← advance; return some (.bool false, sp)
    else if u == "NULL" then let _ ← advance; return some (.null, sp)
    else if (u == "DATETIME" || u == "DURATION") && isSymTok ((← peekN 1).map (·.tok)) "(" then
      let t2 : Option Tok := (← peekN 2).map (fun t => t.tok)
      let t3 : Option Tok := (← peekN 3).map (fun t => t.tok)
      match t2, t3 with
      | some (Tok.str a), some (Tok.sym ")") =>
        let _ ← advance; let _ ← advance; let _ ← advance
        let close ← advance
        return some (.call (w.map Char.toLower) a, join sp close.span)
      | _, _ => stop .function sp
    else return none
  | _ => return none

/-- An expression-position token that starts an excluded construct, as its construct. -/
def operandConstruct (sp : Span) : P Unit := do
  match ← peek with
  | some ⟨.sym "-", s⟩ => stop .unaryMinus s
  | some ⟨.sym "+", s⟩ => stop .unaryMinus s
  | some ⟨.sym "$", s⟩ => stop .parameter s
  | some ⟨.sym "[", s⟩ => stop .list s
  | some ⟨.sym "{", s⟩ => stop .mapExpression s
  | some ⟨.word w false, s⟩ =>
    let u := upper w
    if u == "CASE" then stop .case_ s
    else if isSymTok ((← peekN 1).map (·.tok)) "(" then
      match aggregateConstruct u with
      | some c => stop c s
      | none => stop .function s
    else if u == "EXISTS" && isSymTok ((← peekN 1).map (·.tok)) "{" then stop .existsSubquery s
    else pure ()
  | _ => let _ := sp; pure ()

/-- After an operand: an operator the subset excludes ends the parse there. -/
def afterOperand : P Unit := do
  match ← peek with
  | some ⟨.sym s, sp⟩ =>
    if s == "+" || s == "*" || s == "/" || s == "%" || s == "^" || s == "-" then stop .arithmetic sp
    else if s == "=~" then stop .regex sp
    else pure ()
  | some ⟨.num (.integer t), sp⟩ => if t.startsWith "-" then stop .arithmetic sp else pure ()
  | some ⟨.num (.decimal t), sp⟩ => if t.startsWith "-" then stop .arithmetic sp else pure ()
  | some ⟨.num (.double t), sp⟩ => if t.startsWith "-" then stop .arithmetic sp else pure ()
  | some ⟨.word w false, sp⟩ =>
    let u := upper w
    if u == "IN" then stop .in_ sp
    else if u == "XOR" then stop .xor sp
    else if u == "STARTS" || u == "ENDS" || u == "CONTAINS" then stop .stringPredicate sp
    else pure ()
  | _ => pure ()

/-- An operand: a variable, `v.k`, or a literal. -/
def operandP : P Operand := do
  match ← literal? with
  | some (l, sp) => do afterOperand; return .lit l sp
  | none =>
    operandConstruct (← here)
    match ← peek with
    | some ⟨.word _ _, _⟩ =>
      let v ← identP
      if ← eatSym "." then
        let k ← identP
        if ← atSym "." then stop .mapExpression (← here)
        afterOperand
        return .prop v k
      else
        if ← atSym ":" then stop .labelExpression (← here)
        afterOperand
        return .var v
    | _ => unexpected "a variable, a property or a literal"

/-- A property map `{k: literal, …}`, after its `{` has been taken. -/
def propsP : P (List PropEntry) := do
  let mut out : List PropEntry := []
  repeat
    let k ← identP
    let _ ← expectSym ":"
    match ← literal? with
    | some (l, sp) => out := out ++ [⟨k, l, join k.span sp⟩]
    | none =>
      operandConstruct (← here)
      match ← peek with
      | some ⟨.word _ _, _⟩ =>
        -- a variable or property access as a value is an expression the grammar excludes
        stop .mapExpression (← here)
      | _ => unexpected "a literal"
    if ← eatSym "," then continue else break
  let _ ← expectSym "}"
  return out

/-- A node pattern `( var? :Label* props? )`. -/
def nodeP : P NodePat := do
  let open_ ← expectSym "("
  let mut var : Option Ident := none
  match ← peek with
  | some ⟨.word _ _, _⟩ => var := some (← identP)
  | _ => pure ()
  let mut labels : List Ident := []
  while ← atSym ":" do
    let _ ← advance
    labels := labels ++ [← identP]
    match ← peek with
    | some ⟨.sym "|", sp⟩ => stop .labelExpression sp
    | some ⟨.sym "&", sp⟩ => stop .labelExpression sp
    | _ => pure ()
  let mut props : List PropEntry := []
  if ← atSym "{" then
    let _ ← advance
    props ← propsP
  let close ← expectSym ")"
  return { var, labels, props, span := join open_.span close.span }

/-- The inside of `[ … ]` of a relationship. -/
def relInnerP : P (Option Ident × List Ident × List PropEntry) := do
  let mut var : Option Ident := none
  match ← peek with
  | some ⟨.word _ _, _⟩ => var := some (← identP)
  | _ => pure ()
  let mut types : List Ident := []
  if ← eatSym ":" then
    types := [← identP]
    while ← atSym "|" do
      let _ ← advance
      let _ ← eatSym ":"
      types := types ++ [← identP]
  if ← atSym "*" then
    let star ← advance
    -- the span of `*1..3`: the star and the length tokens that follow
    let mut last := star.span
    repeat
      match ← peek with
      | some ⟨.num _, sp⟩ => let _ ← advance; last := sp
      | some ⟨.sym "..", sp⟩ => let _ ← advance; last := sp
      | _ => break
    stop .variableLength (join star.span last)
  let mut props : List PropEntry := []
  if ← atSym "{" then
    let _ ← advance
    props ← propsP
  return (var, types, props)

/-- A relationship pattern, if one starts here. -/
def relP? : P (Option RelPat) := do
  match ← peek with
  | some ⟨.sym "<", sp⟩ =>
    let _ ← advance
    let _ ← expectSym "-"
    if ← eatSym "[" then
      let (var, types, props) ← relInnerP
      let _ ← expectSym "]"
      let close ← expectSym "-"
      if ← atSym ">" then unexpected "a relationship with one direction"
      return some { var, types, props, dir := .inc, span := join sp close.span }
    else
      let close ← expectSym "-"
      if ← atSym ">" then unexpected "a relationship with one direction"
      return some { dir := .inc, span := join sp close.span }
  | some ⟨.sym "-", sp⟩ =>
    let _ ← advance
    if ← eatSym "[" then
      let (var, types, props) ← relInnerP
      let _ ← expectSym "]"
      let close ← expectSym "-"
      if ← atSym ">" then
        let gt ← advance
        return some { var, types, props, dir := .out, span := join sp gt.span }
      else return some { var, types, props, dir := .either, span := join sp close.span }
    else
      let close ← expectSym "-"
      if ← atSym ">" then
        let gt ← advance
        return some { dir := .out, span := join sp gt.span }
      else return some { dir := .either, span := join sp close.span }
  | _ => return none

/-- A path pattern. -/
def pathP : P PathPat := do
  -- a named path or a shortest-path call
  match ← peek with
  | some ⟨.word w false, sp⟩ =>
    let u := upper w
    if (u == "SHORTESTPATH" || u == "ALLSHORTESTPATHS") && isSymTok ((← peekN 1).map (·.tok)) "(" then
      stop .shortestPath sp
    if isSymTok ((← peekN 1).map (·.tok)) "=" then stop .namedPath sp
  | some ⟨.word _ true, sp⟩ =>
    if isSymTok ((← peekN 1).map (·.tok)) "=" then stop .namedPath sp
  | _ => pure ()
  let head ← nodeP
  let mut steps : List (RelPat × NodePat) := []
  repeat
    match ← relP? with
    | some r =>
      let n ← nodeP
      steps := steps ++ [(r, n)]
    | none => break
  return { head, steps }

/-- Is the next token a comparison operator? -/
def cmpOp? : P (Option SrcCmp) := do
  match ← peekTok with
  | some (.sym "=") => let _ ← advance; return some .eq
  | some (.sym "<>") => let _ ← advance; return some .ne
  | some (.sym "<") => let _ ← advance; return some .lt
  | some (.sym "<=") => let _ ← advance; return some .le
  | some (.sym ">") => let _ ← advance; return some .gt
  | some (.sym ">=") => let _ ← advance; return some .ge
  | _ => return none

mutual
-- @tg: implements:: [[openspec:frontends#Cypher operator precedence]]
/-- `OR`, loosest. -/
def orP : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    let mut e ← andP n
    while ← atKw "OR" do
      let _ ← advance
      e := .or e (← andP n)
    return e

def andP : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    let mut e ← notP n
    while ← atKw "AND" do
      let _ ← advance
      e := .and e (← notP n)
    return e

def notP : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    if ← atKw "NOT" then
      let _ ← advance
      return .not (← nest (notP n))
    else atomP n

/-- A parenthesis, a literal truth value, a comparison, `IS [NOT] NULL` or a path predicate. -/
def atomP : Nat → P Expr
  | 0 => outOfFuel
  | n + 1 => do
    match ← peekTok with
    | some (.sym "(") =>
      -- first as a path predicate: it must hold a relationship
      let saved ← get
      let tried ← tryCatch (do let p ← pathP; pure (some p)) (fun e =>
        match e with
        | .stopped cf => throw (.stopped cf)
        | .fault _ => pure none)
      match tried with
      | some p =>
        if p.steps.isEmpty then
          set saved
          groupP n
        else return .path p
      | none =>
        set saved
        groupP n
    | some (.word w false) =>
      let u := upper w
      if (u == "TRUE" || u == "FALSE") && !isSymTok ((← peekN 1).map (·.tok)) "." then
        let t ← advance
        return .bool (u == "TRUE") t.span
      else comparisonP
    | _ => comparisonP

def groupP (n : Nat) : P Expr := do
  let _ ← expectSym "("
  let e ← nest (orP n)
  let _ ← expectSym ")"
  return e

def comparisonP : P Expr := do
  let a ← operandP
  let sp ← here
  match ← cmpOp? with
  | some op =>
    let b ← operandP
    return .cmp op a b sp
  | none =>
    if ← atKw "IS" then
      let _ ← advance
      let neg ← eatKw "NOT"
      let nul ← expectKw "NULL"
      return .isNull neg a (join sp nul.span)
    else unexpected "a comparison operator or IS [NOT] NULL"
end

/-- A returned item or sort key operand: a variable or `v.k`. -/
def returnOperandP : P Operand := do
  operandConstruct (← here)
  match ← literal? with
  | some (_, sp) => stop .returnExpression sp
  | none =>
    match ← peek with
    | some ⟨.word _ _, _⟩ =>
      let v ← identP
      if ← eatSym "." then
        let k ← identP
        let _ ← afterReturnOperand
        return .prop v k
      else
        let _ ← afterReturnOperand
        return .var v
    | _ => unexpected "a variable or a property"
where
  afterReturnOperand : P Unit := do
    match ← peek with
    | some ⟨.sym s, sp⟩ =>
      if s == "+" || s == "*" || s == "/" || s == "%" || s == "^" || s == "-" then stop .arithmetic sp
      else pure ()
    | some ⟨.num _, sp⟩ => stop .arithmetic sp
    | _ => pure ()

/-- An `INTEGER` for `SKIP` or `LIMIT`. -/
def natP : P (Nat × Span) := do
  match ← peek with
  | some ⟨.num (.integer t), sp⟩ =>
    match t.toNat? with
    | some k => let _ ← advance; return (k, sp)
    | none => unexpected "a non-negative integer"
  | some ⟨.sym "$", sp⟩ => stop .parameter sp
  | _ => unexpected "an integer"

/-- `MATCH` / `OPTIONAL MATCH` with its patterns and `WHERE`. -/
def matchP (fuel : Nat) : P MatchClause := do
  let start ← here
  let optional ← eatKw "OPTIONAL"
  let _ ← expectKw "MATCH"
  let mut pats : List PathPat := [← pathP]
  while ← atSym "," do
    let _ ← advance
    pats := pats ++ [← pathP]
  let mut cond : Option Expr := none
  if ← atKw "WHERE" then
    let _ ← advance
    cond := some (← orP fuel)
  return { optional, pats, cond, span := start }

/-- `RETURN … ORDER BY … SKIP … LIMIT …`. -/
def returnP : P Single := do
  let ret ← expectKw "RETURN"
  let distinct ← eatKw "DISTINCT"
  let mut star := false
  let mut items : List Item := []
  if ← eatSym "*" then star := true
  else
    repeat
      let e ← returnOperandP
      let alias ← if ← eatKw "AS" then do pure (some (← identP)) else pure none
      items := items ++ [({ e := e, alias := alias } : Item)]
      if ← eatSym "," then continue else break
  let mut order : List SortKey := []
  if ← atKw "ORDER" then
    let _ ← advance
    let _ ← expectKw "BY"
    repeat
      let sp ← here
      let e ← returnOperandP
      let dir ← if ← eatKw "DESC" then pure Dir.desc
        else if ← eatKw "DESCENDING" then pure Dir.desc
        else if ← eatKw "ASC" then pure Dir.asc
        else if ← eatKw "ASCENDING" then pure Dir.asc
        else pure Dir.asc
      order := order ++ [{ e, dir, span := sp }]
      if ← eatSym "," then continue else break
  let mut skip : Option (Nat × Span) := none
  let mut limit : Option (Nat × Span) := none
  if ← eatKw "SKIP" then skip := some (← natP)
  if ← eatKw "LIMIT" then limit := some (← natP)
  return { clauses := [], distinct, star, items, order, skip, limit, span := ret.span }

/-- A single query: its `MATCH` clauses, then `RETURN`. -/
def singleP (fuel : Nat) : P Single := do
  let mut ms : List MatchClause := []
  repeat
    match ← peek with
    | some ⟨.word w false, sp⟩ =>
      let u := upper w
      if u == "MATCH" || (u == "OPTIONAL" && isKwTok ((← peekN 1).map (·.tok)) "MATCH") then
        ms := ms ++ [← matchP fuel]
      else if u == "LOAD" && isKwTok ((← peekN 1).map (·.tok)) "CSV" then stop .loadCsv sp
      else
        match clauseConstruct u with
        | some c => stop c sp
        | none => break
    | _ => break
  if ms.isEmpty then unexpected "MATCH"
  let r ← returnP
  return { r with clauses := ms }

/-- The column name of a returned item: its alias, or the text of its operand. -/
def itemName (i : Item) : String :=
  match i.alias with
  | some a => a.name
  | none =>
    match i.e with
    | .var v => v.name
    | .prop v k => v.name ++ "." ++ k.name
    | .lit .. => ""

/-- A `UNION` joins parts that return the same columns; per-part `ORDER BY`, `SKIP`, `LIMIT`
and `RETURN *` are not read (the answer of a union is one set). -/
def unionOk (first : Single) (rest : List (Bool × Single)) : P Unit := do
  unless rest.isEmpty do
    let names := first.items.map itemName
    for p in first :: rest.map (·.2) do
      if p.star then throw (.fault <| synErr p.span "RETURN * is not allowed in a UNION part")
      if !p.order.isEmpty || p.skip.isSome || p.limit.isSome then
        throw (.fault <| synErr p.span "ORDER BY, SKIP and LIMIT are not allowed in a UNION part")
      if p.items.map itemName != names then
        throw (.fault <| synErr p.span "the parts of a UNION must return the same columns")

/-- The whole query: `EXPLAIN` and `PROFILE` first, then the parts joined by `UNION`. -/
def queryP (fuel : Nat) : P Query := do
  match ← peek with
  | some ⟨.word w false, sp⟩ =>
    if upper w == "EXPLAIN" then stop .explain sp
    if upper w == "PROFILE" then stop .profile sp
  | _ => pure ()
  let first ← singleP fuel
  let mut rest : List (Bool × Single) := []
  while ← atKw "UNION" do
    let _ ← advance
    let all ← eatKw "ALL"
    rest := rest ++ [(all, ← singleP fuel)]
  let _ ← eatSym ";"
  match ← peek with
  | none => pure ()
  | some _ => unexpected "end of query"
  unionOk first rest
  return { first, rest }

/-- The result of phases 1 and 2 of the parser: the query (absent when the
parser stopped at an excluded construct) and the construct faults in source order. -/
structure Parsed where
  query : Option Query
  constructs : List FrontendError

/-- The span of the whole source. -/
def srcSpan (src : String) : Span :=
  let cs := Sparql.withPos src.toList ⟨1, 1⟩
  ⟨⟨1, 1⟩, Sparql.endPos ⟨1, 1⟩ cs⟩

-- @tg: implements:: [[openspec:frontends#Cypher subset]]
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

end Metastrudel.Frontend.Cypher
