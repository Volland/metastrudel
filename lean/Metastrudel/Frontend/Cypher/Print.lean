import Metastrudel.Frontend.Cypher.Parse

/-!
# The Cypher subset: printer

Prints a query of the subset as Cypher text that `parse` reads back to the same
AST up to spans: names backtick-quoted when they are not plain identifiers or
are keywords, relationships in their shortest form, and `WHERE` expressions with
the parentheses design D3's precedence needs.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend

/-- Words a plain name must not equal, or the parser would read them as keywords. -/
def reserved : List String :=
  ["MATCH", "OPTIONAL", "WHERE", "RETURN", "DISTINCT", "ORDER", "BY", "SKIP", "LIMIT", "UNION",
   "ALL", "AS", "ASC", "DESC", "ASCENDING", "DESCENDING", "AND", "OR", "NOT", "XOR", "IS", "NULL",
   "TRUE", "FALSE", "IN", "STARTS", "ENDS", "CONTAINS", "WITH", "UNWIND", "CALL", "USE", "EXPLAIN",
   "PROFILE", "CREATE", "MERGE", "SET", "DELETE", "DETACH", "REMOVE", "FOREACH", "LOAD", "CSV",
   "CASE", "EXISTS", "DATETIME", "DURATION", "COUNT", "COLLECT", "SUM", "AVG", "MIN", "MAX",
   "SHORTESTPATH", "ALLSHORTESTPATHS"]

def plainName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdStart c && cs.all isIdChar && !reserved.contains (upper s)

def nameText (s : String) : String :=
  if plainName s then s
  else "`" ++ String.join (s.toList.map fun c => if c == '`' then "``" else String.singleton c) ++ "`"

def quoteStr (s : String) : String :=
  "'" ++ String.join (s.toList.map fun c =>
    if c == '\'' then "\\'" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\r' then "\\r" else if c == '\t' then "\\t" else String.singleton c) ++ "'"

def litText : LitForm → String
  | .integer t | .decimal t | .double t => t
  | .string s => quoteStr s
  | .langString s _ => quoteStr s
  | .typed l _ => quoteStr l
  | .bool b => if b then "true" else "false"
  | .call f a => f ++ "(" ++ quoteStr a ++ ")"
  | .null => "null"

def propsText (ps : List PropEntry) : String :=
  if ps.isEmpty then ""
  else "{" ++ ", ".intercalate (ps.map fun p => nameText p.key.name ++ ": " ++ litText p.value) ++ "}"

def nodeText (n : NodePat) : String :=
  "(" ++ (match n.var with | some v => nameText v.name | none => "") ++
    String.join (n.labels.map fun l => ":" ++ nameText l.name) ++
    (if n.props.isEmpty then "" else " " ++ propsText n.props) ++ ")"

def relInner (r : RelPat) : String :=
  (match r.var with | some v => nameText v.name | none => "") ++
    (if r.types.isEmpty then "" else ":" ++ "|".intercalate (r.types.map (nameText ·.name))) ++
    (if r.props.isEmpty then "" else " " ++ propsText r.props)

def relText (r : RelPat) : String :=
  let inner := relInner r
  let box := if inner.isEmpty then "" else "[" ++ inner ++ "]"
  match r.dir with
  | .out => if box.isEmpty then "-->" else "-" ++ box ++ "->"
  | .inc => if box.isEmpty then "<--" else "<-" ++ box ++ "-"
  | .either => if box.isEmpty then "--" else "-" ++ box ++ "-"

def pathText (p : PathPat) : String :=
  nodeText p.head ++ String.join (p.steps.map fun (r, n) => relText r ++ nodeText n)

def cmpText : SrcCmp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def operandText : Operand → String
  | .var v => nameText v.name
  | .prop v k => nameText v.name ++ "." ++ nameText k.name
  | .lit l _ => litText l

/-- An expression; `p` is the context precedence (0 `OR`, 1 `AND`, 2 `NOT`). -/
def exprText : Nat → Expr → String
  | p, .or a b => let t := exprText 0 a ++ " OR " ++ exprText 1 b; if p > 0 then "(" ++ t ++ ")" else t
  | p, .and a b => let t := exprText 1 a ++ " AND " ++ exprText 2 b; if p > 1 then "(" ++ t ++ ")" else t
  | _, .not e => "NOT " ++ exprText 2 e
  | _, .bool b _ => if b then "true" else "false"
  | _, .cmp op a b _ => operandText a ++ " " ++ cmpText op ++ " " ++ operandText b
  | _, .isNull neg a _ => operandText a ++ (if neg then " IS NOT NULL" else " IS NULL")
  | _, .path p => pathText p

def matchText (m : MatchClause) : String :=
  (if m.optional then "OPTIONAL " else "") ++ "MATCH " ++ ", ".intercalate (m.pats.map pathText) ++
    (match m.cond with | some e => " WHERE " ++ exprText 0 e | none => "")

def itemText (i : Item) : String :=
  operandText i.e ++ (match i.alias with | some a => " AS " ++ nameText a.name | none => "")

def sortText (k : SortKey) : String :=
  operandText k.e ++ (match k.dir with | .asc => "" | .desc => " DESC")

def singleText (s : Single) : String :=
  " ".intercalate (s.clauses.map matchText) ++ " RETURN " ++ (if s.distinct then "DISTINCT " else "") ++
    (if s.star then "*" else ", ".intercalate (s.items.map itemText)) ++
    (if s.order.isEmpty then "" else " ORDER BY " ++ ", ".intercalate (s.order.map sortText)) ++
    (match s.skip with | some (n, _) => s!" SKIP {n}" | none => "") ++
    (match s.limit with | some (n, _) => s!" LIMIT {n}" | none => "")

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The text of a query. -/
def print (q : Query) : String :=
  singleText q.first ++ String.join (q.rest.map fun (all, s) =>
    (if all then " UNION ALL " else " UNION ") ++ singleText s)

end Metastrudel.Frontend.Cypher
