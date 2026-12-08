import Metastrudel.Frontend.Sparql.Parse

/-!
# The SPARQL subset: printer

Prints a query of the subset as SPARQL text that `parse` reads back to the same
AST up to spans: IRIs in full (`ms:` names as `ms:N`), paths and filters with
the parentheses design D3's precedence needs, and `[]` as a labelled blank node.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend

def quoteStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\r' then "\\r" else if c == '\t' then "\\t" else String.singleton c) ++ "\""

def iriText (s : String) : String :=
  let cs := s.toList
  let ns := namePrefix.toList
  let loc := cs.drop ns.length
  if ns.isPrefixOf cs && !loc.isEmpty && loc.all isWordChar then "ms:" ++ String.ofList loc
  else "<" ++ s ++ ">"

def litText : LitForm → String
  | .integer t | .decimal t | .double t => t
  | .string s => quoteStr s
  | .langString s t => quoteStr s ++ "@" ++ t
  | .typed l d => quoteStr l ++ "^^" ++ iriText d
  | .bool b => if b then "true" else "false"
  | .call f a => f ++ "(" ++ quoteStr a ++ ")"
  | .null => "null"

def varText (v : String) : String :=
  if isBlank v then
    "_:" ++ String.ofList ((v.toList.drop 2).map fun c => if isWordChar c then c else '_')
  else "?" ++ v

def nodeText : Node → String
  | .var v _ => varText v
  | .iri s _ => iriText s
  | .lit l _ => litText l

/-- A path; `p` is the precedence of the context (0 alternative, 1 sequence, 2 element). -/
def pathText : Nat → Path → String
  | _, .iri s _ => iriText s
  | _, .inv q => "^" ++ pathText 2 q
  | p, .seq a b => let t := pathText 1 a ++ "/" ++ pathText 2 b; if p > 1 then "(" ++ t ++ ")" else t
  | p, .alt a b => let t := pathText 0 a ++ "|" ++ pathText 1 b; if p > 0 then "(" ++ t ++ ")" else t

def verbText : Verb → String
  | .var v _ => varText v
  | .a _ => "a"
  | .path q => pathText 0 q

def cmpText : SrcCmp → String
  | .eq => "=" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

mutual
/-- An expression; `p` is the context precedence (0 `||`, 1 `&&`, 2 `!`). -/
def exprText : Nat → Expr → String
  | p, .or a b => let t := exprText 0 a ++ " || " ++ exprText 1 b; if p > 0 then "(" ++ t ++ ")" else t
  | p, .and a b => let t := exprText 1 a ++ " && " ++ exprText 2 b; if p > 1 then "(" ++ t ++ ")" else t
  | _, .not e => "!" ++ exprText 2 e
  | _, .cmp op a b _ => "(" ++ nodeText a ++ " " ++ cmpText op ++ " " ++ nodeText b ++ ")"
  | _, .bound v _ => "BOUND(" ++ varText v ++ ")"
  | _, .exists neg g _ => (if neg then "NOT EXISTS " else "EXISTS ") ++ groupText g

def eltText : Elt → String
  | .triple s v o => nodeText s ++ " " ++ verbText v ++ " " ++ nodeText o ++ " ."
  | .union gs => " UNION ".intercalate (groupsText gs)
  | .optional g _ => "OPTIONAL " ++ groupText g
  | .minus g _ => "MINUS " ++ groupText g
  | .graph n g _ => "GRAPH " ++ nodeText n ++ " " ++ groupText g
  | .filter e => "FILTER (" ++ exprText 0 e ++ ")"

def eltsText : List Elt → List String
  | [] => []
  | e :: es => eltText e :: eltsText es

def groupsText : List (List Elt) → List String
  | [] => []
  | g :: gs => groupText g :: groupsText gs

def groupText (g : List Elt) : String := "{ " ++ " ".intercalate (eltsText g) ++ " }"
end

def orderText (k : OrderKey) : String :=
  match k.dir with
  | .asc => "ASC(" ++ varText k.var ++ ")"
  | .desc => "DESC(" ++ varText k.var ++ ")"

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The text of a query. -/
def print (q : Query) : String :=
  let head := match q.form with
    | .ask => "ASK"
    | .select d none => "SELECT " ++ (if d then "DISTINCT " else "") ++ "*"
    | .select d (some vs) => "SELECT " ++ (if d then "DISTINCT " else "") ++
        " ".intercalate (vs.map (varText ·.1))
  let ord := if q.order.isEmpty then "" else " ORDER BY " ++ " ".intercalate (q.order.map orderText)
  let lim := match q.limit with | some n => s!" LIMIT {n}" | none => ""
  let off := match q.offset with | some n => s!" OFFSET {n}" | none => ""
  head ++ " WHERE " ++ groupText q.where_ ++ ord ++ lim ++ off

end Metastrudel.Frontend.Sparql
