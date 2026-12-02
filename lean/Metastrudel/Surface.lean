import Metastrudel.Present
import Elpi.Host

/-!
# The surface shell: parsing and printing through `Elpi.Host`

Design D4 of the query codec. The only module that calls lean-elpi's parser
and printer ([[openspec:query-codec#Parsing through Elpi.Host only]]); the codec
laws stop at `Elpi.Host.Ast` (the parser is not verified, so `parse ∘ print`
is tested, not proved).

* `parse` scans the text once for bracket nesting deeper than `maxDepth`
  (`too-large`) before the Host parser runs, so the parser never recurses past
  the worker's stack. Text that starts with `?-` is an ad-hoc goal
  (`adHocProgram`). Every construct the Host reports outside its view
  (declarations, `accumulate`, namespaces, CHR, macros, clause names and
  attributes, spills, `pi` over hypothetical clauses, Lean quotations) is
  `unsupported-construct` at its position; a syntax error is `parse-error`.
* `print` writes a program with the Host printer, and an ad-hoc goal as
  `?- G.` when re-reading that text gives the same program.
* `presentText` is `print ∘ present`, with the Host's builtin classification,
  so a library predicate that the parser would read as a builtin call is
  written with `q.call`.
-/
namespace Metastrudel.Query

/-- The deepest bracket nesting of a text, with where it first goes past
`limit`; string literals and `%` comments are skipped. -/
def bracketScan (text : String) (limit : Nat) : Option (Nat × Nat) :=
  go text.toList 0 1 0 false false false
where
  /-- `inStr`: inside a string literal; `esc`: the previous character was `\` there. -/
  go : List Char → Nat → Nat → Nat → Bool → Bool → Bool → Option (Nat × Nat)
    | [], _, _, _, _, _, _ => none
    | c :: cs, depth, line, col, inStr, esc, inComment =>
      let (line', col') := if c == '\n' then (line + 1, 0) else (line, col + 1)
      if inComment then go cs depth line' col' false false (c != '\n')
      else if inStr then
        if esc then go cs depth line' col' true false false
        else if c == '\\' then go cs depth line' col' true true false
        else go cs depth line' col' (c != '"') false false
      else if c == '"' then go cs depth line' col' true false false
      else if c == '%' then go cs depth line' col' false false true
      else if c == '(' || c == '[' || c == '{' then
        if depth + 1 > limit then some (line, col) else go cs (depth + 1) line' col' false false false
      else if c == ')' || c == ']' || c == '}' then go cs (depth - 1) line' col' false false false
      else go cs depth line' col' false false false

/-- A Host error as a codec error: `parse-error` at the first located diagnostic. -/
def hostError (e : Elpi.Host.Error) : CodecError :=
  match e with
  | .located (d :: _) => ⟨.parseError, .pos d.line d.col, d.msg⟩
  | _ => ⟨.parseError, .none, "the text does not parse"⟩

def unsupportedError (u : Elpi.Host.Ast.Unsupported) : CodecError :=
  ⟨.unsupportedConstruct, .pos u.pos.line u.pos.col, u.kind⟩

/-- Text that starts with `?-` (after blanks) is an ad-hoc goal. -/
def isGoalText (text : String) : Bool :=
  match text.toList.dropWhile Char.isWhitespace with
  | '?' :: '-' :: _ => true
  | _ => false

-- @tg: implements:: [[openspec:query-codec#Parsing through Elpi.Host only]]
-- @tg: implements:: [[openspec:query-codec#Unsupported constructs are rejected]]
-- @tg: implements:: [[openspec:query-codec#Ad-hoc goals]]
/-- The surface AST of a program or ad-hoc goal text. -/
def parse (text : String) : Except CodecError Elpi.Host.Ast.Program :=
  match bracketScan text maxDepth with
  | some (line, col) => .error ⟨.tooLarge, .pos line col, "bracket nesting deeper than maxDepth"⟩
  | none =>
    if isGoalText text then
      match Elpi.Host.parseGoalAst text with
      | .error e => .error (hostError e)
      | .ok (_, u :: _) => .error (unsupportedError u)
      | .ok (g, []) => .ok (adHocProgram g)
    else
      match Elpi.Host.parseAst [("<query>", text)] with
      | .error e => .error (hostError e)
      | .ok (_, u :: _) => .error (unsupportedError u)
      | .ok (p, []) => .ok p

/-- The body of a program that `print` writes as `?- G.`: its single clause
is the `adHocProgram` of its body. -/
def adHocBody? (p : Elpi.Host.Ast.Program) : Option Elpi.Host.Ast.Goal :=
  match p.clauses.toList with
  | [c] =>
    match (adHocProgram c.body).clauses.toList with
    | [w] => if c.pred == "q.answer" && c.name?.isNone && w.head == c.head then some c.body else none
    | _ => none
  | _ => none

/-- The text of a surface program: `?- G.` for an ad-hoc goal, else the Host printer's text. -/
def print (p : Elpi.Host.Ast.Program) : String :=
  match adHocBody? p with
  | some g => "?- " ++ g.print ++ "."
  | none => p.print

/-- A name the Host parser reads as a builtin call that `normalize` rejects
(`unsupported-builtin`). -/
def hostRejects (n : String) : Bool :=
  !builtinSpelled n &&
    match Elpi.Host.parseGoalAst ("?- " ++ n ++ ".") with
    | .ok (.builtin _ _, _) => true
    | _ => false

/-- The text of a canonical program: `present`, then `print`. -/
def presentText (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local)
    (hints : List (Option String)) (q : Program) : String :=
  print (present H N h ls hints q hostRejects)

/-- Parse then normalise: the canonical program, its locals and hints. -/
def parseNormalize (H : Bytes → Bytes) (N : NameTable) (h : Id) (text : String) :
    Except CodecError (Program × List Local × Hints) :=
  parse text >>= normalize H N h

end Metastrudel.Query
