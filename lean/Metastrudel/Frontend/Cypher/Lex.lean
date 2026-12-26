import Metastrudel.Frontend.Cypher.Ast
import Metastrudel.Frontend.Sparql.Lex

/-!
# The Cypher subset: lexer

The terminals of openCypher 9 that the subset uses (design D3): plain and
backtick-quoted identifiers, strings in single or double quotes with the
openCypher escapes, `INTEGER` (decimal digits, and the hex and octal forms the
literal phase rejects), `DECIMAL` and exponent numbers, whitespace and the
comments `//` and `/* */`. The lexer is total: it recurses on a fuel equal to
the number of characters left.

* A sign directly before a digit is part of the numeric literal (design D3).
* Keywords are case-insensitive words; the parser compares them upper-cased, so
  every keyword of the full language is recognised (`unsupported`, not `syntax`).
  A backtick-quoted identifier is never a keyword.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend
open Metastrudel.Frontend.Sparql (PChars withPos endPos spanOf spanP str number isDigitP strBody)

inductive Tok
  /-- A name; `quoted` for a backtick-quoted one, which is never a keyword. -/
  | word (w : String) (quoted : Bool)
  | str (s : String)
  | num (l : LitForm)
  | sym (s : String)
  deriving DecidableEq, Repr, Inhabited

structure PTok where
  tok : Tok
  span : Span
  deriving DecidableEq, Repr, Inhabited

def lexErr (p : Pos) (msg : String) : FrontendError :=
  { lang := .cypher, kind := .syntax, span := ⟨p, ⟨p.line, p.col + 1⟩⟩, message := msg }

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c.val ≥ 0xC0
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.val ≥ 0xB7

def twoSyms : List String := ["<>", "<=", ">=", "+=", "=~", ".."]
def oneSyms : List Char := ['(', ')', '[', ']', '{', '}', ',', ':', '.', '|', '*', '=', '<', '>',
  '+', '-', '/', '%', '^', '$', ';']

/-- A backtick-quoted identifier body after its opening backtick; `` `` `` is one backtick. -/
def quotedBody : Nat → PChars → List Char → Option (String × PChars)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, (c, _) :: cs, acc =>
    if c == '`' then
      match cs with
      | ('`', _) :: r => quotedBody n r ('`' :: acc)
      | _ => some (String.ofList acc.reverse, cs)
    else quotedBody n cs (c :: acc)

/-- Drop a block comment's body after `/*`; `none` when it is not closed. -/
def blockComment : Nat → PChars → Option PChars
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, (c, _) :: cs =>
    if c == '*' then
      match cs with
      | ('/', _) :: r => some r
      | _ => blockComment n cs
    else blockComment n cs

/-- The main loop; `fuel` is the number of characters left plus one. -/
def lexGo : Nat → PChars → Array PTok → Except FrontendError (Array PTok)
  | 0, (_, p) :: _, _ => .error (lexErr p "lexer fuel")
  | _, [], acc => .ok acc
  | n + 1, (c, p) :: cs, acc =>
    let emit (t : Tok) (used rest : PChars) : Except FrontendError (Array PTok) :=
      lexGo n rest (acc.push ⟨t, spanOf p ((c, p) :: used)⟩)
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then lexGo n cs acc
    else if c == '/' && (match cs with | ('/', _) :: _ => true | _ => false) then
      lexGo n (cs.dropWhile (·.1 != '\n')) acc
    else if c == '/' && (match cs with | ('*', _) :: _ => true | _ => false) then
      match blockComment (cs.length + 1) (cs.drop 1) with
      | some rest => lexGo n rest acc
      | none => .error (lexErr p "unterminated comment")
    else if c == '`' then
      match quotedBody (cs.length + 1) cs [] with
      | some (s, rest) =>
        if s.isEmpty then .error (lexErr p "empty identifier")
        else emit (.word s true) (cs.take (cs.length - rest.length)) rest
      | none => .error (lexErr p "unterminated identifier")
    else if c == '"' || c == '\'' then
      match strBody c false (cs.length + 1) cs [] with
      | some (s, rest) => emit (.str s) (cs.take (cs.length - rest.length)) rest
      | none => .error (lexErr p "unterminated string")
    else if c == '0' && (match cs with
        | (x, _) :: (h, _) :: _ => (x == 'x' || x == 'X') && (Sparql.hexVal h).isSome
        | _ => false) then
      let (hx, r) := spanP (fun d => (Sparql.hexVal d).isSome) (cs.drop 1)
      emit (.num (.integer ("0" ++ str (cs.take 1) ++ str hx))) (cs.take 1 ++ hx) r
    else if c.isDigit || (c == '.' && isDigitP cs) then
      let (l, used, rest) := number "" ((c, p) :: cs)
      lexGo n rest (acc.push ⟨.num l, spanOf p used⟩)
    else if c == '-' && isDigitP cs then
      let (l, used, rest) := number "-" cs
      emit (.num l) used rest
    else if isIdStart c then
      let (w, r) := spanP isIdChar ((c, p) :: cs)
      lexGo n r (acc.push ⟨.word (str w) false, spanOf p w⟩)
    else
      match cs with
      | (d, q) :: r =>
        if twoSyms.contains (String.ofList [c, d]) then emit (.sym (String.ofList [c, d])) [(d, q)] r
        else if oneSyms.contains c then emit (.sym (String.singleton c)) [] cs
        else .error (lexErr p s!"unexpected character '{c}'")
      | [] =>
        if oneSyms.contains c then emit (.sym (String.singleton c)) [] cs
        else .error (lexErr p s!"unexpected character '{c}'")

-- @tg: implements:: [[openspec:frontends#Cypher terminals]]
/-- The tokens of a source text, with spans. -/
def lex (src : String) : Except FrontendError (List PTok) :=
  let cs := withPos src.toList ⟨1, 1⟩
  (lexGo (cs.length + 1) cs #[]).map Array.toList

#guard (lex "MATCH (a:Person)-[:knows]->(b) WHERE b.age >= 18 RETURN a").toOption.map (·.map (·.tok)) ==
  some [.word "MATCH" false, .sym "(", .word "a" false, .sym ":", .word "Person" false, .sym ")",
        .sym "-", .sym "[", .sym ":", .word "knows" false, .sym "]", .sym "-", .sym ">",
        .sym "(", .word "b" false, .sym ")", .word "WHERE" false, .word "b" false, .sym ".",
        .word "age" false, .sym ">=", .num (.integer "18"), .word "RETURN" false, .word "a" false]
#guard (lex "a.x <> -1 // c\n /* d */ 'it\\'s' `my var`").toOption.map (·.map (·.tok)) ==
  some [.word "a" false, .sym ".", .word "x" false, .sym "<>", .num (.integer "-1"),
        .str "it's", .word "my var" true]
#guard (lex "[:k*1..3] 0x1F 1.5e3 .5").toOption.map (·.map (·.tok)) ==
  some [.sym "[", .sym ":", .word "k" false, .sym "*", .num (.integer "1"), .sym "..",
        .num (.integer "3"), .sym "]", .num (.integer "0x1F"), .num (.double "1.5e3"),
        .num (.decimal ".5")]
#guard (lex "'abc").toOption.isNone
#guard (lex "/* x").toOption.isNone

end Metastrudel.Frontend.Cypher
