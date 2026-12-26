import Metastrudel.Frontend.Sparql.Ast

/-!
# The SPARQL subset: lexer

The terminals of SPARQL 1.1 Query §19.8 that the subset uses, with whitespace
and `#` comments as in §19.2 (design D3). The lexer is total: it recurses on a
fuel equal to the number of characters left, and every step consumes at least
one character.

* `<` starts an `IRIREF` when the characters up to the next `>` are allowed in
  one; otherwise it is the comparison `<`, `<=` or the quoted-triple bracket `<<`.
* A sign directly before a digit is part of the numeric literal (design D3: a
  minus sign is part of a numeric literal only).
* Keywords are case-insensitive words; the parser compares them upper-cased,
  so every keyword of the full language is recognised (`unsupported`, not `syntax`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend

inductive Tok
  | iri (s : String)
  | pname (pfx loc : String)
  | var (n : String)
  | blank (l : String)
  | str (s : String)
  | langTag (t : String)
  | num (l : LitForm)
  /-- A bare word: a keyword, `a`, `true`, `false` or a function name. -/
  | word (w : String)
  | sym (s : String)
  deriving DecidableEq, Repr, Inhabited

structure PTok where
  tok : Tok
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- Characters with their 1-based line and column (Unicode scalar values). -/
abbrev PChars := List (Char × Pos)

def withPos : List Char → Pos → PChars
  | [], _ => []
  | c :: cs, p =>
    (c, p) :: withPos cs (if c == '\n' then ⟨p.line + 1, 1⟩ else ⟨p.line, p.col + 1⟩)

/-- The position after the last character, given the position of the first. -/
def endPos (start : Pos) (cs : PChars) : Pos :=
  match cs.getLast? with
  | some (_, p) => ⟨p.line, p.col + 1⟩
  | none => start

def spanOf (start : Pos) (consumed : PChars) : Span := ⟨start, endPos start consumed⟩

def lexErr (p : Pos) (msg : String) : FrontendError :=
  { lang := .sparql, kind := .syntax, span := ⟨p, ⟨p.line, p.col + 1⟩⟩, message := msg }

def isVarChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.val ≥ 0xB7
def isPnChar (c : Char) : Bool := isVarChar c || c == '-' || c == '.'
def isLocalChar (c : Char) : Bool := isPnChar c || c == ':' || c == '%'
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_'
def iriForbidden (c : Char) : Bool := c.val ≤ 0x20 || "<>\"{}|^`\\".contains c

/-- Split off the longest prefix whose characters satisfy `p`. -/
def spanP (p : Char → Bool) (cs : PChars) : PChars × PChars :=
  (cs.takeWhile (p ·.1), cs.dropWhile (p ·.1))

def str (cs : PChars) : String := String.ofList (cs.map (·.1))

/-- Drop trailing dots of a prefixed-name part (they end the triple instead). -/
def trimDots (part rest : PChars) : PChars × PChars :=
  let n := (part.reverse.takeWhile (·.1 == '.')).length
  (part.take (part.length - n), part.drop (part.length - n) ++ rest)

/-- An `IRIREF` body up to `>`, if every character is allowed. -/
def iriBody : PChars → PChars → Option (PChars × PChars)
  | [], _ => none
  | (c, p) :: cs, acc =>
    if c == '>' then some (acc.reverse, cs)
    else if iriForbidden c then none
    else iriBody cs ((c, p) :: acc)

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexN : Nat → PChars → Option (Nat × PChars)
  | 0, cs => some (0, cs)
  | n + 1, (c, _) :: cs => do
    let d ← hexVal c
    let (v, r) ← hexN n cs
    pure (d * 16 ^ n + v, r)
  | _ + 1, [] => none

/-- A string body after its opening quote(s): `q` the quote, `long` for the
triple-quoted forms. Returns the decoded text and the rest after the closing quote. -/
def strBody (q : Char) (long : Bool) : Nat → PChars → List Char → Option (String × PChars)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, (c, p) :: cs, acc =>
    if c == q then
      if !long then some (String.ofList acc.reverse, cs)
      else match cs with
        | (c2, _) :: (c3, _) :: r => if c2 == q && c3 == q then some (String.ofList acc.reverse, r)
                                      else strBody q long n cs (c :: acc)
        | _ => strBody q long n cs (c :: acc)
    else if c == '\\' then
      match cs with
      | (e, _) :: r =>
        let simple : Option Char :=
          match e with
          | 't' => some '\t' | 'n' => some '\n' | 'r' => some '\r' | 'b' => some (Char.ofNat 8)
          | 'f' => some (Char.ofNat 12) | '"' => some '"' | '\'' => some '\'' | '\\' => some '\\'
          | _ => none
        match simple with
        | some d => strBody q long n r (d :: acc)
        | none =>
          let k := if e == 'u' then 4 else if e == 'U' then 8 else 0
          if k == 0 then none else
          match hexN k r with
          | some (v, r') => strBody q long n r' (Char.ofNat v :: acc)
          | none => none
      | [] => none
    else if !long && (c == '\n' || c == '\r') then none
    else let _ := p; strBody q long n cs (c :: acc)

def isDigitP (cs : PChars) : Bool :=
  match cs with
  | (c, _) :: _ => c.isDigit
  | [] => false

/-- An exponent `[eE][+-]?[0-9]+`, if one starts here. -/
def exponent (cs : PChars) : Option (PChars × PChars) :=
  match cs with
  | (e, pe) :: r =>
    if e == 'e' || e == 'E' then
      let (sg, r1) := match r with
        | (s, ps) :: r' => if s == '+' || s == '-' then ([(s, ps)], r') else ([], r)
        | [] => ([], r)
      let (ds, r2) := spanP Char.isDigit r1
      if ds.isEmpty then none else some ((e, pe) :: sg ++ ds, r2)
    else none
  | [] => none

/-- A numeric literal (sign already split off): its form and the rest. -/
def number (sign : String) (cs : PChars) : LitForm × PChars × PChars :=
  let (ip, r) := spanP Char.isDigit cs
  let (frac, r') : Option PChars × PChars :=
    match r with
    | (d, pd) :: r1 =>
      if d == '.' && isDigitP r1 then
        let (fp, r2) := spanP Char.isDigit r1
        (some ((d, pd) :: fp), r2)
      else (none, r)
    | [] => (none, r)
  let body := ip ++ frac.getD []
  match exponent r' with
  | some (ex, r'') => (.double (sign ++ str (body ++ ex)), body ++ ex, r'')
  | none =>
    match frac with
    | some _ => (.decimal (sign ++ str body), body, r')
    | none => (.integer (sign ++ str body), body, r')

def twoSyms : List String := ["^^", "&&", "||", "!=", ">="]
def oneSyms : List Char := ['{', '}', '(', ')', '.', ';', ',', '|', '/', '^', '*', '+', '?', '!',
  '=', '>', '[', ']', '-', '@']

/-- The main loop; `fuel` is the number of characters left plus one. -/
def lexGo : Nat → PChars → Array PTok → Except FrontendError (Array PTok)
  | 0, (_, p) :: _, _ => .error (lexErr p "lexer fuel")
  | _, [], acc => .ok acc
  | n + 1, (c, p) :: cs, acc =>
    let emit (t : Tok) (used rest : PChars) : Except FrontendError (Array PTok) :=
      lexGo n rest (acc.push ⟨t, spanOf p ((c, p) :: used)⟩)
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then lexGo n cs acc
    else if c == '#' then lexGo n (cs.dropWhile (·.1 != '\n')) acc
    else if c == '<' then
      match iriBody cs [] with
      | some (body, rest) => emit (.iri (str body)) (body ++ [('>', p)]) rest
      | none =>
        match cs with
        | ('=', q) :: r => emit (.sym "<=") [('=', q)] r
        | ('<', q) :: r => emit (.sym "<<") [('<', q)] r
        | _ => emit (.sym "<") [] cs
    else if c == '?' || c == '$' then
      let (nm, r) := spanP isVarChar cs
      if nm.isEmpty then emit (.sym "?") [] cs else emit (.var (str nm)) nm r
    else if c == '_' && (match cs with | (':', _) :: _ => true | _ => false) then
      let (lb, r) := spanP isPnChar (cs.drop 1)
      let (lb, r) := trimDots lb r
      if lb.isEmpty then .error (lexErr p "empty blank node label")
      else emit (.blank (str lb)) (cs.take 1 ++ lb) r
    else if c == '"' || c == '\'' then
      let long := match cs with
        | (a, _) :: (b, _) :: _ => a == c && b == c
        | _ => false
      let body := if long then cs.drop 2 else cs
      match strBody c long (body.length + 1) body [] with
      | some (s, rest) => emit (.str s) (cs.take (cs.length - rest.length)) rest
      | none => .error (lexErr p "unterminated string")
    else if c == '@' then
      let (tg, r) := spanP (fun d => d.isAlphanum || d == '-') cs
      if tg.isEmpty then .error (lexErr p "empty language tag") else emit (.langTag (str tg)) tg r
    else if c.isDigit || (c == '.' && isDigitP cs) then
      let (l, used, rest) := number "" ((c, p) :: cs)
      lexGo n rest (acc.push ⟨.num l, spanOf p used⟩)
    else if (c == '+' || c == '-') &&
        (isDigitP cs || (match cs with | ('.', _) :: r => isDigitP r | _ => false)) then
      let (l, used, rest) := number (if c == '-' then "-" else "") cs
      emit (.num l) used rest
    else if c.isAlpha || c == ':' || c.val ≥ 0xC0 then
      let (pf, r) := spanP isPnChar ((c, p) :: cs)
      let (pf, r) := trimDots pf r
      match r with
      | (':', q) :: r1 =>
        let (lc, r2) := spanP isLocalChar r1
        let (lc, r2) := trimDots lc r2
        lexGo n r2 (acc.push ⟨.pname (str pf) (str lc), spanOf p (pf ++ (':', q) :: lc)⟩)
      | _ =>
        let (w, r) := spanP isWordChar ((c, p) :: cs)
        lexGo n r (acc.push ⟨.word (str w), spanOf p w⟩)
    else
      match cs with
      | (d, q) :: r =>
        if twoSyms.contains (String.ofList [c, d]) then emit (.sym (String.ofList [c, d])) [(d, q)] r
        else if oneSyms.contains c then emit (.sym (String.singleton c)) [] cs
        else .error (lexErr p s!"unexpected character '{c}'")
      | [] =>
        if oneSyms.contains c then emit (.sym (String.singleton c)) [] cs
        else .error (lexErr p s!"unexpected character '{c}'")

-- @tg: implements:: [[openspec:frontends#SPARQL terminals]]
/-- The tokens of a source text, with spans. -/
def lex (src : String) : Except FrontendError (List PTok) :=
  let cs := withPos src.toList ⟨1, 1⟩
  (lexGo (cs.length + 1) cs #[]).map Array.toList

#guard (lex "SELECT ?x WHERE { ?x ms:p 1.5 . }").toOption.map (·.map (·.tok)) ==
  some [.word "SELECT", .var "x", .word "WHERE", .sym "{", .var "x", .pname "ms" "p",
        .num (.decimal "1.5"), .sym ".", .sym "}"]
#guard (lex "<urn:a> <= ?y <?z").toOption.map (·.map (·.tok)) ==
  some [.iri "urn:a", .sym "<=", .var "y", .sym "<", .var "z"]
#guard (lex "\"a\"@en -1e3 'it''s' ms:a.").toOption.map (·.map (·.tok)) ==
  some [.str "a", .langTag "en", .num (.double "-1e3"), .str "it", .str "s", .pname "ms" "a", .sym "."]

end Metastrudel.Frontend.Sparql
