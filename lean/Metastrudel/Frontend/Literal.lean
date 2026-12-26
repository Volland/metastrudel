import Metastrudel.Eval
import Metastrudel.PresentProof
import Metastrudel.Frontend.Common

/-!
# Literals and IRIs

The literal tables of both front-ends and the IRI resolver
([[tg.md/adr/0068-front-end-values-follow-closed-primitives]],
[[tg.md/adr/0066-foreign-graph-concepts-map-onto-elements]]).

A lexer delivers a literal as a `LitForm`, its source text unconverted. The
tables `sparqlLiteral` and `cypherLiteral` map it to exactly one Value: integer
to Int, decimal to Dec (parsed exactly, never through a float), string to Str,
boolean to Bool, `xsd:dateTime` with a time zone to Time (microseconds since
1970-01-01T00:00:00Z), `xsd:dayTimeDuration` to Duration (microseconds),
`xsd:base64Binary` to Bytes and `xsd:anyURI` to Iri. Anything else is
`unsupported-literal`; a Value outside the bounds of
[[kernel-invariants#^malformed]], or a time with non-zero digits below the
microsecond, is `literal-out-of-bounds`. `literal_total` proves that every
accepted literal is a Value within the bounds.

`resolveIri` gives the Element an IRI denotes: a literal id
`urn:metastrudel:id:H` without the name table (`resolveIri_literalId`), a
`urn:metastrudel:name:N` or any other IRI through the M2 resolver's table.
-/
namespace Metastrudel.Frontend

/-- A literal as the lexer delivers it, before the literal table. -/
inductive LitForm
  /-- A numeric token without fraction or exponent, with its sign if written
  (SPARQL `INTEGER` and its signed forms, Cypher integers including hex and octal). -/
  | integer (text : String)
  /-- A numeric token with a fraction and no exponent. -/
  | decimal (text : String)
  /-- A numeric token with an exponent. -/
  | double (text : String)
  /-- A string, escapes already applied. -/
  | string (s : String)
  /-- A SPARQL language-tagged string. -/
  | langString (s tag : String)
  /-- A SPARQL typed literal `"lex"^^<datatype>`, the datatype IRI expanded. -/
  | typed (lex : String) (datatype : String)
  | bool (b : Bool)
  /-- A Cypher `datetime("…")` or `duration("…")` with one string literal. -/
  | call (fn : String) (arg : String)
  /-- A Cypher `null` outside `IS [NOT] NULL`. -/
  | null
  deriving DecidableEq, Repr, Inhabited

/-- Why a literal is rejected. -/
inductive LitFault
  | unsupported
  | outOfBounds
  deriving DecidableEq, Repr, Inhabited

def LitFault.kind : LitFault → ErrorKind
  | .unsupported => .unsupportedLiteral
  | .outOfBounds => .literalOutOfBounds

abbrev LitM := Except LitFault

/-! ## Lexical forms -/

open Metastrudel.Query (isDigit digitsNat)

def xsd (local_ : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ local_

/-- An optional `+` or `-`. -/
def splitSign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all isDigit

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- `[+-]? [0-9]+` (xsd:integer, SPARQL `INTEGER`; leading zeros allowed). -/
def intChars (cs : List Char) : LitM Int :=
  let (neg, ds) := splitSign cs
  if allDigits ds then .ok (signed neg (digitsNat ds)) else .error .unsupported

/-- `[+-]? [0-9]* ('.' [0-9]*)?` with at least one digit (xsd:decimal), as an
exact, normalised Dec. -/
def decChars (cs : List Char) : LitM Value :=
  let (neg, rest) := splitSign cs
  let ip := rest.takeWhile isDigit
  match rest.drop ip.length with
  | [] => if ip.isEmpty then .error .unsupported else .ok (.mkDec (signed neg (digitsNat ip)) 0)
  | '.' :: fp =>
    if fp.all isDigit && !(ip ++ fp).isEmpty then .ok (.mkDec (signed neg (digitsNat (ip ++ fp))) fp.length)
    else .error .unsupported
  | _ => .error .unsupported

def ofOpt {α} : Option α → LitM α
  | some a => .ok a
  | none => .error .unsupported

/-- Exactly `n` digits. -/
def digitsN (n : Nat) (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.take n
  if ds.length == n && ds.all isDigit then some (digitsNat ds, cs.drop n) else none

/-- A fraction of a second, in microseconds; non-zero digits past the sixth
are out of bounds. -/
def fracMicros (fs : List Char) : LitM Nat :=
  if !fs.all isDigit then .error .unsupported
  else if (fs.drop 6).any (· != '0') then .error .outOfBounds
  else .ok (digitsNat ((fs.take 6) ++ List.replicate (6 - fs.length) '0'))

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysIn (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Days from 1970-01-01 to the proleptic Gregorian date `y-m-d`. -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- A separator, then exactly two digits. -/
def sepDigits2 (c : Char) : List Char → LitM (Nat × List Char)
  | c' :: r => if c' == c then ofOpt (digitsN 2 r) else .error .unsupported
  | [] => .error .unsupported

/-- `Z` or `(+|-) hh ':' mm` (at most 14:00), in minutes east of UTC. -/
def tzChars : List Char → LitM Int
  | ['Z'] => .ok 0
  | sg :: r =>
    if sg != '+' && sg != '-' then .error .unsupported else
    match digitsN 2 r with
    | some (th, ':' :: r') =>
      match digitsN 2 r' with
      | some (tm, []) =>
        if th > 14 || tm > 59 || (th == 14 && tm != 0) then .error .unsupported
        else .ok (if sg == '-' then -((th * 60 + tm : Nat) : Int) else ((th * 60 + tm : Nat) : Int))
      | _ => .error .unsupported
    | _ => .error .unsupported
  | [] => .error .unsupported

/-- `-? YYYY+ '-' MM '-' DD 'T' hh ':' mm ':' ss ('.' f+)? (Z | (+|-) hh ':' mm)`,
the xsd:dateTime form with a required time zone, in microseconds since the epoch. -/
def dateTimeChars (cs : List Char) : LitM Int := do
  let (neg, r) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let yds := r.takeWhile isDigit
  let r := r.drop yds.length
  if yds.length < 4 || (yds.length > 4 && yds.head? == some '0') then throw .unsupported
  let y : Int := signed neg (digitsNat yds)
  let (mo, r) ← sepDigits2 '-' r
  let (d, r) ← sepDigits2 '-' r
  let (h, r) ← sepDigits2 'T' r
  let (mi, r) ← sepDigits2 ':' r
  let (s, r) ← sepDigits2 ':' r
  let (fs, r) ← match r with
    | '.' :: r' =>
      let fs := r'.takeWhile isDigit
      if fs.isEmpty then throw .unsupported else pure (fs, r'.drop fs.length)
    | r' => pure ([], r')
  let tz ← tzChars r
  if mo < 1 || mo > 12 || d < 1 || d > daysIn y mo || h > 23 || mi > 59 || s > 59 then
    throw .unsupported
  let us ← fracMicros fs
  let secs : Int := daysFromCivil y mo d * 86400 + ((h * 3600 + mi * 60 + s : Nat) : Int) - tz * 60
  pure (secs * 1000000 + (us : Int))

/-- Digits followed by a unit letter. -/
def unitPart (u : Char) (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile isDigit
  match cs.drop ds.length with
  | c :: rest => if c == u && !ds.isEmpty then some (digitsNat ds, rest) else none
  | [] => none

def optPart (u : Char) (cs : List Char) : Option Nat × List Char :=
  match unitPart u cs with
  | some (n, r) => (some n, r)
  | none => (none, cs)

/-- `n ('.' f+)? 'S'`, in microseconds. -/
def secPart (r : List Char) : LitM (Option Nat × List Char) :=
  let ip := r.takeWhile isDigit
  if ip.isEmpty then .ok (none, r) else
  match r.drop ip.length with
  | 'S' :: rest => .ok (some (digitsNat ip * 1000000), rest)
  | '.' :: fr =>
    let fp := fr.takeWhile isDigit
    match fr.drop fp.length with
    | 'S' :: rest =>
      if fp.isEmpty then .error .unsupported
      else (fracMicros fp).map fun us => (some (digitsNat ip * 1000000 + us), rest)
    | _ => .error .unsupported
  | _ => .ok (none, r)

/-- `-? 'P' (n 'D')? ('T' (n 'H')? (n 'M')? (n ('.' f+)? 'S')?)?`, at least one
component, and one after `T` when `T` is written: xsd:dayTimeDuration, in
microseconds. -/
def durationChars (cs : List Char) : LitM Int := do
  let (neg, r) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let r ← match r with
    | 'P' :: r => pure r
    | _ => throw .unsupported
  let (days?, r) := optPart 'D' r
  let days := days?.getD 0
  match r with
  | [] => if days?.isSome then pure (signed neg (days * 86400000000)) else throw .unsupported
  | 'T' :: r =>
    let (hs?, r) := optPart 'H' r
    let (ms?, r) := optPart 'M' r
    let (us?, r) ← secPart r
    if !r.isEmpty || (hs?.isNone && ms?.isNone && us?.isNone) then throw .unsupported
    pure (signed neg (days * 86400000000 + hs?.getD 0 * 3600000000 + ms?.getD 0 * 60000000 +
      us?.getD 0))
  | _ => throw .unsupported

/-- Standard base64 with padding (xsd:base64Binary, canonical form). -/
def b64Val (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

def base64Chars : List Char → Option (List UInt8)
  | [] => some []
  | [a, b, '=', '='] => do
    let x ← b64Val a; let y ← b64Val b
    if y % 16 != 0 then none else pure [(x * 4 + y / 16).toUInt8]
  | [a, b, c, '='] => do
    let x ← b64Val a; let y ← b64Val b; let z ← b64Val c
    if z % 4 != 0 then none else pure [(x * 4 + y / 16).toUInt8, ((y % 16) * 16 + z / 4).toUInt8]
  | a :: b :: c :: d :: rest => do
    let x ← b64Val a; let y ← b64Val b; let z ← b64Val c; let w ← b64Val d
    let r ← base64Chars rest
    pure ([(x * 4 + y / 16).toUInt8, ((y % 16) * 16 + z / 4).toUInt8, ((z % 4) * 64 + w).toUInt8] ++ r)
  | _ => none

/-! ## The literal tables -/

/-- The kernel bounds, applied last by both tables. -/
def bounded (v : Value) : LitM Value := if v.inBounds then .ok v else .error .outOfBounds

/-- The datatypes of a SPARQL typed literal. -/
def xsdTable (lex datatype : String) : LitM Value :=
  let cs := lex.toList
  if datatype == xsd "integer" then (intChars cs).map .int
  else if datatype == xsd "decimal" then decChars cs
  else if datatype == xsd "string" then .ok (.ofString lex)
  else if datatype == xsd "boolean" then
    if lex == "true" || lex == "1" then .ok (.bool true)
    else if lex == "false" || lex == "0" then .ok (.bool false)
    else .error .unsupported
  else if datatype == xsd "dateTime" then (dateTimeChars cs).map .time
  else if datatype == xsd "dayTimeDuration" then (durationChars cs).map .duration
  else if datatype == xsd "base64Binary" then (ofOpt (base64Chars cs)).map .bytes
  else if datatype == xsd "anyURI" then .ok (.iriOf lex)
  else .error .unsupported

def sparqlRaw : LitForm → LitM Value
  | .integer t => (intChars t.toList).map .int
  | .decimal t => decChars t.toList
  | .string s => .ok (.ofString s)
  | .typed lex dt => xsdTable lex dt
  | .bool b => .ok (.bool b)
  | .double _ | .langString _ _ | .call _ _ | .null => .error .unsupported

/-- A Cypher integer: decimal digits with an optional `-`; hex (`0x…`) and
octal (`0…`, openCypher 9) are rejected. -/
def cypherInt (t : String) : LitM Int :=
  let (neg, ds) := match t.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  match ds with
  | '0' :: _ :: _ => .error .unsupported
  | _ => if allDigits ds then .ok (signed neg (digitsNat ds)) else .error .unsupported

/-- A Cypher decimal: `-? [0-9]* '.' [0-9]+`. -/
def cypherDec (t : String) : LitM Value :=
  let (neg, cs) := match t.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  let ip := cs.takeWhile isDigit
  match cs.drop ip.length with
  | '.' :: fp => if allDigits fp then .ok (.mkDec (signed neg (digitsNat (ip ++ fp))) fp.length)
    else .error .unsupported
  | _ => .error .unsupported

def cypherRaw : LitForm → LitM Value
  | .integer t => (cypherInt t).map .int
  | .decimal t => cypherDec t
  | .string s => .ok (.ofString s)
  | .bool b => .ok (.bool b)
  | .call "datetime" a => (dateTimeChars a.toList).map .time
  | .call "duration" a => (durationChars a.toList).map .duration
  | .call _ _ | .double _ | .langString _ _ | .typed _ _ | .null => .error .unsupported

-- @tg: implements:: [[openspec:frontends#Literals map to Primitives]]
-- @tg: implements:: [[openspec:frontends#Unsupported literals are rejected]]
/-- The SPARQL literal table. -/
def sparqlLiteral (l : LitForm) : LitM Value := (sparqlRaw l).bind bounded

-- @tg: implements:: [[openspec:frontends#Literals map to Primitives]]
-- @tg: implements:: [[openspec:frontends#Unsupported literals are rejected]]
-- @tg: implements:: [[openspec:frontends#Cypher literal forms]]
/-- The Cypher literal table of ADR 0068. -/
def cypherLiteral (l : LitForm) : LitM Value := (cypherRaw l).bind bounded

def literal : Lang → LitForm → LitM Value
  | .sparql => sparqlLiteral
  | .cypher => cypherLiteral

theorem bounded_ok {v w : Value} (h : bounded v = .ok w) : w.inBounds = true := by
  unfold bounded at h
  split at h
  · cases h; assumption
  · cases h

theorem bind_bounded_ok {m : LitM Value} {w : Value} (h : m.bind bounded = .ok w) :
    w.inBounds = true := by
  cases m with
  | error e => cases h
  | ok v => exact bounded_ok h

-- @tg: verifies:: [[openspec:frontends#Literals map to Primitives]] {level: proof}
/-- Every literal either fails with one fault or is a Value within the bounds of
`malformed`, in both languages. -/
theorem literal_total (lang : Lang) (l : LitForm) :
    (∃ v, literal lang l = .ok v ∧ v.inBounds = true) ∨ (∃ e, literal lang l = .error e) := by
  cases h : literal lang l with
  | ok v =>
    refine .inl ⟨v, rfl, ?_⟩
    cases lang
    · exact bind_bounded_ok (m := sparqlRaw l) h
    · exact bind_bounded_ok (m := cypherRaw l) h
  | error e => exact .inr ⟨e, rfl⟩

/-! ## IRIs and names -/

def idPrefix : String := "urn:metastrudel:id:"
def namePrefix : String := "urn:metastrudel:name:"

/-- The id of a literal id IRI `urn:metastrudel:id:H`, H 32 lowercase hex digits. -/
def literalId? (iri : String) : Option Id :=
  let cs := iri.toList
  if idPrefix.toList.isPrefixOf cs then
    Query.parseRefText (String.ofList (cs.drop idPrefix.toList.length))
  else none

/-- The name an IRI is looked up by: N for `urn:metastrudel:name:N`, else the full IRI. -/
def iriName (iri : String) : String :=
  let cs := iri.toList
  if namePrefix.toList.isPrefixOf cs then String.ofList (cs.drop namePrefix.toList.length) else iri

/-- Why a name does not resolve. -/
inductive NameFault
  | unknown
  | ambiguous
  deriving DecidableEq, Repr, Inhabited

def NameFault.kind : NameFault → ErrorKind
  | .unknown => .unknownName
  | .ambiguous => .ambiguousName

/-- `q.here` stands for the scope a goal is read in, not for an Element: as a constant of a
query it would mean something else in each scope. So no name and no literal id denotes it. -/
def denotes {α} (id : α → Id) (x : α) : Except NameFault α :=
  if id x = Eval.Builtin.here then .error .unknown else .ok x

-- @tg: implements:: [[openspec:frontends#Names resolve to one Element]]
/-- The M2 resolver (interface A3): a shipped name, else the table built from the
`q:Name` atoms of the home library; several distinct targets are ambiguous.
Returns the target and its declared type. -/
def resolveName (nt : Query.NameTable) (n : String) : Except NameFault (Id × Id) :=
  match List.lookup n Query.shippedNames with
  | some x => denotes (·.1) (x, Query.shippedType x)
  | none =>
    match (nt.filter (·.1 == n)).map (·.2) with
    | [] => .error .unknown
    | (x, t) :: rest => if rest.all (·.1 == x) then denotes (·.1) (x, t) else .error .ambiguous

-- @tg: implements:: [[openspec:frontends#IRIs denote Elements]]
/-- The Element an IRI (after prefix expansion) or a Cypher name denotes. -/
def resolveIri (nt : Query.NameTable) (iri : String) : Except NameFault Id :=
  match literalId? iri with
  | some x => denotes id x
  | none => (resolveName nt (iriName iri)).map (·.1)

/-- The literal id IRI of an id. -/
def idIri (x : Id) : String := idPrefix ++ Query.idHex x

theorem isPrefixOf_append {α} [BEq α] [LawfulBEq α] : ∀ (p s : List α), p.isPrefixOf (p ++ s) = true
  | [], _ => rfl
  | a :: p, s => by simp [isPrefixOf_append p s]

-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements]] {level: proof}
/-- A literal id IRI denotes the Element with that id, whatever the name table:
the resolver is not consulted. The one exception is `q.here`, which is no Element. -/
theorem resolveIri_literalId (nt : Query.NameTable) (x : Id) (hx : x.raw < 2 ^ 128) (hh : x ≠ Eval.Builtin.here) :
    resolveIri nt (idIri x) = .ok x := by
  have h : literalId? (idIri x) = some x := by
    simp only [literalId?, idIri, String.toList_append, isPrefixOf_append, ite_true,
      List.drop_left, String.ofList_toList]
    exact Query.PresentProof.parseRefText_idHex x hx
  simp [resolveIri, h, denotes, hh]

theorem denotes_ok {α} {id : α → Id} {x y : α} (h : denotes id x = .ok y) : y = x ∧ id y ≠ Eval.Builtin.here := by
  unfold denotes at h; split at h
  · cases h
  · cases h; exact ⟨rfl, ‹_›⟩

theorem resolveName_ne_here {nt : Query.NameTable} {n : String} {r : Id × Id} (h : resolveName nt n = .ok r) :
    r.1 ≠ Eval.Builtin.here := by
  unfold resolveName at h; split at h
  · exact (denotes_ok h).2
  · split at h
    · cases h
    · split at h
      · exact (denotes_ok h).2
      · cases h

-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements]] {level: proof}
/-- What an IRI denotes is never the scope word `q.here`. -/
theorem resolveIri_ne_here {nt : Query.NameTable} {s : String} {x : Id} (h : resolveIri nt s = .ok x) :
    x ≠ Eval.Builtin.here := by
  unfold resolveIri at h; split at h
  · exact (denotes_ok h).2
  · cases hr : resolveName nt (iriName s) with
    | error e => simp [hr, Except.map] at h
    | ok r => simp only [hr, Except.map, Except.ok.injEq] at h; exact h ▸ resolveName_ne_here hr

/-! ## Examples -/

namespace LiteralExamples

def ok? (r : LitM Value) (v : Value) : Bool := match r with | .ok w => w == v | _ => false
def fault? (r : LitM Value) (f : LitFault) : Bool := match r with | .error g => g == f | _ => false

-- SPARQL rows of the ADR 0068 table.
#guard ok? (sparqlLiteral (.integer "42")) (.int 42)
#guard ok? (sparqlLiteral (.integer "-7")) (.int (-7))
#guard ok? (sparqlLiteral (.integer "+7")) (.int 7)
#guard ok? (sparqlLiteral (.decimal "1.50")) (.dec 15 1)
#guard ok? (sparqlLiteral (.decimal ".5")) (.dec 5 1)
#guard ok? (sparqlLiteral (.typed "1.50" (xsd "decimal"))) (.dec 15 1)
#guard ok? (sparqlLiteral (.typed "5" (xsd "integer"))) (.int 5)
#guard ok? (sparqlLiteral (.string "Alice")) (.ofString "Alice")
#guard ok? (sparqlLiteral (.typed "Alice" (xsd "string"))) (.ofString "Alice")
#guard ok? (sparqlLiteral (.bool true)) (.bool true)
#guard ok? (sparqlLiteral (.typed "0" (xsd "boolean"))) (.bool false)
#guard ok? (sparqlLiteral (.typed "2026-01-01T00:00:00Z" (xsd "dateTime"))) (.time 1767225600000000)
#guard ok? (sparqlLiteral (.typed "1970-01-01T01:00:00+01:00" (xsd "dateTime"))) (.time 0)
#guard ok? (sparqlLiteral (.typed "2000-01-01T00:00:00Z" (xsd "dateTime"))) (.time 946684800000000)
#guard ok? (sparqlLiteral (.typed "1969-12-31T23:59:59.999999Z" (xsd "dateTime"))) (.time (-1))
#guard ok? (sparqlLiteral (.typed "2024-02-29T12:00:00.5Z" (xsd "dateTime"))) (.time 1709208000500000)
#guard ok? (sparqlLiteral (.typed "P1DT2H3M4.5S" (xsd "dayTimeDuration"))) (.duration 93784500000)
#guard ok? (sparqlLiteral (.typed "-PT1S" (xsd "dayTimeDuration"))) (.duration (-1000000))
#guard ok? (sparqlLiteral (.typed "P2D" (xsd "dayTimeDuration"))) (.duration 172800000000)
#guard ok? (sparqlLiteral (.typed "AQID" (xsd "base64Binary"))) (.bytes [1, 2, 3])
#guard ok? (sparqlLiteral (.typed "AQ==" (xsd "base64Binary"))) (.bytes [1])
-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements#An IRI object is never a Value]] {level: unit}
#guard ok? (sparqlLiteral (.typed "http://example.org/" (xsd "anyURI"))) (.iriOf "http://example.org/")
-- SPARQL rejections.
#guard fault? (sparqlLiteral (.double "1e3")) .unsupported
#guard fault? (sparqlLiteral (.langString "a" "en")) .unsupported
#guard fault? (sparqlLiteral (.typed "2026-01-01T00:00:00" (xsd "dateTime"))) .unsupported
#guard fault? (sparqlLiteral (.typed "2026-02-30T00:00:00Z" (xsd "dateTime"))) .unsupported
#guard fault? (sparqlLiteral (.typed "x" (xsd "float"))) .unsupported
#guard fault? (sparqlLiteral (.typed "P1Y" (xsd "dayTimeDuration"))) .unsupported
#guard fault? (sparqlLiteral (.typed "P" (xsd "dayTimeDuration"))) .unsupported
#guard fault? (sparqlLiteral (.typed "AQ=" (xsd "base64Binary"))) .unsupported
#guard fault? (sparqlLiteral (.typed "" (xsd "anyURI"))) .outOfBounds
#guard fault? (sparqlLiteral (.integer "9223372036854775808")) .outOfBounds
#guard fault? (sparqlLiteral (.typed "2026-01-01T00:00:00.0000001Z" (xsd "dateTime"))) .outOfBounds
#guard ok? (sparqlLiteral (.typed "2026-01-01T00:00:00.0000000Z" (xsd "dateTime"))) (.time 1767225600000000)
#guard fault? (sparqlLiteral (.decimal "0.00000000000000000000000000001")) .outOfBounds
#guard fault? (sparqlLiteral (.decimal "79228162514264337593543950336.0")) .outOfBounds
-- Cypher rows of the ADR 0068 table.
#guard ok? (cypherLiteral (.integer "42")) (.int 42)
#guard ok? (cypherLiteral (.integer "-7")) (.int (-7))
#guard ok? (cypherLiteral (.integer "0")) (.int 0)
#guard ok? (cypherLiteral (.decimal "1.50")) (.dec 15 1)
#guard ok? (cypherLiteral (.string "x")) (.ofString "x")
#guard ok? (cypherLiteral (.bool false)) (.bool false)
-- @tg: verifies:: [[openspec:frontends#Literals map to Primitives#Cypher datetime literal]] {level: unit}
#guard ok? (cypherLiteral (.call "datetime" "2026-01-01T00:00:00Z")) (.time 1767225600000000)
-- @tg: verifies:: [[openspec:frontends#Cypher literal forms#Cypher duration literal]] {level: unit}
#guard ok? (cypherLiteral (.call "duration" "PT1H")) (.duration 3600000000)
-- Decimal literal is exact: Cypher `1.50` is the DSL's `metastrudel.dec "1.50"`.
-- @tg: verifies:: [[openspec:frontends#Literals map to Primitives#Decimal literal is exact]] {level: unit}
#guard ok? (cypherLiteral (.decimal "1.50")) ((Query.parseDecText "1.50").getD (.int 0))
-- Cypher rejections.
#guard fault? (cypherLiteral (.integer "0x1F")) .unsupported
#guard fault? (cypherLiteral (.integer "017")) .unsupported
#guard fault? (cypherLiteral (.double "1e3")) .unsupported
#guard fault? (cypherLiteral .null) .unsupported
#guard fault? (cypherLiteral (.call "datetime" "2026-01-01T00:00:00")) .unsupported
#guard fault? (cypherLiteral (.call "duration" "P1M")) .unsupported
-- @tg: verifies:: [[openspec:frontends#Unsupported literals are rejected#Integer out of range]] {level: unit}
#guard fault? (cypherLiteral (.integer "9223372036854775808")) .outOfBounds
#guard ok? (cypherLiteral (.integer "-9223372036854775808")) (.int (-(2 ^ 63)))

-- IRIs.
def resIs (r e : Except NameFault Id) : Bool :=
  match r, e with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false
def alice : Id := ⟨0x0186b3d2c4e5f6a7b8c9d0e1f2a3b4c5⟩
-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements#Literal id IRI]] {level: unit}
#guard resIs (resolveIri [] "urn:metastrudel:id:0186b3d2c4e5f6a7b8c9d0e1f2a3b4c5") (.ok alice)
#guard resIs (resolveIri [] (idIri alice)) (.ok alice)
-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements#An IRI object is never a Value]] {level: unit}
#guard resIs (resolveIri [] "http://example.org/") (.error .unknown)
#guard resIs (resolveIri [("http://example.org/", ⟨70001⟩, ⟨8⟩)] "http://example.org/") (.ok ⟨70001⟩)
#guard resIs (resolveIri [("Person", ⟨70001⟩, ⟨2⟩)] "urn:metastrudel:name:Person") (.ok ⟨70001⟩)
#guard resIs (resolveIri [("Person", ⟨70001⟩, ⟨2⟩), ("Person", ⟨70002⟩, ⟨2⟩)] "urn:metastrudel:name:Person") (.error .ambiguous)
#guard resIs (resolveIri [("Person", ⟨70001⟩, ⟨2⟩), ("Person", ⟨70001⟩, ⟨2⟩)] "urn:metastrudel:name:Person") (.ok ⟨70001⟩)
-- Uppercase hex is no literal id: it is looked up as a name.
#guard resIs (resolveIri [] "urn:metastrudel:id:0186B3D2C4E5F6A7B8C9D0E1F2A3B4C5") (.error .unknown)

end LiteralExamples

end Metastrudel.Frontend
