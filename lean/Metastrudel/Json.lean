import Lean.Data.Json
import Metastrudel.FastCheck

/-!
# The JSON format of `metastrudel-ref` (formats 1 and 2)

Executable shell code (design D9): ids are 32-hex strings, bytes are base64,
64-bit and larger integers are decimal strings. A request replays commits
from the initial graph (`base`) and runs named scans and lookups after each commit; a reply
holds, per commit, the result or the violation set, and the scan results as
sets (sorted by id, then transaction start). Every version carries its
storage bytes, so the codec is checked on every vector.

Format 2 (design D10 of `add-typing`, [[tg.md/adr/0073-test-vector-format-registry]])
is format 1 with optional entries: a request-level `checker` (`none` or
`fast`, default `none`) and, per commit, a `checker` that overrides it,
`typed` queries (`name`, `context`, `term`, `type`), `matches` queries
(`name`, `pattern`, `input`) and `affected: true`. A reply adds, per commit,
the checker name in an `ok` result, the query answers (`true`/`false`;
`match`/`nomatch`/`invalid`) and the affected set of the commit's candidate
(`null` when the kernel rejected it). A commit with checker `fast` runs
`commitChecked (fastCheckAfter last)`, where `last` is the checker of the
last commit that changed a version (ADR 0080); `none` runs `commit`.
-/
namespace Metastrudel.Js
open Lean

def formatVersion : Nat := 1
/-- The formats this reference reads and writes. -/
def formatVersions : List Nat := [1, 2]

/-! ## Hex, base64, integers -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

def hexOf (b : Bytes) : String := String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

def idHex (i : Id) : String := hexOf (natBE 16 i.raw)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseIdHex (s : String) : Except String Id := do
  unless s.length == 32 do throw s!"id must be 32 hex digits: {s}"
  let n ← s.toList.foldlM (fun acc c => match hexVal c with
    | some v => pure (acc * 16 + v)
    | none => throw s!"bad hex digit in {s}") 0
  pure ⟨n⟩

def b64chars : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def b64enc (b : Bytes) : String :=
  let rec go : List UInt8 → List Char
    | a :: b :: c :: rest =>
      let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
      b64chars[n / 262144]! :: b64chars[n / 4096 % 64]! :: b64chars[n / 64 % 64]! :: b64chars[n % 64]! :: go rest
    | [a, b] =>
      let n := a.toNat * 65536 + b.toNat * 256
      [b64chars[n / 262144]!, b64chars[n / 4096 % 64]!, b64chars[n / 64 % 64]!, '=']
    | [a] =>
      let n := a.toNat * 65536
      [b64chars[n / 262144]!, b64chars[n / 4096 % 64]!, '=', '=']
    | [] => []
  String.ofList (go b)

def b64val (c : Char) : Option Nat := b64chars.idxOf? c

def b64dec (s : String) : Except String Bytes := do
  let cs := s.toList.filter (· != '=')
  let vals ← cs.mapM fun c => match b64val c with | some v => pure v | none => throw s!"bad base64: {s}"
  let rec go : List Nat → List UInt8
    | a :: b :: c :: d :: rest =>
      let n := a * 262144 + b * 4096 + c * 64 + d
      UInt8.ofNat (n / 65536) :: UInt8.ofNat (n / 256 % 256) :: UInt8.ofNat (n % 256) :: go rest
    | [a, b, c] => let n := a * 262144 + b * 4096 + c * 64; [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256)]
    | [a, b] => let n := a * 262144 + b * 4096; [UInt8.ofNat (n / 65536)]
    | _ => []
  pure (go vals)

def intStr (i : Int) : Json := Json.str (toString i)

def parseInt (j : Json) : Except String Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some i => pure i
  | none => throw s!"not a decimal integer: {s}"

/-! ## Encoding -/

def valueJ : Value → Json
  | .bool b => Json.mkObj [("bool", Json.bool b)]
  | .int i => Json.mkObj [("int", intStr i)]
  | .dec m s => Json.mkObj [("dec", Json.mkObj [("m", intStr m), ("s", (s : Nat))])]
  | .str b => Json.mkObj [("str", Json.str (b64enc b))]
  | .bytes b => Json.mkObj [("bytes", Json.str (b64enc b))]
  | .time t => Json.mkObj [("time", intStr t)]
  | .duration d => Json.mkObj [("duration", intStr d)]
  | .iri b => Json.mkObj [("iri", Json.str (b64enc b))]

def termJ : Term → Json
  | .ref i => Json.mkObj [("ref", Json.str (idHex i))]
  | .val v => Json.mkObj [("val", valueJ v)]

def intervalJ (i : Interval) : Json :=
  Json.mkObj [("start", intStr i.start), ("end", match i.stop with | none => Json.null | some e => intStr e)]

def linkJ : Option (Id × Term) → Json
  | none => Json.null
  | some (s, o) => Json.mkObj [("subject", Json.str (idHex s)), ("object", termJ o)]

def elementJ (e : Element) : Json :=
  Json.mkObj [("id", Json.str (idHex e.id)), ("home", Json.str (idHex e.home)), ("type", Json.str (idHex e.type)),
    ("link", linkJ e.link), ("valid", intervalJ e.valid), ("tx", intervalJ e.tx),
    ("bytes", Json.str (b64enc (encodeBytes e)))]

def newElementJ (n : NewElement) : Json :=
  Json.mkObj [("id", Json.str (idHex n.id)), ("home", Json.str (idHex n.home)), ("type", Json.str (idHex n.type)),
    ("link", linkJ n.link), ("valid", match n.valid with | none => Json.null | some i => intervalJ i)]

def opJ : Op → Json
  | .assert n => Json.mkObj [("assert", newElementJ n)]
  | .retract i => Json.mkObj [("retract", Json.str (idHex i))]

def violationJ (v : Violation) : Json :=
  Json.mkObj [("source", match v.source with | .kernel => Json.str "kernel" | .checker n => Json.mkObj [("checker", Json.str n)]),
    ("rule", Json.str v.rule.name), ("elements", Json.arr (v.elements.map (Json.str ∘ idHex)).toArray),
    ("context", match v.context with | none => Json.null | some c => Json.str (idHex c))]

def idsJ (l : List Id) : Json := Json.arr (l.map (Json.str ∘ idHex)).toArray

def resultJ (r : CommitResult) : Json :=
  Json.mkObj [("tx", intStr r.tx), ("asserted", idsJ r.asserted), ("retracted", idsJ r.retracted), ("noops", idsJ r.noops)]

/-! ## Scans and requests -/

/-- An as-of in a request: an explicit transaction time, or `"last"`, and an optional valid time. -/
structure AsOfSpec where
  tx : Option Int   -- none = the last commit
  valid : Option Int

def asOfSpecJ (a : AsOfSpec) : Json :=
  Json.mkObj ([("tx", match a.tx with | none => Json.str "last" | some t => intStr t)] ++
    match a.valid with | none => [] | some v => [("valid", intStr v)])

def tyFilterJ : TyFilter → Json
  | .exact t => Json.mkObj [("exact", Json.str (idHex t))]
  | .withSubtypes t => Json.mkObj [("withSubtypes", Json.str (idHex t))]

def patternJ (p : ScanPattern) : Json :=
  Json.mkObj <|
    (match p.shape with | none => [] | some .atom => [("shape", Json.str "atom")] | some .link => [("shape", Json.str "link")]) ++
    (match p.home with | none => [] | some h => [("home", Json.str (idHex h))]) ++
    (match p.type with | none => [] | some t => [("type", tyFilterJ t)]) ++
    (match p.subject with | none => [] | some s => [("subject", Json.str (idHex s))]) ++
    (match p.object with | none => [] | some o => [("object", termJ o)]) ++
    (match p.memberOf with | none => [] | some m => [("memberOf", Json.str (idHex m))])

structure ScanSpec where
  name : String
  asOf : AsOfSpec
  pattern : ScanPattern

structure LookupSpec where
  name : String
  asOf : AsOfSpec
  id : Id

/-- A deliberately weak hash for generated tests: the first byte of BLAKE3,
then zeros, so content ids collide often and `id-collision` is reachable. -/
def weak8 (b : Bytes) : Bytes := (blake3 b).take 1 ++ List.replicate 31 0

def hashNamed : String → Option (Bytes → Bytes)
  | "blake3" => some blake3
  | "weak8" => some weak8
  | _ => none

/-- A format 2 `typed` query: is `term` of type `type` in Context `context`
(`typedB holdsAll`, with the term's Element, or the Context for a Value, as carrier). -/
structure TypedQ where
  name : String
  context : Id
  term : Term
  type : Id

/-- A format 2 `matches` query: `match`, `nomatch`, or `invalid` when the pattern does not parse. -/
structure MatchQ where
  name : String
  pattern : String
  input : String

/-- The format 2 entries of one commit. -/
structure CommitQ where
  checker : Option String := none
  typed : List TypedQ := []
  matchQs : List MatchQ := []
  affected : Bool := false

def CommitQ.isDefault (q : CommitQ) : Bool :=
  q.checker.isNone && q.typed.isEmpty && q.matchQs.isEmpty && !q.affected

def checkerNames : List String := ["none", "fast"]

/-- A codec call of a format 1 request: the ABI function and its exact request
bytes (design D8), with the source text of a `parse` call for readers. The
reply is the function's status and response bytes (`CodecVectors.runCodec`). -/
structure CodecCall where
  name : String
  call : String
  request : Bytes
  source : Option String := none

def codecCallNames : List String := ["parse", "print", "encode", "decode", "clauses", "retract", "echo"]

structure Request where
  format : Nat := 1
  hash : String := "blake3"
  /-- Format 2: the checker of every commit without its own. -/
  checker : String := "none"
  commits : List (Delta × Timestamp)
  /-- Format 2: per commit, by position (a missing entry is the default). -/
  queries : List CommitQ := []
  scans : List ScanSpec := []
  lookups : List LookupSpec := []
  decodes : List (String × Bytes) := []
  /-- Codec calls, answered after the commits (add-query-codec D11). -/
  codec : List CodecCall := []

def Request.queryAt (r : Request) (i : Nat) : CommitQ := (r.queries[i]?).getD {}

def typedQJ (q : TypedQ) : Json :=
  Json.mkObj [("name", Json.str q.name), ("context", Json.str (idHex q.context)), ("term", termJ q.term),
    ("type", Json.str (idHex q.type))]

def matchQJ (q : MatchQ) : Json :=
  Json.mkObj [("name", Json.str q.name), ("pattern", Json.str q.pattern), ("input", Json.str q.input)]

/-- The format 2 entries of a commit, only those that are not defaults. -/
def commitQJ (q : CommitQ) : List (String × Json) :=
  (match q.checker with | some c => [("checker", Json.str c)] | none => []) ++
  (if q.typed.isEmpty then [] else [("typed", Json.arr (q.typed.map typedQJ).toArray)]) ++
  (if q.matchQs.isEmpty then [] else [("matches", Json.arr (q.matchQs.map matchQJ).toArray)]) ++
  (if q.affected then [("affected", Json.bool true)] else [])

def requestJ (r : Request) : Json :=
  Json.mkObj ([("format", toJson r.format), ("hash", Json.str r.hash)] ++
    (if r.format ≥ 2 then [("checker", Json.str r.checker)] else []) ++ [
    ("commits", Json.arr (r.commits.zipIdx.map fun ((d, t), i) =>
      Json.mkObj ([("tx", intStr t), ("delta", Json.arr (d.map opJ).toArray)] ++
        (if r.format ≥ 2 then commitQJ (r.queryAt i) else []))).toArray),
    ("scans", Json.arr (r.scans.map fun s =>
      Json.mkObj [("name", Json.str s.name), ("asOf", asOfSpecJ s.asOf), ("pattern", patternJ s.pattern)]).toArray),
    ("lookups", Json.arr (r.lookups.map fun l =>
      Json.mkObj [("name", Json.str l.name), ("asOf", asOfSpecJ l.asOf), ("id", Json.str (idHex l.id))]).toArray),
    ("decodes", Json.arr (r.decodes.map fun (n, b) =>
      Json.mkObj [("name", Json.str n), ("bytes", Json.str (b64enc b))]).toArray)] ++
    (if r.codec.isEmpty then [] else [("codec", Json.arr (r.codec.map fun c =>
      Json.mkObj ([("name", Json.str c.name), ("call", Json.str c.call), ("request", Json.str (b64enc c.request))] ++
        (match c.source with | some t => [("source", Json.str t)] | none => []))).toArray)]))

/-! ## Running a request -/

def sortVersions (l : List Element) : List Element :=
  l.mergeSort fun a b => a.id.raw < b.id.raw || (a.id.raw == b.id.raw && decide (a.tx.start ≤ b.tx.start))

def resolveAsOf (g : Graph) (a : AsOfSpec) : Option AsOf :=
  let last := g.lastTx
  let t := a.tx.getD last
  if t > last then none
  else some (match a.valid with | none => .tx t | some v => .bitemporal v t)

def futureView : Json := Json.str "future-view"

/-- The Checker a format 2 commit names, given the checker of the last commit. -/
def checkerFn : String → Option String → Cand → List Violation
  | "fast", last => Typing.fastCheckAfter last
  | _, _ => fun _ => []

/-- The answer to a `typed` query on the live set `S`. -/
def typedAnswer (S : List Element) (q : TypedQ) : Bool :=
  let k := match q.term with | .ref x => x | .val _ => q.context
  Typing.typedB Typing.holdsAll S q.context k q.term q.type

/-- The answer to a `matches` query. -/
def matchAnswer (q : MatchQ) : String :=
  match Pattern.parse q.pattern with
  | none => "invalid"
  | some re => if Pattern.matchB re q.input.toList then "match" else "nomatch"

-- @tg: implements:: [[openspec:typing#Typing reference and differential testing]]
def runRequest (r : Request) : Json := Id.run do
  let H := (hashNamed r.hash).getD blake3
  let v2 := r.format ≥ 2
  let mut g := base
  let mut last : Option String := none
  let mut outs : Array Json := #[]
  for ((d, clock), i) in r.commits.zipIdx do
    let q := r.queryAt i
    let chk := q.checker.getD r.checker
    let affected : Json := if !q.affected then Json.null else
      let cand := mkCand H g d (txTime g clock)
      if (Rules.all cand).isEmpty then idsJ (Typing.affected cand) else Json.null
    let outcome := if v2 then Typing.commitChecked (checkerFn chk last) H g d clock else commit H g d clock
    let res ← match outcome with
      | .ok (g', cr) => do
        g := g'
        if !(cr.asserted.isEmpty && cr.retracted.isEmpty) then last := some chk
        let rj := resultJ cr
        pure (Json.mkObj [("ok", if v2 then rj.setObjVal! "checker" (Json.str chk) else rj)])
      | .error vs => pure (Json.mkObj [("err", Json.arr (vs.map violationJ).toArray)])
    let scans := r.scans.map fun s => (s.name, match resolveAsOf g s.asOf with
      | none => futureView
      | some a => Json.arr ((sortVersions (scan g a s.pattern)).map elementJ).toArray)
    let lookups := r.lookups.map fun l => (l.name, match resolveAsOf g l.asOf with
      | none => futureView
      | some a => match lookup g a l.id with | some e => elementJ e | none => Json.null)
    let S := Graph.liveSet g
    let extra : List (String × Json) := if !v2 then [] else
      (if q.typed.isEmpty then [] else
        [("typed", Json.mkObj (q.typed.map fun t => (t.name, Json.bool (typedAnswer S t))))]) ++
      (if q.matchQs.isEmpty then [] else
        [("matches", Json.mkObj (q.matchQs.map fun m => (m.name, Json.str (matchAnswer m))))]) ++
      (if q.affected then [("affected", affected)] else [])
    outs := outs.push (Json.mkObj ([("result", res), ("scans", Json.mkObj scans), ("lookups", Json.mkObj lookups)] ++ extra))
  let decodes := r.decodes.map fun (n, b) => (n, match decodeBytes b with | some e => elementJ e | none => Json.null)
  return Json.mkObj [("format", (r.format : Nat)), ("commits", Json.arr outs), ("decodes", Json.mkObj decodes)]

/-! ## Decoding requests -/

def getOpt (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def parseIdJ (j : Json) : Except String Id := do parseIdHex (← j.getStr?)

def parseValue (j : Json) : Except String Value := do
  if let some v := getOpt j "bool" then return .bool (← v.getBool?)
  if let some v := getOpt j "int" then return .int (← parseInt v)
  if let some v := getOpt j "dec" then return .dec (← parseInt (← v.getObjVal? "m")) (← (← v.getObjVal? "s").getNat?)
  if let some v := getOpt j "str" then return .str (← b64dec (← v.getStr?))
  if let some v := getOpt j "bytes" then return .bytes (← b64dec (← v.getStr?))
  if let some v := getOpt j "time" then return .time (← parseInt v)
  if let some v := getOpt j "duration" then return .duration (← parseInt v)
  if let some v := getOpt j "iri" then return .iri (← b64dec (← v.getStr?))
  throw s!"bad value: {j.compress}"

def parseTerm (j : Json) : Except String Term := do
  if let some v := getOpt j "ref" then return .ref (← parseIdJ v)
  if let some v := getOpt j "val" then return .val (← parseValue v)
  throw s!"bad term: {j.compress}"

def parseInterval (j : Json) : Except String Interval := do
  let s ← parseInt (← j.getObjVal? "start")
  let e ← match getOpt j "end" with | none => pure none | some v => some <$> parseInt v
  pure ⟨s, e⟩

def parseLink (j : Json) : Except String (Option (Id × Term)) :=
  match getOpt j "link" with
  | none => pure none
  | some l => do pure (some (← parseIdJ (← l.getObjVal? "subject"), ← parseTerm (← l.getObjVal? "object")))

def parseNew (j : Json) : Except String NewElement := do
  pure ⟨← parseIdJ (← j.getObjVal? "id"), ← parseIdJ (← j.getObjVal? "home"), ← parseIdJ (← j.getObjVal? "type"),
    ← parseLink j, ← match getOpt j "valid" with | none => pure none | some v => some <$> parseInterval v⟩

def parseOp (j : Json) : Except String Op := do
  if let some v := getOpt j "assert" then return .assert (← parseNew v)
  if let some v := getOpt j "retract" then return .retract (← parseIdJ v)
  throw s!"bad op: {j.compress}"

def parseAsOf (j : Json) : Except String AsOfSpec := do
  let tx ← match ← j.getObjVal? "tx" with
    | Json.str "last" => pure none
    | v => some <$> parseInt v
  let valid ← match getOpt j "valid" with | none => pure none | some v => some <$> parseInt v
  pure ⟨tx, valid⟩

def parsePattern (j : Json) : Except String ScanPattern := do
  let shape ← match getOpt j "shape" with
    | none => pure none
    | some (Json.str "atom") => pure (some Shape.atom)
    | some (Json.str "link") => pure (some Shape.link)
    | some v => throw s!"bad shape {v.compress}"
  let ty ← match getOpt j "type" with
    | none => pure none
    | some t => match getOpt t "exact", getOpt t "withSubtypes" with
      | some x, _ => some <$> (TyFilter.exact <$> parseIdJ x)
      | _, some x => some <$> (TyFilter.withSubtypes <$> parseIdJ x)
      | _, _ => throw "bad type filter"
  let opt (k : String) : Except String (Option Id) := match getOpt j k with
    | none => pure none
    | some v => some <$> parseIdJ v
  pure { shape, home := ← opt "home", type := ty, subject := ← opt "subject",
         object := ← match getOpt j "object" with | none => pure none | some v => some <$> parseTerm v,
         memberOf := ← opt "memberOf" }

def arrOr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (Json.arr a) => a
  | _ => #[]

def parseTypedQ (j : Json) : Except String TypedQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, context := ← parseIdJ (← j.getObjVal? "context"),
         term := ← parseTerm (← j.getObjVal? "term"), type := ← parseIdJ (← j.getObjVal? "type") }

def parseMatchQ (j : Json) : Except String MatchQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, pattern := ← (← j.getObjVal? "pattern").getStr?,
         input := ← (← j.getObjVal? "input").getStr? }

def parseCheckerName (j : Json) : Except String String := do
  let n ← j.getStr?
  unless checkerNames.contains n do throw s!"unknown checker {n}"
  pure n

/-- The format 2 entries of one commit object. -/
def parseCommitQ (c : Json) : Except String CommitQ := do
  let checker ← match getOpt c "checker" with
    | none => pure none
    | some n => some <$> parseCheckerName n
  let typed ← (arrOr c "typed").toList.mapM parseTypedQ
  let matchQs ← (arrOr c "matches").toList.mapM parseMatchQ
  let affected ← match getOpt c "affected" with
    | none => pure false
    | some b => b.getBool?
  pure { checker, typed, matchQs, affected }

def parseRequest (j : Json) : Except String Request := do
  let fmt ← (← j.getObjVal? "format").getNat?
  unless formatVersions.contains fmt do throw s!"unknown format {fmt}"
  let hash ← match getOpt j "hash" with
    | none => pure "blake3"
    | some h => do
      let n ← h.getStr?
      if (hashNamed n).isNone then throw s!"unknown hash {n}"
      pure n
  let checker ← match getOpt j "checker" with
    | none => pure "none"
    | some n => parseCheckerName n
  let cs := (arrOr j "commits").toList
  let commits ← cs.mapM fun c => do
    let d ← (arrOr c "delta").toList.mapM parseOp
    pure (d, ← parseInt (← c.getObjVal? "tx"))
  let queries ← cs.mapM parseCommitQ
  if fmt == 1 && ((getOpt j "checker").isSome || queries.any (!·.isDefault)) then
    throw "format 1 request with format 2 entries"
  let scans ← (arrOr j "scans").toList.mapM fun s => do
    pure { name := ← (← s.getObjVal? "name").getStr?, asOf := ← parseAsOf (← s.getObjVal? "asOf"),
           pattern := ← parsePattern (← s.getObjVal? "pattern") : ScanSpec }
  let lookups ← (arrOr j "lookups").toList.mapM fun l => do
    pure { name := ← (← l.getObjVal? "name").getStr?, asOf := ← parseAsOf (← l.getObjVal? "asOf"),
           id := ← parseIdJ (← l.getObjVal? "id") : LookupSpec }
  let decodes ← (arrOr j "decodes").toList.mapM fun d => do
    pure (← (← d.getObjVal? "name").getStr?, ← b64dec (← (← d.getObjVal? "bytes").getStr?))
  let codec ← (arrOr j "codec").toList.mapM fun c => do
    let call ← (← c.getObjVal? "call").getStr?
    unless codecCallNames.contains call do throw s!"unknown codec call {call}"
    pure { name := ← (← c.getObjVal? "name").getStr?, call,
           request := ← b64dec (← (← c.getObjVal? "request").getStr?),
           source := (getOpt c "source").bind (·.getStr?.toOption) : CodecCall }
  if fmt != 1 && !codec.isEmpty then throw "codec calls are format 1"
  pure { format := fmt, hash, checker, commits, queries := if fmt == 1 then [] else queries, scans, lookups, decodes,
         codec }

/-- Round trip check of the codec helpers. -/
example : True := trivial
#guard b64enc [] == "" && b64enc [0x66] == "Zg==" && b64enc [0x66, 0x6f] == "Zm8=" && b64enc [0x66, 0x6f, 0x6f] == "Zm9v"
#guard (b64dec "Zm9vYmFy").toOption == some "foobar".toUTF8.toList
#guard (parseIdHex (idHex ⟨70001⟩)).toOption == some ⟨70001⟩

end Metastrudel.Js
