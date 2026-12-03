import Metastrudel.Vectors
import Metastrudel.Export
import Metastrudel.CodecTests

/-!
# Codec test vectors

One vector per `query-codec` scenario that a codec call or a commit sequence
can show ([[openspec:query-codec#Codec test vectors]]). `metastrudel-ref gen`
writes each to `testvectors/v1/query-codec/<requirement>/<scenario>.json`.

A vector is a format 1 request: commits from a fresh store (the fixture
library, and encoded programs, which commit as ordinary asserts), the usual
scans and lookups, and codec calls. A call holds the exact ABI request bytes
(design D8), so a replay sends them through the ABI unchanged; its expected
reply is the status byte, the response bytes, and a readable summary (root
id, printed text, error code, ids). The Rust kernel replay ignores the codec
replies (task 9.2 replays them through the ABI).

Scenarios about the Rust runtime and the build are tests there instead: the
Layers of vocabulary Elements, append-only vocabulary ids, the import check,
`decodeClause` (not an ABI call), the decoded query interface, the runtime
lifecycle, the worker pool, marshalling of generated programs, and the vector
replay itself.
-/
namespace Metastrudel.CodecVectors

open Lean Metastrudel.Js Metastrudel.Query Metastrudel.Wire Metastrudel.Export Metastrudel.Sc


/-! ## Running codec calls -/

def runCall (c : CodecCall) : Bytes :=
  match c.call with
  | "parse" => parseReq c.request
  | "print" => printReq c.request
  | "encode" => encodeReq c.request
  | "decode" => decodeReq c.request
  | "clauses" => clausesReq c.request
  | "retract" => retractReq c.request
  | "echo" => echoReq c.request
  | _ => malformedReq

def errorAtJ : ErrorAt → Json
  | .none => Json.null
  | .pos l c => Json.mkObj [("line", (l : Nat)), ("col", (c : Nat))]
  | .id x => Json.str (Js.idHex x)

def localJ : Local → Json
  | .pred n k => Json.str s!"{n}/{k}"
  | .sym n => Json.str n

/-- The home a request names first, if any. -/
def homeOf (req : Bytes) : Option Id :=
  match decodeRequest req with
  | some (.id h :: _) => some h
  | _ => none

/-- What a reader needs from a response: the error, or the root id, text, ids
or count it carries. -/
def summary (req resp : Bytes) : List (String × Json) :=
  let h := (homeOf req).getD 0
  match resp, decodeRequest resp.tail with
  | _, some [.codecError e] =>
    [("error", Json.mkObj [("code", Json.str e.code.name), ("at", errorAtJ e.at_), ("detail", Json.str e.detail)])]
  | _, some [.program q, .locals ls, .hints hs] =>
    [("root", Json.str (Js.idHex (rootId blake3 h q))), ("locals", Json.arr (ls.map localJ).toArray),
     ("hints", Json.arr (hs.map Json.str).toArray)]
  | _, some [.program q, .locals ls] =>
    [("root", Json.str (Js.idHex (rootId blake3 h q))), ("locals", Json.arr (ls.map localJ).toArray)]
  | _, some [.newElements ns] =>
    [("root", match ns.find? (·.type == Q.Program) with
        | some n => Json.str (Js.idHex n.id)
        | none => Json.null), ("elements", (ns.length : Nat))]
  | _, some [.text t] => [("text", Json.str t)]
  | _, some [.ids is] => [("ids", idsJ is)]
  | _, some [.clauses cs] => [("clauses", (cs.length : Nat))]
  | _, _ => []

def callReplyJ (c : CodecCall) : Json :=
  let resp := runCall c
  Json.mkObj ([("status", toJson (resp.head?.getD 4).toNat), ("response", Json.str (b64enc resp))] ++
    summary c.request resp)

/-- `runRequest`, with the replies of the codec calls when there are any. -/
def runFull (r : Request) : Json :=
  let j := runRequest r
  if r.codec.isEmpty then j
  else j.setObjVal! "codec" (Json.mkObj (r.codec.map fun c => (c.name, callReplyJ c)))

/-! ## The fixture

Library L (and L2) with atom types owns and person, link types owner and
part_of (a `sub_of` Membership), the nodes team42, two alices and bob; the
name table names all but bob. -/

def L : Id := 70100
def L2 : Id := 70110
def owns : Id := 70101
def owner : Id := 70102
def person : Id := 70103
def team42 : Id := 70104
def alice1 : Id := 70105
def alice2 : Id := 70106
def partOf : Id := 70107
def bob : Id := 70108

def names : NameTable :=
  [("owns", owns, P.Type_), ("owner", owner, P.LinkType), ("person", person, P.Type_),
   ("team42", team42, P.Node), ("alice", alice1, P.Node), ("alice", alice2, P.Node),
   ("part_of", partOf, P.LinkType)]

def setup : Delta :=
  [atom L.raw 1 Q.Library.raw, atom L2.raw 1 Q.Library.raw, atom owns.raw 1 P.Type_.raw,
   atom owner.raw 1 P.LinkType.raw, atom person.raw 1 P.Type_.raw, atom team42.raw 1 P.Node.raw,
   atom alice1.raw 1 P.Node.raw, atom alice2.raw 1 P.Node.raw, atom partOf.raw 1 P.LinkType.raw,
   link 70109 1 P.sub_of.raw partOf.raw (ref P.Membership.raw), atom bob.raw 1 P.Node.raw]

/-! ## Calls -/

def reqB (ps : List Payload) : Bytes := (ps.map encodeWire).flatten

def compiled (text : String) (h : Id := L) (N : NameTable := names) : Option (Program × List Local × Hints) :=
  (parseNormalize blake3 N h text).toOption

def parseC (n text : String) (h : Id := L) (N : NameTable := names) : CodecCall :=
  ⟨n, "parse", reqB [.id h, .nameTable N, .text text], some text⟩

def encodeC (n : String) (q : Program) (ls : List Local) (h : Id := L) : CodecCall :=
  ⟨n, "encode", reqB [.id h, .program q, .locals ls], none⟩

def printC (n : String) (q : Program) (ls : List Local) (hs : Hints) (h : Id := L) (N : NameTable := names) :
    CodecCall :=
  ⟨n, "print", reqB [.id h, .nameTable N, .program q, .locals ls, .hints hs], none⟩

def decodeC (n : String) (root : Id) (es : List Element) (h : Id := L) : CodecCall :=
  ⟨n, "decode", reqB [.id h, .id root, .elements es], none⟩

def clausesC (n : String) (p : Id) (es : List Element) (h : Id := L) : CodecCall :=
  ⟨n, "clauses", reqB [.id h, .id p, .elements es], none⟩

def retractC (n : String) (root : Id) (es : List Element) (h : Id := L) : CodecCall :=
  ⟨n, "retract", reqB [.id h, .id root, .elements es], none⟩

/-- Parse a text, then encode and print what it normalises to (with its
hints, or none): calls `n`, `n.encode` and `n.print`. -/
def compileC (n text : String) (h : Id := L) (N : NameTable := names) (hints : Bool := true) : List CodecCall :=
  match compiled text h N with
  | some (q, ls, hs) =>
    [parseC n text h N, encodeC (n ++ ".encode") q ls h,
     printC (n ++ ".print") q ls (if hints then hs else hs.map fun _ => "") h N]
  | none => [parseC n text h N]

/-- The text `present` writes for a program, printed and then parsed again:
calls `n` (print) and `n.reparse`. -/
def printAndReparse (n : String) (q : Program) (ls : List Local) (h : Id := L) (N : NameTable := names) :
    List CodecCall :=
  [printC n q ls [] h N, parseC (n ++ ".reparse") (presentText blake3 N h ls [] q) h N]

/-- The asserts of a text's encoding (empty if it does not normalise). -/
def progDelta (text : String) (h : Id := L) (N : NameTable := names) : Delta :=
  match compiled text h N with
  | some (q, ls, _) => asserts (encode blake3 h q ls)
  | none => []

def rootOf (text : String) (h : Id := L) (N : NameTable := names) : Id :=
  match compiled text h N with
  | some (q, _, _) => rootId blake3 h q
  | none => 0

def firstClauseId (text : String) (h : Id := L) : Id :=
  match compiled text h with
  | some (q, _, _) => clauseId blake3 h (q.clauses.headD default)
  | none => 0

/-- The Delta of `retractProgram` for `root` on the live Elements of `h`. -/
def retractDelta (g : Graph) (root : Id) (h : Id := L) : Delta :=
  (retractProgram blake3 h root (homed g h)).toOption.getD []

/-! ## Vectors -/

/-- A codec vector: commits, reads, and codec calls built from the graph
after the first `k` commits (`gAt k`). -/
structure CV where
  requirement : String
  scenario : String
  commits : List (Delta × Timestamp) := []
  scans : List ScanSpec := []
  lookups : List LookupSpec := []
  calls : (Nat → Graph) → List CodecCall := fun _ => []

def CV.named (v : CV) : Vectors.Named :=
  let gAt (k : Nat) : Graph := (Sc.run (v.commits.take k)).1
  ⟨"query-codec", v.requirement, v.scenario,
    { commits := v.commits, scans := v.scans, lookups := v.lookups, codec := v.calls gAt }⟩

def cv (req scen : String) (calls : List CodecCall) : CV := { requirement := req, scenario := scen, calls := fun _ => calls }

def scanP (name : String) (p : ScanPattern) : ScanSpec := ⟨name, ⟨none, none⟩, p⟩
def lookId (name : String) (x : Id) : LookupSpec := ⟨name, ⟨none, none⟩, x⟩

def ownersText : String := "owners X :- owns E, owner E X."
def hypText : String := "p X :- (q X :- r X) => s X."
def blocksText : String :=
  "p X Y :- (a X ; b X, c X), not (d X), pi z\\ e z X, M |- person Y, el Y _ owns _ _, X != 1."

/-- The five programs of `golden-query-ids.json`, in home L. -/
def golden : List (String × String) :=
  [("owners", ownersText),
   ("reach", "reach X Y :- edge X Y.\nreach X Z :- edge X Y, reach Y Z."),
   ("blocks", "p X :- (a X ; b X, c X), not (d X)."),
   ("scoped", "q1 M X :- M |- (person X)."),
   ("ad-hoc", "?- el E _ owns _ _, E != team42.")]

def goldenJ : Json :=
  Json.mkObj [("format", (formatVersion : Nat)), ("hash", Json.str "blake3"), ("home", Json.str (Js.idHex L)),
    ("programs", Json.arr (golden.map fun (n, t) =>
      Json.mkObj [("name", Json.str n), ("text", Json.str t), ("root", Json.str (Js.idHex (rootOf t)))]).toArray)]

open Metastrudel.Query.CodecTests in
-- @tg: implements:: [[openspec:query-codec#Codec test vectors]]
def all : List CV := [
  -- Shipped q: vocabulary
  { requirement := "Shipped q: vocabulary", scenario := "Fresh store has the q: vocabulary",
    scans := [Vectors.lastAll] },
  { requirement := "Shipped q: vocabulary", scenario := "Vocabulary ids are the same in every store",
    lookups := [lookId "q:Call" 32772, lookId "q:Call-arg-pos" 33123] },
  { requirement := "Shipped q: vocabulary", scenario := "Hypothetical clause type is shipped",
    lookups := [lookId "q:HypClause" 32788, lookId "sub_of" 33037, lookId "head" 33127, lookId "body" 33128] },
  -- Program and clause structure
  { requirement := "Program and clause structure", scenario := "A clause is a context of its goals",
    commits := [(setup, 100), (progDelta ownersText, 200)],
    scans := [scanP "members" { memberOf := some (firstClauseId ownersText) }],
    calls := fun _ => compileC "owners" ownersText },
  cv "Program and clause structure" "Goal order is identity"
    (compileC "ab" "p X :- a X, b X." ++ compileC "ba" "p X :- b X, a X."),
  cv "Program and clause structure" "Empty body" (compileC "fact" "p 1."),
  -- Goal blocks
  cv "Goal blocks" "Disjunction branches" (compileC "or" "p X :- (a X ; b X, c X)."),
  cv "Goal blocks" "Hypothetical clause" (compileC "hyp" hypText),
  cv "Goal blocks" "Assumed clause in the wrong type" [decodeC "decode" wrongAssume.2.1 wrongAssume.1],
  -- Match atoms
  cv "Match atoms" "Link-type sugar matches subtypes" (compileC "membership" "p M X :- meta.membership M X."),
  cv "Match atoms" "Full element pattern is exact" (compileC "el" "p E H S O :- el E H owns S O."),
  cv "Match atoms" "Wildcard slot" (compileC "el" "p E :- el E _ owns _ _."),
  -- Call atoms and argument positions
  cv "Call atoms and argument positions" "Argument order is identity"
    (compileC "xy" "p X Y :- reach X Y." ++ compileC "yx" "p X Y :- reach Y X."),
  cv "Call atoms and argument positions" "Comparison is a builtin Call" (compileC "neq" "p N :- N != \"\"."),
  -- Terms are nodes
  { requirement := "Terms are nodes", scenario := "A constant is shared within a home",
    commits := [(setup, 100), (progDelta "a E :- el E _ owns _ _.", 200), (progDelta "b X :- owns X.", 300)],
    scans := [scanP "consts" { home := some L, type := some (.exact Q.Const) }],
    calls := fun _ => compileC "a" "a E :- el E _ owns _ _." ++ compileC "b" "b X :- owns X." },
  { requirement := "Terms are nodes", scenario := "A query over queries",
    commits := [(setup, 100), (progDelta "p X :- q X.", 200),
      (progDelta s!"m X :- n X (metastrudel.ref \"{Js.idHex (varId blake3 L 0)}\").", 300)],
    calls := fun gAt =>
      compileC "meta" s!"m X :- n X (metastrudel.ref \"{Js.idHex (varId blake3 L 0)}\")." ++
      [decodeC "decode" (rootOf s!"m X :- n X (metastrudel.ref \"{Js.idHex (varId blake3 L 0)}\").") (homed (gAt 3) L)] },
  cv "Terms are nodes" "List terms" (compileC "list" "len [A, B] 2."),
  -- Values
  cv "Value syntax" "Float is rejected" [parseC "float" "price X 1.5."],
  cv "Value syntax" "Out-of-range Int" [parseC "int" "age X 9223372036854775808."],
  cv "Int and Bool payloads" "Negative Int prints in tagged form" (compileC "neg" "delta X (metastrudel.int \"-5\")."),
  cv "Int and Bool payloads" "Bool payload"
    (compileC "true" "active X (metastrudel.bool \"true\")." ++ [parseC "yes" "active X (metastrudel.bool \"yes\")."]),
  cv "Dec payload" "Dec is normalised" (compileC "dec" "price X (metastrudel.dec \"1.50\")."),
  cv "Dec payload" "Dec with a leading zero is rejected" [parseC "dec" "price X (metastrudel.dec \"01.5\")."],
  cv "Bytes and Iri payloads" "Bytes are lowercase hex"
    (compileC "lower" "blob X (metastrudel.bytes \"00ff\")." ++ [parseC "upper" "blob X (metastrudel.bytes \"00FF\")."]),
  cv "Bytes and Iri payloads" "Empty Iri is rejected" [parseC "iri" "see X (metastrudel.iri \"\")."],
  cv "Time and Duration payloads" "Time payload"
    (compileC "native" "at X (metastrudel.time 1735689600000000)." ++ compileC "negative" "at X (metastrudel.time \"-1\")."),
  -- Sugar
  cv "Match and typing sugar" "Typing sugar in scope" (compileC "scoped" "q1 M X :- M |- (person X)."),
  cv "Match and typing sugar" "Both type slots in the explicit form" [parseC "both" "?- q.match E _ owns owns _ _ _."],
  cv "Match and typing sugar" "Wrong arity for a type" [parseC "arity" "?- person X Y."],
  cv "The scope constant q.here" "q.here is left for evaluation" (compileC "adult" "adult X :- person X."),
  cv "Goal sugar" "Fact written with true" (compileC "true" "p 1 :- true." ++ compileC "fact" "p 1."),
  -- Printing
  cv "Canonical printing" "Sugar is not printed back" (compileC "not" "p X :- \\+ owner X _." (hints := false)),
  cv "Canonical printing" "Unnamed predicate prints in explicit form"
    (printAndReparse "print" ⟨[.mk (localId blake3 L (.pred "p" 0)) [] [.call 70999 [.val (.int 1)]]]⟩ [.pred "p" 0]),
  cv "Canonical printing" "Call of a type prints explicitly"
    (printAndReparse "print" ⟨[.mk (localId blake3 L (.pred "p" 1)) [.var 0] [.call person [.var 0]]]⟩ [.pred "p" 1]),
  -- Names
  cv "Name resolution" "Unknown constant" [parseC "active" "status X active."],
  cv "Name resolution" "Printing falls back to an explicit id"
    (printAndReparse "print" ⟨[.mk (localId blake3 L (.pred "p" 1)) [.var 0] [.call 32903 [.var 0, .const bob]]]⟩
      [.pred "p" 1]),
  cv "Predicates are created on use" "A new predicate name is created" (compileC "reahc" "p X :- reahc X Y."),
  cv "Name table" "Name from the library" (compileC "team" "in_team X :- meta.membership team42 X."),
  cv "Name table" "Ambiguous name" [parseC "alice" "p X :- q X alice."],
  cv "Predicates and function symbols" "One predicate per name and arity"
    (compileC "a" "a X Y :- reach X Y." ++ compileC "b" "b X Y :- reach X Y." ++ compileC "c" "c X :- reach X."),
  cv "Clause heads" "Type as a clause head" [parseC "head" "person X :- employee X."],
  cv "Clause heads" "of as a clause head" [parseC "head" "of S X person :- employee X."],
  -- Alpha-normal form
  cv "Alpha-normal form" "Renaming variables keeps the id"
    (compileC "x" ownersText ++ compileC "y" "owners Y :- owns F, owner F Y."),
  cv "Alpha-normal form" "Binders are numbered where they stand" (compileC "pi" "p X :- pi y\\ q X y."),
  cv "Alpha-normal form" "Non-canonical numbering is rejected"
    (let q : Program := ⟨[.mk (P "p" 1) [.var 1] []]⟩
     [decodeC "decode" (rootId blake3 L q) (els L q [pred "p" 1])]),
  cv "Encodable programs" "Normalised programs are encodable" (compileC "owners" ownersText ++ compileC "blocks" blocksText),
  { requirement := "Program locals", scenario := "Locals are decoded",
    commits := [(setup, 100), (progDelta ownersText, 200)],
    calls := fun gAt => [decodeC "decode" (rootOf ownersText) (homed (gAt 2) L)] },
  cv "Encoding checks its input" "Hand-built program with a Value subject"
    [encodeC "encode" ⟨[.mk (localId blake3 L (.pred "owners" 1)) [.var 0]
      [.match_ ⟨none, none, none, some (.val (.int 5)), some (.var 0), false, none⟩]]⟩ [.pred "owners" 1]],
  -- Ids
  cv "Query content ids" "Golden query ids are stable" (golden.flatMap fun (n, t) => compileC n t),
  cv "Query content ids" "Same program in two libraries" (compileC "l1" ownersText ++ compileC "l2" ownersText L2),
  cv "Root ids are injective" "Different programs, different roots"
    (compileC "a" "p X :- a X." ++ compileC "b" "p X :- b X."),
  -- Decode
  { requirement := "Decode inverts encode", scenario := "Round trip",
    commits := [(setup, 100), (progDelta blocksText, 200)],
    calls := fun gAt => [decodeC "decode" (rootOf blocksText) (homed (gAt 2) L)] },
  { requirement := "Decode inverts encode", scenario := "Extra elements are ignored",
    commits := [(setup, 100), (progDelta ownersText, 200), (progDelta blocksText, 300)],
    calls := fun gAt => [decodeC "decode" (rootOf ownersText) (homed (gAt 3) L)] },
  { requirement := "Decode rejects malformed graphs", scenario := "Missing node",
    commits := [(setup, 100), (progDelta ownersText, 200)],
    calls := fun gAt => [decodeC "decode" (rootOf ownersText)
      ((homed (gAt 2) L).filter (·.id != varId blake3 L 1))] },
  cv "Decode rejects malformed graphs" "Gap in positions" [decodeC "decode" gapCall.2.1 gapCall.1],
  cv "Decode rejects malformed graphs" "Node with a wrong id"
    (let q : Program := ⟨[.mk (P "p" 1) [v 0] []]⟩
     let x := varId blake3 L 0
     let mv (y : Id) : Id := if y == x then 70950 else y
     let g := (els L q [pred "p" 1]).map fun e =>
       { e with id := mv e.id, link := e.link.map fun (s, o) => (mv s, match o with | .ref y => .ref (mv y) | o => o) }
     [decodeC "decode" ((g.find? (·.type == Q.Program)).map (·.id) |>.getD 0) g]),
  cv "Decode rejects malformed graphs" "Node of another home"
    (let H := blake3
     let other : Program := ⟨[.mk (localId H L2 (.pred "t" 1)) [v 0] [.call 32898 [.const 32900, v 0, .const owns]]]⟩
     let k2 := constId H L2 owns
     let cEs := [refE Q.pred 32898, ⟨Q.arg, .ref (constId H L 32900), [posE 1]⟩,
       ⟨Q.arg, .ref (varId H L 0), [posE 2]⟩, ⟨Q.arg, .ref k2, [posE 3]⟩]
     let c := contentId H L Q.Call cEs
     let clEs := [refE Q.head (goalId H L (.call (P "p" 1) [v 0])), refAt Q.body c 1]
     let cl := contentId H L Q.Clause clEs
     let rootEs := [refAt Q.clause cl 1]
     let es := nodeEls H L Q.Program rootEs ++ nodeEls H L Q.Clause clEs ++ callEls H L (P "p" 1) [v 0] ++
       nodeEls H L Q.Call cEs ++ constEls H L 32900 ++ localEls H L (pred "p" 1)
     [decodeC "decode" (contentId H L Q.Program rootEs) (es.map toElement ++ els L2 other [.pred "t" 1])]),
  cv "Decode rejects malformed graphs" "Both type slots are rejected"
    (let H := blake3
     let mEs := [⟨Q.type_, .ref (constId H L owns), []⟩, ⟨Q.isa, .ref (constId H L owns), []⟩]
     let m := contentId H L Q.Match mEs
     let clEs := [refE Q.head (goalId H L (.call (P "p" 1) [v 0])), refAt Q.body m 1]
     let cl := contentId H L Q.Clause clEs
     let rootEs := [refAt Q.clause cl 1]
     let es := nodeEls H L Q.Program rootEs ++ nodeEls H L Q.Clause clEs ++ callEls H L (P "p" 1) [v 0] ++
       nodeEls H L Q.Match mEs ++ constEls H L owns ++ localEls H L (pred "p" 1)
     [decodeC "decode" (contentId H L Q.Program rootEs) (es.map toElement)]),
  -- Surface
  cv "Surface round trip" "Text survives a round trip"
    (compileC "owners" ownersText ++
      (match compiled ownersText with
       | some (q, ls, hs) => [parseC "owners.reparse" (presentText blake3 names L ls (hs.map some) q)]
       | none => [])),
  cv "Surface round trip" "Printing without hints" (compileC "len" "len [A, B] 2." (hints := false)),
  cv "Surface round trip" "Shadowed library name"
    [printC "print" ⟨[.mk (localId blake3 L (.pred "p" 1)) [.var 0]
      [.call (localId blake3 L (.pred "owner" 2)) [.var 0, .var 0]]]⟩ [.pred "p" 1, .pred "owner" 2] []],
  cv "Variable name hints" "Parse returns one hint per clause" [parseC "parse" "p X :- q X Y. p Z :- r Z."],
  cv "Variable name hints" "Hints restore names" (compileC "owners" ownersText),
  cv "Variable name hints" "Shared clause keeps the first hint"
    (compileC "a" "p A :- q A." ++
      (match compiled "p B :- q B." with
       | some (q, ls, _) => [printC "b.print" q ls ["A"]]
       | none => [])),
  -- Unsupported
  cv "Unsupported constructs are rejected" "Mode declaration"
    [parseC "pred" "pred reach i:node, o:node.\nreach X Y :- edge X Y."],
  cv "Unsupported constructs are rejected" "Variable goal" [parseC "var" "call_it G :- G."],
  cv "Unsupported constructs are rejected" "Type declaration" [parseC "type" "p X.\ntype node type."],
  cv "Unsupported constructs are rejected" "Unknown builtin" [parseC "builtin" "p X :- name X."],
  -- Ad-hoc goals
  cv "Ad-hoc goals" "Goal with two variables" (compileC "goal" "?- owns E, owner E X."),
  cv "Ad-hoc goals" "Ad-hoc goal prints as a query"
    (compileC "goal" "?- owns E, owner E X." (hints := false) ++
      (match compiled "?- owns E, owner E X." with
       | some (q, ls, _) => [parseC "goal.reparse" (presentText blake3 names L ls [] q)]
       | none => [])),
  -- Committing stored programs
  { requirement := "Stored-query homes", scenario := "Second store of the same program",
    commits := [(setup, 100), (progDelta ownersText, 200), (progDelta "owners Y :- owns F, owner F Y.", 300)] },
  { requirement := "Encoded programs commit", scenario := "Commit of a new program",
    commits := [(setup, 100), (progDelta ownersText, 200)],
    scans := [scanP "library" { home := some L }],
    calls := fun _ => compileC "owners" ownersText },
  { requirement := "Encoded programs commit", scenario := "Dangling constant",
    commits := [(setup, 100), ([retract bob.raw], 200),
      (progDelta s!"p X :- q X (metastrudel.ref \"{Js.idHex bob}\").", 300)] },
  { requirement := "Stored queries are queryable", scenario := "Queries that touch a type",
    commits := [(setup, 100), (progDelta "a E :- el E _ owns _ _.", 200),
      (progDelta "b E X :- el E _ owns X _.", 300), (progDelta "c X :- person X.", 400)],
    scans := [scanP "targets" { type := some (.exact Q.target), object := some (.ref owns) },
              scanP "slots" { object := some (.ref (constId blake3 L owns)) }] },
  { requirement := "Stored-query validity", scenario := "Call without a predicate",
    commits := [(setup, 100), ([atom (Id.kindBit + 70990) L.raw Q.Call.raw], 200)] },
  { requirement := "Query references pin their targets", scenario := "A named element is pinned",
    commits := [(setup, 100), (progDelta ownersText, 200), ([retract owns.raw], 300)] },
  { requirement := "Retracting a stored query", scenario := "Retract a program, then its target",
    commits := [(setup, 100), (progDelta ownersText, 200),
      (retractDelta (Sc.run [(setup, 100), (progDelta ownersText, 200)]).1 (rootOf ownersText), 300),
      ([retract owns.raw], 400)],
    calls := fun gAt => [retractC "retract" (rootOf ownersText) (homed (gAt 2) L)] },
  { requirement := "Retracting a stored query", scenario := "Shared nodes stay",
    commits := [(setup, 100), (progDelta "p X :- q X.\np X :- r X.", 200), (progDelta "p X :- q X.", 300),
      (retractDelta (Sc.run [(setup, 100), (progDelta "p X :- q X.\np X :- r X.", 200),
        (progDelta "p X :- q X.", 300)]).1 (rootOf "p X :- q X.\np X :- r X."), 400)],
    calls := fun gAt => [decodeC "p2" (rootOf "p X :- q X.") (homed (gAt 4) L)] },
  { requirement := "Clauses of a predicate", scenario := "Hypothetical clause is not a rule",
    commits := [(setup, 100), (progDelta hypText, 200)],
    calls := fun gAt => [clausesC "q/1" (localId blake3 L (.pred "q" 1)) (homed (gAt 2) L)] },
  { requirement := "Clauses of a predicate", scenario := "Clauses of two programs",
    commits := [(setup, 100), (progDelta "reach X Y :- edge X Y.", 200),
      (progDelta "reach X Z :- edge X Y, reach Y Z.", 300)],
    calls := fun gAt => [clausesC "reach/2" (localId blake3 L (.pred "reach" 2)) (homed (gAt 3) L)] },
  -- ABI
  cv "Codec exported over the C ABI" "Encode through the ABI"
    (match compiled ownersText with
     | some (q, ls, _) => [encodeC "encode" q ls]
     | none => []),
  cv "ABI payloads and statuses" "Malformed request"
    [⟨"truncated", "decode", (reqB [.id L, .id (rootOf ownersText), .elements []]).dropLast, none⟩],
  cv "ABI payloads and statuses" "Codec error is returned as data" [parseC "float" "price X 1.5."],
  cv "ABI request limits" "Deep nesting is refused"
    [parseC "deep" ("p :- " ++ String.ofList (List.replicate 10000 '(') ++ "true" ++
      String.ofList (List.replicate 10000 ')') ++ ".")],
  cv "ABI request limits" "Unknown payload kind" [⟨"kind-200", "decode", [0x4D, 0x53, 0x51, 0x57, 1, 200], none⟩],
  cv "Codec error codes" "Value in a subject slot" [parseC "subject" "?- el E H T 5 O."]
]

/-! ## Checks -/

/-- The status of the first codec call of a vector with this scenario. -/
def statusOf (scen : String) (call : String) : Option Nat :=
  ((all.find? (·.scenario == scen)).map CV.named).bind fun n =>
    (n.request.codec.find? (·.name == call)).map fun c => ((runCall c).head?.getD 4).toNat

#guard all.length == 86
#guard statusOf "Encode through the ABI" "encode" == some 0
#guard statusOf "Float is rejected" "float" == some 1
#guard statusOf "Deep nesting is refused" "deep" == some 2
#guard statusOf "Unknown payload kind" "kind-200" == some 2
#guard statusOf "Malformed request" "truncated" == some 2
#guard statusOf "Shadowed library name" "print" == some 1
#guard statusOf "Hypothetical clause is not a rule" "q/1" == some 0
#guard statusOf "Retract a program, then its target" "retract" == some 0

end Metastrudel.CodecVectors
