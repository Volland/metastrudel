import Metastrudel.Codec
import Metastrudel.Surface
import Metastrudel.Wire

/-!
# The codec ABI exports

The only module with `@[export]` ([[openspec:query-codec#Codec exported over the C ABI]]).
The C shim `lean/ffi/metastrudel.c` wraps each `metastrudel_*_impl` function in
a plain C signature over byte buffers and keeps the runtime lifecycle
(design D9).

A request is the concatenation of its payloads in the order of the function's
signature (design D8). Every `*_impl` takes the request bytes and returns one
status byte followed by the response payloads: 0 success, 1 codec error (one
`CodecError` payload), 2 malformed request, 4 internal failure (a Lean
exception, caught here). Status 3, runtime not ready, is the shim's. The hash
is blake3.

Exported: `parse`, `print`, `encode`, `decode`, `clauses`, `heads`, `retract` and `echo`.
-/
namespace Metastrudel.Export

open Metastrudel.Query Metastrudel.Wire

/-- The ABI version the shim and `metastrudel-lean-sys` check at load. -/
def abiVersion : UInt32 := 1

@[export metastrudel_abi_version_impl]
def abiVersionImpl (_ : Unit) : UInt32 := abiVersion

/-! ## Requests and responses -/

-- @tg: implements:: [[openspec:query-codec#ABI request limits]]
/-- The payloads of a request, in order, filling the whole buffer, within the
request bound. Each payload consumes at least its 6 header bytes, so the walk
takes at most `|b|` steps. -/
def decodeRequest (b : Bytes) : Option (List Payload) :=
  if b.length ≤ maxRequest then go b.length b else none
where
  go : Nat → Bytes → Option (List Payload)
    | _, [] => some []
    | 0, _ => none
    | n + 1, b => match decPayload b with
      | some (p, r) => if r.length < b.length then (go n r).map (p :: ·) else none
      | none => none

inductive Status
  | ok | codecError | malformed | internal

def Status.byte : Status → UInt8
  | .ok => 0 | .codecError => 1 | .malformed => 2 | .internal => 4

-- @tg: implements:: [[openspec:query-codec#ABI payloads and statuses]]
def respond (s : Status) (ps : List Payload) : Bytes :=
  s.byte :: (ps.map encodeWire).flatten

def malformedReq : Bytes := respond .malformed []

def codecErr (e : CodecError) : Bytes := respond .codecError [.codecError e]

/-! ## Entry points (pure) -/

-- @tg: implements:: [[openspec:query-codec#Encoding checks its input]]
/-- `[id h, program q, locals ls]` → `[newElements]`. -/
def encodeReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .program q, .locals ls] =>
    match encodeError blake3 h ls q with
    | some e => codecErr e
    | none =>
      if isLocalsOk blake3 h ls q then respond .ok [.newElements (encode blake3 h q ls)]
      else malformedReq
  | _ => malformedReq

/-- `[id h, id root, elements g]` → `[program, locals]`. -/
def decodeReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .id root, .elements g] =>
    match decodeAll blake3 h root g with
    | .ok (q, ls) => respond .ok [.program q, .locals ls]
    | .error e => codecErr e
  | _ => malformedReq

/-- `[id h, id p, elements g]` → `[clauses]`. -/
def clausesReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .id p, .elements g] =>
    match clausesOf blake3 h p g with
    | .ok cs => respond .ok [.clauses cs]
    | .error e => codecErr e
  | _ => malformedReq

-- @tg: implements:: [[openspec:query-codec#Clause heads of a home]]
/-- `[id h, elements g]` → `[ids xs, ids ps]`: the `clauseHeads` of `h`, the
`q:Clause` ids in id order and, at the same positions, the predicates their
heads Call. Never status 1. -/
def headsReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .elements g] =>
    let hs := clauseHeads blake3 h g
    respond .ok [.ids (hs.map (·.1)), .ids (hs.map (·.2))]
  | _ => malformedReq

-- @tg: implements:: [[openspec:query-codec#Retracting a stored query]]
/-- `[id h, id root, elements g]` → `[ids]`: the retracts of `retractProgram`,
root first. -/
def retractReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .id root, .elements g] =>
    match retractProgram blake3 h root g with
    | .ok d => respond .ok [.ids (d.filterMap fun | .retract i => some i | .assert _ => none)]
    | .error e => codecErr e
  | _ => malformedReq

-- @tg: implements:: [[openspec:query-codec#Variable name hints]]
/-- `[id h, nameTable N, text]` → `[program, locals, hints]`: parse, then normalise. -/
def parseReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .nameTable n, .text t] =>
    -- nesting past maxDepth is refused before the Host parser runs: status 2
    if (bracketScan t maxDepth).isSome then malformedReq else
    match parseNormalize blake3 n h t with
    | .ok (q, ls, hs) => respond .ok [.program q, .locals ls, .hints hs]
    | .error e => codecErr e
  | _ => malformedReq

-- @tg: implements:: [[openspec:query-codec#Canonical printing]]
/-- `[id h, nameTable N, program q, locals ls, hints hs]` → `[text]`: `present`
then the Host printer, an empty hint meaning none. A program that is not
`Normal` or not `Encodable`, or has no surface spelling (`presentError`), is
status 1; locals that are not `LocalsOk` are status 2, as in `encode`. -/
def printReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.id h, .nameTable n, .program q, .locals ls, .hints hs] =>
    if !q.isNormal then codecErr ⟨.nonCanonical, .none, "the program is not in normal form"⟩ else
    match encodeError blake3 h ls q with
    | some e => codecErr e
    | none =>
      if !isLocalsOk blake3 h ls q then malformedReq else
      match presentError blake3 n h ls q with
      | some e => codecErr e
      | none =>
        let hints := hs.map fun s => if s.isEmpty then none else some s
        respond .ok [.text (presentText blake3 n h ls hints q)]
  | _ => malformedReq

/-- Any payloads, written back (the marshalling test of the ABI). -/
def echoReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some ps => respond .ok ps
  | none => malformedReq

/-! ## Exports

Each runs its entry point inside `IO`, so an exception becomes status 4 and
nothing unwinds into C. -/

-- @tg: implements:: [[openspec:query-codec#Codec exported over the C ABI]]
def guarded (f : Bytes → Bytes) (req : ByteArray) : IO ByteArray := do
  try
    let out := f req.data.toList
    return ⟨out.toArray⟩
  catch _ =>
    return ⟨#[Status.internal.byte]⟩

@[export metastrudel_encode_impl]
def encodeImpl (req : ByteArray) : IO ByteArray := guarded encodeReq req

@[export metastrudel_decode_impl]
def decodeImpl (req : ByteArray) : IO ByteArray := guarded decodeReq req

@[export metastrudel_clauses_impl]
def clausesImpl (req : ByteArray) : IO ByteArray := guarded clausesReq req

@[export metastrudel_heads_impl]
def headsImpl (req : ByteArray) : IO ByteArray := guarded headsReq req

@[export metastrudel_parse_impl]
def parseImpl (req : ByteArray) : IO ByteArray := guarded parseReq req

@[export metastrudel_print_impl]
def printImpl (req : ByteArray) : IO ByteArray := guarded printReq req

@[export metastrudel_retract_impl]
def retractImpl (req : ByteArray) : IO ByteArray := guarded retractReq req

@[export metastrudel_echo_impl]
def echoImpl (req : ByteArray) : IO ByteArray := guarded echoReq req

/-! ## Checks -/

section
open Examples

def req (ps : List Payload) : Bytes := (ps.map encodeWire).flatten
def statusOf (b : Bytes) : Option UInt8 := b.head?

def ownersL' : List Local := [ownersL, ownerL]

-- encode then decode through the request functions
#guard
  let out := encodeReq (req [.id lib, .program ownersQ, .locals ownersL'])
  out == respond .ok [.newElements (encode blake3 lib ownersQ ownersL')]
#guard
  let g := (encode blake3 lib ownersQ ownersL').map toElement
  decodeReq (req [.id lib, .id (rootId blake3 lib ownersQ), .elements g]) ==
    respond .ok [.program ownersQ, .locals ownersL']
-- Hand-built program with a Value subject: status 1 with bad-slot
#guard
  let q : Program := ⟨[.mk owners [.var 0]
    [.match_ ⟨none, none, none, some (.val (.int 5)), some (.var 0), false, none⟩]]⟩
  let out := encodeReq (req [.id lib, .program q, .locals [ownersL]])
  statusOf out == some 1 &&
  (match decodeRequest out.tail with
   | some [.codecError e] => e.code == .badSlot
   | _ => false)
-- the other conditions, in order
#guard
  let code (q : Program) (ls : List Local) : Option CodecErrorCode :=
    (encodeError blake3 lib ls q).map (·.code)
  code ⟨[.mk owners [.var 0] [.call owner [.var 0, .val (.int (2 ^ 63))]]]⟩ ownersL' == some .badValue &&
  code ⟨[.mk 32898 [.var 0, .var 1, .var 2] []]⟩ [] == some .headNotPredicate &&
  code ⟨[.mk owners [.var 0] [.call owner [.var 0]]]⟩ ownersL' == some .badArity &&
  code ⟨[.mk owners [.var 0] [.call 32903 [.var 0]]]⟩ [ownersL] == some .badArity &&
  code ownersQ ownersL' == none
-- LocalsOk fails: status 2
#guard statusOf (encodeReq (req [.id lib, .program ownersQ, .locals [ownerL, ownersL]])) == some 2
-- malformed requests: truncated, wrong shape, unknown kind
#guard statusOf (decodeReq [0x4D, 0x53, 0x51]) == some 2
#guard statusOf (decodeReq (req [.id lib])) == some 2
#guard statusOf (echoReq [0x4D, 0x53, 0x51, 0x57, 1, 200]) == some 2
-- echo writes payloads back
#guard echoReq (req [.id lib, .text "x"]) == 0 :: req [.id lib, .text "x"]
-- retract returns the ids to retract, root first; a non-program root is status 1
#guard
  let g := (encode blake3 lib ownersQ ownersL').map toElement
  match decodeRequest (retractReq (req [.id lib, .id (rootId blake3 lib ownersQ), .elements g])).tail with
  | some [.ids is] => is.head? == some (rootId blake3 lib ownersQ) && is.contains (varId blake3 lib 0)
  | _ => false
#guard statusOf (retractReq (req [.id lib, .id owns, .elements []])) == some 1
-- heads: each clause of the home with the predicate its head Calls, `of` included
#guard
  let ofQ : Program := ⟨[.mk 32898 [.var 0, .var 1, .var 2] []]⟩
  let g := (encode blake3 lib ownersQ ownersL' ++ encode blake3 lib ofQ []).map toElement
  let x := clauseId blake3 lib (ownersQ.clauses.headD default)
  let y := clauseId blake3 lib (ofQ.clauses.headD default)
  let xs := if x.raw ≤ y.raw then [x, y] else [y, x]
  headsReq (req [.id lib, .elements g]) ==
    respond .ok [.ids xs, .ids (xs.map fun z => if z == x then owners else 32898)]
#guard statusOf (headsReq (req [.id lib])) == some 2
-- print writes the text with the hints; an empty hint falls back to X0, X1, …
#guard printReq (req [.id lib, .nameTable [("owns", owns, P.Type_)], .program ownersQ, .locals ownersL',
    .hints ["X E"]]) == respond .ok [.text "owners X :- of q.here E owns, owner E X.\n"]
#guard printReq (req [.id lib, .nameTable [], .program ownersQ, .locals ownersL', .hints [""]]) ==
  respond .ok [.text "owners X0 :- of q.here X1 (metastrudel.ref \"000000000000000000000000000111d5\"), owner X1 X0.\n"]
-- not normal: status 1; locals not LocalsOk: status 2; no surface spelling: status 1
#guard statusOf (printReq (req [.id lib, .nameTable [], .program ⟨[.mk owners [.var 1] [.call owner [.var 1, .var 0]]]⟩,
  .locals ownersL', .hints []])) == some 1
#guard statusOf (printReq (req [.id lib, .nameTable [], .program ownersQ, .locals [ownerL, ownersL], .hints []])) == some 2
#guard statusOf (printReq (req [.id lib, .nameTable [("owner", owns, P.Type_)], .program ownersQ, .locals ownersL',
  .hints []])) == some 1
-- parse returns the program, its locals and hints; a syntax error is status 1
#guard
  match decodeRequest (parseReq (req [.id lib, .nameTable [("owns", owns, P.Type_)],
      .text "owners X :- owns E, owner E X."])).tail with
  | some [.program q, .locals ls, .hints hs] =>
    q == ownersQ && ls == [ownersL, ownerL] && hs == ["X E"]
  | _ => false
#guard statusOf (parseReq (req [.id lib, .nameTable [], .text "p ("])) == some 1
-- a decode error is status 1
#guard statusOf (decodeReq (req [.id lib, .id 1, .elements []])) == some 1
end

end Metastrudel.Export
