import Metastrudel.Codec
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

Exported so far: `encode`, `decode`, `clauses` and `echo`. `parse` and `print`
wait for lean-elpi's parse-only AST and printer (task 4.1), and `retract` for
`retractProgram` (task 3.7).
-/
namespace Metastrudel.Export

open Metastrudel.Query Metastrudel.Wire

/-- The ABI version the shim and `metastrudel-lean-sys` check at load. -/
def abiVersion : UInt32 := 1

@[export metastrudel_abi_version_impl]
def abiVersionImpl (_ : Unit) : UInt32 := abiVersion

/-! ## Requests and responses -/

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

def respond (s : Status) (ps : List Payload) : Bytes :=
  s.byte :: (ps.map encodeWire).flatten

def malformedReq : Bytes := respond .malformed []

def codecErr (e : CodecError) : Bytes := respond .codecError [.codecError e]

/-! ## Why a program is not encodable

The ABI `encode` reports the first failing condition of `Encodable`, in the
order of [[openspec:query-codec#Encoding checks its input]]: `bad-slot`,
`bad-value`, `head-not-predicate`, `bad-arity`, and `too-large` for what is
left (nesting and the `2^32` bounds). -/

/-- One fact of a program that the conditions of `Encodable` look at. -/
inductive Item
  | slot (objectSlot : Bool) (s : Slot)
  | term (t : Query.Term)
  /-- A clause head; `top` for a program clause, not an assumed one. -/
  | head (top : Bool) (p : Id) (n : Nat)
  | call (p : Id) (n : Nat)

mutual
def termVals : Query.Term → List Value
  | .val v => [v]
  | .var _ | .const _ => []
  | .app _ args => termValsL args
  | .lam _ t => termVals t
def termValsL : List Query.Term → List Value
  | [] => []
  | t :: ts => termVals t ++ termValsL ts
end

mutual
def goalItems : Goal → List Item
  | .match_ m =>
    [(false, m.id), (false, m.home), (false, m.ty), (false, m.subject), (true, m.object)].filterMap
      fun (o, s?) => s?.map (.slot o)
  | .call p args => .call p args.length :: args.map .term
  | .or l r => goalItemsL l ++ goalItemsL r
  | .not b | .pi _ b | .sigma _ b => goalItemsL b
  | .hyp a b => clauseItemsL false a ++ goalItemsL b
  | .within s b => .slot false s :: goalItemsL b
def goalItemsL : List Goal → List Item
  | [] => []
  | g :: gs => goalItems g ++ goalItemsL gs
def clauseItems (top : Bool) : Clause → List Item
  | .mk p args body => .head top p args.length :: args.map .term ++ goalItemsL body
def clauseItemsL (top : Bool) : List Clause → List Item
  | [] => []
  | c :: cs => clauseItems top c ++ clauseItemsL top cs
end

/-- The first failing condition of `Encodable`, or `none` when it holds. -/
def encodeError (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Option CodecError :=
  if isEncodable H h ls q then none else
  let items := clauseItemsL true q.clauses
  let localPred (p : Id) := ls.any fun l => match l with
    | .pred _ _ => localId H h l == p
    | .sym _ => false
  let exempt (top : Bool) := top && adHoc q
  let err (c : CodecErrorCode) (d : String) : Option CodecError := some ⟨c, .none, d⟩
  if items.any (fun | .slot false (.val _) => true | _ => false) then
    err .badSlot "a Value outside a Match object slot"
  else if items.any (fun
      | .slot _ (.val v) => !v.inBounds
      | .term t => (termVals t).any (!·.inBounds)
      | _ => false) || q.refs.any (fun x => decide (2 ^ 128 ≤ x.raw)) then
    err .badValue "a Value or id out of bounds"
  else if items.any (fun | .head top p _ => !exempt top && !localPred p | _ => false) then
    err .headNotPredicate "a head that is not a predicate of the home"
  else if items.any (fun
      | .head top p n => !exempt top && !headOk H h ls p n
      | .call p n => !callOk H h ls p n
      | _ => false) then
    err .badArity "a head or Call with the wrong arity"
  else err .tooLarge "nesting or a count over its bound"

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

/-- Any payloads, written back (the marshalling test of the ABI). -/
def echoReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some ps => respond .ok ps
  | none => malformedReq

/-! ## Exports

Each runs its entry point inside `IO`, so an exception becomes status 4 and
nothing unwinds into C. -/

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
-- a decode error is status 1
#guard statusOf (decodeReq (req [.id lib, .id 1, .elements []])) == some 1
end

end Metastrudel.Export
