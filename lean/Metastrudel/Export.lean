import Metastrudel.Codec
import Metastrudel.Surface
import Metastrudel.Wire
import Metastrudel.Frontend.Bridge
import Metastrudel.Elpi.Solve
import Metastrudel.Cert.Check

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
  | ok | codecError | malformed | internal | frontendError

def Status.byte : Status → UInt8
  | .ok => 0 | .codecError => 1 | .malformed => 2 | .internal => 4 | .frontendError => 5

-- @tg: implements:: [[openspec:query-codec#ABI payloads and statuses]]
def respond (s : Status) (ps : List Payload) : Bytes :=
  s.byte :: (ps.map encodeWire).flatten

def malformedReq : Bytes := respond .malformed []

def codecErr (e : CodecError) : Bytes := respond .codecError [.codecError e]

def frontendErr (e : Frontend.FrontendError) : Bytes :=
  respond .frontendError (Frontend.Bridge.errorPayloads e)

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

/-! ## Front-end entry points (pure, design D2 of `add-query-frontends`) -/

/-- `[ids [lang], text src]` → `[text names]` (NUL-separated); a fault is status 5. -/
def frontendNamesReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.ids [lId], .text src] =>
    match Frontend.Bridge.langOf lId.raw with
    | none => malformedReq
    | some lang =>
      match Frontend.Bridge.namesOf lang src with
      | .ok ns => respond .ok [.text (Frontend.Bridge.joinNul ns)]
      | .error e => frontendErr e
  | _ => malformedReq

/-- `[ids [lang], text src]` → `[text printed]`: the source parsed and printed back; a fault is status 5. -/
def frontendPrintReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.ids [lId], .text src] =>
    match Frontend.Bridge.langOf lId.raw with
    | none => malformedReq
    | some lang =>
      match Frontend.Bridge.printOf lang src with
      | .ok t => respond .ok [.text t]
      | .error e => frontendErr e
  | _ => malformedReq

/-- `[ids [lang], id home, nameTable nt, ids valueClasses, text src]` →
`[program, locals, id entry, ids layout, text columns]`; a fault is status 5. -/
def frontendCompileReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.ids [lId], .id home, .nameTable nt, .ids vcs, .text src] =>
    match Frontend.Bridge.langOf lId.raw with
    | none => malformedReq
    | some lang =>
      let env : Frontend.Sparql.Env := { nt, valueClasses := vcs }
      match Frontend.Bridge.compileFor lang env blake3 home src with
      | .ok c => respond .ok (Frontend.Bridge.compiledPayloads c)
      | .error e => frontendErr e
  | _ => malformedReq

/-- `[ids [lang, home], nameTable nt, program q, locals ls, id entry, ids layout, text columns]` →
`[text rendered]`; outside the translation's image is status 5 (`not-expressible`). -/
def frontendRenderReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some (.ids [lId, home] :: .nameTable nt :: rest) =>
    match Frontend.Bridge.langOf lId.raw, Frontend.Bridge.compiledOfPayloads rest with
    | some lang, some c =>
      match Frontend.Bridge.renderFor lang blake3 home nt c with
      | .ok txt => respond .ok [.text txt]
      | .error e => frontendErr e
    | _, _ => malformedReq
  | _ => malformedReq

/-- `[ids [lang, n], clauses [⟨0, answerTerms, []⟩]]` → `[clauses [⟨0, rowTerms, []⟩]]`. -/
def frontendAssembleReq (b : Bytes) : Bytes :=
  match decodeRequest b with
  | some [.ids [lId, nId], .clauses [cl]] =>
    match Frontend.Bridge.langOf lId.raw, Frontend.Bridge.answerOfClause cl with
    | some lang, some answer =>
      let shape : Frontend.ResultShape :=
        ⟨(List.range nId.raw).map fun i => ("", i), lang⟩
      match Frontend.Bridge.assemble shape answer with
      | some row => respond .ok (Frontend.Bridge.rowPayloads row)
      | none => malformedReq
    | _, _ => malformedReq
  | _ => malformedReq

/-! ## lean-elpi solve sessions

`start`: `[ids [scopeKind, scope, pred, budget, tx] ++ optionally [callback, context, force], clauses [⟨0, args, []⟩], elements view, text extra]`
→ `[ids [ok], id handle, text message]`. A scope kind of 0 is All, 1 the Context `scope`; an
argument `var _` of the goal clause is an output and a `const`/`val` is bound; `view` is the
Elements of the graph the solve reads, `tx` the as-of; `extra` holds extra lean-elpi units, each
a name and a source separated by NUL (empty for none). The host predicates read the view
(`refBackend`); the Rust reasoner supplies its own host function instead (task 6.4).
`slice`: `[ids [handle, n]]` → `[ids [status, used], clauses [⟨0, answer, []⟩] or none, text message]`,
with status 0 solution, 1 paused, 2 exhausted, 3 out of fuel, 4 non-ground answer, 5 error.
`drop`: `[ids [handle]]` → `[]`. -/

open Metastrudel.Elpi in
def goalArgsOf (cl : Query.Clause) : Option (List (Option Term)) :=
  match cl with
  | .mk _ args _ => args.mapM fun
    | .var _ => some none
    | .const x => some (some (.ref x))
    | .val v => some (some (.val v))
    | _ => none

def splitUnits : List String → List (String × String)
  | n :: s :: rest => (n, s) :: splitUnits rest
  | _ => []

open Metastrudel.Elpi in
def solveStartReq (b : Bytes) : IO Bytes := do
  let fail (msg : String) : IO Bytes := pure (respond .ok [.ids [⟨0⟩], .id ⟨0⟩, .text msg])
  match decodeRequest b with
  | some (.ids (kind :: m :: pred :: budget :: tx :: host) :: .clauses [cl] :: .elements es :: .text extra :: rest) =>
    match goalArgsOf cl with
    | none => pure malformedReq
    | some args =>
      let scope : Scope := if kind.raw = 0 then .all else .ctx m
      let a : AsOf := .tx (Int.ofNat tx.raw)
      let goal : Query.Clause := .mk 0 (args.map fun _ => .var 0) [.call pred (args.map fun _ => .var 0)]
      -- clauses a checker supplies itself, not reached from a stored goal, come as a fifth payload
      let sup : List Datalog.RClause := match rest with
        | [.clauses cs] => cs.map fun c => ⟨⟨0⟩, c⟩
        | _ => []
      match Datalog.ruleBaseVWith (Eval.View es a) sup goal with
      | .error e => fail s!"the rule base does not decode: {repr e.code}"
      | .ok rb =>
        -- a callback and its context (two more ids) read the view through the host; none reads `es`
        let backend := match host with
          | cb :: ctx :: _ => externBackend cb.raw.toUSize ctx.raw.toUSize
          | _ => refBackend rb.program es a
        let force := match host with | [_, _, f] => f.raw ≠ 0 | _ => false
        let fn := hostFn backend
        match ← Solve.start fn rb scope pred args budget.raw (splitUnits (extra.splitOn "\x00")) force with
        | .ok h => pure (respond .ok [.ids [⟨1⟩], .id ⟨h⟩, .text ""])
        | .error msg => fail msg
  | _ => pure malformedReq

open Metastrudel.Elpi in
def solveSliceReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.ids [h, n]] =>
    let (o, used) ← Solve.slice h.raw n.raw
    let (status, answer, msg) : Nat × List Query.Clause × String := match o with
      | .solution ts => (0, [.mk 0 (ts.map fun
          | .ref x => .const x
          | .val v => .val v) []], "")
      | .paused => (1, [], "")
      | .exhausted => (2, [], "")
      | .outOfFuel => (3, [], "")
      | .nonGround => (4, [], "")
      | .error m => (5, [], m)
    pure (respond .ok [.ids [⟨status⟩, ⟨used⟩], .clauses answer, .text msg])
  | _ => pure malformedReq

open Metastrudel.Elpi in
def solveDropReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.ids [h]] => Solve.drop h.raw; pure (respond .ok [])
  | some [.ids [h, kind]] =>
    if kind.raw = 1 then Solve.dropLF h.raw else Solve.drop h.raw
    pure (respond .ok [])
  | _ => pure malformedReq

/- `startLF`: `[text signature, text hostFamilies, text facts]` → `[ids [ok], id handle, text message]`.
The families are separated by NUL, the facts by newlines, each `family constant constant …`.
`solveLF`: `[ids [handle, budget], text goal]` →
`[ids [status, used], text proof, text leaves, text bindings, text message]`, status 0 an answer,
1 no answer, 2 an error; leaves and bindings (`name=term`) are separated by NUL. -/
open Metastrudel.Elpi in
def solveStartLFReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.text sig, .text fams, .text facts] =>
    let hostFams := if fams.isEmpty then [] else fams.splitOn "\x00"
    let rows := (facts.splitOn "\n").filterMap fun l =>
      match (l.splitOn " ").filter (· ≠ "") with
      | f :: cs => some (f, cs)
      | [] => none
    match ← Solve.startLF sig hostFams rows with
    | .ok h => pure (respond .ok [.ids [⟨1⟩], .id ⟨h⟩, .text ""])
    | .error m => pure (respond .ok [.ids [⟨0⟩], .id ⟨0⟩, .text m])
  | _ => pure malformedReq

open Metastrudel.Elpi in
def solveLFReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.ids [h, budget], .text goal] =>
    match ← Solve.solveLF h.raw goal budget.raw with
    | .answer proof leaves bs used =>
      pure (respond .ok [.ids [⟨0⟩, ⟨used⟩], .text proof, .text ("\x00".intercalate leaves),
        .text ("\x00".intercalate (bs.map fun (n, t) => n ++ "=" ++ t)), .text ""])
    | .noAnswer => pure (respond .ok [.ids [⟨1⟩, ⟨0⟩], .text "", .text "", .text "", .text ""])
    | .error m => pure (respond .ok [.ids [⟨2⟩, ⟨0⟩], .text "", .text "", .text "", .text m])
  | _ => pure malformedReq

/- Certificates (add-certified-checking D8). `certCheck`: `[elements g, ids [horizon], text certHex]`
→ `[ids [status], text message]`, status 0 passed, 1 failed, 3 unverifiable, 2 malformed Certificate.
`certBuild`: `[elements g, text rules, text goal, ids [pred, ctx, carrier, refined, judgedAt, steps,
offlineN], text subjectHex]` → `[ids [status], text certHex or message]`, status 0 built, 1 no
answer, 2 failed. A Certificate crosses the ABI as hex text. -/
open Metastrudel.Cert Metastrudel.Check Metastrudel.Typing in
def certCheckReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.elements es, .ids [h], .text hex] =>
    match hexBytes hex with
    | none => pure (respond .ok [.ids [⟨2⟩], .text "the Certificate is not hex"])
    | some bs =>
      match decodeCert bs with
      | none => pure (respond .ok [.ids [⟨2⟩], .text "the Certificate does not decode"])
      | some c =>
        match ← checkCertificate es (h.raw : Int) c with
        | .passed => pure (respond .ok [.ids [⟨0⟩], .text "passed"])
        | .unverifiable w => pure (respond .ok [.ids [⟨3⟩], .text w])
        | .failed st m => pure (respond .ok [.ids [⟨1⟩], .text s!"{st.name}: {m}"])
  | _ => pure malformedReq

open Metastrudel.Cert Metastrudel.Check Metastrudel.Typing in
def certBuildReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.elements es, .text rules, .text goal, .ids [p, ctx, carrier, refined, t, steps, n], .text subj] =>
    match hexBytes subj with
    | none => pure (respond .ok [.ids [⟨2⟩], .text "the subject is not hex"])
    | some sb =>
      match decTerm sb with
      | some (s, []) =>
        let ob : Obligation := ⟨p, .offline n.raw, ctx, carrier, s, refined⟩
        let f := frame es ob
        match ← buildCertificate (lfPrelude ++ rules) ob (t.raw : Int) (frameDigest f) f goal steps.raw with
        | .certificate c _ => pure (respond .ok [.ids [⟨0⟩], .text (Metastrudel.Cert.bytesHex (encodeCert c))])
        | .noAnswer => pure (respond .ok [.ids [⟨1⟩], .text ""])
        | .failed m => pure (respond .ok [.ids [⟨2⟩], .text m])
      | _ => pure (respond .ok [.ids [⟨2⟩], .text "the subject does not decode"])
  | _ => pure malformedReq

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

def guardedIO (f : Bytes → IO Bytes) (req : ByteArray) : IO ByteArray := do
  try
    let out ← f req.data.toList
    return ⟨out.toArray⟩
  catch ex =>
    -- the status is all that crosses the ABI; the message goes to the log
    IO.eprintln s!"metastrudel: an entry point raised: {ex}"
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

-- @tg: implements:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host]]
@[export metastrudel_solve_start_impl]
def solveStartImpl (req : ByteArray) : IO ByteArray := guardedIO solveStartReq req

-- @tg: implements:: [[openspec:reasoning#Steps used are reported]]
@[export metastrudel_solve_slice_impl]
def solveSliceImpl (req : ByteArray) : IO ByteArray := guardedIO solveSliceReq req

-- @tg: implements:: [[openspec:reasoning#LF solve session]]
@[export metastrudel_solve_start_lf_impl]
def solveStartLFImpl (req : ByteArray) : IO ByteArray := guardedIO solveStartLFReq req

@[export metastrudel_solve_lf_impl]
def solveLFImpl (req : ByteArray) : IO ByteArray := guardedIO solveLFReq req

@[export metastrudel_solve_drop_impl]
def solveDropImpl (req : ByteArray) : IO ByteArray := guardedIO solveDropReq req

-- @tg: implements:: [[openspec:certified-checking#Certificates are checked by the Lean kernel]]
@[export metastrudel_cert_build_impl]
def certBuildImpl (req : ByteArray) : IO ByteArray := guardedIO certBuildReq req

@[export metastrudel_cert_check_impl]
def certCheckImpl (req : ByteArray) : IO ByteArray := guardedIO certCheckReq req

@[export metastrudel_frontend_names_impl]
def frontendNamesImpl (req : ByteArray) : IO ByteArray := guarded frontendNamesReq req

@[export metastrudel_frontend_print_impl]
def frontendPrintImpl (req : ByteArray) : IO ByteArray := guarded frontendPrintReq req

@[export metastrudel_frontend_compile_impl]
def frontendCompileImpl (req : ByteArray) : IO ByteArray := guarded frontendCompileReq req

@[export metastrudel_frontend_render_impl]
def frontendRenderImpl (req : ByteArray) : IO ByteArray := guarded frontendRenderReq req

@[export metastrudel_frontend_assemble_impl]
def frontendAssembleImpl (req : ByteArray) : IO ByteArray := guarded frontendAssembleReq req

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

-- front-end exports: decoding each export's output bytes gives the Lean value back
#guard
  let src := "SELECT ?x ?y WHERE { ?x ms:name ?y }"
  let out := frontendNamesReq (req [.ids [⟨0⟩], .text src])
  statusOf out == some 0 &&
  match decodeRequest out.tail with
  | some [.text t] => t.splitOn Frontend.Bridge.nul == ["name"]
  | _ => false
#guard
  let src := "SELECT ?x ?y WHERE { ?x ms:name ?y }"
  let nt : NameTable := [("name", ⟨2011⟩, P.Type_)]
  let expected := Frontend.Bridge.compileFor .sparql { nt } blake3 lib src
  let out := frontendCompileReq (req [.ids [⟨0⟩], .id lib, .nameTable nt, .ids [], .text src])
  statusOf out == some 0 &&
  match decodeRequest out.tail, expected with
  | some ps, .ok c => Frontend.Bridge.compiledOfPayloads ps == some c
  | _, _ => false
#guard
  let src := "MATCH (x:Person)-[:knows]->(y) RETURN x, y"
  let nt : NameTable := [("Person", ⟨2000⟩, P.Type_), ("knows", ⟨2010⟩, P.LinkType)]
  let expected := Frontend.Bridge.compileFor .cypher { nt } blake3 lib src
  let out := frontendCompileReq (req [.ids [⟨1⟩], .id lib, .nameTable nt, .ids [], .text src])
  statusOf out == some 0 &&
  match decodeRequest out.tail, expected with
  | some ps, .ok c => Frontend.Bridge.compiledOfPayloads ps == some c
  | _, _ => false
#guard
  let src := "CREATE (x:Person) RETURN x"
  let expected := Frontend.Bridge.compileFor .cypher {} blake3 lib src
  let out := frontendCompileReq (req [.ids [⟨1⟩], .id lib, .nameTable [], .ids [], .text src])
  statusOf out == some 5 &&
  match decodeRequest out.tail, expected with
  | some ps, .error e => Frontend.Bridge.errorOfPayloads ps == some e
  | _, _ => false
#guard
  let answer : List Term :=
    [.val (.bool true), .ref ⟨1001⟩, .val (.bool false), .val (.bool false),
     .val (.bool true), .val (.int 42)]
  let out := frontendAssembleReq (req (Frontend.Bridge.answerPayloads .sparql 3 answer))
  statusOf out == some 0 &&
  match decodeRequest out.tail with
  | some ps => Frontend.Bridge.rowOfPayloads ps == some [some (.ref ⟨1001⟩), none, some (.val (.int 42))]
  | _ => false
#guard
  let reachP : Id := ⟨90001⟩
  let recQ : Program := ⟨[.mk reachP [.var 0] [.call reachP [.var 0]]]⟩
  let c : Frontend.Compiled :=
    { program := recQ, entry := reachP, shape := ⟨[("x", 0)], .cypher⟩, modifiers := {}, locals := [] }
  let out := frontendRenderReq (req ([.ids [⟨1⟩, lib], .nameTable []] ++ Frontend.Bridge.compiledPayloads c))
  statusOf out == some 5 &&
  match decodeRequest out.tail with
  | some ps =>
    match Frontend.Bridge.errorOfPayloads ps with
    | some e => e.kind == .notExpressible && e.construct == some .recursion
    | none => false
  | _ => false
end

end Metastrudel.Export
