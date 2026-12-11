import Metastrudel.Elpi.Compile
import Metastrudel.Elpi.Scan
import Metastrudel.Datalog.Semantics
import Metastrudel.Wire
import Elpi.Host

/-!
# The host predicates of the lean-elpi reasoner

Design D7 of `add-reasoning`: lean-elpi reaches stored facts and Datalog relations
through six host predicates, each a `Elpi.Host.HostFn`:

* `metastrudel.scan Pat Elem`: `Pat` is `metastrudel.pat Scope Shape Isa` and `Elem` is
  `metastrudel.el Id Home Type Subject Object`; every Element of the scope with that shape
  whose bound slots agree is an answer. An atom has `metastrudel.none` as subject and
  object, so it unifies with `_` and with no bound term.
* `metastrudel.get Id Elem`: the visible Element with that id.
* `metastrudel.member Scope Id`: the Element is in the scope.
* `metastrudel.call Pred Scope Args`: the tuples of a relation in a scope, as a list.
* `metastrudel.lt A B` and `metastrudel.le A B`: M3's `cmp` on two Values.

The host functions are written over a `Backend`: the Rust reasoner supplies one that reads
its view (through `@[extern]` calls, with `Scan.lean`'s byte encoding), and `refBackend`
reads a graph and a rule base with `naive` and `ofB` of `Datalog/Semantics.lean`, so that
`metastrudel-ref` can judge a rule base that calls `datalog` predicates with no Rust in the
loop. An executable shell: functions here may be partial, and none panics.
-/
namespace Metastrudel.Elpi

open Elpi.Host (HostFn ResultTerm)
open Metastrudel.Query (ATerm idHex)
open Metastrudel.Datalog
open Metastrudel.Wire (decPayload encodeWire Payload)

/-! ## Terms -/

/-- A host value as a term of the clause AST; none for what has no AST form. -/
partial def toAst : ResultTerm → Option ATerm
  | .const n => some (.const n)
  | .app h args => (args.toList.mapM toAst).map (.app (.const h))
  | .int i => some (.int i)
  | .str s => some (.str s)
  | .float b => some (.float (Float.ofBits b))
  | _ => none

/-- A term of the clause AST as a host value; none for what a host value cannot hold. -/
partial def ofAst : ATerm → Option ResultTerm
  | .const n => some (.const n)
  | .app (.const h) args => (args.mapM ofAst).map fun xs => .app h xs.toArray
  | .int i => some (.int i)
  | .str s => some (.str s)
  | .float f => some (.float f.toBits)
  | _ => none

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The id `idHex` spells: 32 lowercase hex digits. -/
def idOfHex (s : String) : Option Id :=
  if s.length ≠ 32 then none else
  (s.toList.foldlM (fun acc c => (hexDigit c).map fun d => acc * 16 + d) 0).map fun n => ⟨n⟩

/-- A Term as a host value: a reference as `metastrudel.ref "<hex>"`, a Value in the normal
form `termOfValue` gives. -/
def resultOfTerm : Term → ResultTerm
  | .ref x => .app "metastrudel.ref" #[.str (idHex x)]
  | .val v => (ofAst (termOfValue v)).getD .unbound

/-- A host value as a Term, when it spells one. -/
def termOfResult : ResultTerm → Option Term
  | .app "metastrudel.ref" #[.str h] => (idOfHex h).map .ref
  | r => ((toAst r).bind valueOfTerm).map .val

def allConst : String := "metastrudel.all"
def noneConst : String := "metastrudel.none"

/-- The scope a host value names: `metastrudel.all` or a reference. -/
def scopeOfResult : ResultTerm → Option Scope
  | .const n => if n = allConst then some .all else none
  | r => match termOfResult r with
    | some (.ref m) => some (.ctx m)
    | _ => none

def idOfResult (r : ResultTerm) : Option Id :=
  match termOfResult r with
  | some (.ref x) => some x
  | _ => none

/-! ## Scan requests -/

/-- The error of a scope argument that names no scope. An unbound one is `scope-unbound`
([[openspec:reasoning#Reasoning errors]]): a scoped goal reached with its scope not yet bound. -/
def scopeError (pred : String) (sc : ResultTerm) : String :=
  match sc with
  | .unbound => s!"scope-unbound: {pred} was reached with its scope unbound"
  | _ => s!"{pred}: the scope is not metastrudel.all or an id: {sc}"

/-- What `metastrudel.scan` was asked: the pattern it can push into a scan, and the slots to
check on each Element it returns (the engine unifies the rest). -/
structure ScanAsk where
  pat : ScanPattern
  id : Option Id := none
  /-- A slot holds `metastrudel.all`: `q.here` written in a slot in scope All, which equals
  nothing ([[openspec:reasoning#q.here in a clause is the scope of the Call]]), so no Element
  can match. -/
  impossible : Bool := false

private def bound : ResultTerm → Bool
  | .unbound => false
  | _ => true

/-- Read the arguments of `metastrudel.scan`. A closure type (`metastrudel.isa T`) that is not
yet bound pushes no type filter, as an unbound closure slot of the Datalog semantics ranges
over the supertypes instead of filtering. -/
def scanAsk (pat el : ResultTerm) : Except String ScanAsk := do
  let .app "metastrudel.pat" #[sc, sh, isa] := pat
    | throw s!"metastrudel.scan: the pattern is not metastrudel.pat Scope Shape Isa: {pat}"
  let some scope := scopeOfResult sc
    | throw (scopeError "metastrudel.scan" sc)
  let shape ← match sh with
    | .const "metastrudel.atom" => pure (some Shape.atom)
    | .const "metastrudel.link" => pure (some Shape.link)
    | .unbound => pure none
    | _ => throw s!"metastrudel.scan: the shape is not metastrudel.atom or metastrudel.link: {sh}"
  let .app "metastrudel.el" #[i, h, t, s, o] := el
    | throw s!"metastrudel.scan: the element is not metastrudel.el Id Home Type Subject Object: {el}"
  let isAll (r : ResultTerm) : Bool := match r with | .const n => n == allConst | _ => false
  let ref? (r : ResultTerm) : Except String (Option Id) :=
    if !bound r || isAll r then pure none
    else match idOfResult r with
      | some x => pure (some x)
      | none => throw s!"metastrudel.scan: an id slot holds {r}"
  let ty ← match isa with
    | .app "metastrudel.isa" #[t'] => do
      match ← ref? t' with
      | some x => pure (some (TyFilter.withSubtypes x))
      | none => pure none
    | .const "metastrudel.exact" => do
      match ← ref? t with
      | some x => pure (some (TyFilter.exact x))
      | none => pure none
    | _ => throw s!"metastrudel.scan: the type filter is not metastrudel.isa T or metastrudel.exact: {isa}"
  let object ← if !bound o || isAll o then pure none else
    match termOfResult o with
    | some t => pure (some t)
    | none => match o with
      | .const n => if n = noneConst then pure none else throw s!"metastrudel.scan: an object slot holds {o}"
      | _ => throw s!"metastrudel.scan: an object slot holds {o}"
  return { pat := { shape, home := ← ref? h, type := ty, subject := ← ref? s, object,
                    memberOf := match scope with | .all => none | .ctx m => some m },
           id := ← ref? i
           impossible := [i, h, t, s, o].any isAll || (match isa with | .app _ #[t'] => isAll t' | _ => false) }

/-- An Element as the row `metastrudel.scan` and `metastrudel.get` answer. -/
def elemRow (e : Element) : ResultTerm :=
  let none' : ResultTerm := .const noneConst
  let (s, o) := match e.link with
    | none => (none', none')
    | some (s, o) => (resultOfTerm (.ref s), resultOfTerm o)
  .app "metastrudel.el" #[resultOfTerm (.ref e.id), resultOfTerm (.ref e.home),
    resultOfTerm (.ref e.type), s, o]

/-! ## The backend -/

/-- What the host predicates read. Every function may fail with a message, which ends the
solve (a host error, never zero rows). -/
structure Backend where
  scan : ScanPattern → IO (Except String (List Element))
  get : Id → IO (Except String (Option Element))
  member : Scope → Id → IO (Except String Bool)
  /-- The tuples of a predicate in a scope, those agreeing with the bound arguments. For the
  builtin `of` the scope is the Call's scope argument and the arguments are its two others. -/
  call : Id → Scope → List (Option Term) → IO (Except String (List (List Term)))

/-- Does a tuple agree with the bound arguments? -/
def agrees (args : List (Option Term)) (ts : List Term) : Bool :=
  args.length == ts.length && (args.zip ts).all fun (a, t) => match a with
    | some u => u == t
    | none => true

private def ok (rows : List (List ResultTerm)) : IO (Except String (Array (Array ResultTerm))) :=
  pure (.ok (rows.map List.toArray).toArray)

private def err {α} (msg : String) : IO (Except String α) := pure (.error msg)

-- @tg: implements:: [[openspec:reasoning#Host predicates for stored facts]]
-- @tg: implements:: [[openspec:reasoning#Datalog predicates are callable from lean-elpi]]
-- @tg: implements:: [[openspec:reasoning#Value comparisons agree across engines]]
/-- The six host predicates over a backend. -/
def hostFn (b : Backend) : HostFn := fun name args => do
  match name, args with
  | "metastrudel.scan", #[pat, el] =>
    match scanAsk pat el with
    | .error m => err m
    | .ok ask =>
      match ← b.scan ask.pat with
      | .error m => err m
      | .ok es =>
        if ask.impossible then ok []
        else ok ((es.filter fun e => ask.id.all (· == e.id)).map fun e => [elemRow e])
  | "metastrudel.get", #[i, _] =>
    match idOfResult i with
    | none => err s!"metastrudel.get: the id is not bound to an id: {i}"
    | some x =>
      match ← b.get x with
      | .error m => err m
      | .ok none => ok []
      | .ok (some e) => ok [[elemRow e]]
  | "metastrudel.member", #[sc, i] =>
    match scopeOfResult sc, idOfResult i with
    | some s, some x =>
      match ← b.member s x with
      | .error m => err m
      | .ok true => ok [[]]
      | .ok false => ok []
    | none, _ => err (scopeError "metastrudel.member" sc)
    | _, _ => err s!"metastrudel.member: the id must be bound: {i}"
  | "metastrudel.call", #[p, sc, as] =>
    match idOfResult p, scopeOfResult sc, as with
    | some pred, some s, .list xs =>
      let bound : List (Option Term) := xs.toList.map fun x => if x == .unbound then none else termOfResult x
      if (xs.toList.zip bound).any fun (x, t) => x != .unbound && t.isNone then
        err s!"metastrudel.call: an argument is not a Term: {as}"
      else
        match ← b.call pred s bound with
        | .error m => err m
        | .ok rows => ok ((rows.filter (agrees bound)).map fun ts => [.list (ts.map resultOfTerm).toArray])
    | _, none, _ => err (scopeError "metastrudel.call" sc)
    | _, _, _ => err s!"metastrudel.call: the predicate must be bound and the arguments a list: {p}, {as}"
  | "metastrudel.lt", #[x, y] => compare Eval.CmpOp.lt x y
  | "metastrudel.le", #[x, y] => compare Eval.CmpOp.le x y
  | _, _ => err s!"unknown host predicate {name} with {args.size} arguments"
where
  compare (op : Eval.CmpOp) (x y : ResultTerm) : IO (Except String (Array (Array ResultTerm))) :=
    match termOfResult x, termOfResult y with
    | some a, some c => if Eval.cmp op a c then ok [[]] else ok []
    | _, _ => err s!"a comparison needs two bound Terms: {x}, {y}"

/-! ## The host backend

The Rust reasoner serves the reads of a solve from its view. `Backend`'s four functions become
calls of one C function, `metastrudel_host_call(cb, ctx, kind, request)`, which calls the
callback `cb` Rust registered with the solve, handing it `ctx` (its solve context). The request
is bytes, and so is the answer: `[status][body]`, with status 0 a body, 1 a store fault (the solve
ends `failed`), 2 an error with its message as the body.

* kind 0, scan: the request is `encodeScan`; the body is a wire `elements` payload.
* kind 1, get: the request is `encId`; the body is a wire `elements` payload of at most one.
* kind 2, member: `[0 | 1 + encId scope] ++ encId x`; the body is one byte, 1 for a member.
* kind 3, call: the wire payloads `[ids [pred, scopeKind, scope], clauses [⟨0, args, []⟩]]`, an
  argument `var` being unbound; the body is a wire `clauses` payload, one clause per tuple. -/

@[extern "metastrudel_host_call"]
opaque hostCall (cb ctx : USize) (kind : UInt8) (req : @& ByteArray) : IO ByteArray

def termAsQuery : Term → Query.Term
  | .ref x => .const x
  | .val v => .val v

def queryAsTerm : Query.Term → Option Term
  | .const x => some (.ref x)
  | .val v => some (.val v)
  | _ => none

/-- A host message as text; bytes that are not UTF-8 give a placeholder, never a panic. -/
def utf8Message (b : Bytes) : String :=
  (String.fromUTF8? ⟨b.toArray⟩).getD "(a message that is not UTF-8)"

/-- One host call: the body of an answer with status 0, else the message. -/
def hostRequest (cb ctx : USize) (kind : UInt8) (req : Bytes) : IO (Except String Bytes) := do
  let out ← hostCall cb ctx kind ⟨req.toArray⟩
  match out.data.toList with
  | 0 :: body => return .ok body
  | 1 :: msg => return .error s!"store fault: {utf8Message msg}"
  | _ :: msg => return .error (utf8Message msg)
  | [] => return .error "the host answered nothing"

def elementsOf (body : Bytes) : Except String (List Element) :=
  match decPayload body with
  | some (.elements es, []) => .ok es
  | _ => .error "the host answered something that is not an elements payload"

-- @tg: implements:: [[openspec:reasoning#Host predicates for stored facts]]
/-- A backend whose reads call the Rust callback `cb` with the solve context `ctx`. -/
def externBackend (cb ctx : USize) : Backend where
  scan p := do
    match ← hostRequest cb ctx 0 (encodeScan p) with
    | .error m => return .error m
    | .ok body => return elementsOf body
  get x := do
    match ← hostRequest cb ctx 1 (encId x) with
    | .error m => return .error m
    | .ok body => return (elementsOf body).map List.head?
  member s x := do
    let sb := match s with | .all => [0] | .ctx m => 1 :: encId m
    match ← hostRequest cb ctx 2 (sb ++ encId x) with
    | .error m => return .error m
    | .ok [1] => return .ok true
    | .ok [0] => return .ok false
    | .ok _ => return .error "the host answered a malformed membership"
  call p s args := do
    let (kind, m) := match s with | .all => (0, 0) | .ctx m => (1, m.raw)
    let goal : Query.Clause := .mk 0 (args.map fun
      | some t => termAsQuery t
      | none => .var 0) []
    let req := encodeWire (.ids [p, ⟨kind⟩, ⟨m⟩]) ++ encodeWire (.clauses [goal])
    match ← hostRequest cb ctx 3 req with
    | .error m => return .error m
    | .ok body =>
      match decPayload body with
      | some (.clauses cs, []) =>
        match cs.mapM fun | .mk _ ts _ => ts.mapM queryAsTerm with
        | some rows => return .ok rows
        | none => return .error "the host answered a tuple that is not ground"
      | _ => return .error "the host answered something that is not a clauses payload"


/-! ## Declaring them -/

/-- The constants a host answer may name: a reference, an Element row, the absent subject and
object of an atom, and the tagged Values of `termOfValue`. Declared with the signatures so that
the program knows them, as `declareHost` requires of a host answer. -/
def hostTypes : String :=
  "type metastrudel.ref any -> any.\ntype metastrudel.el any -> any -> any -> any -> any -> any.\n" ++
  "type metastrudel.none any.\n" ++
  "\n".intercalate (valueTags.map fun t => s!"type metastrudel.{t} any -> any.")

/-- The signatures of the host predicates. A unit with them goes before the compiled rules,
so that the rules may call them, and `declareHosts` then makes them host predicates. -/
def hostSigs : List (String × String) :=
  [("metastrudel.scan", hostTypes ++ "\npred metastrudel.scan i:any, o:any."),
   ("metastrudel.get", "pred metastrudel.get i:any, o:any."),
   ("metastrudel.member", "pred metastrudel.member i:any, i:any."),
   ("metastrudel.call", "pred metastrudel.call i:any, i:any, o:any."),
   ("metastrudel.lt", "pred metastrudel.lt i:any, i:any."),
   ("metastrudel.le", "pred metastrudel.le i:any, i:any.")]

/-- The source unit that declares them. -/
def hostSigUnit : String := "\n".intercalate (hostSigs.map (·.2))

/-- Make the six predicates host predicates of a program that loaded `hostSigUnit`. -/
def declareHosts (p : Elpi.CompiledProgram) : Except Elpi.Host.Error Elpi.CompiledProgram :=
  hostSigs.foldlM (fun p (n, s) => Elpi.Host.declareHost p n s) p

/-- A compiled program with a `pred` declaration for each predicate it defines, every
argument an output of type `any`: a program that declares host predicates is typed, so its
own predicates must be declared too. -/
def withDecls (prog : Elpi.Host.Ast.Program) : Elpi.Host.Ast.Program :=
  let arities := prog.clauses.foldl (init := ([] : List (String × Nat))) fun acc c =>
    if acc.any (·.1 == c.pred) then acc
    else acc ++ [(c.pred, match c.head with | .app _ as => as.length | _ => 0)]
  { prog with preds := (arities.map fun (n, k) =>
      ({ name := n, args := (List.replicate k { mode := .o, ty := .const "any" }).toArray } : Elpi.Host.PredSig)).toArray }

/-! ## The reference backend -/

/-- The goal clause that asks a relation: its head arguments, one variable each. -/
def callGoal (p : Id) (n : Nat) : DClause :=
  let vars := (List.range n).map DTerm.var
  if p = Eval.Builtin.of then ⟨0, vars, [.call p (.here :: vars)], 0⟩
  else ⟨0, vars, [.call p vars], 0⟩

-- @tg: implements:: [[openspec:reasoning#Reference host functions]]
/-- A backend over a graph, an as-of and a rule base: scans and lookups read the view, `call`
asks `answers` (which is `naive` over the demanded pairs, and `ofB` for the builtin `of`). -/
def refBackend (P : List DClause) (g : Graph) (a : AsOf) : Backend where
  scan p := pure (.ok (scan g a p))
  get x := pure (.ok (lookup g a x))
  member s x := pure (.ok (inScope (view g a) s x))
  call p s args := pure (.ok (answers P g a s (callGoal p args.length)))

end Metastrudel.Elpi
