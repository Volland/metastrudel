import Metastrudel.Query
import Metastrudel.Graph
import Metastrudel.Wf

/-!
# The query codec: statements

Design D3 of the query codec. `encode` writes a canonical program as the
content-addressed nodes of design D2, homed in a library `h`; `decode` is the
decision procedure for "the graph holds an encoding at root `r`"; `clausesOf`
is the rule-base entry point of the reasoning milestone.

This module states the codec's signatures and laws (task 3.1). The missing
bodies and proofs are filled by tasks 3.2–3.7, and each is counted in the
baseline that `scripts/` checks. `normalize`, `AlphaEq` and their laws
(`normalize_good`, `hints_length`, `encode_alpha`, `normalize_normal`) take
`Elpi.Host.Ast.Program` and live in `Normalize.lean`, so this module does not
depend on lean-elpi.
-/
namespace Metastrudel.Query

/-- The 16 codes of [[openspec:query-codec#Codec error codes]], numbered 1–16
in declaration order. -/
inductive CodecErrorCode
  | parseError | unsupportedConstruct | unsupportedBuiltin | floatNumber | badValue
  | unknownName | ambiguousName | badArity | badSlot | headNotPredicate
  | notAProgram | missingNode | malformedNode | nonCanonical | tooLarge | notAClause
  deriving DecidableEq, Repr, Inhabited

def CodecErrorCode.all : List CodecErrorCode :=
  [.parseError, .unsupportedConstruct, .unsupportedBuiltin, .floatNumber, .badValue,
   .unknownName, .ambiguousName, .badArity, .badSlot, .headNotPredicate,
   .notAProgram, .missingNode, .malformedNode, .nonCanonical, .tooLarge, .notAClause]

/-- The wire number of a code (1–16). -/
def CodecErrorCode.num (c : CodecErrorCode) : Nat := c.ctorIdx + 1

def CodecErrorCode.name : CodecErrorCode → String
  | .parseError => "parse-error" | .unsupportedConstruct => "unsupported-construct"
  | .unsupportedBuiltin => "unsupported-builtin" | .floatNumber => "float-number"
  | .badValue => "bad-value" | .unknownName => "unknown-name"
  | .ambiguousName => "ambiguous-name" | .badArity => "bad-arity" | .badSlot => "bad-slot"
  | .headNotPredicate => "head-not-predicate" | .notAProgram => "not-a-program"
  | .missingNode => "missing-node" | .malformedNode => "malformed-node"
  | .nonCanonical => "non-canonical" | .tooLarge => "too-large" | .notAClause => "not-a-clause"

/-- Where an error is: an offending id, or a source position (line, column). -/
inductive ErrorAt
  | id (x : Id)
  | pos (line col : Nat)
  | none
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:query-codec#Codec error codes]] {confidence: partial}
/-- A codec error: one code, where it is, and a detail text. -/
structure CodecError where
  code : CodecErrorCode
  at_ : ErrorAt
  detail : String
  deriving DecidableEq, Repr, Inhabited

/-- (symbol, target, the target's declared type), from the `q:Name` atoms of
the encoding scope (design D6). -/
abbrev NameTable := List (String × Id × Id)

/-! ## Graph predicates used by the laws -/

/-- A NewElement as the version a commit would write, for decoding the output of
`encode` directly. -/
def toElement (n : NewElement) : Element :=
  ⟨n.id, n.home, n.type, n.link, n.valid.getD Interval.always, preludeTx⟩

/-- The live Elements homed in `h`. -/
def homed (g : Graph) (h : Id) : List Element := g.filter fun e => e.live && e.home == h

/-- `h` is a live library. -/
def liveLibrary (g : Graph) (h : Id) : Prop :=
  ∃ e ∈ g, e.live = true ∧ e.id = h ∧ e.type = Q.Library ∧ e.link = none

/-- Every id `q` refers to that is not one of its locals is live in `g`. -/
def refsLive (g : Graph) (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Prop :=
  ∀ x ∈ q.refs, x ∉ ls.map (localId H h) → ∃ e ∈ g, e.live = true ∧ e.id = x

/-- `r` is the root of a live program of `h`. -/
def isLiveProgram (g : Graph) (h r : Id) : Prop :=
  ∃ e ∈ g, e.live = true ∧ e.id = r ∧ e.home = h ∧ e.type = Q.Program

def asserts (ns : List NewElement) : Delta := ns.map .assert

/-! ## The codec -/

-- @tg: implements:: [[openspec:query-codec#Root ids are injective]]
/-- The id of a program's `q:Program` root in home `h`. -/
def rootId (H : Bytes → Bytes) (h : Id) (q : Program) : Id :=
  contentId H h Q.Program ((numbered q.clauses).map fun (c, n) => refAt Q.clause (clauseId H h c) n)

/-! ### Encoding

Each node is emitted by `nodeEls` from the same key entries its id is computed
from in `Query.lean`, so the ids `encode` writes are the ids the AST names. -/

mutual
/-- The key Links of the entries `es` on subject `s`, each followed by its own
key Links (the `q:pos` Link on a `q:arg`, `q:body`, `q:clause` or `q:assume`). -/
def keyLinkEls (H : Bytes → Bytes) (h s : Id) : List KeyEntry → List NewElement
  | [] => []
  | e :: es => keyLinkEl H h s e ++ keyLinkEls H h s es
def keyLinkEl (H : Bytes → Bytes) (h s : Id) : KeyEntry → List NewElement
  | ⟨t, o, subs⟩ =>
    let l := keyLinkId H s ⟨t, o, subs⟩
    ⟨l, h, t, some (s, o), some Interval.always⟩ :: keyLinkEls H h l subs
end

/-- A node of type `t` keyed by `es`: its atom, then its key Links. -/
def nodeEls (H : Bytes → Bytes) (h t : Id) (es : List KeyEntry) : List NewElement :=
  let x := contentId H h t es
  ⟨x, h, t, none, some Interval.always⟩ :: keyLinkEls H h x es

def varEls (H : Bytes → Bytes) (h : Id) (i : Nat) : List NewElement :=
  nodeEls H h Q.Var [⟨Q.index, .val (.int i), []⟩]

def constEls (H : Bytes → Bytes) (h x : Id) : List NewElement :=
  nodeEls H h Q.Const [refE Q.target x]

def slotEls (H : Bytes → Bytes) (h : Id) : Slot → List NewElement
  | .var i => varEls H h i
  | .const x => constEls H h x
  | .val _ => []

def optSlotEls (H : Bytes → Bytes) (h : Id) : Option Slot → List NewElement
  | some s => slotEls H h s
  | none => []

mutual
def termEls (H : Bytes → Bytes) (h : Id) : Term → List NewElement
  | .var i => varEls H h i
  | .const x => constEls H h x
  | .val _ => []
  | .app f args => nodeEls H h Q.App (refE Q.fun_ f :: argEntries H h 1 args) ++ termElsL H h args
  | .lam b t => nodeEls H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩] ++
      varEls H h b ++ termEls H h t
def termElsL (H : Bytes → Bytes) (h : Id) : List Term → List NewElement
  | [] => []
  | t :: ts => termEls H h t ++ termElsL H h ts
end

def matchEls (H : Bytes → Bytes) (h : Id) (m : MatchPat) : List NewElement :=
  nodeEls H h Q.Match (m.entries H h) ++ optSlotEls H h m.id ++ optSlotEls H h m.home ++
    optSlotEls H h m.ty ++ optSlotEls H h m.subject ++ optSlotEls H h m.object

def callEls (H : Bytes → Bytes) (h p : Id) (args : List Term) : List NewElement :=
  nodeEls H h Q.Call (refE Q.pred p :: argEntries H h 1 args) ++ termElsL H h args

mutual
def goalEls (H : Bytes → Bytes) (h : Id) : Goal → List NewElement
  | .match_ m => matchEls H h m
  | .call p args => callEls H h p args
  | .or l r =>
    nodeEls H h Q.Or
      [refE Q.left (contentId H h Q.And (bodyEntries H h 1 l)),
       refE Q.right (contentId H h Q.And (bodyEntries H h 1 r))] ++
    nodeEls H h Q.And (bodyEntries H h 1 l) ++ nodeEls H h Q.And (bodyEntries H h 1 r) ++
    goalElsL H h l ++ goalElsL H h r
  | .not b => nodeEls H h Q.Not (bodyEntries H h 1 b) ++ goalElsL H h b
  | .pi x b => nodeEls H h Q.Pi (refE Q.binder (varId H h x) :: bodyEntries H h 1 b) ++
      varEls H h x ++ goalElsL H h b
  | .sigma x b => nodeEls H h Q.Sigma (refE Q.binder (varId H h x) :: bodyEntries H h 1 b) ++
      varEls H h x ++ goalElsL H h b
  | .hyp a b => nodeEls H h Q.Hyp (assumeEntries H h 1 a ++ bodyEntries H h 1 b) ++
      clauseElsL H h Q.HypClause a ++ goalElsL H h b
  | .within s b => nodeEls H h Q.Within (⟨Q.scope, slotObj H h s, []⟩ :: bodyEntries H h 1 b) ++
      slotEls H h s ++ goalElsL H h b
def goalElsL (H : Bytes → Bytes) (h : Id) : List Goal → List NewElement
  | [] => []
  | g :: gs => goalEls H h g ++ goalElsL H h gs
/-- A clause node of type `t`, its head Call, and everything below. -/
def clauseEls (H : Bytes → Bytes) (h t : Id) : Clause → List NewElement
  | .mk p args body =>
    nodeEls H h t (refE Q.head (contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)) ::
      bodyEntries H h 1 body) ++
    callEls H h p args ++ goalElsL H h body
def clauseElsL (H : Bytes → Bytes) (h t : Id) : List Clause → List NewElement
  | [] => []
  | c :: cs => clauseEls H h t c ++ clauseElsL H h t cs
end

/-- The `q:Pred` or `q:Sym` node of a local (`localId`). -/
def localEls (H : Bytes → Bytes) (h : Id) : Local → List NewElement
  | .pred n k => nodeEls H h Q.Pred [⟨Q.symbol, .val (strV n), []⟩, ⟨Q.arity, .val (.int k), []⟩]
  | .sym n => nodeEls H h Q.Sym [⟨Q.symbol, .val (strV n), []⟩]

-- @tg: implements:: [[openspec:query-codec#Program and clause structure]]
-- @tg: implements:: [[openspec:query-codec#Goal blocks]]
-- @tg: implements:: [[openspec:query-codec#Match atoms]]
-- @tg: implements:: [[openspec:query-codec#Call atoms and argument positions]]
-- @tg: implements:: [[openspec:query-codec#Terms are nodes]]
-- @tg: implements:: [[openspec:query-codec#Query content ids]]
-- @tg: implements:: [[openspec:query-codec#Predicates and function symbols]]
-- @tg: implements:: [[openspec:query-codec#Encoded programs commit]]
/-- The Elements of a program: every node and key Link, each once, homed in `h`
and timeless: the root, the clauses and everything below them, then the nodes
of the locals. -/
def encode (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) : List NewElement :=
  (nodeEls H h Q.Program ((numbered q.clauses).map fun (c, n) => refAt Q.clause (clauseId H h c) n) ++
    clauseElsL H h Q.Clause q.clauses ++ ls.flatMap (localEls H h)).eraseDups

/-! ### Decoding

`readNode` checks one node: it is an atom of `h` of an expected type, its key
Links (those whose type is key-marked on its type in `qVocab`) are homed in
`h` with their key-link ids, and its id is the key hash of their entries. The
typed decoders then read the entries. Other Links on a node (such as
`q:hints`) and other Elements are ignored, and of several copies of one id
only the first is read. A wrong child type is
`malformed-node` naming the parent; a wrong home, shape or id names the node.
Recursion takes fuel `|g| + 1` (out of fuel: `malformed-node` naming the root)
and the depth budget of `Encodable` (exhausted: `too-large`). The decoded
program is then checked against `Normal`, `Encodable` and `LocalsOk`. -/

/-- The key marks of a `q:` type. -/
def qMarks (t : Id) : List Id := PS.marks qVocab t

def malformed (x : Id) (d : String) : CodecError := ⟨.malformedNode, .id x, d⟩

def findEl (g : List Element) (x : Id) : Option Element := g.find? (·.id == x)

/-- The first copy of each id, as `findEl` reads it. -/
def firstById (l : List Element) : List Element :=
  (l.foldl (fun (seen, acc) e => if seen.contains e.id then (seen, acc) else (e.id :: seen, e :: acc))
    (([] : List Id), ([] : List Element))).2.reverse

/-- The key entries on the key Link `l` of node `x`: its `q:pos` Links, each
with its key-link id. (`q:pos` itself has no key marks.) -/
def readSubs (H : Bytes → Bytes) (h x : Id) (g : List Element) (l : Element) :
    Except CodecError (List KeyEntry) :=
  (firstById (g.filter fun s => s.subject? == some l.id && (qMarks l.type).contains s.type)).mapM fun s =>
    match s.link with
    | some (_, o) =>
      let e : KeyEntry := ⟨s.type, o, []⟩
      if s.home == h && s.id == keyLinkId H l.id e then pure e
      else throw (malformed x "bad key link")
    | none => throw (malformed x "bad key link")

/-- Node `x`, reached from `parent`, of one of the types `ts`: its type and key entries. -/
def readNode (H : Bytes → Bytes) (h : Id) (g : List Element) (parent x : Id) (ts : List Id) :
    Except CodecError (Id × List KeyEntry) := do
  let some e := findEl g x | throw ⟨.missingNode, .id x, "node not found"⟩
  unless ts.contains e.type do throw (malformed parent "child node of the wrong type")
  unless e.home == h && e.link.isNone do throw (malformed x "not an atom of the home")
  let ks := firstById (g.filter fun l => l.subject? == some x && (qMarks e.type).contains l.type)
  let es ← ks.mapM fun l => do
    match l.link with
    | some (_, o) =>
      let en : KeyEntry := ⟨l.type, o, ← readSubs H h x g l⟩
      unless l.home == h && l.id == keyLinkId H x en do throw (malformed x "bad key link")
      pure en
    | none => throw (malformed x "bad key link")
  unless x == contentId H h e.type es do throw (malformed x "id is not the key hash")
  pure (e.type, es)

def ofType (t : Id) (es : List KeyEntry) : List KeyEntry := es.filter (·.type == t)

/-- The object of the one entry of type `t`. -/
def one (x t : Id) (es : List KeyEntry) : Except CodecError Metastrudel.Term :=
  match ofType t es with
  | [e] => pure e.object
  | _ => throw (malformed x "expected exactly one key link of a slot")

/-- The object of the entry of type `t`, if any. -/
def opt (x t : Id) (es : List KeyEntry) : Except CodecError (Option Metastrudel.Term) :=
  match ofType t es with
  | [] => pure none
  | [e] => pure (some e.object)
  | _ => throw (malformed x "more than one key link of a slot")

def posOf : KeyEntry → Option Nat
  | ⟨_, _, [⟨p, .val (.int n), []⟩]⟩ => if p == Q.pos && 1 ≤ n then some n.toNat else none
  | _ => none

/-- The objects of the entries of type `t`, ordered by their `q:pos`, which
must be exactly `1..n`. -/
def seq (x t : Id) (es : List KeyEntry) : Except CodecError (List Metastrudel.Term) := do
  let ps ← (ofType t es).mapM fun e => match posOf e with
    | some n => pure (n, e.object)
    | none => throw (malformed x "bad position")
  let sorted := ps.mergeSort fun a b => a.1 ≤ b.1
  unless sorted.map (·.1) == List.range' 1 sorted.length do
    throw (malformed x "positions are not 1..n")
  pure (sorted.map (·.2))

def refOf (x : Id) : Metastrudel.Term → Except CodecError Id
  | .ref y => pure y
  | .val _ => throw (malformed x "expected a node")

def natOf (x : Id) : Metastrudel.Term → Except CodecError Nat
  | .val (.int n) => if 0 ≤ n then pure n.toNat else throw (malformed x "negative number")
  | _ => throw (malformed x "expected an Int")

def strOf (x : Id) : Metastrudel.Term → Except CodecError String
  | .val (.str bs) => match String.fromUTF8? ⟨bs.toArray⟩ with
    | some s => if strV s == .str bs then pure s else throw (malformed x "bad symbol")
    | none => throw (malformed x "bad symbol")
  | _ => throw (malformed x "expected a Str")

/-- What the recursive decoders read from: the hash, home, Elements and root. -/
structure Ctx where
  H : Bytes → Bytes
  h : Id
  g : List Element
  root : Id

def Ctx.read (c : Ctx) (parent x : Id) (ts : List Id) : Except CodecError (Id × List KeyEntry) :=
  readNode c.H c.h c.g parent x ts

def Ctx.outOfFuel (c : Ctx) : CodecError := malformed c.root "walk out of fuel"
def tooDeep (x : Id) : CodecError := ⟨.tooLarge, .id x, "nesting deeper than maxDepth"⟩

/-- A `q:Var` node: its index. -/
def decVar (c : Ctx) (parent x : Id) : Except CodecError Nat := do
  let (_, es) ← c.read parent x [Q.Var]
  natOf x (← one x Q.index es)

/-- A Match slot or `q:Within` scope: a `q:Var`, a `q:Const`, or (object slot
only) an in-bounds Value. -/
def decSlot (c : Ctx) (parent : Id) (objectSlot : Bool) : Metastrudel.Term → Except CodecError Slot
  | .val v => if objectSlot && v.inBounds then pure (.val v) else throw (malformed parent "Value outside an object slot")
  | .ref y => do
    let (t, es) ← c.read parent y [Q.Var, Q.Const]
    if t == Q.Var then return .var (← natOf y (← one y Q.index es))
    else return .const (← refOf y (← one y Q.target es))

def decOptSlot (c : Ctx) (x t : Id) (objectSlot : Bool) (es : List KeyEntry) :
    Except CodecError (Option Slot) := do
  match ← opt x t es with
  | some o => return some (← decSlot c x objectSlot o)
  | none => return none

def decMatch (c : Ctx) (x : Id) (es : List KeyEntry) : Except CodecError MatchPat := do
  let ty ← decOptSlot c x Q.type_ false es
  let isa ← decOptSlot c x Q.isa false es
  if ty.isSome && isa.isSome then throw (malformed x "both q:type and q:isa")
  let shape ← match ← opt x Q.shape es with
    | none => pure none
    | some (.ref s) =>
      if s == Shape.atom.id then pure (some Shape.atom)
      else if s == Shape.link.id then pure (some Shape.link)
      else throw (malformed x "bad shape")
    | some (.val _) => throw (malformed x "bad shape")
  return { id := ← decOptSlot c x Q.id_ false es, home := ← decOptSlot c x Q.home_ false es,
           ty := ty.or isa, subject := ← decOptSlot c x Q.subject false es,
           object := ← decOptSlot c x Q.object true es, withSubtypes := isa.isSome, shape }

/-- A term at fuel `f` and depth budget `d` (the budget of `Term.ok`). -/
def decTerm (c : Ctx) : Nat → Nat → Id → Metastrudel.Term → Except CodecError Term
  | 0, _, _, _ => throw c.outOfFuel
  | _ + 1, 0, p, _ => throw (tooDeep p)
  | _ + 1, _ + 1, p, .val v => if v.inBounds then pure (.val v) else throw (malformed p "Value out of bounds")
  | f + 1, d + 1, p, .ref x => do
    let (t, es) ← c.read p x [Q.Var, Q.Const, Q.App, Q.Lam]
    if t == Q.Var then return .var (← natOf x (← one x Q.index es))
    else if t == Q.Const then return .const (← refOf x (← one x Q.target es))
    else if t == Q.App then
      let fn ← refOf x (← one x Q.fun_ es)
      return .app fn (← (← seq x Q.arg es).mapM (decTerm c f d x))
    else
      let b ← decVar c x (← refOf x (← one x Q.binder es))
      return .lam b (← decTerm c f d x (← one x Q.term es))

/-- The goal types a `q:body` Link may point at. -/
def goalTypes : List Id := [Q.Match, Q.Call, Q.Or, Q.Not, Q.Pi, Q.Sigma, Q.Hyp, Q.Within]

/-- A body Call: not `q.answer`, and a builtin with its arity. -/
def checkCall (x p : Id) (n : Nat) : Except CodecError Unit := do
  if p == answer then throw (malformed x "q.answer called in a body")
  match builtinArity.find? (·.1 == p) with
  | some (_, k) => unless k == n do throw (malformed x "builtin arity")
  | none => pure ()

mutual
/-- A goal node at fuel `f` and depth budget `d` (the budget of `Goal.ok`). -/
def decGoal (c : Ctx) : Nat → Nat → Id → Id → Except CodecError Goal
  | 0, _, _, _ => throw c.outOfFuel
  | _ + 1, 0, _, x => throw (tooDeep x)
  | f + 1, d + 1, p, x => do
    let (t, es) ← c.read p x goalTypes
    if t == Q.Match then return .match_ (← decMatch c x es)
    else if t == Q.Call then
      let pr ← refOf x (← one x Q.pred es)
      let args ← (← seq x Q.arg es).mapM (decTerm c f d x)
      checkCall x pr args.length
      return .call pr args
    else if t == Q.Or then
      let l ← refOf x (← one x Q.left es)
      let r ← refOf x (← one x Q.right es)
      let (_, les) ← c.read x l [Q.And]
      let (_, res) ← c.read x r [Q.And]
      let lg ← (← seq l Q.body les).mapM fun o => do decGoal c f d l (← refOf l o)
      let rg ← (← seq r Q.body res).mapM fun o => do decGoal c f d r (← refOf r o)
      return .or lg rg
    else
      let body ← (← seq x Q.body es).mapM fun o => do decGoal c f d x (← refOf x o)
      if t == Q.Not then return .not body
      else if t == Q.Pi then return .pi (← decVar c x (← refOf x (← one x Q.binder es))) body
      else if t == Q.Sigma then return .sigma (← decVar c x (← refOf x (← one x Q.binder es))) body
      else if t == Q.Hyp then
        let a ← (← seq x Q.assume es).mapM fun o => do
          decClauseNode c f d x (← refOf x o) Q.HypClause
        return .hyp a body
      else return .within (← decSlot c x false (← one x Q.scope es)) body
/-- A clause node of type `t` at fuel `f` and depth budget `d` (of `Clause.ok`). -/
def decClauseNode (c : Ctx) : Nat → Nat → Id → Id → Id → Except CodecError Clause
  | 0, _, _, _, _ => throw c.outOfFuel
  | _ + 1, 0, _, x, _ => throw (tooDeep x)
  | f + 1, d + 1, p, x, t => do
    let (_, es) ← c.read p x [t]
    let hd ← refOf x (← one x Q.head es)
    let (_, hes) ← c.read x hd [Q.Call]
    let pr ← refOf hd (← one hd Q.pred hes)
    let args ← (← seq hd Q.arg hes).mapM (decTerm c f d hd)
    let body ← (← seq x Q.body es).mapM fun o => do decGoal c f d x (← refOf x o)
    return .mk pr args body
end

/-- The local of node `x`, when `x` is a `q:Pred` or `q:Sym` atom of `h`. -/
def readLocal (H : Bytes → Bytes) (h : Id) (g : List Element) (x : Id) :
    Except CodecError (Option Local) :=
  match findEl g x with
  | some e =>
    if e.home == h && e.link.isNone && (e.type == Q.Pred || e.type == Q.Sym) then do
      let (t, es) ← readNode H h g x x [Q.Pred, Q.Sym]
      let n ← strOf x (← one x Q.symbol es)
      if t == Q.Pred then return some (.pred n (← natOf x (← one x Q.arity es)))
      else return some (.sym n)
    else pure none
  | none => pure none

/-- The locals of `q` found in `g`, in order of first occurrence. -/
def localsOf (H : Bytes → Bytes) (h : Id) (g : List Element) (q : Program) :
    Except CodecError (List Local) :=
  q.refs.eraseDups.filterMapM (readLocal H h g)

/-- Each clause is normal and (outside an ad-hoc goal) encodable on its own;
then the whole program is `Normal`, `Encodable` and its locals `LocalsOk`. -/
def checkDecoded (H : Bytes → Bytes) (h root : Id) (g : List Element) (q : Program) :
    Except CodecError (Program × List Local) :=
  match q.clauses.find? (fun c => !c.isNormal) with
  | some c => .error ⟨.nonCanonical, .id (clauseId H h c), "variables not in binding order"⟩
  | none =>
    match localsOf H h g q with
    | .error e => .error e
    | .ok ls =>
      match (if adHoc q then none else q.clauses.find? fun c => !Clause.ok H h ls (maxDepth + 1) c) with
      | some c => .error (malformed (clauseId H h c) "head or Call arity")
      | none =>
        if q.isNormal && isEncodable H h ls q && isLocalsOk H h ls q then .ok (q, ls)
        else .error (malformed root "not encodable")

/-- The walk from `root`: the decoded clauses, before the whole-program checks. -/
def decodeWalk (H : Bytes → Bytes) (h root : Id) (g : List Element) :
    Except CodecError (List Clause) := do
  let notProg : CodecError := ⟨.notAProgram, .id root, "not a q:Program of the home"⟩
  let some e := findEl g root | throw notProg
  unless e.type == Q.Program && e.home == h && e.link.isNone do throw notProg
  let c : Ctx := ⟨H, h, g, root⟩
  let (_, es) ← c.read root root [Q.Program]
  (← seq root Q.clause es).mapM fun o => do
    decClauseNode c (g.length + 1) (maxDepth + 1) root (← refOf root o) Q.Clause

/-- The program at `root` and its locals. -/
def decodeAll (H : Bytes → Bytes) (h root : Id) (g : List Element) :
    Except CodecError (Program × List Local) :=
  decodeWalk H h root g >>= fun cs => checkDecoded H h root g ⟨cs⟩

-- @tg: implements:: [[openspec:query-codec#Decode rejects malformed graphs]]
-- @tg: implements:: [[openspec:query-codec#Decode inverts encode]]
def decode (H : Bytes → Bytes) (h root : Id) (g : List Element) : Except CodecError Program :=
  (decodeAll H h root g).map (·.1)

def decodeLocals (H : Bytes → Bytes) (h root : Id) (g : List Element) : Except CodecError (List Local) :=
  (decodeAll H h root g).map (·.2)

/-- The walk from the clause `c`. -/
def decodeClauseWalk (H : Bytes → Bytes) (h c : Id) (g : List Element) : Except CodecError Clause := do
  let some e := findEl g c | throw ⟨.missingNode, .id c, "node not found"⟩
  unless e.type == Q.Clause do throw ⟨.notAClause, .id c, "not a q:Clause"⟩
  decClauseNode ⟨H, h, g, c⟩ (g.length + 1) (maxDepth + 1) c c Q.Clause

-- @tg: implements:: [[openspec:query-codec#Decoding one clause]]
/-- The one `q:Clause` atom `c` of `h`, with the walk and checks of `decode`. -/
def decodeClause (H : Bytes → Bytes) (h c : Id) (g : List Element) : Except CodecError Clause :=
  decodeClauseWalk H h c g >>= fun cl => (checkDecoded H h c g ⟨[cl]⟩).map fun _ => cl

/-- The ids of the live `q:Clause` Elements of `h`, once each, in id order. -/
def clauseIds (h : Id) (g : List Element) : List Id :=
  (((g.filter fun e => e.live && e.home == h && e.type == Q.Clause).map (·.id)).eraseDups).mergeSort
    fun a b => a.raw ≤ b.raw

-- @tg: implements:: [[openspec:query-codec#Clauses of a predicate]]
/-- The live `q:Clause` atoms of `h` whose head Calls `p`, decoded, in id order;
or the first decode error among the live `q:Clause` atoms of `h`. -/
def clausesOf (H : Bytes → Bytes) (h p : Id) (g : List Element) : Except CodecError (List Clause) :=
  ((clauseIds h g).mapM fun x => decodeClause H h x g).map (·.filter (·.pred == p))

/-! ### Retracting a program

`retractProgram` retracts the root, then every node of `h` that the root
reaches by key Links, except a node that another live program of `h` reaches,
and except (to a fixpoint) a node that a live Link from outside the retracted
set names or that homes or types a live Element outside it. Elements of other
homes are out of sight; `retractProgram_commits` assumes there are none that
refer to the home (`HomeClosed`). The kernel cascade removes the key Links of the retracted nodes and
every Link joining them ([[tg.md/adr/0077-query-references-pin-their-targets]]). -/

/-- The node ids that the key Links of node `x` name, among the live atoms of
`h` in `g`. -/
def keyChildren (h : Id) (g : List Element) (x : Id) : List Id :=
  match findEl g x with
  | some e =>
    (g.filter fun l => l.live && l.subject? == some x && (qMarks e.type).contains l.type).filterMap fun l =>
      match l.link with
      | some (_, .ref y) =>
        match findEl g y with
        | some c => if c.live && c.home == h && c.link.isNone then some y else none
        | none => none
      | _ => none
  | none => []

/-- The nodes reachable from `xs` by key Links (with `xs`), walking at most `f` rounds. -/
def keyReach (h : Id) (g : List Element) : Nat → List Id → List Id
  | 0, seen => seen
  | f + 1, seen =>
    let new := (seen.flatMap (keyChildren h g)).eraseDups.filter (!seen.contains ·)
    if new.isEmpty then seen else keyReach h g f (seen ++ new)

/-- Drop from `R` every node other than `root` that a live Link with its
subject outside `R` names, or that is the home or declared type of a live
Element outside `R`,
until nothing changes (at most `f` rounds). -/
def unpinned (g : List Element) (root : Id) : Nat → List Id → List Id
  | 0, R => R
  | f + 1, R =>
    let pinned := R.filter fun x => x != root && g.any fun l =>
      l.live && (((l.home == x || l.type == x) && !R.contains l.id) || (l.object? == some (.ref x) && match l.subject? with
        | some s => !R.contains s
        | none => false))
    if pinned.isEmpty then R else unpinned g root f (R.filter (!pinned.contains ·))

-- @tg: implements:: [[openspec:query-codec#Retracting a stored query]]
-- @tg: implements:: [[decisions#Retracting a stored program]]
/-- The retracts of a live program `root` of `h`, given the live Elements `g`
of `h`: the root, then the nodes only it reaches and nothing outside names,
in id order. -/
def retractProgram (_H : Bytes → Bytes) (h root : Id) (g : List Element) : Except CodecError Delta :=
  match findEl g root with
  | some e =>
    if e.live && e.type == Q.Program && e.home == h && e.link.isNone then
      let fuel := g.length + 1
      let others := (g.filter fun p => p.live && p.type == Q.Program && p.home == h &&
        p.link.isNone && p.id != root).map (·.id)
      let shared := keyReach h g fuel others
      let mine := (keyReach h g fuel [root]).filter fun x => x == root || !shared.contains x
      let R := unpinned g root fuel mine
      .ok (.retract root :: ((R.filter (· != root)).mergeSort (fun a b => a.raw ≤ b.raw)).map .retract)
    else .error ⟨.notAProgram, .id root, "not a live q:Program of the home"⟩
  | none => .error ⟨.notAProgram, .id root, "not a live q:Program of the home"⟩

/-! ## Why a program is not encodable

The ABI `encode` reports the first failing condition of `Encodable`, in the
order of [[openspec:query-codec#Encoding checks its input]]: `bad-slot`,
`bad-value`, `head-not-predicate`, `bad-arity`, and `too-large` for what is
left (nesting and the `2^32` bounds). -/

/-- One fact of a program that the conditions of `Encodable` look at. -/
inductive Item
  | slot (objectSlot : Bool) (s : Slot)
  | term (t : Term)
  /-- A clause head; `top` for a program clause, not an assumed one. -/
  | head (top : Bool) (p : Id) (n : Nat)
  | call (p : Id) (n : Nat)

mutual
def termVals : Term → List Value
  | .val v => [v]
  | .var _ | .const _ => []
  | .app _ args => termValsL args
  | .lam _ t => termVals t
def termValsL : List Term → List Value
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

/-! ## Laws (design D3)

`decode` finds nodes by id, so two different Elements of one encoding with one
id (a hash collision, possibly after truncation to an id) would mislead it.
The laws that decode an encoding assume `CollisionFree`, the condition the
kernel's `id-collision` rule enforces at commit; with `H := fun _ => []` a
`Good` program does not decode. Injectivity of roots assumes the id function
`hashToId ∘ H` injective, since `hashToId` keeps 127 bits of the hash. -/

/-- No two different Elements of the encoding share an id. -/
def CollisionFree (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) : Prop :=
  ((encode H h q ls).map (·.id)).Nodup

instance (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) :
    Decidable (CollisionFree H h q ls) := by unfold CollisionFree; infer_instance

/-! ### Proof helpers on `Except` -/

theorem bind_eq_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b → ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => intro hx; cases hx
  | ok a => intro hx; exact ⟨a, rfl, hx⟩

theorem map_eq_ok {ε α β} {x : Except ε α} {f : α → β} {b : β} :
    x.map f = .ok b → ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => intro hx; cases hx
  | ok a => intro hx; cases hx; exact ⟨a, rfl, rfl⟩

theorem mapM_ok_mem {ε α β} {f : α → Except ε β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], ys, hm => by
    simp only [List.mapM_nil] at hm; cases hm; simp
  | a :: l, ys, hm => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
    obtain ⟨bs, hbs, hm⟩ := bind_eq_ok hm
    cases hm
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_ok_mem hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_ok_of_mem {ε α β} {f : α → Except ε β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ x ∈ l, ∃ y ∈ ys, f x = .ok y
  | [], _, _ => by simp
  | a :: l, ys, hm => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
    obtain ⟨bs, hbs, hm⟩ := bind_eq_ok hm
    cases hm
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_ok_of_mem hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- What `checkDecoded` returns is the program it was given, `Good` with the locals. -/
theorem checkDecoded_good {H : Bytes → Bytes} {h root : Id} {g : List Element} {q₀ q : Program}
    {ls : List Local} : checkDecoded H h root g q₀ = .ok (q, ls) → q = q₀ ∧ Good H h ls q := by
  unfold checkDecoded
  intro hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · split at hc
        · rename_i hg
          cases hc
          simp only [Bool.and_eq_true] at hg
          exact ⟨rfl, (isNormal_iff _).1 hg.1.1, hg.1.2, hg.2⟩
        · cases hc

section
variable {H : Bytes → Bytes} {h : Id} {ls : List Local} {q : Program}

theorem decode_encode : Good H h ls q → CollisionFree H h q ls →
    decode H h (rootId H h q) ((encode H h q ls).map toElement) = .ok q := sorry

theorem decodeLocals_encode : Good H h ls q → CollisionFree H h q ls →
    decodeLocals H h (rootId H h q) ((encode H h q ls).map toElement) = .ok ls := sorry

-- @tg: verifies:: [[openspec:query-codec#Program locals]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Encodable programs]] {level: proof}
theorem decode_encodable {r : Id} {g : List Element} :
    decode H h r g = .ok q → decodeLocals H h r g = .ok ls → Good H h ls q := by
  intro hd hl
  unfold decode at hd; unfold decodeLocals at hl
  obtain ⟨p, hp, rfl⟩ := map_eq_ok hd
  rw [hp] at hl
  cases hl
  obtain ⟨cs, -, hc⟩ := bind_eq_ok hp
  exact (checkDecoded_good hc).2

theorem encode_decode {r : Id} {g : List Element} :
    decode H h r g = .ok q → decodeLocals H h r g = .ok ls →
    r = rootId H h q ∧ ∀ e ∈ encode H h q ls, ∃ e' ∈ g,
      e'.id = e.id ∧ e'.home = e.home ∧ e'.type = e.type ∧ e'.link = e.link := sorry

theorem rootId_injective {ls₁ ls₂ : List Local} {q₁ q₂ : Program} :
    Function.Injective (fun b => hashToId (H b)) → Good H h ls₁ q₁ → Good H h ls₂ q₂ →
    rootId H h q₁ = rootId H h q₂ → q₁ = q₂ := sorry

theorem encode_keyHash {e : NewElement} : CollisionFree blake3 h q ls → e ∈ encode blake3 h q ls →
    Rules.keyHashOk blake3 (base ++ (encode blake3 h q ls).map toElement) (toElement e) = true ∧
    e.home = h ∧ e.valid = some Interval.always := sorry

theorem encode_commits {g : Graph} {t : Timestamp} :
    Good blake3 h ls q → CollisionFree blake3 h q ls → WF blake3 g → (∀ e ∈ base, e ∈ g) → liveLibrary g h →
    refsLive g blake3 h ls q →
    ∃ g' r, commit blake3 g (asserts (encode blake3 h q ls)) t = .ok (g', r) := sorry

theorem decodeClause_encode {c : Clause} : Good H h ls q → CollisionFree H h q ls → c ∈ q.clauses →
    decodeClause H h (clauseId H h c) ((encode H h q ls).map toElement) = .ok c := sorry

theorem mem_clauseIds {g : List Element} {x : Id} :
    x ∈ clauseIds h g ↔ ∃ e ∈ g, e.live = true ∧ e.home = h ∧ e.type = Q.Clause ∧ e.id = x := by
  simp [clauseIds, List.mem_mergeSort, List.mem_eraseDups, and_assoc]

-- @tg: verifies:: [[openspec:query-codec#Clauses of a predicate]] {level: proof}
theorem clausesOf_sound {p : Id} {g : List Element} {cs : List Clause} {c : Clause} :
    clausesOf H h p g = .ok cs → c ∈ cs →
    c.pred = p ∧ ∃ e ∈ g, e.live = true ∧ e.home = h ∧ e.type = Q.Clause ∧
      decodeClause H h e.id g = .ok c := by
  intro hc hmem
  obtain ⟨ys, hys, rfl⟩ := map_eq_ok hc
  rw [List.mem_filter] at hmem
  obtain ⟨x, hx, hdx⟩ := mapM_ok_mem hys c hmem.1
  obtain ⟨e, he, hl, hh, ht, rfl⟩ := mem_clauseIds.1 hx
  exact ⟨by simpa using hmem.2, e, he, hl, hh, ht, hdx⟩

-- @tg: verifies:: [[openspec:query-codec#Clauses of a predicate]] {level: proof}
theorem clausesOf_complete {p : Id} {g : List Element} {cs : List Clause} {c : Clause}
    {e : Element} :
    clausesOf H h p g = .ok cs → e ∈ g → e.live = true → e.home = h → e.type = Q.Clause →
    decodeClause H h e.id g = .ok c → c.pred = p → c ∈ cs := by
  intro hc he hl hh ht hd hp
  obtain ⟨ys, hys, rfl⟩ := map_eq_ok hc
  obtain ⟨y, hy, hdy⟩ := mapM_ok_of_mem hys e.id (mem_clauseIds.2 ⟨e, he, hl, hh, ht, rfl⟩)
  rw [hd] at hdy
  cases hdy
  exact List.mem_filter.2 ⟨hy, by simp [hp]⟩

/-- No live Element of another home refers to an Element of `h`: none is homed
in one, has one as its declared type, or links from or to one. `retractProgram`
reads only the Elements of `h`, so it cannot see such an Element; one homed in
a retracted node blocks the commit with `home-in-use`, and a key Link to one
with `key-stable`. -/
def HomeClosed (g : Graph) (h : Id) : Prop :=
  ∀ e ∈ g, e.live = true → e.home ≠ h → ∀ x ∈ homed g h,
    e.home ≠ x.id ∧ e.type ≠ x.id ∧ e.subject? ≠ some x.id ∧ e.object? ≠ some (.ref x.id)

-- @tg: verifies:: [[openspec:query-codec#Retracting a stored query]] {level: proof}
/-- Left open (task 3.7). -/
theorem retractProgram_commits {g : Graph} {root : Id} {d : Delta} {t : Timestamp} :
    WF blake3 g → HomeClosed g h → isLiveProgram g h root → retractProgram blake3 h root (homed g h) = .ok d →
    ∃ g' r, commit blake3 g d t = .ok (g', r) ∧
      ∀ r', r' ≠ root → isLiveProgram g h r' →
        decode blake3 h r' (homed g' h) = decode blake3 h r' (homed g h) := sorry

end

#guard CodecErrorCode.all.map CodecErrorCode.num == List.range' 1 16
#guard (CodecErrorCode.all.map CodecErrorCode.name).eraseDups.length == 16

end Metastrudel.Query
