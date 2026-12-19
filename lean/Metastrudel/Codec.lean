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

/-- The predicate the head of the `q:Clause` atom `x` of `h` Calls, read
before decoding: the clause node and its head Call node only, each with the
key-link and key-hash checks of `readNode`; `none` when they do not read. The
rest of the clause is not walked, and the predicate is not checked. -/
def clauseHead (H : Bytes → Bytes) (h x : Id) (g : List Element) : Option Id :=
  (do
    let (_, es) ← readNode H h g x x [Q.Clause]
    let hd ← refOf x (← one x Q.head es)
    let (_, hes) ← readNode H h g x hd [Q.Call]
    refOf hd (← one hd Q.pred hes) : Except CodecError Id).toOption

-- @tg: implements:: [[openspec:query-codec#Clause heads of a home]]
/-- Each live `q:Clause` atom of `h` whose head reads (`clauseHead`), with the
predicate its head Calls, in id order. -/
def clauseHeads (H : Bytes → Bytes) (h : Id) (g : List Element) : List (Id × Id) :=
  (clauseIds h g).filterMap fun x => (clauseHead H h x g).map (x, ·)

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

/-! ### The nodes of an encoding

`encodeNodes` lists the nodes `encode` emits, each as its type and the key
entries its id is computed from, in the order `encode` emits them (before
deduplication); `encodeItems` lists every emitted Element with the key entries
of its identity: an atom's entries, a key Link's sub-entries. -/

/-- A node: its type and key entries. -/
abbrev Node := Id × List KeyEntry

def varNs (i : Nat) : List Node := [(Q.Var, [⟨Q.index, .val (.int i), []⟩])]

def constNs (x : Id) : List Node := [(Q.Const, [refE Q.target x])]

def slotNs : Slot → List Node
  | .var i => varNs i
  | .const x => constNs x
  | .val _ => []

def optSlotNs : Option Slot → List Node
  | some s => slotNs s
  | none => []

mutual
def termNs (H : Bytes → Bytes) (h : Id) : Term → List Node
  | .var i => varNs i
  | .const x => constNs x
  | .val _ => []
  | .app f args => (Q.App, refE Q.fun_ f :: argEntries H h 1 args) :: termNsL H h args
  | .lam b t => (Q.Lam, [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩]) ::
      (varNs b ++ termNs H h t)
def termNsL (H : Bytes → Bytes) (h : Id) : List Term → List Node
  | [] => []
  | t :: ts => termNs H h t ++ termNsL H h ts
end

def matchNs (H : Bytes → Bytes) (h : Id) (m : MatchPat) : List Node :=
  (Q.Match, m.entries H h) :: (optSlotNs m.id ++ optSlotNs m.home ++
    optSlotNs m.ty ++ optSlotNs m.subject ++ optSlotNs m.object)

def callNs (H : Bytes → Bytes) (h p : Id) (args : List Term) : List Node :=
  (Q.Call, refE Q.pred p :: argEntries H h 1 args) :: termNsL H h args

mutual
def goalNs (H : Bytes → Bytes) (h : Id) : Goal → List Node
  | .match_ m => matchNs H h m
  | .call p args => callNs H h p args
  | .or l r =>
    (Q.Or, [refE Q.left (contentId H h Q.And (bodyEntries H h 1 l)),
       refE Q.right (contentId H h Q.And (bodyEntries H h 1 r))]) ::
    ((Q.And, bodyEntries H h 1 l) :: (Q.And, bodyEntries H h 1 r) ::
      (goalNsL H h l ++ goalNsL H h r))
  | .not b => (Q.Not, bodyEntries H h 1 b) :: goalNsL H h b
  | .pi x b => (Q.Pi, refE Q.binder (varId H h x) :: bodyEntries H h 1 b) :: (varNs x ++ goalNsL H h b)
  | .sigma x b => (Q.Sigma, refE Q.binder (varId H h x) :: bodyEntries H h 1 b) :: (varNs x ++ goalNsL H h b)
  | .hyp a b => (Q.Hyp, assumeEntries H h 1 a ++ bodyEntries H h 1 b) ::
      (clauseNsL H h Q.HypClause a ++ goalNsL H h b)
  | .within s b => (Q.Within, ⟨Q.scope, slotObj H h s, []⟩ :: bodyEntries H h 1 b) ::
      (slotNs s ++ goalNsL H h b)
def goalNsL (H : Bytes → Bytes) (h : Id) : List Goal → List Node
  | [] => []
  | g :: gs => goalNs H h g ++ goalNsL H h gs
def clauseNs (H : Bytes → Bytes) (h t : Id) : Clause → List Node
  | .mk p args body =>
    (t, refE Q.head (contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)) ::
      bodyEntries H h 1 body) :: (callNs H h p args ++ goalNsL H h body)
def clauseNsL (H : Bytes → Bytes) (h t : Id) : List Clause → List Node
  | [] => []
  | c :: cs => clauseNs H h t c ++ clauseNsL H h t cs
end

def localNs : Local → List Node
  | .pred n k => [(Q.Pred, [⟨Q.symbol, .val (strV n), []⟩, ⟨Q.arity, .val (.int k), []⟩])]
  | .sym n => [(Q.Sym, [⟨Q.symbol, .val (strV n), []⟩])]

/-- The nodes of `encode H h q ls`, before deduplication. -/
def encodeNodes (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) : List Node :=
  (Q.Program, (numbered q.clauses).map fun (c, n) => refAt Q.clause (clauseId H h c) n) ::
    (clauseNsL H h Q.Clause q.clauses ++ ls.flatMap localNs)

mutual
/-- `keyLinkEls`, each Link with its sub-entries. -/
def keyLinkKs (H : Bytes → Bytes) (h s : Id) : List KeyEntry → List (NewElement × List KeyEntry)
  | [] => []
  | e :: es => keyLinkK H h s e ++ keyLinkKs H h s es
def keyLinkK (H : Bytes → Bytes) (h s : Id) : KeyEntry → List (NewElement × List KeyEntry)
  | ⟨t, o, subs⟩ =>
    let l := keyLinkId H s ⟨t, o, subs⟩
    (⟨l, h, t, some (s, o), some Interval.always⟩, subs) :: keyLinkKs H h l subs
end

/-- `nodeEls`, each Element with the key entries of its identity. -/
def nodeKs (H : Bytes → Bytes) (h : Id) (n : Node) : List (NewElement × List KeyEntry) :=
  (⟨contentId H h n.1 n.2, h, n.1, none, some Interval.always⟩, n.2) :: keyLinkKs H h (contentId H h n.1 n.2) n.2

/-- Every Element `encode` emits, with the key entries of its identity. -/
def encodeItems (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) :
    List (NewElement × List KeyEntry) :=
  (encodeNodes H h q ls).flatMap (nodeKs H h)

mutual
def KeyEntry.decEq : (a b : KeyEntry) → Decidable (a = b)
  | ⟨t, o, s⟩, ⟨t', o', s'⟩ =>
    if ht : t = t' then
      if ho : o = o' then
        match KeyEntry.decEqL s s' with
        | isTrue hs => isTrue (by subst ht ho hs; rfl)
        | isFalse hs => isFalse (by intro h; cases h; exact hs rfl)
      else isFalse (by intro h; cases h; exact ho rfl)
    else isFalse (by intro h; cases h; exact ht rfl)
def KeyEntry.decEqL : (a b : List KeyEntry) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | a :: as, b :: bs =>
    match KeyEntry.decEq a b, KeyEntry.decEqL as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
end

instance : DecidableEq KeyEntry := KeyEntry.decEq

-- @tg: implements:: [[openspec:query-codec#Encoded programs commit]] {confidence: partial}
/-- No hash collision in the encoding: two Elements it emits with one id have
the same identity input, that is the same home, type and link, and the same
canonical key entries (an atom's entries, a key Link's sub-entries). Two
different nodes of one type with one content id would otherwise give one
deduplicated atom carrying the key Links of both. -/
def CollisionFree (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) : Prop :=
  ∀ a ∈ encodeItems H h q ls, ∀ b ∈ encodeItems H h q ls,
    a.1.id = b.1.id → a.1 = b.1 ∧ canonEntries a.2 = canonEntries b.2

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

/-! ### Encode after decode: helpers -/

theorem encKEs_eq_flatten : ∀ l : List KeyEntry, encKEs l = (l.map encKE).flatten
  | [] => rfl
  | k :: ks => by simp [encKEs, encKEs_eq_flatten ks]

/-- A content id does not depend on the order of the key entries, in or out of bounds:
equal byte strings sort the same. -/
theorem contentId_perm_any (H : Bytes → Bytes) (home type : Id) {es es' : List KeyEntry}
    (hp : es.Perm es') : contentId H home type es = contentId H home type es' := by
  have hm : ∀ l : List KeyEntry, (canonEntries l).map encKE = ((canonL l).map encKE).mergeSort bytesLe := by
    intro l
    simp only [canonEntries, sortKE]
    exact List.map_mergeSort (fun _ _ _ _ => rfl)
  have h2 : (canonEntries es).map encKE = (canonEntries es').map encKE := by
    rw [hm, hm]
    apply List.Perm.eq_of_pairwise (le := fun a b => bytesLe a b = true)
    · intro a b _ _ h1 h2
      simp only [bytesLe, decide_eq_true_eq] at h1 h2
      exact List.le_antisymm h1 h2
    · exact List.pairwise_mergeSort (fun a b c => bytesLe_trans a b c) (fun a b => bytesLe_total a b) _
    · exact List.pairwise_mergeSort (fun a b c => bytesLe_trans a b c) (fun a b => bytesLe_total a b) _
    · refine (List.mergeSort_perm _ _).trans (List.Perm.trans ?_ (List.mergeSort_perm _ _).symm)
      rw [canonL_eq_map, canonL_eq_map]
      exact (hp.map _).map _
  have h1 : (canonEntries es).length = (canonEntries es').length := by
    rw [← List.length_map (f := encKE), h2, List.length_map]
  simp only [contentId, elIdentityBytes, h1, encKEs_eq_flatten, h2]

/-- An Element of `g` with the id, home, type and link of `n`. -/
def Pres (g : List Element) (n : NewElement) : Prop :=
  ∃ e ∈ g, e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link

def AllPres (g : List Element) (ns : List NewElement) : Prop := ∀ n ∈ ns, Pres g n

theorem AllPres.nil {g : List Element} : AllPres g [] := by simp [AllPres]

theorem allPres_append {g : List Element} {a b : List NewElement} :
    AllPres g (a ++ b) ↔ AllPres g a ∧ AllPres g b := by
  simp only [AllPres, List.mem_append]
  exact ⟨fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩,
    fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

theorem allPres_cons {g : List Element} {a : NewElement} {b : List NewElement} :
    AllPres g (a :: b) ↔ Pres g a ∧ AllPres g b := by
  simp [AllPres]

theorem allPres_flatMap {α} {g : List Element} {f : α → List NewElement} {l : List α} :
    AllPres g (l.flatMap f) ↔ ∀ a ∈ l, AllPres g (f a) := by
  simp only [AllPres, List.mem_flatMap]
  exact ⟨fun h a ha n hn => h n ⟨a, ha, hn⟩, fun h n ⟨a, ha, hn⟩ => h a ha n hn⟩

mutual
theorem keyLinkEls_eq (H : Bytes → Bytes) (h s : Id) :
    ∀ es : List KeyEntry, keyLinkEls H h s es = es.flatMap (keyLinkEl H h s)
  | [] => by simp [keyLinkEls]
  | e :: es => by simp [keyLinkEls, keyLinkEls_eq H h s es]
end

theorem nodeEls_perm {H : Bytes → Bytes} {h t : Id} {g : List Element} {es es' : List KeyEntry}
    (hp : es.Perm es') (hes : AllPres g (nodeEls H h t es)) : AllPres g (nodeEls H h t es') := by
  simp only [nodeEls, allPres_cons, keyLinkEls_eq, allPres_flatMap] at hes ⊢
  rw [← contentId_perm_any H h t hp]
  exact ⟨hes.1, fun a ha => hes.2 a (hp.mem_iff.2 ha)⟩

theorem mem_firstById {l : List Element} {e : Element} : e ∈ firstById l → e ∈ l := by
  have : ∀ (l : List Element) (seen : List Id) (acc : List Element) e,
      e ∈ (l.foldl (fun (seen, acc) e => if seen.contains e.id then (seen, acc) else (e.id :: seen, e :: acc))
        (seen, acc)).2 → e ∈ acc ∨ e ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ _ h; exact .inl h
    | cons a l ih =>
      intro seen acc e he
      simp only [List.foldl_cons] at he
      split at he
      · rcases ih _ _ _ he with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases ih _ _ _ he with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
  intro he
  simp only [firstById, List.mem_reverse] at he
  rcases this _ _ _ _ he with h | h
  · simp at h
  · exact h

theorem mapM_ok_inv {ε α β} {F : α → Except ε β} {φ : β → α} {Q : β → Prop}
    (hF : ∀ a b, F a = .ok b → a = φ b ∧ Q b) :
    ∀ {l : List α} {rs : List β}, l.mapM F = .ok rs → l = rs.map φ ∧ ∀ b ∈ rs, Q b
  | [], rs, hm => by simp only [List.mapM_nil] at hm; cases hm; simp
  | a :: l, rs, hm => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
    obtain ⟨bs, hbs, hm⟩ := bind_eq_ok hm
    cases hm
    obtain ⟨rfl, hq⟩ := hF a b hb
    obtain ⟨rfl, hqs⟩ := mapM_ok_inv hF hbs
    refine ⟨rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hq
    · exact hqs x hx


/-- What `readSubs` reads: sub-entries without sub-entries, of marked types, each
with its `q:pos`-style key Link present in `g`. -/
theorem readSubs_ok {H : Bytes → Bytes} {h x : Id} {g : List Element} {l : Element}
    {subs : List KeyEntry} : readSubs H h x g l = .ok subs →
    ∀ s ∈ subs, s.subs = [] ∧ s.type ∈ qMarks l.type ∧ AllPres g (keyLinkEl H h l.id s) := by
  intro hr s hs
  obtain ⟨m, hm, hF⟩ := mapM_ok_mem hr s hs
  have hm' := mem_firstById hm
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm'
  split at hF
  · rename_i o hl
    dsimp only at hF
    split at hF
    · rename_i hc
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨rfl, hm'.2.2, ?_⟩
      simp only [keyLinkEl, keyLinkEls, allPres_cons]
      refine ⟨⟨m, hm'.1, hc.2, hc.1, rfl, ?_⟩, AllPres.nil⟩
      have := hm'.2.1
      simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at this
      simp [hl, this]
    · cases hF
  · cases hF

theorem readNode_ok {H : Bytes → Bytes} {h : Id} {g : List Element} {p x : Id} {ts : List Id}
    {t : Id} {es : List KeyEntry} : readNode H h g p x ts = .ok (t, es) →
    t ∈ ts ∧ x = contentId H h t es ∧ (∃ e ∈ g, e.id = x ∧ e.home = h ∧ e.type = t ∧ e.link = none) ∧
    (∀ en ∈ es, en.type ∈ qMarks t ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type) ∧
    AllPres g (keyLinkEls H h x es) := by
  intro hr
  unfold readNode at hr
  cases hf : findEl g x with
  | none => simp [hf] at hr
  | some e =>
  by_cases h1 : ts.contains e.type = true
  · by_cases h2 : (e.home == h && e.link.isNone) = true
    · simp only [hf, h1, h2, ↓reduceIte] at hr
      obtain ⟨es', hm, hr⟩ := bind_eq_ok hr
      by_cases h3 : (x == contentId H h e.type es') = true
      · simp only [h3, ↓reduceIte] at hr
        cases hr
        have he := List.mem_of_find?_eq_some hf
        have hx : e.id = x := by simpa using List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h2
        refine ⟨by simpa using h1, by simpa using h3, ⟨e, he, hx, h2.1, rfl, h2.2⟩, ?_, ?_⟩
        · intro en hen
          obtain ⟨l, hl, hF⟩ := mapM_ok_mem hm en hen
          have hl' := mem_firstById hl
          simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl'
          split at hF
          · rename_i o hlk
            obtain ⟨subs, hs, hF⟩ := bind_eq_ok hF
            have := readSubs_ok hs
            by_cases h4 : (l.home == h && l.id == keyLinkId H x ⟨l.type, o, subs⟩) = true
            · simp only [h4, ↓reduceIte] at hF
              cases hF
              exact ⟨hl'.2.2, fun s hs' => ⟨(this s hs').1, (this s hs').2.1⟩⟩
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hF; nomatch hF
          · nomatch hF
        · rw [keyLinkEls_eq, allPres_flatMap]
          intro en hen
          obtain ⟨l, hl, hF⟩ := mapM_ok_mem hm en hen
          have hl' := mem_firstById hl
          simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl'
          split at hF
          · rename_i o hlk
            obtain ⟨subs, hs, hF⟩ := bind_eq_ok hF
            have := readSubs_ok hs
            by_cases h4 : (l.home == h && l.id == keyLinkId H x ⟨l.type, o, subs⟩) = true
            · simp only [h4, ↓reduceIte] at hF
              cases hF
              simp only [Bool.and_eq_true, beq_iff_eq] at h4
              have hsx : l.link = some (x, o) := by
                have := hl'.2.1
                simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at this
                simp [hlk, this]
              simp only [keyLinkEl, allPres_cons, keyLinkEls_eq, allPres_flatMap]
              refine ⟨⟨l, hl'.1, h4.2, h4.1, rfl, hsx⟩, fun s hs' => ?_⟩
              rw [← h4.2]; exact (this s hs').2.2
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hF; nomatch hF
          · nomatch hF
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr; nomatch hr
    · simp only [hf, h1, h2, Bool.false_eq_true, ↓reduceIte] at hr; nomatch hr
  · simp only [hf, h1, Bool.false_eq_true, ↓reduceIte] at hr; nomatch hr


theorem mapM_ok_inv' {ε α β} {F : α → Except ε β} {φ : β → α} {Q : β → Prop} :
    ∀ {l : List α} {rs : List β}, (∀ a ∈ l, ∀ b, F a = .ok b → a = φ b ∧ Q b) →
    l.mapM F = .ok rs → l = rs.map φ ∧ ∀ b ∈ rs, Q b
  | [], rs, _, hm => by simp only [List.mapM_nil] at hm; cases hm; simp
  | a :: l, rs, hF, hm => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
    obtain ⟨bs, hbs, hm⟩ := bind_eq_ok hm
    cases hm
    obtain ⟨rfl, hq⟩ := hF a (List.mem_cons_self ..) b hb
    obtain ⟨rfl, hqs⟩ := mapM_ok_inv' (fun a' ha' => hF a' (List.mem_cons_of_mem _ ha')) hbs
    refine ⟨rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hq
    · exact hqs x hx

/-- Entries of type `t` with objects `os` at positions `n, n+1, …`. -/
def posEnts (t : Id) : Nat → List Metastrudel.Term → List KeyEntry
  | _, [] => []
  | n, o :: os => ⟨t, o, [posE n]⟩ :: posEnts t (n + 1) os

theorem posEnts_of_range (t : Id) :
    ∀ (L : List (Nat × Metastrudel.Term)) (n : Nat), L.map (·.1) = List.range' n L.length →
      L.map (fun (k, o) => (⟨t, o, [posE k]⟩ : KeyEntry)) = posEnts t n (L.map (·.2))
  | [], _, _ => rfl
  | (k, o) :: L, n, hL => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hL
    obtain ⟨rfl, hL⟩ := hL
    simp only [List.map_cons, posEnts, posEnts_of_range t L (k + 1) hL]

theorem posOf_some {e : KeyEntry} {n : Nat} : posOf e = some n → e.subs = [posE n] ∧ 1 ≤ n := by
  intro hp
  unfold posOf at hp
  split at hp
  · rename_i p m
    split at hp
    · rename_i hc
      cases hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      have hm : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg (by omega)
      refine ⟨?_, by omega⟩
      simp only [posE, hm]
    · cases hp
  · cases hp

theorem seq_ok {x t : Id} {es : List KeyEntry} {os : List Metastrudel.Term} :
    seq x t es = .ok os → (ofType t es).Perm (posEnts t 1 os) := by
  intro hr
  unfold seq at hr
  obtain ⟨ps, hps, hr⟩ := bind_eq_ok hr
  by_cases hc : ((ps.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.1) ==
      List.range' 1 (ps.mergeSort fun a b => decide (a.1 ≤ b.1)).length) = true
  · simp only [hc, ↓reduceIte] at hr
    cases hr
    obtain ⟨hl, -⟩ := mapM_ok_inv' (φ := fun (k, o) => (⟨t, o, [posE k]⟩ : KeyEntry)) (Q := fun _ => True)
      (fun a ha b hb => by
        have ht : a.type = t := by
          simp only [ofType, List.mem_filter, beq_iff_eq] at ha; exact ha.2
        split at hb
        · rename_i n hn
          cases hb
          obtain ⟨hs, -⟩ := posOf_some hn
          obtain ⟨at_, ao, asubs⟩ := a
          simp only at ht hs ⊢
          subst ht hs
          exact ⟨rfl, trivial⟩
        · nomatch hb) hps
    rw [hl]
    simp only [beq_iff_eq] at hc
    rw [← posEnts_of_range t _ 1 hc]
    exact ((List.mergeSort_perm _ _).map _).symm
  · simp only [hc] at hr; nomatch hr

theorem flatMap_congr' {α β} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem ofType_perm_marks :
    ∀ (Ts : List Id) (es : List KeyEntry), (∀ en ∈ es, en.type ∈ Ts) → Ts.Nodup →
      es.Perm (Ts.flatMap fun T => ofType T es)
  | [], es, hes, _ => by
    cases es with
    | nil => simp
    | cons e _ => exact absurd (hes e (List.mem_cons_self ..)) (by simp)
  | T :: Ts, es, hes, hnd => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := ofType_perm_marks Ts (es.filter fun e => !(e.type == T))
      (by
        intro en hen
        simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hen
        rcases List.mem_cons.1 (hes en hen.1) with h | h
        · exact absurd h hen.2
        · exact h) hnd'.2
    have he : (Ts.flatMap fun T' => ofType T' (es.filter fun e => !(e.type == T))) =
        Ts.flatMap fun T' => ofType T' es := by
      apply flatMap_congr'
      intro T' hT'
      simp only [ofType, List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases h : e.type = T'
      · have : T' ≠ T := fun h' => hnd'.1 (h' ▸ hT')
        simp [h, this]
      · simp [h]
    rw [List.flatMap_cons, ← he]
    exact (List.filter_append_perm (fun e => e.type == T) es).symm.trans (List.Perm.append_left _ ih)

theorem ofType_nil_subs {t T : Id} {es : List KeyEntry}
    (hsub : ∀ en ∈ es, en.type ∈ qMarks t ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type)
    (hT : qMarks T = []) : ∀ e ∈ ofType T es, e = ⟨T, e.object, []⟩ := by
  intro e he
  simp only [ofType, List.mem_filter, beq_iff_eq] at he
  obtain ⟨et, eo, es'⟩ := e
  simp only at he ⊢
  obtain ⟨he, rfl⟩ := he
  cases es' with
  | nil => rfl
  | cons s _ =>
    have := ((hsub _ he).2 s (List.mem_cons_self ..)).2
    simp [hT] at this

theorem one_ok {x t T : Id} {es : List KeyEntry} {o : Metastrudel.Term}
    (hsub : ∀ en ∈ es, en.type ∈ qMarks t ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type)
    (hT : qMarks T = []) : one x T es = .ok o → ofType T es = [⟨T, o, []⟩] := by
  intro hr
  have hn := ofType_nil_subs hsub hT
  unfold one at hr
  split at hr
  · rename_i e he
    cases hr
    rw [he, hn e (by simp [he])]
  · nomatch hr

theorem opt_ok {x t T : Id} {es : List KeyEntry} {r : Option Metastrudel.Term}
    (hsub : ∀ en ∈ es, en.type ∈ qMarks t ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type)
    (hT : qMarks T = []) : opt x T es = .ok r → ofType T es = (r.map fun o => (⟨T, o, []⟩ : KeyEntry)).toList := by
  intro hr
  have hn := ofType_nil_subs hsub hT
  unfold opt at hr
  split at hr
  · rename_i he; cases hr; simp [he]
  · rename_i e he
    cases hr
    rw [he, hn e (by simp [he])]; rfl
  · nomatch hr

theorem refOf_ok {x y : Id} {o : Metastrudel.Term} : refOf x o = .ok y → o = .ref y := by
  cases o <;> intro h <;> first | (cases h; rfl) | nomatch h

theorem natOf_ok {x : Id} {o : Metastrudel.Term} {n : Nat} : natOf x o = .ok n → o = .val (.int n) := by
  unfold natOf
  split
  · rename_i i
    split
    · rename_i hi; intro h; cases h; simp [Int.toNat_of_nonneg hi]
    · intro h; nomatch h
  · intro h; nomatch h

theorem strOf_ok {x : Id} {o : Metastrudel.Term} {s : String} : strOf x o = .ok s → o = .val (strV s) := by
  unfold strOf
  split
  · rename_i bs
    split
    · rename_i s' _
      split
      · rename_i hs; intro h; cases h; simp only [beq_iff_eq] at hs; rw [hs]
      · intro h; nomatch h
    · intro h; nomatch h
  · intro h; nomatch h


theorem posEnts_zipIdx (t : Id) (f : Clause → Id) :
    ∀ (cs : List Clause) (n : Nat),
      (cs.zipIdx n).map (fun (c, k) => refAt t (f c) k) = posEnts t n (cs.map fun c => .ref (f c))
  | [], _ => rfl
  | c :: cs, n => by
    have ih := posEnts_zipIdx t f cs (n + 1)
    simp only [refAt] at ih
    simp only [List.zipIdx_cons, List.map_cons, posEnts, refAt, ih]

theorem argEntries_eq (H : Bytes → Bytes) (h : Id) :
    ∀ (n : Nat) (ts : List Term), argEntries H h n ts = posEnts Q.arg n (ts.map (termObj H h))
  | _, [] => by simp [argEntries, posEnts]
  | n, t :: ts => by simp [argEntries, posEnts, argEntries_eq H h (n + 1) ts]

theorem bodyEntries_eq (H : Bytes → Bytes) (h : Id) :
    ∀ (n : Nat) (gs : List Goal), bodyEntries H h n gs = posEnts Q.body n (gs.map fun g => .ref (goalId H h g))
  | _, [] => by simp [bodyEntries, posEnts]
  | n, g :: gs => by simp [bodyEntries, posEnts, refAt, bodyEntries_eq H h (n + 1) gs]

theorem assumeEntries_eq (H : Bytes → Bytes) (h : Id) :
    ∀ (n : Nat) (cs : List Clause),
      assumeEntries H h n cs = posEnts Q.assume n (cs.map fun c => .ref (clauseNodeId H h Q.HypClause c))
  | _, [] => by simp [assumeEntries, posEnts]
  | n, c :: cs => by simp [assumeEntries, posEnts, refAt, assumeEntries_eq H h (n + 1) cs]

theorem termElsL_eq (H : Bytes → Bytes) (h : Id) :
    ∀ ts : List Term, termElsL H h ts = ts.flatMap (termEls H h)
  | [] => by simp [termElsL]
  | t :: ts => by simp [termElsL, termElsL_eq H h ts]

theorem goalElsL_eq (H : Bytes → Bytes) (h : Id) :
    ∀ gs : List Goal, goalElsL H h gs = gs.flatMap (goalEls H h)
  | [] => by simp [goalElsL]
  | g :: gs => by simp [goalElsL, goalElsL_eq H h gs]

theorem clauseElsL_eq (H : Bytes → Bytes) (h t : Id) :
    ∀ cs : List Clause, clauseElsL H h t cs = cs.flatMap (clauseEls H h t)
  | [] => by simp [clauseElsL]
  | c :: cs => by simp [clauseElsL, clauseElsL_eq H h t cs]

/-! Key marks of the query vocabulary. -/

theorem qm_Program : qMarks Q.Program = [Q.clause] := by decide
theorem qm_Clause : qMarks Q.Clause = [Q.head, Q.body] := by decide
theorem qm_HypClause : qMarks Q.HypClause = [Q.head, Q.body] := by decide
theorem qm_Match : qMarks Q.Match = [Q.id_, Q.home_, Q.type_, Q.isa, Q.subject, Q.object, Q.shape] := by decide
theorem qm_Call : qMarks Q.Call = [Q.pred, Q.arg] := by decide
theorem qm_Var : qMarks Q.Var = [Q.index] := by decide
theorem qm_Const : qMarks Q.Const = [Q.target] := by decide
theorem qm_App : qMarks Q.App = [Q.fun_, Q.arg] := by decide
theorem qm_Lam : qMarks Q.Lam = [Q.binder, Q.term] := by decide
theorem qm_And : qMarks Q.And = [Q.body] := by decide
theorem qm_Or : qMarks Q.Or = [Q.left, Q.right] := by decide
theorem qm_Not : qMarks Q.Not = [Q.body] := by decide
theorem qm_Pi : qMarks Q.Pi = [Q.binder, Q.body] := by decide
theorem qm_Sigma : qMarks Q.Sigma = [Q.binder, Q.body] := by decide
theorem qm_Hyp : qMarks Q.Hyp = [Q.assume, Q.body] := by decide
theorem qm_Within : qMarks Q.Within = [Q.scope, Q.body] := by decide
theorem qm_Pred : qMarks Q.Pred = [Q.symbol, Q.arity] := by decide
theorem qm_Sym : qMarks Q.Sym = [Q.symbol] := by decide
theorem qm_head : qMarks Q.head = [] := by decide
theorem qm_id_ : qMarks Q.id_ = [] := by decide
theorem qm_home_ : qMarks Q.home_ = [] := by decide
theorem qm_type_ : qMarks Q.type_ = [] := by decide
theorem qm_isa : qMarks Q.isa = [] := by decide
theorem qm_subject : qMarks Q.subject = [] := by decide
theorem qm_object : qMarks Q.object = [] := by decide
theorem qm_shape : qMarks Q.shape = [] := by decide
theorem qm_pred : qMarks Q.pred = [] := by decide
theorem qm_index : qMarks Q.index = [] := by decide
theorem qm_target : qMarks Q.target = [] := by decide
theorem qm_fun_ : qMarks Q.fun_ = [] := by decide
theorem qm_binder : qMarks Q.binder = [] := by decide
theorem qm_term : qMarks Q.term = [] := by decide
theorem qm_left : qMarks Q.left = [] := by decide
theorem qm_right : qMarks Q.right = [] := by decide
theorem qm_scope : qMarks Q.scope = [] := by decide
theorem qm_symbol : qMarks Q.symbol = [] := by decide
theorem qm_arity : qMarks Q.arity = [] := by decide

/-- A node read by `readNode` whose key entries are a permutation of `L`. -/
theorem readNode_perm {H : Bytes → Bytes} {h : Id} {g : List Element} {p x : Id} {ts : List Id}
    {t : Id} {es L : List KeyEntry} (hr : readNode H h g p x ts = .ok (t, es)) (hp : es.Perm L) :
    t ∈ ts ∧ x = contentId H h t L ∧ AllPres g (nodeEls H h t L) := by
  obtain ⟨ht, hx, ⟨e, he, hid, hh, hty, hl⟩, -, hk⟩ := readNode_ok hr
  refine ⟨ht, hx.trans (contentId_perm_any H h t hp), nodeEls_perm hp ?_⟩
  simp only [nodeEls, allPres_cons]
  exact ⟨⟨e, he, hid.trans hx, hh, hty, hl⟩, hx ▸ hk⟩


theorem es_perm {H : Bytes → Bytes} {h : Id} {g : List Element} {p x : Id} {ts : List Id}
    {t : Id} {es : List KeyEntry} {Ts : List Id} (hr : readNode H h g p x ts = .ok (t, es))
    (hT : qMarks t = Ts) (hnd : Ts.Nodup) : es.Perm (Ts.flatMap fun T => ofType T es) :=
  ofType_perm_marks Ts es (fun en hen => hT ▸ ((readNode_ok hr).2.2.2.1 en hen).1) hnd

theorem decVar_ok {c : Ctx} {p x : Id} {i : Nat} :
    decVar c p x = .ok i → x = varId c.H c.h i ∧ AllPres c.g (varEls c.H c.h i) := by
  intro hr
  unfold decVar at hr
  obtain ⟨⟨t, es⟩, hrd, hr1⟩ := bind_eq_ok hr
  obtain ⟨o, ho, hr2⟩ := bind_eq_ok hr1
  have hsub := (readNode_ok hrd).2.2.2.1
  have ht : t = Q.Var := by simpa using (readNode_ok hrd).1
  subst ht
  have h1 := one_ok hsub qm_index ho
  rw [natOf_ok hr2] at h1
  have hp := es_perm hrd qm_Var (by decide)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
  obtain ⟨-, hx, hall⟩ := readNode_perm hrd hp
  exact ⟨hx, hall⟩


theorem decSlot_ok {c : Ctx} {p : Id} {os : Bool} {o : Metastrudel.Term} {s : Slot} :
    decSlot c p os o = .ok s → o = slotObj c.H c.h s ∧ AllPres c.g (slotEls c.H c.h s) := by
  intro hr
  unfold decSlot at hr
  split at hr
  · rename_i v
    split at hr
    · cases hr; exact ⟨rfl, AllPres.nil⟩
    · nomatch hr
  · rename_i y
    obtain ⟨⟨t, es⟩, hrd, hr1⟩ := bind_eq_ok hr
    have hsub := (readNode_ok hrd).2.2.2.1
    have ht : t = Q.Var ∨ t = Q.Const := by simpa using (readNode_ok hrd).1
    rcases ht with rfl | rfl
    · simp only [show (Q.Var == Q.Var) = true from rfl, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨i, hi, hr3⟩ := bind_eq_ok hr2
      cases hr3
      have h1 := one_ok hsub qm_index ho
      rw [natOf_ok hi] at h1
      have hp := es_perm hrd qm_Var (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      obtain ⟨-, hx, hall⟩ := readNode_perm hrd hp
      exact ⟨by rw [hx]; rfl, hall⟩
    · simp only [show (Q.Const == Q.Var) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨z, hz, hr3⟩ := bind_eq_ok hr2
      cases hr3
      have h1 := one_ok hsub qm_target ho
      rw [refOf_ok hz] at h1
      have hp := es_perm hrd qm_Const (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      obtain ⟨-, hx, hall⟩ := readNode_perm hrd hp
      exact ⟨by rw [hx]; rfl, hall⟩


/-- The key entry of an optional slot. -/
def optE (H : Bytes → Bytes) (h T : Id) (r : Option Slot) : List KeyEntry :=
  (r.map fun s => (⟨T, slotObj H h s, []⟩ : KeyEntry)).toList

theorem decOptSlot_ok {c : Ctx} {x t T : Id} {os : Bool} {es : List KeyEntry} {r : Option Slot}
    (hsub : ∀ en ∈ es, en.type ∈ qMarks t ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type)
    (hT : qMarks T = []) :
    decOptSlot c x T os es = .ok r → ofType T es = optE c.H c.h T r ∧ AllPres c.g (optSlotEls c.H c.h r) := by
  intro hr
  unfold decOptSlot at hr
  obtain ⟨o?, ho, hr1⟩ := bind_eq_ok hr
  have h1 := opt_ok hsub hT ho
  cases o? with
  | none => cases hr1; exact ⟨h1, AllPres.nil⟩
  | some o =>
    obtain ⟨s, hs, hr2⟩ := bind_eq_ok hr1
    cases hr2
    obtain ⟨rfl, hall⟩ := decSlot_ok hs
    exact ⟨h1, hall⟩

theorem entries_eq (H : Bytes → Bytes) (h : Id) (m : MatchPat) :
    m.entries H h = optE H h Q.id_ m.id ++ optE H h Q.home_ m.home ++
      optE H h (if m.withSubtypes then Q.isa else Q.type_) m.ty ++ optE H h Q.subject m.subject ++
      optE H h Q.object m.object ++ (m.shape.map fun s => refE Q.shape s.id).toList := by
  obtain ⟨a, b, c, d, e, f, g⟩ := m
  unfold MatchPat.entries
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl

theorem decMatch_ok {c : Ctx} {x : Id} {es : List KeyEntry} {m : MatchPat}
    (hsub : ∀ en ∈ es, en.type ∈ qMarks Q.Match ∧ ∀ s ∈ en.subs, s.subs = [] ∧ s.type ∈ qMarks en.type)
    (hp : es.Perm (List.flatMap (fun T => ofType T es) [Q.id_, Q.home_, Q.type_, Q.isa, Q.subject, Q.object, Q.shape])) :
    decMatch c x es = .ok m → es.Perm (m.entries c.H c.h) ∧
      AllPres c.g (optSlotEls c.H c.h m.id ++ optSlotEls c.H c.h m.home ++ optSlotEls c.H c.h m.ty ++
        optSlotEls c.H c.h m.subject ++ optSlotEls c.H c.h m.object) := by
  intro hr
  unfold decMatch at hr
  obtain ⟨ty, hty, hr⟩ := bind_eq_ok hr
  obtain ⟨isa, hisa, hr⟩ := bind_eq_ok hr
  by_cases hb : (ty.isSome && isa.isSome) = true
  · simp only [hb, ↓reduceIte] at hr; nomatch hr
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr
  obtain ⟨sh, hsh, hr⟩ := bind_eq_ok hr
  have hsh' := opt_ok hsub qm_shape hsh
  -- the shape, and what it contributes to the entries
  obtain ⟨shape, hshape, hr⟩ : ∃ shape : Option Shape,
      ofType Q.shape es = (shape.map fun s => refE Q.shape s.id).toList ∧
      (do
        let a ← decOptSlot c x Q.id_ false es
        let b ← decOptSlot c x Q.home_ false es
        let d ← decOptSlot c x Q.subject false es
        let e ← decOptSlot c x Q.object true es
        pure ({ id := a, home := b, ty := ty.or isa, subject := d, object := e,
                withSubtypes := isa.isSome, shape := shape } : MatchPat)) = Except.ok m := by
    rcases sh with _ | (s | v)
    · exact ⟨none, hsh', hr⟩
    · by_cases h1 : (s == Shape.atom.id) = true
      · simp only [h1, ↓reduceIte] at hr
        simp only [beq_iff_eq] at h1
        exact ⟨some .atom, by rw [hsh', h1]; rfl, hr⟩
      · by_cases h2 : (s == Shape.link.id) = true
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hr
          simp only [beq_iff_eq] at h2
          exact ⟨some .link, by rw [hsh', h2]; rfl, hr⟩
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hr; nomatch hr
    · nomatch hr
  obtain ⟨a, ha, hr⟩ := bind_eq_ok hr
  obtain ⟨b, hb', hr⟩ := bind_eq_ok hr
  obtain ⟨d, hd, hr⟩ := bind_eq_ok hr
  obtain ⟨e, he, hr⟩ := bind_eq_ok hr
  cases hr
  obtain ⟨hty1, hty2⟩ := decOptSlot_ok hsub qm_type_ hty
  obtain ⟨hisa1, hisa2⟩ := decOptSlot_ok hsub qm_isa hisa
  obtain ⟨ha1, ha2⟩ := decOptSlot_ok hsub qm_id_ ha
  obtain ⟨hb1, hb2⟩ := decOptSlot_ok hsub qm_home_ hb'
  obtain ⟨hd1, hd2⟩ := decOptSlot_ok hsub qm_subject hd
  obtain ⟨he1, he2⟩ := decOptSlot_ok hsub qm_object he
  have hty' : optE c.H c.h Q.type_ ty ++ optE c.H c.h Q.isa isa =
      optE c.H c.h (if isa.isSome then Q.isa else Q.type_) (ty.or isa) := by
    cases ty <;> cases isa <;> simp_all [optE]
  have hall : AllPres c.g (optSlotEls c.H c.h (ty.or isa)) := by
    cases ty <;> cases isa <;> simp_all [optSlotEls, AllPres.nil]
  refine ⟨?_, ?_⟩
  · refine hp.trans ?_
    rw [entries_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hty1, hisa1, ha1, hb1, hd1, he1, hshape,
      List.append_assoc]
    rw [← List.append_assoc (optE c.H c.h Q.type_ ty), hty']
  · simp only [allPres_append]
    exact ⟨⟨⟨⟨ha2, hb2⟩, hall⟩, hd2⟩, he2⟩


theorem decTerm_ok (c : Ctx) :
    ∀ (f d : Nat) (p : Id) (o : Metastrudel.Term) (t : Term), decTerm c f d p o = .ok t →
      o = termObj c.H c.h t ∧ AllPres c.g (termEls c.H c.h t)
  | 0, _, _, _, _, hr => by simp [decTerm] at hr
  | _ + 1, 0, _, _, _, hr => by simp [decTerm] at hr
  | f + 1, d + 1, p, .val v, t, hr => by
    simp only [decTerm] at hr
    split at hr
    · cases hr; exact ⟨rfl, by simp [termEls, AllPres.nil]⟩
    · nomatch hr
  | f + 1, d + 1, p, .ref x, t, hr => by
    simp only [decTerm] at hr
    obtain ⟨⟨ty, es⟩, hrd, hr1⟩ := bind_eq_ok hr
    have hsub := (readNode_ok hrd).2.2.2.1
    have ht : ty = Q.Var ∨ ty = Q.Const ∨ ty = Q.App ∨ ty = Q.Lam := by simpa using (readNode_ok hrd).1
    rcases ht with rfl | rfl | rfl | rfl
    · simp only [show (Q.Var == Q.Var) = true from rfl, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨i, hi, hr3⟩ := bind_eq_ok hr2
      cases hr3
      have h1 := one_ok hsub qm_index ho
      rw [natOf_ok hi] at h1
      have hp := es_perm hrd qm_Var (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      obtain ⟨-, hx, hall⟩ := readNode_perm hrd hp
      exact ⟨by rw [hx]; rfl, hall⟩
    · simp only [show (Q.Const == Q.Var) = false from rfl, show (Q.Const == Q.Const) = true from rfl,
        Bool.false_eq_true, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨z, hz, hr3⟩ := bind_eq_ok hr2
      cases hr3
      have h1 := one_ok hsub qm_target ho
      rw [refOf_ok hz] at h1
      have hp := es_perm hrd qm_Const (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      obtain ⟨-, hx, hall⟩ := readNode_perm hrd hp
      exact ⟨by rw [hx]; rfl, hall⟩
    · simp only [show (Q.App == Q.Var) = false from rfl, show (Q.App == Q.Const) = false from rfl,
        show (Q.App == Q.App) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨fn, hfn, hr3⟩ := bind_eq_ok hr2
      obtain ⟨os, hos, hr4⟩ := bind_eq_ok hr3
      obtain ⟨args, hargs, hr5⟩ := bind_eq_ok hr4
      cases hr5
      have h1 := one_ok hsub qm_fun_ ho
      rw [refOf_ok hfn] at h1
      have h2 := seq_ok hos
      obtain ⟨rfl, hall⟩ := mapM_ok_inv (fun a b hab => decTerm_ok c f d x a b hab) hargs
      have hp := es_perm hrd qm_App (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      have hp' := hp.trans (List.Perm.cons _ h2)
      rw [← argEntries_eq] at hp'
      obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp'
      refine ⟨by rw [hx]; rfl, ?_⟩
      simp only [termEls, allPres_append, termElsL_eq, allPres_flatMap]
      exact ⟨hn, hall⟩
    · simp only [show (Q.Lam == Q.Var) = false from rfl, show (Q.Lam == Q.Const) = false from rfl,
        show (Q.Lam == Q.App) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hr1
      obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨bx, hbx, hr3⟩ := bind_eq_ok hr2
      obtain ⟨b, hb, hr4⟩ := bind_eq_ok hr3
      obtain ⟨o'', ho', hr5⟩ := bind_eq_ok hr4
      obtain ⟨t', ht', hr6⟩ := bind_eq_ok hr5
      cases hr6
      have h1 := one_ok hsub qm_binder ho
      rw [refOf_ok hbx] at h1
      have h2 := one_ok hsub qm_term ho'
      obtain ⟨rfl, hv⟩ := decVar_ok hb
      obtain ⟨rfl, hall⟩ := decTerm_ok c f d x o'' t' ht'
      have hp := es_perm hrd qm_Lam (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2] at hp
      obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp
      refine ⟨by rw [hx]; rfl, ?_⟩
      simp only [termEls, allPres_append]
      exact ⟨⟨hn, hv⟩, hall⟩


theorem decGoal_ok (c : Ctx) : ∀ f : Nat,
    (∀ d p x G, decGoal c f d p x = .ok G → x = goalId c.H c.h G ∧ AllPres c.g (goalEls c.H c.h G)) ∧
    (∀ d p x t C, qMarks t = [Q.head, Q.body] → decClauseNode c f d p x t = .ok C →
      x = clauseNodeId c.H c.h t C ∧ AllPres c.g (clauseEls c.H c.h t C))
  | 0 => ⟨fun _ _ _ _ hr => by simp [decGoal] at hr, fun _ _ _ _ _ _ hr => by simp [decClauseNode] at hr⟩
  | f + 1 => by
    obtain ⟨ihG, ihC⟩ := decGoal_ok c f
    -- a body list under node `y`
    have hbody : ∀ (d : Nat) (y : Id) (os : List Metastrudel.Term) (gs : List Goal),
        os.mapM (fun o => do decGoal c f d y (← refOf y o)) = .ok gs →
        os = gs.map (fun G => .ref (goalId c.H c.h G)) ∧ ∀ G ∈ gs, AllPres c.g (goalEls c.H c.h G) := by
      intro d y os gs hm
      refine mapM_ok_inv (fun o G hG => ?_) hm
      obtain ⟨z, hz, hG⟩ := bind_eq_ok hG
      obtain ⟨rfl, hall⟩ := ihG _ _ _ _ hG
      exact ⟨refOf_ok hz, hall⟩
    -- a body read from the entries `es` of node `y`
    have hbody' : ∀ (d : Nat) (y : Id) (es : List KeyEntry) (os : List Metastrudel.Term) (gs : List Goal),
        seq y Q.body es = .ok os → os.mapM (fun o => do decGoal c f d y (← refOf y o)) = .ok gs →
        (ofType Q.body es).Perm (bodyEntries c.H c.h 1 gs) ∧ AllPres c.g (goalElsL c.H c.h gs) := by
      intro d y es os gs hos hm
      obtain ⟨rfl, hall⟩ := hbody d y os gs hm
      refine ⟨by rw [bodyEntries_eq]; exact seq_ok hos, ?_⟩
      rw [goalElsL_eq, allPres_flatMap]; exact hall
    refine ⟨?_, ?_⟩
    · intro d p x G hr
      cases d with
      | zero => simp [decGoal] at hr
      | succ d =>
      simp only [decGoal] at hr
      obtain ⟨⟨ty, es⟩, hrd, hr1⟩ := bind_eq_ok hr
      have hsub := (readNode_ok hrd).2.2.2.1
      have ht : ty = Q.Match ∨ ty = Q.Call ∨ ty = Q.Or ∨ ty = Q.Not ∨ ty = Q.Pi ∨ ty = Q.Sigma ∨
          ty = Q.Hyp ∨ ty = Q.Within := by simpa [goalTypes] using (readNode_ok hrd).1
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- Match
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨m, hm, hr2⟩ := bind_eq_ok hr1
        cases hr2
        have hp := es_perm hrd qm_Match (by decide)
        obtain ⟨hp', hall⟩ := decMatch_ok hsub hp hm
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp'
        refine ⟨hx, ?_⟩
        simp only [goalEls, matchEls, allPres_append] at hall ⊢
        exact ⟨⟨⟨⟨⟨hn, hall.1.1.1.1⟩, hall.1.1.1.2⟩, hall.1.1.2⟩, hall.1.2⟩, hall.2⟩
      · -- Call
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨o', ho, hr2⟩ := bind_eq_ok hr1
        obtain ⟨pr, hpr, hr3⟩ := bind_eq_ok hr2
        obtain ⟨os, hos, hr4⟩ := bind_eq_ok hr3
        obtain ⟨args, hargs, hr5⟩ := bind_eq_ok hr4
        obtain ⟨u, -, hr6⟩ := bind_eq_ok hr5
        cases hr6
        have h1 := one_ok hsub qm_pred ho
        rw [refOf_ok hpr] at h1
        have h2 := seq_ok hos
        obtain ⟨rfl, hall⟩ := mapM_ok_inv (fun a b hab => decTerm_ok c f d x a b hab) hargs
        have hp := es_perm hrd qm_Call (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
        have hp' := hp.trans (List.Perm.cons _ h2)
        rw [← argEntries_eq] at hp'
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp'
        refine ⟨hx, ?_⟩
        simp only [goalEls, callEls, allPres_append, termElsL_eq, allPres_flatMap]
        exact ⟨hn, hall⟩
      · -- Or
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨o1, ho1, hr2⟩ := bind_eq_ok hr1
        obtain ⟨l, hl, hr3⟩ := bind_eq_ok hr2
        obtain ⟨o2, ho2, hr4⟩ := bind_eq_ok hr3
        obtain ⟨r, hr', hr5⟩ := bind_eq_ok hr4
        obtain ⟨⟨tl, les⟩, hrl, hr6⟩ := bind_eq_ok hr5
        obtain ⟨⟨tr, res⟩, hrr, hr7⟩ := bind_eq_ok hr6
        obtain ⟨osl, hosl, hr7a⟩ := bind_eq_ok hr7
        obtain ⟨lg, hlg, hr8⟩ := bind_eq_ok hr7a
        obtain ⟨osr, hosr, hr8a⟩ := bind_eq_ok hr8
        obtain ⟨rg, hrg, hr9⟩ := bind_eq_ok hr8a
        cases hr9
        have h1 := one_ok hsub qm_left ho1
        rw [refOf_ok hl] at h1
        have h2 := one_ok hsub qm_right ho2
        rw [refOf_ok hr'] at h2
        have htl : tl = Q.And := by simpa using (readNode_ok hrl).1
        have htr : tr = Q.And := by simpa using (readNode_ok hrr).1
        subst htl htr
        obtain ⟨hlp, hlall⟩ := hbody' d l les osl lg hosl hlg
        obtain ⟨hrp, hrall⟩ := hbody' d r res osr rg hosr hrg
        have hlp' := (es_perm hrl qm_And (by decide)).trans (by simpa using hlp)
        have hrp' := (es_perm hrr qm_And (by decide)).trans (by simpa using hrp)
        obtain ⟨-, hlx, hln⟩ := readNode_perm hrl hlp'
        obtain ⟨-, hrx, hrn⟩ := readNode_perm hrr hrp'
        have hp := es_perm hrd qm_Or (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2] at hp
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp
        subst hlx hrx
        refine ⟨hx, ?_⟩
        simp only [goalEls, allPres_append]
        exact ⟨⟨⟨⟨hn, hln⟩, hrn⟩, hlall⟩, hrall⟩
      · -- Not
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨osb, hosb, hr1a⟩ := bind_eq_ok hr1
        obtain ⟨body, hb, hr2⟩ := bind_eq_ok hr1a
        cases hr2
        obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
        have hp := (es_perm hrd qm_Not (by decide)).trans (by simpa using hbp)
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd hp
        exact ⟨hx, by simp only [goalEls, allPres_append]; exact ⟨hn, hball⟩⟩
      · -- Pi
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨osb, hosb, hr1a⟩ := bind_eq_ok hr1
        obtain ⟨body, hb, hr2⟩ := bind_eq_ok hr1a
        obtain ⟨o', ho, hr3⟩ := bind_eq_ok hr2
        obtain ⟨bx, hbx, hr4⟩ := bind_eq_ok hr3
        obtain ⟨i, hi, hr5⟩ := bind_eq_ok hr4
        cases hr5
        obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
        have h1 := one_ok hsub qm_binder ho
        rw [refOf_ok hbx] at h1
        obtain ⟨rfl, hv⟩ := decVar_ok hi
        have hp := es_perm hrd qm_Pi (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans (List.Perm.cons _ hbp))
        exact ⟨hx, by simp only [goalEls, allPres_append]; exact ⟨⟨hn, hv⟩, hball⟩⟩
      · -- Sigma
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨osb, hosb, hr1a⟩ := bind_eq_ok hr1
        obtain ⟨body, hb, hr2⟩ := bind_eq_ok hr1a
        obtain ⟨o', ho, hr3⟩ := bind_eq_ok hr2
        obtain ⟨bx, hbx, hr4⟩ := bind_eq_ok hr3
        obtain ⟨i, hi, hr5⟩ := bind_eq_ok hr4
        cases hr5
        obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
        have h1 := one_ok hsub qm_binder ho
        rw [refOf_ok hbx] at h1
        obtain ⟨rfl, hv⟩ := decVar_ok hi
        have hp := es_perm hrd qm_Sigma (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans (List.Perm.cons _ hbp))
        exact ⟨hx, by simp only [goalEls, allPres_append]; exact ⟨⟨hn, hv⟩, hball⟩⟩
      · -- Hyp
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨osb, hosb, hr1a⟩ := bind_eq_ok hr1
        obtain ⟨body, hb, hr2⟩ := bind_eq_ok hr1a
        obtain ⟨os, hos, hr3⟩ := bind_eq_ok hr2
        obtain ⟨a, ha, hr4⟩ := bind_eq_ok hr3
        cases hr4
        obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
        obtain ⟨rfl, hall⟩ := mapM_ok_inv (φ := fun C => .ref (clauseNodeId c.H c.h Q.HypClause C))
          (Q := fun C => AllPres c.g (clauseEls c.H c.h Q.HypClause C))
          (fun o C hC => by
            obtain ⟨z, hz, hC⟩ := bind_eq_ok hC
            obtain ⟨rfl, hall⟩ := ihC _ _ _ _ _ qm_HypClause hC
            exact ⟨refOf_ok hz, hall⟩) ha
        have h2 := seq_ok hos
        rw [← assumeEntries_eq] at h2
        have hp := es_perm hrd qm_Hyp (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans (List.Perm.append h2 hbp))
        refine ⟨hx, ?_⟩
        simp only [goalEls, allPres_append, clauseElsL_eq, allPres_flatMap]
        exact ⟨⟨hn, hall⟩, hball⟩
      · -- Within
        simp (config := { decide := true }) only [↓reduceIte] at hr1
        obtain ⟨osb, hosb, hr1a⟩ := bind_eq_ok hr1
        obtain ⟨body, hb, hr2⟩ := bind_eq_ok hr1a
        obtain ⟨o', ho, hr3⟩ := bind_eq_ok hr2
        obtain ⟨s, hs, hr4⟩ := bind_eq_ok hr3
        cases hr4
        obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
        have h1 := one_ok hsub qm_scope ho
        obtain ⟨rfl, hsl⟩ := decSlot_ok hs
        have hp := es_perm hrd qm_Within (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
        obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans (List.Perm.cons _ hbp))
        exact ⟨hx, by simp only [goalEls, allPres_append]; exact ⟨⟨hn, hsl⟩, hball⟩⟩
    · intro d p x t C hqt hr
      cases d with
      | zero => simp [decClauseNode] at hr
      | succ d =>
      simp only [decClauseNode] at hr
      obtain ⟨⟨ty, es⟩, hrd, hr1⟩ := bind_eq_ok hr
      have hsub := (readNode_ok hrd).2.2.2.1
      have ht : ty = t := by simpa using (readNode_ok hrd).1
      subst ht
      obtain ⟨o1, ho1, hr2⟩ := bind_eq_ok hr1
      obtain ⟨hd, hhd, hr3⟩ := bind_eq_ok hr2
      obtain ⟨⟨tc, hes⟩, hrc, hr4⟩ := bind_eq_ok hr3
      obtain ⟨o2, ho2, hr5⟩ := bind_eq_ok hr4
      obtain ⟨pr, hpr, hr6⟩ := bind_eq_ok hr5
      obtain ⟨os, hos, hr7⟩ := bind_eq_ok hr6
      obtain ⟨args, hargs, hr8⟩ := bind_eq_ok hr7
      obtain ⟨osb, hosb, hr8a⟩ := bind_eq_ok hr8
      obtain ⟨body, hb, hr9⟩ := bind_eq_ok hr8a
      cases hr9
      have htc : tc = Q.Call := by simpa using (readNode_ok hrc).1
      subst htc
      have hsubc := (readNode_ok hrc).2.2.2.1
      have h1 := one_ok hsub qm_head ho1
      rw [refOf_ok hhd] at h1
      have h2 := one_ok hsubc qm_pred ho2
      rw [refOf_ok hpr] at h2
      have h3 := seq_ok hos
      obtain ⟨rfl, hall⟩ := mapM_ok_inv (fun a b hab => decTerm_ok c f d hd a b hab) hargs
      have hpc := es_perm hrc qm_Call (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h2] at hpc
      have hpc' := hpc.trans (List.Perm.cons _ h3)
      rw [← argEntries_eq] at hpc'
      obtain ⟨-, hcx, hcn⟩ := readNode_perm hrc hpc'
      subst hcx
      obtain ⟨hbp, hball⟩ := hbody' d x es osb body hosb hb
      have hp := es_perm hrd hqt (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
      obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans (List.Perm.cons _ hbp))
      refine ⟨hx, ?_⟩
      simp only [clauseEls, callEls, allPres_append, termElsL_eq, allPres_flatMap]
      exact ⟨⟨hn, hcn, hall⟩, hball⟩


theorem readLocal_ok {H : Bytes → Bytes} {h : Id} {g : List Element} {x : Id} {l : Local} :
    readLocal H h g x = .ok (some l) → AllPres g (localEls H h l) := by
  intro hr
  unfold readLocal at hr
  split at hr
  · split at hr
    · obtain ⟨⟨t, es⟩, hrd, hr1⟩ := bind_eq_ok hr
      have hsub := (readNode_ok hrd).2.2.2.1
      have ht : t = Q.Pred ∨ t = Q.Sym := by simpa using (readNode_ok hrd).1
      obtain ⟨o, ho, hr2⟩ := bind_eq_ok hr1
      obtain ⟨n, hn, hr3⟩ := bind_eq_ok hr2
      have h1 := one_ok hsub qm_symbol ho
      rw [strOf_ok hn] at h1
      rcases ht with rfl | rfl
      · simp (config := { decide := true }) only [↓reduceIte] at hr3
        obtain ⟨o', ho', hr4⟩ := bind_eq_ok hr3
        obtain ⟨k, hk, hr5⟩ := bind_eq_ok hr4
        cases hr5
        have h2 := one_ok hsub qm_arity ho'
        rw [natOf_ok hk] at h2
        have hp := es_perm hrd qm_Pred (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2] at hp
        exact (readNode_perm hrd hp).2.2
      · simp (config := { decide := true }) only [↓reduceIte] at hr3
        cases hr3
        have hp := es_perm hrd qm_Sym (by decide)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1] at hp
        exact (readNode_perm hrd hp).2.2
    · nomatch hr
  · nomatch hr

theorem filterMapM_loop_ok {ε α β} {f : α → Except ε (Option β)} :
    ∀ (as : List α) (bs ys : List β), List.filterMapM.loop f as bs = .ok ys →
      ∀ y ∈ ys, y ∈ bs ∨ ∃ a ∈ as, f a = .ok (some y)
  | [], bs, ys, hr => by
    simp only [List.filterMapM.loop] at hr
    cases hr
    intro y hy; exact .inl (List.mem_reverse.1 hy)
  | a :: as, bs, ys, hr => by
    simp only [List.filterMapM.loop] at hr
    obtain ⟨b?, hb, hr⟩ := bind_eq_ok hr
    intro y hy
    cases b? with
    | none =>
      rcases filterMapM_loop_ok as bs ys hr y hy with h | ⟨a', ha', h⟩
      · exact .inl h
      · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
    | some b =>
      rcases filterMapM_loop_ok as (b :: bs) ys hr y hy with h | ⟨a', ha', h⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨a, List.mem_cons_self .., hb⟩
        · exact .inl h
      · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h⟩

theorem localsOf_ok {H : Bytes → Bytes} {h : Id} {g : List Element} {q : Program} {ls : List Local} :
    localsOf H h g q = .ok ls → ∀ l ∈ ls, AllPres g (localEls H h l) := by
  intro hr l hl
  unfold localsOf List.filterMapM at hr
  rcases filterMapM_loop_ok _ _ _ hr l hl with h | ⟨x, -, hx⟩
  · simp at h
  · exact readLocal_ok hx

theorem checkDecoded_locals {H : Bytes → Bytes} {h root : Id} {g : List Element} {q₀ q : Program}
    {ls : List Local} : checkDecoded H h root g q₀ = .ok (q, ls) → localsOf H h g q₀ = .ok ls := by
  unfold checkDecoded
  intro hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · rename_i ls' hls
      split at hc
      · cases hc
      · split at hc
        · cases hc; exact hls
        · cases hc

theorem decodeWalk_ok {H : Bytes → Bytes} {h root : Id} {g : List Element} {cs : List Clause} :
    decodeWalk H h root g = .ok cs →
    root = rootId H h ⟨cs⟩ ∧
    AllPres g (nodeEls H h Q.Program ((numbered cs).map fun (c, n) => refAt Q.clause (clauseId H h c) n)) ∧
    AllPres g (clauseElsL H h Q.Clause cs) := by
  intro hr
  unfold decodeWalk at hr
  dsimp only at hr
  cases hf : findEl g root with
  | none => simp only [hf] at hr; nomatch hr
  | some e =>
    by_cases hc : (e.type == Q.Program && e.home == h && e.link.isNone) = true
    · simp only [hf, hc, ↓reduceIte] at hr
      obtain ⟨⟨t, es⟩, hrd, hr1⟩ := bind_eq_ok hr
      obtain ⟨os, hos, hr2⟩ := bind_eq_ok hr1
      have ht : t = Q.Program := by simpa using (readNode_ok hrd).1
      subst ht
      obtain ⟨rfl, hall⟩ := mapM_ok_inv (φ := fun C => .ref (clauseNodeId H h Q.Clause C))
        (Q := fun C => AllPres g (clauseEls H h Q.Clause C))
        (fun o C hC => by
          obtain ⟨z, hz, hC⟩ := bind_eq_ok hC
          obtain ⟨rfl, hall⟩ := (decGoal_ok ⟨H, h, g, root⟩ _).2 _ _ _ _ _ qm_Clause hC
          exact ⟨refOf_ok hz, hall⟩) hr2
      have h1 := seq_ok hos
      have hp := es_perm hrd qm_Program (by decide)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
      have hl : (numbered cs).map (fun (c, n) => refAt Q.clause (clauseId H h c) n) =
          posEnts Q.clause 1 (cs.map fun C => .ref (clauseNodeId H h Q.Clause C)) :=
        posEnts_zipIdx Q.clause (clauseId H h) cs 1
      rw [← hl] at h1
      obtain ⟨-, hx, hn⟩ := readNode_perm hrd (hp.trans h1)
      refine ⟨hx, hn, ?_⟩
      rw [clauseElsL_eq, allPres_flatMap]; exact hall
    · simp only [hf, hc, Bool.false_eq_true, ↓reduceIte] at hr; nomatch hr

/-! ### Roots: `hashToId` has a finite range -/

theorem hashToId_lt (b : Bytes) : (hashToId b).raw < 2 ^ 128 := by
  simp only [hashToId, Id.kindBit]
  generalize (readNat 16 (b ++ List.replicate 16 0)).elim 0 (·.1) = n
  have := Nat.mod_lt n (show 0 < 2 ^ 127 by decide)
  omega

/-- No `hashToId ∘ H` is injective: infinitely many byte strings, at most `2^128` ids. -/
theorem not_injective_hashToId (H : Bytes → Bytes) : ¬ Function.Injective (fun b => hashToId (H b)) := by
  intro hi
  let g : Nat → Nat := fun n => (hashToId (H (List.replicate n 0))).raw
  have gi : ∀ a b, g a = g b → a = b := by
    intro a b e
    have e' : hashToId (H (List.replicate a 0)) = hashToId (H (List.replicate b 0)) := by
      cases h1 : hashToId (H (List.replicate a 0)); cases h2 : hashToId (H (List.replicate b 0))
      simp only [g, h1, h2] at e; rw [e]
    have := congrArg List.length (hi e')
    simpa using this
  have hnd : ((List.range (2 ^ 128 + 1)).map g).Nodup :=
    List.Pairwise.map g (fun a b hab e => hab (gi a b e)) List.nodup_range
  have hsub : (List.range (2 ^ 128 + 1)).map g ⊆ List.range (2 ^ 128) := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hashToId_lt _)
  have := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_range] at this
  omega

/-! ### Encoded programs are key-hash correct (task 3.3)

The proof of `encode_keyHash` reads the encoding as its nodes (`encodeNodes`) and
their Elements with the entries of their identities (`encodeItems`). -/

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have := nodup_eraseDups (as.filter fun b => !b == a)
    refine List.nodup_cons.2 ⟨?_, this⟩
    intro hm
    simp [List.mem_eraseDups] at hm
termination_by l => l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

/-! Encode as nodes -/

def nodeElsN (H : Bytes → Bytes) (h : Id) (n : Node) : List NewElement := nodeEls H h n.1 n.2

mutual
theorem keyLinkKs_fst (H : Bytes → Bytes) (h s : Id) :
    ∀ es : List KeyEntry, (keyLinkKs H h s es).map (·.1) = keyLinkEls H h s es
  | [] => by simp [keyLinkKs, keyLinkEls]
  | e :: es => by simp only [keyLinkKs, keyLinkEls, List.map_append, keyLinkK_fst H h s e, keyLinkKs_fst H h s es]
theorem keyLinkK_fst (H : Bytes → Bytes) (h s : Id) :
    ∀ e : KeyEntry, (keyLinkK H h s e).map (·.1) = keyLinkEl H h s e
  | ⟨t, o, subs⟩ => by simp only [keyLinkK, keyLinkEl, List.map_cons, keyLinkKs_fst H h _ subs]
end

theorem nodeKs_fst (H : Bytes → Bytes) (h : Id) (n : Node) : (nodeKs H h n).map (·.1) = nodeElsN H h n := by
  simp [nodeKs, nodeElsN, nodeEls, keyLinkKs_fst]

theorem slotEls_eq (H : Bytes → Bytes) (h : Id) (s : Slot) : slotEls H h s = (slotNs s).flatMap (nodeElsN H h) := by
  cases s <;> simp [slotEls, slotNs, varNs, constNs, varEls, constEls, nodeElsN]

theorem optSlotEls_eq (H : Bytes → Bytes) (h : Id) (s : Option Slot) :
    optSlotEls H h s = (optSlotNs s).flatMap (nodeElsN H h) := by
  cases s <;> simp [optSlotEls, optSlotNs, slotEls_eq]

mutual
theorem termEls_eq (H : Bytes → Bytes) (h : Id) : ∀ t : Term, termEls H h t = (termNs H h t).flatMap (nodeElsN H h)
  | .var i => by simp [termEls, termNs, varNs, varEls, nodeElsN]
  | .const x => by simp [termEls, termNs, constNs, constEls, nodeElsN]
  | .val _ => by simp [termEls, termNs]
  | .app f args => by simp [termEls, termNs, nodeElsN, termElsL_eq' H h args]
  | .lam b t => by simp [termEls, termNs, nodeElsN, varNs, varEls, termEls_eq H h t]
theorem termElsL_eq' (H : Bytes → Bytes) (h : Id) : ∀ ts : List Term, termElsL H h ts = (termNsL H h ts).flatMap (nodeElsN H h)
  | [] => by simp [termElsL, termNsL]
  | t :: ts => by simp [termElsL, termNsL, termEls_eq H h t, termElsL_eq' H h ts]
end

theorem matchEls_eq (H : Bytes → Bytes) (h : Id) (m : MatchPat) :
    matchEls H h m = (matchNs H h m).flatMap (nodeElsN H h) := by
  simp [matchEls, matchNs, nodeElsN, optSlotEls_eq]

theorem callEls_eq (H : Bytes → Bytes) (h p : Id) (args : List Term) :
    callEls H h p args = (callNs H h p args).flatMap (nodeElsN H h) := by
  simp [callEls, callNs, nodeElsN, termElsL_eq']

mutual
theorem goalEls_eq (H : Bytes → Bytes) (h : Id) : ∀ g : Goal, goalEls H h g = (goalNs H h g).flatMap (nodeElsN H h)
  | .match_ m => by simp [goalEls, goalNs, matchEls_eq]
  | .call p args => by simp [goalEls, goalNs, callEls_eq]
  | .or l r => by simp [goalEls, goalNs, nodeElsN, goalElsL_eq' H h l, goalElsL_eq' H h r]
  | .not b => by simp [goalEls, goalNs, nodeElsN, goalElsL_eq' H h b]
  | .pi x b => by simp [goalEls, goalNs, nodeElsN, varNs, varEls, goalElsL_eq' H h b]
  | .sigma x b => by simp [goalEls, goalNs, nodeElsN, varNs, varEls, goalElsL_eq' H h b]
  | .hyp a b => by simp [goalEls, goalNs, nodeElsN, clauseElsL_eq' H h Q.HypClause a, goalElsL_eq' H h b]
  | .within s b => by simp [goalEls, goalNs, nodeElsN, slotEls_eq, goalElsL_eq' H h b]
theorem goalElsL_eq' (H : Bytes → Bytes) (h : Id) : ∀ gs : List Goal, goalElsL H h gs = (goalNsL H h gs).flatMap (nodeElsN H h)
  | [] => by simp [goalElsL, goalNsL]
  | g :: gs => by simp [goalElsL, goalNsL, goalEls_eq H h g, goalElsL_eq' H h gs]
theorem clauseEls_eq (H : Bytes → Bytes) (h t : Id) : ∀ c : Clause, clauseEls H h t c = (clauseNs H h t c).flatMap (nodeElsN H h)
  | .mk p args body => by simp [clauseEls, clauseNs, nodeElsN, callEls_eq, goalElsL_eq' H h body]
theorem clauseElsL_eq' (H : Bytes → Bytes) (h t : Id) : ∀ cs : List Clause, clauseElsL H h t cs = (clauseNsL H h t cs).flatMap (nodeElsN H h)
  | [] => by simp [clauseElsL, clauseNsL]
  | c :: cs => by simp [clauseElsL, clauseNsL, clauseEls_eq H h t c, clauseElsL_eq' H h t cs]
end

theorem localEls_eq (H : Bytes → Bytes) (h : Id) (l : Local) : localEls H h l = (localNs l).flatMap (nodeElsN H h) := by
  cases l <;> simp [localEls, localNs, nodeElsN]

theorem encode_eq_items (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) :
    encode H h q ls = ((encodeItems H h q ls).map (·.1)).eraseDups := by
  have hf : ∀ l : List Node, (l.flatMap (nodeKs H h)).map (·.1) = l.flatMap (nodeElsN H h) := by
    intro l; induction l with
    | nil => rfl
    | cons n l ih => simp only [List.flatMap_cons, List.map_append, ih, nodeKs_fst]
  simp only [encode, encodeItems, encodeNodes, List.flatMap_cons, List.map_append, hf, nodeKs_fst,
    clauseElsL_eq', localEls_eq, List.append_assoc]
  congr 2
  rw [List.flatMap_append]
  congr 1
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.flatMap_cons, List.flatMap_append, ih, localEls_eq]


/-! Node forms -/

def sForm (sing : List (Id × Metastrudel.Term)) (pos : List (Id × List Metastrudel.Term)) : List KeyEntry :=
  sing.map (fun p => ⟨p.1, p.2, []⟩) ++ pos.flatMap (fun p => posEnts p.1 1 p.2)

/-- `t` is a shipped Atom type that is not a Meta id and is neither a schema nor a data type
itself: an Atom of type `t` has the Data layer. -/
def AtomTy (t : Id) : Bool :=
  base.any (fun b => b.id == t && b.link.isNone && b.type == P.Type_ && !isMetaId b.id) &&
    !schemaTypes.contains t && !dataTypes.contains t

def FormOk (t : Id) (Ts Ps : List Id) : Prop :=
  (Ts ++ Ps).Nodup ∧ t ≠ P.key ∧ t ≠ P.card ∧ qMarks t = PS.marks base t ∧
  (∀ L ∈ PS.marks base t, L ≠ P.key ∧ L ≠ P.card) ∧
  (∀ T ∈ Ts, T ∈ PS.marks base t ∧ PS.marks base T = [] ∧ qMarks T = [] ∧
    (markCard base t T).1 ≤ 1 ∧ (markCard base t T).2.all (1 ≤ ·)) ∧
  (∀ P ∈ Ps, P ∈ PS.marks base t ∧ PS.marks base P = [Q.pos] ∧ qMarks P = [Q.pos] ∧
    markCard base t P = (0, none) ∧ markCard base P Q.pos = (1, some 1)) ∧
  (∀ L ∈ PS.marks base t, L ∉ Ts → L ∉ Ps → (markCard base t L).1 = 0) ∧
  (t ∈ qVocabIds ∧ PS.marks base t ≠ [] ∧ AtomTy t = true)

instance (t : Id) (Ts Ps : List Id) : Decidable (FormOk t Ts Ps) := by unfold FormOk; infer_instance

def NodeForm (n : Node) : Prop :=
  ∃ sing pos, n.2 = sForm sing pos ∧ FormOk n.1 (sing.map (·.1)) (pos.map (·.1))

theorem mem_posEnts {P : Id} : ∀ {n : Nat} {os : List Metastrudel.Term} {k : KeyEntry},
    k ∈ posEnts P n os → k.type = P ∧ ∃ m, n ≤ m ∧ k.subs = [posE m]
  | _, [], _, hk => by simp [posEnts] at hk
  | n, o :: os, k, hk => by
    simp only [posEnts, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ⟨rfl, n, Nat.le_refl _, rfl⟩
    · obtain ⟨h1, m, hm, h2⟩ := mem_posEnts hk
      exact ⟨h1, m, by omega, h2⟩

theorem posE_inj {a b : Nat} (h : posE a = posE b) : a = b := by
  simp only [posE, KeyEntry.mk.injEq, Metastrudel.Term.val.injEq, Value.int.injEq, true_and, and_true] at h
  exact_mod_cast h

theorem nodup_posEnts {P : Id} : ∀ {n : Nat} {os : List Metastrudel.Term}, (posEnts P n os).Nodup
  | _, [] => by simp [posEnts]
  | n, o :: os => by
    simp only [posEnts]
    refine List.nodup_cons.2 ⟨fun hk => ?_, nodup_posEnts⟩
    obtain ⟨-, m, hm, h2⟩ := mem_posEnts hk
    simp only [List.cons.injEq, and_true] at h2
    have := posE_inj h2; omega

theorem length_posEnts {P : Id} : ∀ {n : Nat} {os : List Metastrudel.Term}, (posEnts P n os).length = os.length
  | _, [] => rfl
  | _, _ :: _ => by simp [posEnts, length_posEnts]

theorem nodup_map_of_inj {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab e => hab (hf a b e)) h

theorem nodup_of_map {α β} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  List.Pairwise.of_map f (fun a b h e => h (e ▸ rfl)) h

theorem nodup_posFlat : ∀ (pos : List (Id × List Metastrudel.Term)), (pos.map (·.1)).Nodup →
    (pos.flatMap fun p => posEnts p.1 1 p.2).Nodup
  | [], _ => by simp
  | p :: pos, hnd2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd2
    simp only [List.flatMap_cons]
    refine List.nodup_append.2 ⟨nodup_posEnts, nodup_posFlat pos hnd2.2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨h1, -⟩ := mem_posEnts ha
    obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨h2, -⟩ := mem_posEnts hb
    exact hnd2.1 (h1 ▸ h2 ▸ List.mem_map_of_mem hq)

theorem length_filter_sing (L : Id) : ∀ sing : List (Id × Metastrudel.Term),
    ((sing.map fun p => (⟨p.1, p.2, []⟩ : KeyEntry)).filter (·.type == L)).length =
      ((sing.map (·.1)).filter (· == L)).length
  | [] => rfl
  | s :: sing => by
    by_cases hs : s.1 = L <;> simp [List.filter_cons, hs, length_filter_sing L sing]

/-- What the key-hash and decode proofs read off a node form. -/
theorem NodeForm.props {t : Id} {es : List KeyEntry} (hf : NodeForm (t, es)) :
    es.Nodup ∧ t ≠ P.key ∧ t ≠ P.card ∧ qMarks t = PS.marks base t ∧
    (∀ L ∈ PS.marks base t, L ≠ P.key ∧ L ≠ P.card) ∧
    (∀ k ∈ es, k.type ∈ PS.marks base t ∧
      ((k.subs = [] ∧ PS.marks base k.type = [] ∧ qMarks k.type = []) ∨
       (∃ m, k.subs = [posE m] ∧ PS.marks base k.type = [Q.pos] ∧ qMarks k.type = [Q.pos] ∧
          markCard base k.type Q.pos = (1, some 1)))) ∧
    (∀ L ∈ PS.marks base t, let n := (es.filter (·.type == L)).length;
      (markCard base t L).1 ≤ n ∧ (markCard base t L).2.all (n ≤ ·)) := by
  obtain ⟨sing, pos, rfl, hnd, hk, hc, hq, hL, hT, hP, hO, -⟩ := hf
  simp only at *
  have hnd1 := (List.nodup_append.1 hnd).1
  have hnd2 := (List.nodup_append.1 hnd).2.1
  have hdis := (List.nodup_append.1 hnd).2.2
  refine ⟨?_, hk, hc, hq, hL, ?_, ?_⟩
  · -- no duplicate entries
    unfold sForm
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · refine nodup_map_of_inj (fun a b he => ?_) (nodup_of_map hnd1)
      simp only [KeyEntry.mk.injEq, and_true] at he
      exact Prod.ext he.1 he.2
    · exact nodup_posFlat pos hnd2
    · intro a ha b hb hab
      subst hab
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨h2, -⟩ := mem_posEnts hb
      exact hdis s.1 (List.mem_map_of_mem hs) q.1 (List.mem_map_of_mem hq) h2
  · intro k hkm
    unfold sForm at hkm
    rcases List.mem_append.1 hkm with hkm | hkm
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hkm
      obtain ⟨h1, h2, h3, -⟩ := hT s.1 (List.mem_map_of_mem hs)
      exact ⟨h1, .inl ⟨rfl, h2, h3⟩⟩
    · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hkm
      obtain ⟨h1, m, -, h2⟩ := mem_posEnts hb
      obtain ⟨p1, p2, p3, -, p5⟩ := hP q.1 (List.mem_map_of_mem hq)
      rw [h1]
      exact ⟨p1, .inr ⟨m, h2, p2, p3, p5⟩⟩
  · intro L hLm
    simp only [sForm, List.filter_append, List.length_append]
    have hpos : ∀ (ps : List (Id × List Metastrudel.Term)),
        ((ps.flatMap fun p => posEnts p.1 1 p.2).filter (·.type == L)).length =
          ((ps.filter (·.1 == L)).map (·.2.length)).sum := by
      intro ps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
        by_cases hp : p.1 = L
        · have : (posEnts p.1 1 p.2).filter (·.type == L) = posEnts p.1 1 p.2 :=
            List.filter_eq_self.2 fun k hk => by simp [(mem_posEnts hk).1, hp]
          rw [this, length_posEnts]; simp [hp]
        · have : (posEnts p.1 1 p.2).filter (·.type == L) = [] :=
            List.filter_eq_nil_iff.2 fun k hk => by simp [(mem_posEnts hk).1, hp]
          simp [this, hp]
    rw [hpos, length_filter_sing]
    by_cases hT' : L ∈ sing.map (·.1)
    · have hcount : ((sing.map (·.1)).filter (· == L)).length = 1 := by
        rw [← List.count_eq_length_filter]
        exact hnd1.count_of_mem hT'
      have hnp : ((pos.filter (·.1 == L)).map (·.2.length)).sum = 0 := by
        have : pos.filter (·.1 == L) = [] := List.filter_eq_nil_iff.2 fun p hp => by
          have := hdis L hT' p.1 (List.mem_map_of_mem hp)
          intro he; simp only [beq_iff_eq] at he; exact this he.symm
        simp [this]
      rw [hcount, hnp]
      obtain ⟨-, -, -, h4, h5⟩ := hT L hT'
      exact ⟨h4, by simpa using h5⟩
    · have h0 : ((sing.map (·.1)).filter (· == L)).length = 0 := by
        simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro a ha he; simp only [beq_iff_eq] at he; exact hT' (he ▸ ha)
      rw [h0]
      by_cases hP' : L ∈ pos.map (·.1)
      · obtain ⟨-, -, -, h4, -⟩ := hP L hP'
        simp [h4]
      · have := hO L hLm hT' hP'
        refine ⟨by omega, ?_⟩
        rcases (markCard base t L).2 with _ | hi
        · rfl
        · have : pos.filter (·.1 == L) = [] := List.filter_eq_nil_iff.2 fun p hp he => by
            simp only [beq_iff_eq] at he; exact hP' (he ▸ List.mem_map_of_mem hp)
          simp [this]


/-- Every node type of the encoding is shipped. -/
theorem NodeForm.shipped {n : Node} (hn : NodeForm n) :
    n.1 ∈ qVocabIds ∧ PS.marks base n.1 ≠ [] ∧ AtomTy n.1 = true := by
  obtain ⟨_, _, _, hf⟩ := hn
  exact hf.2.2.2.2.2.2.2.2

/-! The forms of the query node types -/

set_option maxRecDepth 100000 in
theorem fo_Var : FormOk Q.Var [Q.index] [] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Const : FormOk Q.Const [Q.target] [] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_App : FormOk Q.App [Q.fun_] [Q.arg] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Lam : FormOk Q.Lam [Q.binder, Q.term] [] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Call : FormOk Q.Call [Q.pred] [Q.arg] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Or : FormOk Q.Or [Q.left, Q.right] [] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_And : FormOk Q.And [] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Not : FormOk Q.Not [] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Pi : FormOk Q.Pi [Q.binder] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Sigma : FormOk Q.Sigma [Q.binder] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Hyp : FormOk Q.Hyp [] [Q.assume, Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Within : FormOk Q.Within [Q.scope] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Clause : FormOk Q.Clause [Q.head] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_HypClause : FormOk Q.HypClause [Q.head] [Q.body] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Program : FormOk Q.Program [] [Q.clause] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Pred : FormOk Q.Pred [Q.symbol, Q.arity] [] := by decide +kernel
set_option maxRecDepth 100000 in
theorem fo_Sym : FormOk Q.Sym [Q.symbol] [] := by decide +kernel

def matchTs : List Id := [Q.id_, Q.home_, Q.type_, Q.isa, Q.subject, Q.object, Q.shape]

set_option maxRecDepth 100000 in
theorem fo_Match_all : FormOk Q.Match matchTs [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem match_lo : ∀ L ∈ PS.marks base Q.Match, (markCard base Q.Match L).1 = 0 := by decide +kernel

theorem fo_Match {Ts : List Id} (hs : Ts.Sublist matchTs) : FormOk Q.Match Ts [] := by
  obtain ⟨hnd, a, b, c, d, hT, hP, -, hv⟩ := fo_Match_all
  simp only [List.append_nil] at hnd
  exact ⟨by rw [List.append_nil]; exact hnd.sublist hs, a, b, c, d, fun T hT' => hT T (hs.subset hT'), by simp,
    fun L hL _ _ => match_lo L hL, hv⟩


def AllForm (l : List Node) : Prop := ∀ n ∈ l, NodeForm n

theorem AllForm.nil : AllForm [] := by simp [AllForm]
theorem AllForm.cons {n : Node} {l : List Node} (h1 : NodeForm n) (h2 : AllForm l) : AllForm (n :: l) := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact h1
  · exact h2 x hx
theorem AllForm.append {a b : List Node} (h1 : AllForm a) (h2 : AllForm b) : AllForm (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem nf_var (i : Nat) : AllForm (varNs i) :=
  AllForm.cons ⟨[(Q.index, .val (.int i))], [], by simp [sForm], fo_Var⟩ AllForm.nil
theorem nf_const (x : Id) : AllForm (constNs x) :=
  AllForm.cons ⟨[(Q.target, .ref x)], [], by simp [sForm, refE], fo_Const⟩ AllForm.nil
theorem nf_slot (s : Slot) : AllForm (slotNs s) := by
  cases s
  · exact nf_var _
  · exact nf_const _
  · exact AllForm.nil
theorem nf_optSlot (s : Option Slot) : AllForm (optSlotNs s) := by
  cases s
  · exact AllForm.nil
  · exact nf_slot _

theorem sForm_pos1 (P : Id) (os : List Metastrudel.Term) (sing : List (Id × Metastrudel.Term)) :
    sing.map (fun p => (⟨p.1, p.2, []⟩ : KeyEntry)) ++ posEnts P 1 os = sForm sing [(P, os)] := by
  simp [sForm]

mutual
theorem nf_term (H : Bytes → Bytes) (h : Id) : ∀ t : Term, AllForm (termNs H h t)
  | .var i => nf_var i
  | .const x => nf_const x
  | .val _ => AllForm.nil
  | .app f args => AllForm.cons ⟨[(Q.fun_, .ref f)], [(Q.arg, args.map (termObj H h))],
      by simp [sForm, argEntries_eq, refE], fo_App⟩ (nf_termL H h args)
  | .lam b t => AllForm.cons ⟨[(Q.binder, .ref (varId H h b)), (Q.term, termObj H h t)], [],
      by simp [sForm, refE], fo_Lam⟩ ((nf_var b).append (nf_term H h t))
theorem nf_termL (H : Bytes → Bytes) (h : Id) : ∀ ts : List Term, AllForm (termNsL H h ts)
  | [] => AllForm.nil
  | t :: ts => (nf_term H h t).append (nf_termL H h ts)
end

def optS (H : Bytes → Bytes) (h T : Id) (r : Option Slot) : List (Id × Metastrudel.Term) :=
  (r.map fun s => (T, slotObj H h s)).toList

def matchSing (H : Bytes → Bytes) (h : Id) (m : MatchPat) : List (Id × Metastrudel.Term) :=
  optS H h Q.id_ m.id ++ optS H h Q.home_ m.home ++ optS H h (if m.withSubtypes then Q.isa else Q.type_) m.ty ++
    optS H h Q.subject m.subject ++ optS H h Q.object m.object ++ (m.shape.map fun s => (Q.shape, .ref s.id)).toList

theorem optS_sub (H : Bytes → Bytes) (h T : Id) (r : Option Slot) : ((optS H h T r).map (·.1)).Sublist [T] := by
  cases r <;> simp [optS]

theorem matchSing_sub (H : Bytes → Bytes) (h : Id) (m : MatchPat) : ((matchSing H h m).map (·.1)).Sublist matchTs := by
  simp only [matchSing, List.map_append, matchTs]
  have hty : ((optS H h (if m.withSubtypes then Q.isa else Q.type_) m.ty).map (·.1)).Sublist [Q.type_, Q.isa] := by
    split
    · exact (optS_sub H h _ _).trans (by simp)
    · exact (optS_sub H h _ _).trans (by simp)
  have hsh : ((m.shape.map fun s => ((Q.shape, .ref s.id) : Id × Metastrudel.Term)).toList.map (·.1)).Sublist [Q.shape] := by
    cases m.shape <;> simp
  have := ((((((optS_sub H h Q.id_ m.id).append (optS_sub H h Q.home_ m.home)).append hty).append
    (optS_sub H h Q.subject m.subject)).append (optS_sub H h Q.object m.object)).append hsh)
  simpa using this

theorem matchEntries_form (H : Bytes → Bytes) (h : Id) (m : MatchPat) : m.entries H h = sForm (matchSing H h m) [] := by
  have ho : ∀ T r, optE H h T r = (optS H h T r).map fun p => (⟨p.1, p.2, []⟩ : KeyEntry) := by
    intro T r; cases r <;> rfl
  rw [entries_eq]
  simp only [sForm, matchSing, ho, List.map_append, List.flatMap_nil, List.append_nil]
  cases m.shape <;> rfl

theorem nf_match (H : Bytes → Bytes) (h : Id) (m : MatchPat) : AllForm (matchNs H h m) :=
  AllForm.cons ⟨matchSing H h m, [], matchEntries_form H h m, fo_Match (matchSing_sub H h m)⟩
    (((((nf_optSlot _).append (nf_optSlot _)).append (nf_optSlot _)).append (nf_optSlot _)).append (nf_optSlot _))

theorem nf_call (H : Bytes → Bytes) (h p : Id) (args : List Term) : AllForm (callNs H h p args) :=
  AllForm.cons ⟨[(Q.pred, .ref p)], [(Q.arg, args.map (termObj H h))],
      by simp [sForm, argEntries_eq, refE], fo_Call⟩ (nf_termL H h args)

theorem bodyForm (H : Bytes → Bytes) (h : Id) (b : List Goal) :
    bodyEntries H h 1 b = posEnts Q.body 1 (b.map fun g => .ref (goalId H h g)) := bodyEntries_eq H h 1 b

mutual
theorem nf_goal (H : Bytes → Bytes) (h : Id) : ∀ g : Goal, AllForm (goalNs H h g)
  | .match_ m => nf_match H h m
  | .call p args => nf_call H h p args
  | .or l r => AllForm.cons ⟨[(Q.left, .ref (contentId H h Q.And (bodyEntries H h 1 l))),
        (Q.right, .ref (contentId H h Q.And (bodyEntries H h 1 r)))], [], by simp [sForm, refE], fo_Or⟩
      (AllForm.cons ⟨[], [(Q.body, l.map fun g => .ref (goalId H h g))], by simp [sForm, bodyForm], fo_And⟩
        (AllForm.cons ⟨[], [(Q.body, r.map fun g => .ref (goalId H h g))], by simp [sForm, bodyForm], fo_And⟩
          ((nf_goalL H h l).append (nf_goalL H h r))))
  | .not b => AllForm.cons ⟨[], [(Q.body, b.map fun g => .ref (goalId H h g))], by simp [sForm, bodyForm], fo_Not⟩
      (nf_goalL H h b)
  | .pi x b => AllForm.cons ⟨[(Q.binder, .ref (varId H h x))], [(Q.body, b.map fun g => .ref (goalId H h g))],
      by simp [sForm, bodyForm, refE], fo_Pi⟩ ((nf_var x).append (nf_goalL H h b))
  | .sigma x b => AllForm.cons ⟨[(Q.binder, .ref (varId H h x))], [(Q.body, b.map fun g => .ref (goalId H h g))],
      by simp [sForm, bodyForm, refE], fo_Sigma⟩ ((nf_var x).append (nf_goalL H h b))
  | .hyp a b => AllForm.cons ⟨[], [(Q.assume, a.map fun c => .ref (clauseNodeId H h Q.HypClause c)),
        (Q.body, b.map fun g => .ref (goalId H h g))], by simp [sForm, bodyForm, assumeEntries_eq], fo_Hyp⟩
      ((nf_clauseL H h Q.HypClause fo_HypClause a).append (nf_goalL H h b))
  | .within s b => AllForm.cons ⟨[(Q.scope, slotObj H h s)], [(Q.body, b.map fun g => .ref (goalId H h g))],
      by simp [sForm, bodyForm], fo_Within⟩ ((nf_slot s).append (nf_goalL H h b))
theorem nf_goalL (H : Bytes → Bytes) (h : Id) : ∀ gs : List Goal, AllForm (goalNsL H h gs)
  | [] => AllForm.nil
  | g :: gs => (nf_goal H h g).append (nf_goalL H h gs)
theorem nf_clause (H : Bytes → Bytes) (h t : Id) (ht : FormOk t [Q.head] [Q.body]) :
    ∀ c : Clause, AllForm (clauseNs H h t c)
  | .mk p args body => AllForm.cons ⟨[(Q.head, .ref (contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)))],
      [(Q.body, body.map fun g => .ref (goalId H h g))], by simp [sForm, bodyForm, refE], ht⟩
      ((nf_call H h p args).append (nf_goalL H h body))
theorem nf_clauseL (H : Bytes → Bytes) (h t : Id) (ht : FormOk t [Q.head] [Q.body]) :
    ∀ cs : List Clause, AllForm (clauseNsL H h t cs)
  | [] => AllForm.nil
  | c :: cs => (nf_clause H h t ht c).append (nf_clauseL H h t ht cs)
end

theorem nf_local (l : Local) : AllForm (localNs l) := by
  cases l with
  | pred n k => exact AllForm.cons ⟨[(Q.symbol, .val (strV n)), (Q.arity, .val (.int k))], [], by simp [sForm], fo_Pred⟩ AllForm.nil
  | sym n => exact AllForm.cons ⟨[(Q.symbol, .val (strV n))], [], by simp [sForm], fo_Sym⟩ AllForm.nil

theorem nf_encode (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) :
    AllForm (encodeNodes H h q ls) := by
  refine AllForm.cons ⟨[], [(Q.clause, q.clauses.map fun c => .ref (clauseId H h c))], ?_, fo_Program⟩
    ((nf_clauseL H h Q.Clause fo_Clause _).append ?_)
  · simp only [sForm, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
    exact posEnts_zipIdx Q.clause (clauseId H h) q.clauses 1
  · intro n hn
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hn
    exact nf_local l n hl


/-! Items -/

def linkOf (H : Bytes → Bytes) (h s : Id) (k : KeyEntry) : NewElement :=
  ⟨keyLinkId H s k, h, k.type, some (s, k.object), some Interval.always⟩

def atomOf (H : Bytes → Bytes) (h : Id) (n : Node) : NewElement :=
  ⟨contentId H h n.1 n.2, h, n.1, none, some Interval.always⟩

/-- A key entry of a node or key Link: no sub-entries and no marks, or one `q:pos`. -/
def KOk (k : KeyEntry) : Prop :=
  k.type ≠ P.key ∧ k.type ≠ P.card ∧
  ((k.subs = [] ∧ PS.marks base k.type = [] ∧ qMarks k.type = []) ∨
   (∃ m, k.subs = [posE m] ∧ PS.marks base k.type = [Q.pos] ∧ qMarks k.type = [Q.pos] ∧
      markCard base k.type Q.pos = (1, some 1)))

set_option maxRecDepth 100000 in
theorem pos_facts : PS.marks base Q.pos = [] ∧ qMarks Q.pos = [] ∧ Q.pos ≠ P.key ∧ Q.pos ≠ P.card := by
  decide +kernel

theorem KOk_posE (m : Nat) : KOk (posE m) :=
  ⟨pos_facts.2.2.1, pos_facts.2.2.2, .inl ⟨rfl, pos_facts.1, pos_facts.2.1⟩⟩

theorem KOk.subs {k : KeyEntry} (hk : KOk k) : ∀ j ∈ k.subs, KOk j ∧ j.type ∈ PS.marks base k.type := by
  obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, h2, -⟩⟩ := hk
  · simp [h1]
  · intro j hj; rw [h1] at hj; simp only [List.mem_singleton] at hj; subst hj
    exact ⟨KOk_posE m, by rw [h2]; simp [posE]⟩

theorem KOk.canon {k : KeyEntry} (hk : KOk k) : k.canon = k := by
  obtain ⟨t, o, subs⟩ := k
  obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hk <;> simp only at h1 <;> subst h1 <;>
    simp [KeyEntry.canon, canonL, sortKE, posE, List.mergeSort]

/-- What every emitted Element satisfies, with the entries of its identity. -/
def ItemOk (a : NewElement × List KeyEntry) : Prop :=
  a.1.type ≠ P.key ∧ a.1.type ≠ P.card ∧ a.1.home = a.1.home ∧ a.2.Nodup ∧
  (∀ k ∈ a.2, k.type ∈ PS.marks base a.1.type ∧ KOk k) ∧
  (∀ L ∈ PS.marks base a.1.type, let n := (a.2.filter (·.type == L)).length;
      (markCard base a.1.type L).1 ≤ n ∧ (markCard base a.1.type L).2.all (n ≤ ·))

theorem itemOk_link (H : Bytes → Bytes) (h s : Id) {k : KeyEntry} (hk : KOk k) : ItemOk (linkOf H h s k, k.subs) := by
  have hs := hk.subs
  obtain ⟨k1, k2, hk3⟩ := hk
  refine ⟨k1, k2, rfl, ?_, fun j hj => ⟨(hs j hj).2, (hs j hj).1⟩, ?_⟩
  · rcases hk3 with ⟨h1, -⟩ | ⟨m, h1, -⟩ <;> simp [h1]
  · rcases hk3 with ⟨h1, h2, -⟩ | ⟨m, h1, h2, -, h4⟩
    · simp [linkOf, h2]
    · intro L hL
      simp only [linkOf, h2, List.mem_singleton] at hL ⊢
      subst hL
      simp [h1, h4, posE]

mutual
/-- Every item of `keyLinkKs` is a link of one of the entries, or of a sub-entry of an earlier item. -/
theorem keyLinkKs_struct (H : Bytes → Bytes) (h s : Id) : ∀ (es : List KeyEntry) a, a ∈ keyLinkKs H h s es →
    (∃ k ∈ es, a = (linkOf H h s k, k.subs)) ∨ ∃ p ∈ keyLinkKs H h s es, ∃ k ∈ p.2, a = (linkOf H h p.1.id k, k.subs)
  | [], a, ha => by simp [keyLinkKs] at ha
  | e :: es, a, ha => by
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · rcases keyLinkK_struct H h s e a ha with h1 | ⟨p, hp, k, hk, rfl⟩
      · exact .inl ⟨e, List.mem_cons_self .., h1⟩
      · exact .inr ⟨p, by simp [keyLinkKs, hp], k, hk, rfl⟩
    · rcases keyLinkKs_struct H h s es a ha with ⟨k, hk, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
      · exact .inl ⟨k, List.mem_cons_of_mem _ hk, rfl⟩
      · exact .inr ⟨p, by simp [keyLinkKs, hp], k, hk, rfl⟩
theorem keyLinkK_struct (H : Bytes → Bytes) (h s : Id) : ∀ (e : KeyEntry) a, a ∈ keyLinkK H h s e →
    a = (linkOf H h s e, e.subs) ∨ ∃ p ∈ keyLinkK H h s e, ∃ k ∈ p.2, a = (linkOf H h p.1.id k, k.subs)
  | ⟨t, o, subs⟩, a, ha => by
    simp only [keyLinkK, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact .inl rfl
    · rcases keyLinkKs_struct H h _ subs a ha with ⟨k, hk, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
      · exact .inr ⟨_, List.mem_cons_self .., k, hk, rfl⟩
      · exact .inr ⟨p, List.mem_cons_of_mem _ hp, k, hk, rfl⟩
end

mutual
/-- The link of every entry of every item of `keyLinkKs` is an item too. -/
theorem keyLinkKs_kids (H : Bytes → Bytes) (h s : Id) : ∀ (es : List KeyEntry),
    (∀ k ∈ es, (linkOf H h s k, k.subs) ∈ keyLinkKs H h s es) ∧
    ∀ p ∈ keyLinkKs H h s es, ∀ k ∈ p.2, (linkOf H h p.1.id k, k.subs) ∈ keyLinkKs H h s es
  | [] => by simp [keyLinkKs]
  | e :: es => by
    obtain ⟨a1, a2⟩ := keyLinkK_kids H h s e
    obtain ⟨b1, b2⟩ := keyLinkKs_kids H h s es
    simp only [keyLinkKs, List.mem_cons, List.mem_append]
    refine ⟨fun k hk => ?_, fun p hp k hk => ?_⟩
    · rcases hk with rfl | hk
      · exact .inl a1
      · exact .inr (b1 k hk)
    · rcases hp with hp | hp
      · exact .inl (a2 p hp k hk)
      · exact .inr (b2 p hp k hk)
theorem keyLinkK_kids (H : Bytes → Bytes) (h s : Id) : ∀ (e : KeyEntry),
    (linkOf H h s e, e.subs) ∈ keyLinkK H h s e ∧
    ∀ p ∈ keyLinkK H h s e, ∀ k ∈ p.2, (linkOf H h p.1.id k, k.subs) ∈ keyLinkK H h s e
  | ⟨t, o, subs⟩ => by
    obtain ⟨b1, b2⟩ := keyLinkKs_kids H h (keyLinkId H s ⟨t, o, subs⟩) subs
    simp only [keyLinkK, List.mem_cons]
    refine ⟨.inl rfl, fun p hp k hk => ?_⟩
    rcases hp with rfl | hp
    · exact .inr (b1 k hk)
    · exact .inr (b2 p hp k hk)
end

mutual
theorem keyLinkKs_ok (H : Bytes → Bytes) (h s : Id) : ∀ (es : List KeyEntry), (∀ k ∈ es, KOk k) →
    ∀ a ∈ keyLinkKs H h s es, ItemOk a
  | [], _ => by simp [keyLinkKs]
  | e :: es, hk => by
    intro a ha
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact keyLinkK_ok H h s e (hk e (List.mem_cons_self ..)) a ha
    · exact keyLinkKs_ok H h s es (fun k h' => hk k (List.mem_cons_of_mem _ h')) a ha
theorem keyLinkK_ok (H : Bytes → Bytes) (h s : Id) : ∀ (e : KeyEntry), KOk e → ∀ a ∈ keyLinkK H h s e, ItemOk a
  | ⟨t, o, subs⟩, hk => by
    intro a ha
    simp only [keyLinkK, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact itemOk_link H h s hk
    · exact keyLinkKs_ok H h _ subs (fun j hj => (hk.subs j hj).1) a ha
end

theorem nodeKs_struct (H : Bytes → Bytes) (h : Id) (n : Node) :
    ∀ a ∈ nodeKs H h n, a = (atomOf H h n, n.2) ∨ ∃ p ∈ nodeKs H h n, ∃ k ∈ p.2, a = (linkOf H h p.1.id k, k.subs) := by
  intro a ha
  simp only [nodeKs, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact .inl rfl
  · rcases keyLinkKs_struct H h _ n.2 a ha with ⟨k, hk, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
    · exact .inr ⟨_, List.mem_cons_self .., k, hk, rfl⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, k, hk, rfl⟩

theorem nodeKs_kids (H : Bytes → Bytes) (h : Id) (n : Node) :
    ∀ p ∈ nodeKs H h n, ∀ k ∈ p.2, (linkOf H h p.1.id k, k.subs) ∈ nodeKs H h n := by
  intro p hp k hk
  obtain ⟨b1, b2⟩ := keyLinkKs_kids H h (contentId H h n.1 n.2) n.2
  simp only [nodeKs, List.mem_cons] at hp ⊢
  rcases hp with rfl | hp
  · exact .inr (b1 k hk)
  · exact .inr (b2 p hp k hk)

theorem nodeKs_ok (H : Bytes → Bytes) (h : Id) {n : Node} (hn : NodeForm n) : ∀ a ∈ nodeKs H h n, ItemOk a := by
  obtain ⟨t, es⟩ := n
  obtain ⟨hnd, hk, hc, hq, hL, hent, hcnt⟩ := NodeForm.props hn
  intro a ha
  simp only [nodeKs, List.mem_cons] at ha
  rcases ha with rfl | ha
  · refine ⟨hk, hc, rfl, hnd, fun k hk' => ?_, hcnt⟩
    obtain ⟨h1, h2⟩ := hent k hk'
    obtain ⟨l1, l2⟩ := hL _ h1
    exact ⟨h1, l1, l2, h2⟩
  · refine keyLinkKs_ok H h _ es (fun k hk' => ?_) a ha
    obtain ⟨h1, h2⟩ := hent k hk'
    obtain ⟨l1, l2⟩ := hL _ h1
    exact ⟨l1, l2, h2⟩

/-- Items of an encoding. -/
theorem items_struct {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local} :
    ∀ a ∈ encodeItems H h q ls, (∃ n ∈ encodeNodes H h q ls, a = (atomOf H h n, n.2)) ∨
      ∃ p ∈ encodeItems H h q ls, ∃ k ∈ p.2, a = (linkOf H h p.1.id k, k.subs) := by
  intro a ha
  obtain ⟨n, hn, ha⟩ := List.mem_flatMap.1 ha
  rcases nodeKs_struct H h n a ha with rfl | ⟨p, hp, k, hk, rfl⟩
  · exact .inl ⟨n, hn, rfl⟩
  · exact .inr ⟨p, List.mem_flatMap.2 ⟨n, hn, hp⟩, k, hk, rfl⟩

theorem items_kids {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local} :
    ∀ p ∈ encodeItems H h q ls, ∀ k ∈ p.2, (linkOf H h p.1.id k, k.subs) ∈ encodeItems H h q ls := by
  intro p hp k hk
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  exact List.mem_flatMap.2 ⟨n, hn, nodeKs_kids H h n p hp k hk⟩

theorem items_ok {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local} :
    ∀ a ∈ encodeItems H h q ls, ItemOk a := by
  intro a ha
  obtain ⟨n, hn, ha⟩ := List.mem_flatMap.1 ha
  exact nodeKs_ok H h (nf_encode H h q ls n hn) a ha

theorem items_home {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local} :
    ∀ a ∈ encodeItems H h q ls, a.1.home = h ∧ a.1.valid = some Interval.always ∧ a.1.id.isHashed = true := by
  intro a ha
  rcases items_struct a ha with ⟨n, -, rfl⟩ | ⟨p, -, k, -, rfl⟩
  · exact ⟨rfl, rfl, hashToId_isHashed _⟩
  · exact ⟨rfl, rfl, hashToId_isHashed _⟩


/-! Collision-free encodings -/

theorem perm_of_canon {l1 l2 : List KeyEntry} (h1 : ∀ k ∈ l1, KOk k) (h2 : ∀ k ∈ l2, KOk k)
    (h : canonEntries l1 = canonEntries l2) : l1.Perm l2 := by
  have hc : ∀ l : List KeyEntry, (∀ k ∈ l, KOk k) → canonEntries l = l.mergeSort keLe := by
    intro l hl
    simp only [canonEntries, sortKE, canonL_eq_map]
    congr 1
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun k hk => (hl k hk).canon
  rw [hc l1 h1, hc l2 h2] at h
  exact (List.mergeSort_perm l1 keLe).symm.trans (h ▸ List.mergeSort_perm l2 keLe)

theorem subs_eq_of_perm {k1 k2 : KeyEntry} (h1 : KOk k1) (h2 : KOk k2) (h : k1.subs.Perm k2.subs) : k1.subs = k2.subs := by
  obtain ⟨-, -, ⟨a1, -⟩ | ⟨m, a1, -⟩⟩ := h1 <;> rw [a1] at h ⊢
  · exact (List.Perm.nil_eq h)
  · exact (List.singleton_perm.1 h)

section CF
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem cf_eq (hcf : CollisionFree H h q ls) {a b : NewElement × List KeyEntry}
    (ha : a ∈ encodeItems H h q ls) (hb : b ∈ encodeItems H h q ls) (he : a.1.id = b.1.id) :
    a.1 = b.1 ∧ a.2.Perm b.2 := by
  obtain ⟨h1, h2⟩ := hcf a ha b hb he
  exact ⟨h1, perm_of_canon (fun k hk => ((items_ok a ha).2.2.2.2.1 k hk).2)
    (fun k hk => ((items_ok b hb).2.2.2.2.1 k hk).2) h2⟩

/-- The Links of an encoding on the id of one of its items are the links of its entries. -/
theorem links_on (hcf : CollisionFree H h q ls) {p a : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) (ha : a ∈ encodeItems H h q ls)
    (hs : a.1.link.map (·.1) = some p.1.id) : ∃ k ∈ p.2, a = (linkOf H h p.1.id k, k.subs) := by
  rcases items_struct a ha with ⟨n, -, rfl⟩ | ⟨p', hp', k, hk, rfl⟩
  · simp [atomOf] at hs
  · simp only [linkOf, Option.map_some, Option.some.injEq] at hs
    obtain ⟨-, hperm⟩ := cf_eq hcf hp' hp hs
    exact ⟨k, hperm.subset hk, by rw [hs]⟩

theorem mem_encode {e : NewElement} : e ∈ encode H h q ls ↔ ∃ a ∈ encodeItems H h q ls, a.1 = e := by
  rw [encode_eq_items, List.mem_eraseDups, List.mem_map]

theorem toElement_inj (hcf : CollisionFree H h q ls) {e1 e2 : NewElement} (h1 : e1 ∈ encode H h q ls)
    (h2 : e2 ∈ encode H h q ls) (he : toElement e1 = toElement e2) : e1 = e2 := by
  obtain ⟨a, ha, rfl⟩ := mem_encode.1 h1
  obtain ⟨b, hb, rfl⟩ := mem_encode.1 h2
  have := congrArg Element.id he
  exact (cf_eq hcf ha hb this).1

theorem nodup_map_on {α β} {f : α → β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hf, hl => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl ⊢
    refine ⟨fun ⟨b, hb, he⟩ => hl.1 ?_, nodup_map_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hl.2⟩
    rw [hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) he] at hb; exact hb

theorem nodup_g (hcf : CollisionFree H h q ls) : ((encode H h q ls).map toElement).Nodup := by
  refine nodup_map_on (fun a ha b hb he => toElement_inj hcf ha hb he) ?_
  rw [encode_eq_items]; exact nodup_eraseDups _

theorem link_inj (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry} (hp : p ∈ encodeItems H h q ls)
    {k1 k2 : KeyEntry} (h1 : k1 ∈ p.2) (h2 : k2 ∈ p.2)
    (he : toElement (linkOf H h p.1.id k1) = toElement (linkOf H h p.1.id k2)) : k1 = k2 := by
  have i1 := items_kids p hp k1 h1
  have i2 := items_kids p hp k2 h2
  have ok := (items_ok p hp).2.2.2.2.1
  obtain ⟨he', hperm⟩ := cf_eq hcf i1 i2 (congrArg Element.id he)
  have hs := subs_eq_of_perm (ok k1 h1).2 (ok k2 h2).2 hperm
  obtain ⟨t1, o1, s1⟩ := k1
  obtain ⟨t2, o2, s2⟩ := k2
  simp only [linkOf, NewElement.mk.injEq, Option.some.injEq, Prod.mk.injEq] at he'
  simp only at hs
  rw [he'.2.2.1, he'.2.2.2.1.2, hs]

/-- The Links of `g` on an item's id, of a marked type, are the links of its entries. -/
theorem filter_links (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) :
    (((encode H h q ls).map toElement).filter fun l =>
        l.subject? == some p.1.id && (PS.marks base p.1.type).contains l.type).Perm
      (p.2.map fun k => toElement (linkOf H h p.1.id k)) := by
  have ok := (items_ok p hp).2.2.2.2.1
  refine (List.perm_ext_iff_of_nodup ((nodup_g hcf).filter _)
    (nodup_map_on (fun a ha b hb he => link_inj hcf hp ha hb he) (items_ok p hp).2.2.2.1)).2 fun y => ?_
  simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hs, -⟩
    obtain ⟨a, ha, rfl⟩ := mem_encode.1 he
    have hs' : a.1.link.map (·.1) = some p.1.id := by simpa [Element.subject?, toElement] using hs
    obtain ⟨k, hk, rfl⟩ := links_on hcf hp ha hs'
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨linkOf H h p.1.id k, mem_encode.2 ⟨_, items_kids p hp k hk, rfl⟩, rfl⟩, ?_, ?_⟩
    · simp [toElement, linkOf, Element.subject?]
    · simpa [toElement, linkOf] using (ok k hk).1

end CF


set_option maxRecDepth 100000 in
theorem base_unhashed : base ≠ [] ∧ ∀ b ∈ base, b.id.isHashed = false ∧ (b.subject?.all fun s => !s.isHashed) = true := by
  decide +kernel

section CF2
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem mem_g {y : Element} : y ∈ (encode H h q ls).map toElement →
    ∃ a ∈ encodeItems H h q ls, y = toElement a.1 := by
  intro hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a, ha, rfl⟩ := mem_encode.1 he
  exact ⟨a, ha, rfl⟩

theorem marks_S (t : Id) : PS.marks (base ++ (encode H h q ls).map toElement) t = PS.marks base t := by
  unfold PS.marks
  rw [List.filterMap_append]
  refine (fun (a b : List Id) (hb : b = []) => (by rw [hb, List.append_nil] : a ++ b = a)) _ _
    (List.filterMap_eq_nil_iff.2 ?_)
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_g hy
  have := (items_ok a ha).1
  simp [toElement, this]

theorem find_S_none {p : Element → Bool} (hp : ∀ a ∈ encodeItems H h q ls, p (toElement a.1) = false) :
    (base ++ (encode H h q ls).map toElement).find? p = base.find? p := by
  rw [List.find?_append]
  refine (fun (a b : Option Element) (hb : b = none) => (by rw [hb, Option.or_none] : a.or b = a)) _ _
    (List.find?_eq_none.2 ?_)
  intro y hy hpy
  obtain ⟨a, ha, rfl⟩ := mem_g hy
  rw [hp a ha] at hpy; exact Bool.false_ne_true hpy

theorem markCard_S (t L : Id) : markCard (base ++ (encode H h q ls).map toElement) t L = markCard base t L := by
  have h1 : (base ++ (encode H h q ls).map toElement).find? (fun e => e.type == P.key && e.link == some (t, .ref L)) =
      base.find? (fun e => e.type == P.key && e.link == some (t, .ref L)) :=
    find_S_none fun a ha => by simp [toElement, (items_ok a ha).1]
  have h2 : ∀ x, (base ++ (encode H h q ls).map toElement).find? (fun e => e.type == P.card && e.subject? == some x) =
      base.find? (fun e => e.type == P.card && e.subject? == some x) :=
    fun x => find_S_none fun a ha => by simp [toElement, (items_ok a ha).2.1]
  unfold markCard
  simp only [h1, h2]

theorem isMarked_S (T : Id) : PS.isMarkedLinkType (base ++ (encode H h q ls).map toElement) T =
    PS.isMarkedLinkType base T := by
  unfold PS.isMarkedLinkType
  rw [List.any_append]
  refine (fun (a b : Bool) (hb : b = false) => (by rw [hb, Bool.or_false] : (a || b) = a)) _ _
    (List.any_eq_false.2 ?_)
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_g hy
  simp [toElement, (items_ok a ha).1]

theorem find_S (hcf : CollisionFree H h q ls) {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    PS.find (base ++ (encode H h q ls).map toElement) a.1.id = some (toElement a.1) := by
  unfold PS.find
  rw [List.find?_append]
  have hb : base.find? (·.id == a.1.id) = none := by
    rw [List.find?_eq_none]
    intro b hb he
    have := (base_unhashed.2 b hb).1
    simp only [beq_iff_eq] at he
    rw [he, (items_home a ha).2.2] at this; exact Bool.false_ne_true this.symm
  rw [hb, Option.none_or]
  cases hf : ((encode H h q ls).map toElement).find? (·.id == a.1.id) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [toElement]) (hf (toElement a.1) (List.mem_map.2 ⟨a.1, mem_encode.2 ⟨a, ha, rfl⟩, rfl⟩))
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hid : y.id = a.1.id := by simpa using List.find?_some hf
    obtain ⟨b, hb, rfl⟩ := mem_g hy
    rw [(cf_eq hcf hb ha hid).1]

theorem filter_S {x : Id} (hx : x.isHashed = true) (c : Element → Bool) :
    (base ++ (encode H h q ls).map toElement).filter (fun l => l.subject? == some x && c l) =
      ((encode H h q ls).map toElement).filter (fun l => l.subject? == some x && c l) := by
  rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
  intro b hb hc
  have := (base_unhashed.2 b hb).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [hc.1] at this
  simp [hx] at this

theorem entriesF_nil {T : Id} (hT : PS.marks base T = []) (sel : Element → Bool) :
    ∀ n y, entriesF (base ++ (encode H h q ls).map toElement)
      (PS.marks (base ++ (encode H h q ls).map toElement)) sel n y T = []
  | 0, _ => rfl
  | n + 1, y => by simp [entriesF, marks_S, hT]

theorem entriesF_item (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) (n : Nat) :
    (entriesF (base ++ (encode H h q ls).map toElement)
      (PS.marks (base ++ (encode H h q ls).map toElement)) (fun _ => true) (n + 2) p.1.id p.1.type).Perm p.2 := by
  -- one level, for any item, any fuel
  have lvl : ∀ (p : NewElement × List KeyEntry), p ∈ encodeItems H h q ls → ∀ m,
      (entriesF (base ++ (encode H h q ls).map toElement)
        (PS.marks (base ++ (encode H h q ls).map toElement)) (fun _ => true) (m + 1) p.1.id p.1.type).Perm
      ((p.2.map fun k => toElement (linkOf H h p.1.id k)).map fun l =>
        (⟨l.type, l.object?.getD (.ref 0), entriesF (base ++ (encode H h q ls).map toElement)
          (PS.marks (base ++ (encode H h q ls).map toElement)) (fun _ => true) m l.id l.type⟩ : KeyEntry)) := by
    intro p hp m
    simp only [entriesF, Bool.true_and, marks_S]
    rw [filter_S (items_home p hp).2.2]
    exact (filter_links hcf hp).map _
  refine (lvl p hp (n + 1)).trans ?_
  rw [List.map_map]
  conv => rhs; rw [← List.map_id p.2]
  refine (List.Perm.refl _).trans (by
    rw [List.map_congr_left]
    intro k hk
    have ok := ((items_ok p hp).2.2.2.2.1 k hk).2
    simp only [Function.comp, toElement, linkOf, Element.object?, Option.map_some, Option.getD_some, id]
    obtain ⟨t, o, subs⟩ := k
    obtain ⟨-, -, ⟨h1, h2, -⟩ | ⟨m, h1, h2, -, -⟩⟩ := ok
    · simp only at h1 h2 ⊢; subst h1; rw [entriesF_nil h2]
    · simp only at h1 h2 ⊢
      subst h1
      have hc := items_kids p hp ⟨t, o, [posE m]⟩ hk
      have := lvl _ hc n
      simp only [linkOf, List.map_cons, List.map_nil, List.perm_singleton] at this
      rw [this]
      simp [toElement, Element.object?, posE, entriesF_nil pos_facts.1])

end CF2


section CF3
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem count_S (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry} (hp : p ∈ encodeItems H h q ls)
    {L : Id} (hL : L ∈ PS.marks base p.1.type) :
    ((base ++ (encode H h q ls).map toElement).filter fun l => l.subject? == some p.1.id && l.type == L).length =
      (p.2.filter (·.type == L)).length := by
  rw [filter_S (items_home p hp).2.2]
  have : (((encode H h q ls).map toElement).filter fun l => l.subject? == some p.1.id && l.type == L) =
      (((encode H h q ls).map toElement).filter fun l =>
        l.subject? == some p.1.id && (PS.marks base p.1.type).contains l.type).filter (·.type == L) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases hy : y.type = L
    · simp [hy, hL]
    · have : (y.type == L) = false := by simpa using hy
      simp [this]
  rw [this, ((filter_links hcf hp).filter _).length_eq, List.filter_map, List.length_map]
  congr 2

theorem keyHash_item (hcf : CollisionFree H h q ls) {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    Rules.keyHashOk H (base ++ (encode H h q ls).map toElement) (toElement a.1) = true := by
  have ok := items_ok a ha
  obtain ⟨-, -, hx⟩ := items_home a ha
  obtain ⟨n, hn⟩ : ∃ n, (base ++ (encode H h q ls).map toElement).length + 1 = n + 2 := by
    have := base_unhashed.1
    have : base.length ≠ 0 := by simpa using this
    exact ⟨(base ++ (encode H h q ls).map toElement).length - 1, by simp; omega⟩
  have hcnt : ((PS.marks (base ++ (encode H h q ls).map toElement) (toElement a.1).type).all fun L =>
      let n := ((base ++ (encode H h q ls).map toElement).filter fun l =>
        l.subject? == some (toElement a.1).id && l.type == L).length
      let (lo, hi) := markCard (base ++ (encode H h q ls).map toElement) (toElement a.1).type L
      decide (lo ≤ n) && match hi with | some h => decide (n ≤ h) | none => true) = true := by
    rw [List.all_eq_true]
    intro L hL
    simp only [toElement, marks_S] at hL
    have e1 := count_S hcf ha hL
    simp only [toElement, markCard_S, e1]
    obtain ⟨c1, c2⟩ := ok.2.2.2.2.2 L hL
    revert c1 c2
    rcases markCard base a.1.type L with ⟨lo, _ | hi⟩ <;> simp <;> exact fun a b => ⟨a, b⟩
  unfold Rules.keyHashOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, hcnt⟩, ?_⟩
  · -- marked
    rcases items_struct a ha with ⟨nd, -, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
    · simp [toElement, atomOf]
    · simp only [toElement, linkOf, Bool.or_eq_true, Bool.not_eq_true']
      right
      unfold PS.isKeyLink PS.typeOf
      dsimp only
      rw [find_S hcf hp]
      simp only [Option.map_some, marks_S, List.contains_iff_mem, toElement]
      exact ((items_ok p hp).2.2.2.2.1 k hk).1
  · rcases items_struct a ha with ⟨nd, hnd, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
    · -- an atom: its id is the key hash of its entries
      have hE := entriesF_item hcf ha n
      simp only [toElement, atomOf, Option.isNone_none, Element.isAtom, Option.getD_some] at hE ⊢
      split
      · rw [hn]
        simp only [Bool.and_eq_true, beq_iff_eq, true_and]
        exact contentId_perm_any H h nd.1 hE.symm
      · simp [PS.isKeyLink]
    · -- a key Link
      have hc := items_kids p hp k hk
      have hE := entriesF_item hcf hc n
      have hkok := ((items_ok p hp).2.2.2.2.1 k hk).2
      have hkey : PS.isKeyLink (base ++ (encode H h q ls).map toElement) (toElement (linkOf H h p.1.id k)) = true := by
        unfold PS.isKeyLink PS.typeOf
        simp only [toElement, linkOf]
        rw [find_S hcf hp]
        simp only [Option.map_some, marks_S, List.contains_iff_mem]
        exact ((items_ok p hp).2.2.2.2.1 k hk).1
      have hnotatom : (toElement (linkOf H h p.1.id k)).isAtom = false := by simp [toElement, linkOf, Element.isAtom]
      simp only [hnotatom, Bool.false_eq_true, ↓reduceIte, hkey]
      simp only [toElement, linkOf, Option.getD_some, beq_self_eq_true, Bool.true_and]
      rw [find_S hcf hp]
      simp only [toElement, (items_home p hp).1, beq_self_eq_true, Bool.true_and]
      have hsub : entriesF (base ++ (encode H h q ls).map toElement)
          (PS.marks (base ++ (encode H h q ls).map toElement)) (fun _ => true)
          ((base ++ (encode H h q ls).map toElement).length + 1) (keyLinkId H p.1.id k) k.type = k.subs := by
        rw [hn]
        have := hE
        simp only [linkOf] at this
        obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hkok
        · rw [h1] at this ⊢; exact List.Perm.nil_eq this.symm |>.symm
        · rw [h1] at this ⊢; exact List.perm_singleton.1 this
      unfold keyEntryOf
      simp only [Element.object?, Option.map_some, Option.getD_some, hsub, false_and, ↓reduceIte]
      simp
      cases k; rfl

theorem encode_keyHash_gen (hcf : CollisionFree H h q ls) {e : NewElement} (he : e ∈ encode H h q ls) :
    Rules.keyHashOk H (base ++ (encode H h q ls).map toElement) (toElement e) = true ∧
    e.home = h ∧ e.valid = some Interval.always := by
  obtain ⟨a, ha, rfl⟩ := mem_encode.1 he
  exact ⟨keyHash_item hcf ha, (items_home a ha).1, (items_home a ha).2.1⟩

end CF3

section
variable {H : Bytes → Bytes} {h : Id} {ls : List Local} {q : Program}

/- `decode_encode`, `decodeLocals_encode` and `decodeClause_encode` are stated and
proved in `Metastrudel/CodecDecode.lean`, after the decoders' completeness lemmas. -/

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
      e'.id = e.id ∧ e'.home = e.home ∧ e'.type = e.type ∧ e'.link = e.link := by
  intro hd hl
  unfold decode at hd; unfold decodeLocals at hl
  obtain ⟨⟨q', ls'⟩, hp, rfl⟩ := map_eq_ok hd
  rw [hp] at hl
  have hl' : ls' = ls := Except.ok.inj hl
  subst hl'
  obtain ⟨cs, hw, hc⟩ := bind_eq_ok hp
  obtain ⟨rfl, -⟩ := checkDecoded_good hc
  have hloc := localsOf_ok (checkDecoded_locals hc)
  obtain ⟨hr, hroot, hcl⟩ := decodeWalk_ok hw
  refine ⟨hr, fun e he => ?_⟩
  have he' := List.mem_eraseDups.1 he
  have hall : AllPres g (nodeEls H h Q.Program ((numbered cs).map fun (c, n) => refAt Q.clause (clauseId H h c) n) ++
      clauseElsL H h Q.Clause cs ++ ls'.flatMap (localEls H h)) := by
    simp only [allPres_append, allPres_flatMap]
    exact ⟨⟨hroot, hcl⟩, hloc⟩
  exact hall e he'

theorem rootId_injective {ls₁ ls₂ : List Local} {q₁ q₂ : Program} :
    Function.Injective (fun b => hashToId (H b)) → Good H h ls₁ q₁ → Good H h ls₂ q₂ →
    rootId H h q₁ = rootId H h q₂ → q₁ = q₂ :=
  -- The hypothesis cannot hold (`not_injective_hashToId`), so the law holds vacuously.
  fun hi _ _ _ => absurd hi (not_injective_hashToId H)

-- @tg: verifies:: [[openspec:query-codec#Query content ids]] {level: proof}
theorem encode_keyHash {e : NewElement} : CollisionFree blake3 h q ls → e ∈ encode blake3 h q ls →
    Rules.keyHashOk blake3 (base ++ (encode blake3 h q ls).map toElement) (toElement e) = true ∧
    e.home = h ∧ e.valid = some Interval.always :=
  fun hcf he => encode_keyHash_gen hcf he

/-- No id of the encoding names something else already in `g`: every version in
`g` with the id of an Element the encoding emits has that Element's home, type
and link, and the same canonical key entries in `g` (read as the kernel's
`id-collision` rule reads them: the key Links asserted with it, under the key
marks of `g`). With a hash that collides, an encoding whose own Elements are
`CollisionFree` can still meet a different Element of `g` under one id. -/
def CollisionFreeIn (H : Bytes → Bytes) (g : Graph) (h : Id) (q : Program) (ls : List Local) : Prop :=
  ∀ a ∈ encodeItems H h q ls, ∀ v ∈ g, v.id = a.1.id →
    v.home = a.1.home ∧ v.type = a.1.type ∧ v.link = a.1.link ∧
    canonEntries (entriesF g (PS.marks (Graph.liveSet g)) (fun l => l.tx.start == v.tx.start)
      (g.length + 1) v.id v.type) = canonEntries a.2

theorem encode_commits {g : Graph} {t : Timestamp} :
    Good blake3 h ls q → CollisionFree blake3 h q ls → CollisionFreeIn blake3 g h q ls → WF blake3 g →
    (∀ e ∈ base, e ∈ g) → liveLibrary g h →
    refsLive g blake3 h ls q →
    ∃ g' r, commit blake3 g (asserts (encode blake3 h q ls)) t = .ok (g', r) := sorry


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

/-- No live Link of `h` names the root `root` from another subject. `retractProgram`
never keeps the root, so such a Link (a `q:Const` of another program targeting
the root, say) would be cascaded with it, and a key Link that way fails with
`key-stable`. -/
def RootUnreferenced (g : Graph) (h root : Id) : Prop :=
  ∀ e ∈ g, e.live = true → e.home = h → e.object? = some (.ref root) → e.subject? = some root

-- Tracked exception (task 3.7): states [[openspec:query-codec#Retracting a stored query]]; no `verifies` edge until proved.
/-- Left open (task 3.7). -/
theorem retractProgram_commits {g : Graph} {root : Id} {d : Delta} {t : Timestamp} :
    WF blake3 g → HomeClosed g h → RootUnreferenced g h root → isLiveProgram g h root →
    retractProgram blake3 h root (homed g h) = .ok d →
    ∃ g' r, commit blake3 g d t = .ok (g', r) ∧
      ∀ r', r' ≠ root → isLiveProgram g h r' →
        decode blake3 h r' (homed g' h) = decode blake3 h r' (homed g h) := sorry

end

#guard CodecErrorCode.all.map CodecErrorCode.num == List.range' 1 16
#guard (CodecErrorCode.all.map CodecErrorCode.name).eraseDups.length == 16

end Metastrudel.Query
