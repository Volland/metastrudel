import Metastrudel.Prelude
import Metastrudel.Identity
import Metastrudel.Pattern

/-!
# Graph, deltas, views and commit

The list-based model of design D1: `Graph := List Element` (each value one
version), `Delta := List Op` read as a set, the as-of model, `Violation`, the
cascade, one violation function per rule id of `tg.md/kernel-invariants.md`,
and `commit`. `metastrudel-ref` runs these definitions, and
`metastrudel-core::kernel` mirrors them function for function.

Every recursion is structural (on a fuel bounded by the graph size), so the
Lean kernel can evaluate the checks, as `prelude_wf` does.

Most helpers take `S : List Element`, the set of elements *present* in some
state: the live elements of a graph, or the elements visible in a view.
-/
namespace Metastrudel

abbrev Graph := List Element


/-! ## Ids as sets -/

def insertId (x : Id) : List Id → List Id
  | [] => [x]
  | y :: ys => if x.raw < y.raw then x :: y :: ys else if x = y then y :: ys else y :: insertId x ys

/-- Sorted by id, without duplicates. -/
def sortIds (l : List Id) : List Id := l.foldr insertId []

def dedupIds (l : List Id) : List Id := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ## Present sets -/

namespace PS
variable (S : List Element)

def find (x : Id) : Option Element := S.find? (·.id == x)
def has (x : Id) : Bool := S.any (·.id == x)
def typeOf (x : Id) : Option Id := (find S x).map (·.type)
def typeIs (x : Id) (t : Id) : Bool := typeOf S x == some t
def typeIn (x : Id) (ts : List Id) : Bool := match typeOf S x with | some t => ts.contains t | none => false

/-- `sub_of` edges among present links: (subtype, supertype). -/
def subOfEdges : List (Id × Id) :=
  S.filterMap fun e => if e.type == P.sub_of then
    match e.link with | some (s, .ref o) => some (s, o) | _ => none
  else none

def reachFrom (es : List (Id × Id)) : Nat → List Id → List Id → List Id
  | 0, _, seen => seen
  | n + 1, frontier, seen =>
    let next := dedupIds ((es.filter fun p => frontier.contains p.1 && !seen.contains p.2).map (·.2))
    if next.isEmpty then seen else reachFrom es n next (seen ++ next)

/-- `x` itself and every supertype of `x` through present `sub_of` links. -/
def supers (x : Id) : List Id := reachFrom (subOfEdges S) (S.length + 1) [x] [x]
/-- `x` is `y` or descends from `y` through `sub_of`. -/
def descends (x y : Id) : Bool := (supers S x).contains y

def isAtomType (x : Id) : Bool := typeIs S x P.Type_
def isLinkType (x : Id) : Bool := typeIn S x [P.LinkType, P.Role, P.Attribute, P.Parameter]
def isType (x : Id) : Bool := isAtomType S x || isLinkType S x
def isContext (x : Id) : Bool := match typeOf S x with | some t => descends S t P.Context | none => false
def isMembershipType (t : Id) : Bool := descends S t P.Membership
def isAtomId (x : Id) : Bool := match find S x with | some e => e.isAtom | none => false

/-- Key marks on `t`: the link types `L` of present `key` links `t → L`. -/
def marks (t : Id) : List Id :=
  S.filterMap fun e => if e.type == P.key then
    match e.link with | some (s, .ref l) => if s == t then some l else none | _ => none
  else none

/-- `l` is key-marked on some type. -/
def isMarkedLinkType (l : Id) : Bool :=
  S.any fun e => e.type == P.key && match e.link with | some (_, .ref x) => x == l | _ => false

/-- `e` is a key Link of its subject: its type is key-marked on the subject's type. -/
def isKeyLink (e : Element) : Bool :=
  match e.link with
  | some (s, _) => match typeOf S s with | some st => (marks S st).contains e.type | none => false
  | none => false

/-- Content-addressed: an Atom of a key-marked type, or a key Link. -/
def isContentAddressed (e : Element) : Bool :=
  (e.isAtom && !(marks S e.type).isEmpty) || isKeyLink S e

end PS

/-! ## Cardinality strings `min..max` -/

def parseNat? (b : List UInt8) : Option Nat :=
  if b.isEmpty || !b.all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) then none
  else some (b.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

def splitDots : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | [_] => none
  | a :: b :: rest => if a == 46 && b == 46 then some ([], rest)
    else (splitDots (b :: rest)).map fun (l, r) => (a :: l, r)

/-- A `card` object: `min..max` with decimal naturals and `min ≤ max`, or `max = *`. -/
def parseCard (v : Value) : Option (Nat × Option Nat) :=
  match v with
  | .str b => match splitDots b with
    | some (l, r) => match parseNat? l with
      | some lo => if r == [42] then some (lo, none) else match parseNat? r with
        | some hi => if lo ≤ hi then some (lo, some hi) else none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- The card of the mark `t → l`: from a present `card` link on the `key` link. -/
def markCard (S : List Element) (t l : Id) : Nat × Option Nat :=
  let k? := S.find? fun e => e.type == P.key && e.link == some (t, .ref l)
  match k? with
  | none => (1, some 1)
  | some k => match S.find? (fun e => e.type == P.card && e.subject? == some k.id) with
    | some c => match c.link with
      | some (_, .val v) => (parseCard v).getD (1, some 1)
      | _ => (1, some 1)
    | none => (1, some 1)

/-! ## Key entries -/

/-- Key entries of `x` (of type `xt`): the selected present links on `x` whose
type is key-marked on `xt`, recursively. `M` gives the marks. -/
def entriesF (S : List Element) (M : Id → List Id) (sel : Element → Bool) : Nat → Id → Id → List KeyEntry
  | 0, _, _ => []
  | n + 1, x, xt =>
    (S.filter fun l => sel l && l.subject? == some x && (M xt).contains l.type).map fun l =>
      ⟨l.type, l.object?.getD (.ref 0), entriesF S M sel n l.id l.type⟩

/-- The key entry of a key Link `l`. -/
def keyEntryOf (S : List Element) (M : Id → List Id) (sel : Element → Bool) (l : Element) : KeyEntry :=
  ⟨l.type, l.object?.getD (.ref 0), entriesF S M sel (S.length + 1) l.id l.type⟩

/-- The key content of `e`: home, type, link and canonical key-entry bytes. -/
def keyContent (S : List Element) (M : Id → List Id) (sel : Element → Bool) (e : Element) :
    Id × Id × Option (Id × Term) × Bytes :=
  (e.home, e.type, e.link, encKEs (canonEntries (entriesF S M sel (S.length + 1) e.id e.type)))

/-! ## Layers -/

/-- The three named layers (ADR 0006). -/
inductive Layer
  | data | schema | meta_
  deriving DecidableEq, Repr, Hashable, Inhabited

def Layer.rank : Layer → Nat
  | .data => 0 | .schema => 1 | .meta_ => 2

def schemaTypes : List Id := [P.Type_, P.LinkType, P.Role, P.Attribute, P.Signature, P.Parameter]
def dataTypes : List Id := [P.Node, P.Edge, P.Context]

/-- The five ordered cases of [[kernel-invariants#^layer-fn]], with fuel. -/
def layerF (S : List Element) : Nat → Element → Option Layer
  | 0, _ => none
  | n + 1, e =>
    if isPreludeId e.id then some .meta_
    else match e.link with
      | some (s, _) => match PS.find S s with
        | some se => layerF S n se
        | none => none
      | none =>
        if schemaTypes.contains e.type then some .schema
        else if dataTypes.contains e.type then some .data
        else match PS.find S e.type with
          | some te => if layerF S n te == some .schema then some .data else none
          | none => none

/-- The layer of `e` among the present elements `S`. -/
def layer (S : List Element) (e : Element) : Option Layer := layerF S (S.length + 1) e

/-- [[kernel-invariants#^layer]]: a layer exists, the declared type has the
right kind, and outside Meta the type's layer is strictly above. -/
def layerOk (S : List Element) (e : Element) : Bool :=
  match layer S e with
  | none => false
  | some l =>
    (if e.isAtom then PS.isAtomType S e.type else PS.isLinkType S e.type) &&
    (l == .meta_ || match PS.find S e.type with
      | some te => match layer S te with | some lt => decide (l.rank < lt.rank) | none => false
      | none => false)

/-! ## Home -/

def homeReach (S : List Element) : Nat → Id → Bool
  | 0, _ => false
  | n + 1, x => if x == P.Root then true else match PS.find S x with
    | some e => homeReach S n e.home
    | none => false

/-- [[kernel-invariants#^home]]: the home is a present context, and the home chain reaches Root. -/
def homeOk (S : List Element) (e : Element) : Bool :=
  PS.isContext S e.home && homeReach S (S.length + 1) e.home

/-! ## Membership and scopes -/

/-- Membership in `S`: home, or the object of a present Membership link from `m`. -/
def memberB (S : List Element) (m x : Id) : Bool :=
  (match PS.find S x with | some e => e.home == m | none => false) ||
  S.any fun l => PS.isMembershipType S l.type && l.link == some (m, .ref x) && PS.has S x

/-- A scope: one context, or All (ADR 0028). -/
inductive Scope
  | ctx (m : Id)
  | all
  deriving DecidableEq, Repr

def inScope (S : List Element) : Scope → Id → Bool
  | .ctx m, x => memberB S m x
  | .all, x => PS.has S x

/-! ## Shapes of Meta links ([[kernel-invariants#^meta-shape]]) -/

def classifierTypes : List Id := [P.Type_, P.LinkType, P.Role, P.Attribute, P.Parameter, P.Signature]
/-- The refinement predicate link types, ids 29–33 ([[tg.md/adr/0037-value-refinement-link-types]]). -/
def predicateLinkTypes : List Id := [P.min_value, P.max_value, P.one_of, P.length, P.pattern]
def preludeLinkTypes : List Id :=
  [P.Membership, P.sub_of, P.refines, P.domain, P.range, P.card, P.key, P.conforms_to, P.extends_, P.succeeds] ++
  predicateLinkTypes

/-- A `pattern` object: a Str whose UTF-8 parses as a pattern of design D6
([[tg.md/adr/0038-one-pattern-dialect]]). -/
def patternOk : Value → Bool
  | .str b => match String.fromUTF8? ⟨b.toArray⟩ with
    | some p => (Pattern.parse p).isSome
    | none => false
  | _ => false

def sameKind (S : List Element) (a b : Id) : Bool :=
  (PS.isAtomType S a && PS.isAtomType S b) || (PS.isLinkType S a && PS.isLinkType S b)

/-- The link needs a shape check. -/
def needsShape (S : List Element) (e : Element) : Bool :=
  e.isLink && (preludeLinkTypes.contains e.type || PS.isMembershipType S e.type || PS.typeIs S e.type P.Parameter)

def shapeOk (S : List Element) (e : Element) : Bool :=
  match e.link with
  | none => true
  | some (s, o) =>
    let ref? : Option Id := match o with | .ref i => some i | .val _ => none
    let refIs (f : Id → Bool) : Bool := match ref? with | some x => f x | none => false
    if e.type == P.sub_of then PS.isType S s && refIs fun x => sameKind S s x && !classifierTypes.contains x
    else if e.type == P.refines then PS.isType S s && refIs fun x => sameKind S s x
    else if e.type == P.key then PS.isType S s && refIs (PS.isLinkType S)
    else if e.type == P.conforms_to then PS.isContext S s && refIs fun x => PS.typeIs S x P.Signature
    else if e.type == P.extends_ then PS.typeIs S s P.Signature && refIs fun x => PS.typeIs S x P.Signature
    else if e.type == P.domain || e.type == P.range then PS.isLinkType S s && refIs (PS.isType S)
    else if e.type == P.card then
      (PS.isLinkType S s || (match PS.typeOf S s with | some t => PS.isMembershipType S t | none => false) ||
        PS.typeIs S s P.key) &&
      match o with | .val v => (parseCard v).isSome | .ref _ => false
    else if e.type == P.succeeds then PS.isAtomId S s && refIs (PS.isAtomId S)
    else if e.type == P.min_value || e.type == P.max_value || e.type == P.one_of then
      PS.isAtomType S s && ref?.isNone
    else if e.type == P.length then
      PS.isAtomType S s && match o with | .val v => (parseCard v).isSome | .ref _ => false
    else if e.type == P.pattern then
      PS.isAtomType S s && match o with | .val v => patternOk v | .ref _ => false
    else if PS.isMembershipType S e.type then PS.isContext S s && ref?.isSome
    else if PS.typeIs S e.type P.Parameter then PS.typeIs S s P.conforms_to && refIs (PS.isType S)
    else true

/-! ## Graph basics -/

namespace Graph
variable (g : Graph)

def liveSet : List Element := g.filter (·.live)
def isLive (x : Id) : Bool := g.any fun e => e.live && e.id == x
def lastTx : Timestamp :=
  g.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) 0

end Graph

/-! ## Deltas -/

/-- An operation of a delta. -/
inductive Op
  | assert (n : NewElement)
  | retract (id : Id)
  deriving DecidableEq, Repr, Hashable, Inhabited

abbrev Delta := List Op

/-! ### A structural sort key for operations

`Op.key` is injective (`Laws.lean`), so sorting by it gives one canonical
order for a delta whatever its input order, with no bound on the fields. -/

def bytesK (b : List UInt8) : List Int := (b.length : Int) :: b.map fun x => (x.toNat : Int)

def valueK : Value → List Int
  | .bool b => [0, if b then 1 else 0]
  | .int i => [1, i]
  | .dec m s => [2, m, s]
  | .str b => 3 :: bytesK b
  | .bytes b => 4 :: bytesK b
  | .time t => [5, t]
  | .duration d => [6, d]
  | .iri b => 7 :: bytesK b

def termK : Term → List Int
  | .ref i => [0, i.raw]
  | .val v => 1 :: valueK v

def intervalK (i : Interval) : List Int :=
  i.start :: match i.stop with | none => [0] | some e => [1, e]

def validK : Option Interval → List Int
  | none => [0]
  | some i => 1 :: intervalK i

def linkK : Option (Id × Term) → List Int
  | none => [0]
  | some (s, o) => 1 :: (s.raw : Int) :: termK o

def Op.key : Op → List Int
  | .assert n => 0 :: (n.id.raw : Int) :: (n.home.raw : Int) :: (n.type.raw : Int) :: (validK n.valid ++ linkK n.link)
  | .retract i => [1, i.raw]

def Op.le (a b : Op) : Bool := decide (a.key ≤ b.key)

def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdj (b :: rest) else a :: dedupAdj (b :: rest)

/-- The normal form of a delta: sorted by `Op.key`, identical operations collapsed. -/
def Delta.normalize (d : Delta) : Delta := dedupAdj (d.mergeSort Op.le)

/-! ## Violations -/

/-- Rule ids: exactly the violation rules of `tg.md/kernel-invariants.md`. -/
inductive RuleId
  | unknownId | malformed | danglingRef | idKind | layer | prelude | metaShape | subCycle
  | home | homeInUse | memberType | contextType | containment | typeInUse | keyMark | keyHash
  | keyStable | idCollision | duplicateId | noUpdate
  deriving DecidableEq, Repr, Hashable, Inhabited

def RuleId.all : List RuleId :=
  [.unknownId, .malformed, .danglingRef, .idKind, .layer, .prelude, .metaShape, .subCycle, .home,
   .homeInUse, .memberType, .contextType, .containment, .typeInUse, .keyMark, .keyHash, .keyStable,
   .idCollision, .duplicateId, .noUpdate]

def RuleId.name : RuleId → String
  | .unknownId => "unknown-id" | .malformed => "malformed" | .danglingRef => "dangling-ref"
  | .idKind => "id-kind" | .layer => "layer" | .prelude => "prelude" | .metaShape => "meta-shape"
  | .subCycle => "sub-cycle" | .home => "home" | .homeInUse => "home-in-use"
  | .memberType => "member-type" | .contextType => "context-type" | .containment => "containment"
  | .typeInUse => "type-in-use" | .keyMark => "key-mark" | .keyHash => "key-hash"
  | .keyStable => "key-stable" | .idCollision => "id-collision" | .duplicateId => "duplicate-id"
  | .noUpdate => "no-update"

def RuleId.index (r : RuleId) : Nat := (RuleId.all.idxOf r)

/-- Typing rule ids: the checker rule ids of category `fast` in
`tg.md/typing-rules.md` ([[tg.md/adr/0035-typing-violations-and-rule-ids]]). -/
inductive TypingRuleId
  | allowedType | domain | range | card | memberCard | binding | ruleConflict | foreignParameter
  | refinement | refinedInstance
  deriving DecidableEq, Repr, Hashable, Inhabited

def TypingRuleId.all : List TypingRuleId :=
  [.allowedType, .domain, .range, .card, .memberCard, .binding, .ruleConflict, .foreignParameter,
   .refinement, .refinedInstance]

def TypingRuleId.name : TypingRuleId → String
  | .allowedType => "allowed-type" | .domain => "domain" | .range => "range" | .card => "card"
  | .memberCard => "member-card" | .binding => "binding" | .ruleConflict => "rule-conflict"
  | .foreignParameter => "foreign-parameter" | .refinement => "refinement"
  | .refinedInstance => "refined-instance"

def TypingRuleId.index (r : TypingRuleId) : Nat := (TypingRuleId.all.idxOf r)

/-- Checker rule ids of category `tx` in `tg.md/typing-rules.md`: the guard and the ElpiChecker of
`metastrudel-tx` ([[tg.md/adr/0064-external-predicates-are-prelude-links]], add-certified-checking). -/
inductive CheckerRuleId
  | externalShape | externalPredicate | externalFails | externalBudget | externalError
  | externalUnavailable | ledgerWrite | ledgerScope
  deriving DecidableEq, Repr, Hashable, Inhabited

def CheckerRuleId.all : List CheckerRuleId :=
  [.externalShape, .externalPredicate, .externalFails, .externalBudget, .externalError,
   .externalUnavailable, .ledgerWrite, .ledgerScope]

def CheckerRuleId.name : CheckerRuleId → String
  | .externalShape => "external-shape" | .externalPredicate => "external-predicate"
  | .externalFails => "external-fails" | .externalBudget => "external-budget"
  | .externalError => "external-error" | .externalUnavailable => "external-unavailable"
  | .ledgerWrite => "ledger-write" | .ledgerScope => "ledger-scope"

def CheckerRuleId.index (r : CheckerRuleId) : Nat := (CheckerRuleId.all.idxOf r)

/-- The rule a violation names: a kernel rule, a typing rule (design D8) or a checker rule of
`metastrudel-tx`. -/
inductive RuleRef
  | kernel (r : RuleId)
  | typing (r : TypingRuleId)
  | checker (r : CheckerRuleId)
  deriving DecidableEq, Repr, Hashable, Inhabited

def RuleRef.name : RuleRef → String
  | .kernel r => r.name
  | .typing r => r.name
  | .checker r => r.name

/-- Kernel rules first, in `RuleId.all` order, then typing rules, then checker rules. -/
def RuleRef.index : RuleRef → Nat
  | .kernel r => r.index
  | .typing r => RuleId.all.length + r.index
  | .checker r => RuleId.all.length + TypingRuleId.all.length + r.index

/-- The kernel and typing rule names are disjoint, so a rule name in JSON is unambiguous. -/
theorem ruleNames_disjoint :
    (RuleId.all.map RuleId.name).all (fun n => !(TypingRuleId.all.map TypingRuleId.name).contains n) = true := by
  decide

#guard (RuleId.all.map RuleId.name).all fun n => !(TypingRuleId.all.map TypingRuleId.name).contains n
#guard TypingRuleId.all.length == 10 && (TypingRuleId.all.map TypingRuleId.name).eraseDups.length == 10
#guard CheckerRuleId.all.length == 8 && (CheckerRuleId.all.map CheckerRuleId.name).eraseDups.length == 8
-- the three name sets are disjoint, so a rule name is unambiguous
#guard (CheckerRuleId.all.map CheckerRuleId.name).all fun n =>
  !(RuleId.all.map RuleId.name).contains n && !(TypingRuleId.all.map TypingRuleId.name).contains n
#guard (RuleId.all.length, TypingRuleId.all.length) == (20, 10)

/-- Who reported a violation (ADR 0033). -/
inductive Source
  | kernel
  | checker (name : String)
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Violation where
  source : Source
  rule : RuleRef
  elements : List Id
  context : Option Id
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A kernel violation: primary element first, related elements sorted by id. -/
def kv (r : RuleId) (primary : Id) (related : List Id) (ctx : Option Id := none) : Violation :=
  ⟨.kernel, .kernel r, primary :: sortIds (related.filter (· != primary)), ctx⟩

/-- A typing violation of the FastChecker: source `checker "fast"`, primary
element first, related elements sorted by id (design D8). -/
def tv (r : TypingRuleId) (primary : Id) (related : List Id) (ctx : Option Id := none) : Violation :=
  ⟨.checker "fast", .typing r, primary :: sortIds related, ctx⟩

def Violation.key (v : Violation) : List Int :=
  (match v.source with | .kernel => [0] | .checker n => 1 :: bytesK n.toUTF8.toList) ++
  [(v.rule.index : Int)] ++ (match v.context with | none => [0] | some c => [1, c.raw]) ++
  v.elements.map fun i => (i.raw : Int)

/-- A violation set: sorted by key, without duplicates. -/
def sortViolations (vs : List Violation) : List Violation :=
  dedupAdj (vs.mergeSort fun a b => decide (a.key ≤ b.key))

/-- `if b x then [f x] else []` over a list. -/
def violIf {α} (l : List α) (b : α → Bool) (f : α → Violation) : List Violation :=
  l.filterMap fun x => if b x then some (f x) else none

/-! ## The cascade ([[kernel-invariants#^cascade]]) -/

/-- Live links joining a retracted set `R`: subject in `R`, or object in `R`
unless the link is a `domain` or `range` link (those block instead). -/
def cascadeStep (L : List Element) (R : List Id) : List Id :=
  (L.filter fun l => !R.contains l.id && match l.link with
    | some (s, o) => R.contains s || match o with
      | .ref x => R.contains x && !(l.type == P.domain || l.type == P.range)
      | .val _ => false
    | none => false).map (·.id)

def cascadeF (L : List Element) : Nat → List Id → List Id
  | 0, R => R
  | n + 1, R => let new := dedupIds (cascadeStep L R); if new.isEmpty then R else cascadeF L n (R ++ new)

/-- The cascade of retracting `R` (its live members) in `g`, with `R`, sorted. -/
def cascade (g : Graph) (R : List Id) : List Id :=
  let L := g.liveSet
  sortIds (cascadeF L (L.length + 1) (dedupIds (R.filter g.isLive)))

/-- Close the live version of every id in `C` at `t`. -/
def closeAt (C : List Id) (t : Timestamp) (e : Element) : Element :=
  if e.live && C.contains e.id then { e with tx := ⟨e.tx.start, some t⟩ } else e

/-! ## The candidate state of a commit -/

/-- Everything a commit judges: the state before, the normalised delta, the
resolved asserts, the cascade and the post-delta state. -/
structure Cand where
  H : Bytes → Bytes
  g : Graph
  t : Timestamp
  d : Delta
  /-- Explicit retracts of the normalised delta. -/
  R : List Id
  /-- The full retract set, cascade included (sorted). -/
  C : List Id
  /-- Resolved asserts that are not no-ops. -/
  N : List Element
  noops : List Id
  /-- The post-delta graph: every version before, the cascade closed at `t`, plus `N`. -/
  post : Graph

namespace Cand
variable (c : Cand)

/-- Live elements after the delta. -/
def P : List Element := c.post.liveSet
/-- Live elements before the delta. -/
def G : List Element := c.g.liveSet
def marks (t : Id) : List Id := PS.marks c.P t
/-- Ids asserted by `N`. -/
def nIds : List Id := c.N.map (·.id)

end Cand

def resolveValid (contentAddr : Bool) (t : Timestamp) (v : Option Interval) : Interval :=
  v.getD (if contentAddr then Interval.always else Interval.from_ t)

/-- Build the candidate of committing `d` on `g` at time `t`. -/
def mkCand (H : Bytes → Bytes) (g : Graph) (d : Delta) (t : Timestamp) : Cand :=
  let d := d.normalize
  let asserts := d.filterMap fun | .assert n => some n | .retract _ => none
  let R := d.filterMap fun | .retract i => some i | .assert _ => none
  let C := cascade g R
  let closed := g.map (closeAt C t)
  -- the skeleton: every assert, valid interval not yet resolved
  let skel := asserts.map fun n => (⟨n.id, n.home, n.type, n.link, n.valid.getD (Interval.from_ t), ⟨t, none⟩⟩ : Element)
  let S0 := Graph.liveSet (closed ++ skel)
  let M0 := PS.marks S0
  let G := g.liveSet
  let resolved := asserts.map fun n =>
    let e0 : Element := ⟨n.id, n.home, n.type, n.link, Interval.always, ⟨t, none⟩⟩
    { e0 with valid := resolveValid (PS.isContentAddressed S0 e0) t n.valid }
  let isNoop (e : Element) : Bool :=
    PS.isContentAddressed S0 e && !C.contains e.id &&
    match G.find? (·.id == e.id) with
    | some old => old.home == e.home && old.type == e.type && old.link == e.link && old.valid == e.valid &&
        keyContent G M0 (fun _ => true) old == keyContent S0 M0 (fun l => l.tx.start == t) e
    | none => false
  let noops := sortIds ((resolved.filter isNoop).map (·.id))
  let N := (resolved.filter fun e => !isNoop e).eraseDups
  { H, g, t, d, R, C, N, noops, post := closed ++ N }

/-! ## The rules, one violation function per rule id -/

namespace Rules
variable (c : Cand)

/-- [[kernel-invariants#^unknown-id]] -/
def unknownId : List Violation := violIf c.R (fun r => !c.g.isLive r) (fun r => kv .unknownId r [])

def malformedEl (S : List Element) (e : Element) : Bool :=
  !(e.id.inBounds && e.home.inBounds && e.type.inBounds && e.valid.inBounds && e.valid.nonempty &&
    match e.link with
    | none => true
    | some (s, .ref o) => s.inBounds && o.inBounds
    | some (s, .val v) => s.inBounds && v.inBounds && !PS.isMembershipType S e.type)

/-- [[kernel-invariants#^malformed]] -/
def malformed : List Violation := violIf c.N (malformedEl c.P) (fun e => kv .malformed e.id [])

def chainAtom (S : List Element) : Nat → Id → Bool
  | 0, _ => false
  | n + 1, x => match PS.find S x with
    | none => false
    | some e => match e.link with | none => true | some (s, _) => chainAtom S n s

/-- The ids an element names that are not live, and the subject if its chain
does not end at an Atom. -/
def danglingOf (S : List Element) (e : Element) : List Id :=
  let named := [e.type, e.home] ++ (match e.link with
    | some (s, .ref o) => [s, o] | some (s, .val _) => [s] | none => [])
  let missing := named.filter fun x => !PS.has S x
  let chain := match e.link with
    | some (s, _) => if PS.has S s && !chainAtom S (S.length + 1) s then [s] else []
    | none => []
  missing ++ chain

/-- [[kernel-invariants#^dangling-ref]] -/
def danglingRef : List Violation :=
  violIf c.N (fun e => !malformedEl c.P e && !(danglingOf c.P e).isEmpty)
    (fun e => kv .danglingRef e.id (danglingOf c.P e))

/-- Asserted elements evaluated by the other rules. -/
def N' : List Element := c.N.filter fun e => !malformedEl c.P e && (danglingOf c.P e).isEmpty

/-- [[kernel-invariants#^id-kind]] -/
def idKind : List Violation :=
  violIf (N' c) (fun e => PS.isContentAddressed c.P e != e.id.isHashed) (fun e => kv .idKind e.id [])

/-- [[kernel-invariants#^layer]] -/
def layer : List Violation := violIf (N' c) (fun e => !layerOk c.P e) (fun e => kv .layer e.id [e.type])

/-- [[kernel-invariants#^prelude]] -/
def prelude : List Violation :=
  violIf c.C Id.isReserved (fun x => kv .prelude x []) ++
  violIf (N' c) (fun e => e.id.isReserved || match e.link with | some (s, _) => s.isReserved | none => false)
    (fun e => kv .prelude e.id [])

/-- [[kernel-invariants#^meta-shape]] -/
def metaShape : List Violation :=
  violIf (N' c) (fun e => needsShape c.P e && !shapeOk c.P e) (fun e => kv .metaShape e.id [])

/-- Present `sub_of` links with an element object. -/
def subOfLinks (S : List Element) : List Element :=
  S.filter fun e => e.type == P.sub_of && match e.link with | some (_, .ref _) => true | _ => false

def linkEnds (e : Element) : Id × Id :=
  match e.link with | some (s, .ref o) => (s, o) | _ => (0, 0)

/-- `x` and `y` lie on one `sub_of` cycle. -/
def mutualReach (S : List Element) (x y : Id) : Bool := PS.descends S x y && PS.descends S y x

/-- The representative of the cycle through `x`: the lowest id mutually reachable with it. -/
def sccRep (S : List Element) (x : Id) : Id :=
  ((PS.supers S x).filter (mutualReach S x)).foldl (fun m y => if y.raw < m.raw then y else m) x

/-- [[kernel-invariants#^sub-cycle]]: one violation per cycle (strongly
connected set of `sub_of` links), named by its lowest-id link. -/
def subCycle : List Violation :=
  let S := c.P
  let onCycle := (subOfLinks S).filter fun l => let (s, o) := linkEnds l; PS.descends S o s
  let reps := dedupIds (onCycle.map fun l => sccRep S (linkEnds l).1)
  reps.filterMap fun r =>
    match sortIds ((onCycle.filter fun l => sccRep S (linkEnds l).1 == r).map (·.id)) with
    | [] => none
    | p :: rest => some (kv .subCycle p rest)

/-- [[kernel-invariants#^home]] -/
def home : List Violation := violIf (N' c) (fun e => !homeOk c.P e) (fun e => kv .home e.id [e.home])

/-- Live elements before the delta that the delta does not retract and that satisfy `f`. -/
def survivors (f : Element → Bool) : List Id := (c.G.filter fun y => !c.C.contains y.id && f y).map (·.id)

/-- [[kernel-invariants#^home-in-use]] -/
def homeInUse : List Violation :=
  c.C.filterMap fun x =>
    if PS.isContext c.G x then
      match survivors c (fun y => y.home == x && y.id != x) with
      | [] => none
      | bs => some (kv .homeInUse x bs (some x))
    else none

/-- `sub_of` links changed by the delta: asserted, or retracted (cascade included). -/
def changedSubOf : List Element :=
  (N' c).filter (·.type == P.sub_of) ++ c.G.filter fun e => e.type == P.sub_of && c.C.contains e.id

/-- Types `T`, live before the delta, below the subject of `s` (before or
after) whose descent from `root` changes, and that have a present instance
satisfying `inst T`. A type the delta creates has no earlier family to change. -/
def frozenBlockers (root : Id) (inst : Id → Bool) (s : Element) : List Id :=
  let a := (linkEnds s).1
  let cands := dedupIds (c.G.map (·.id))
  cands.filter fun T =>
    (PS.descends c.G T a || PS.descends c.P T a) &&
    PS.descends c.G T root != PS.descends c.P T root && inst T

/-- [[kernel-invariants#^member-type]] -/
def memberType : List Violation :=
  (changedSubOf c).filterMap fun s =>
    match frozenBlockers c P.Membership (fun T => c.P.any fun l => l.isLink && l.type == T) s with
    | [] => none
    | bs => some (kv .memberType s.id bs)

/-- [[kernel-invariants#^context-type]] -/
def contextType : List Violation :=
  (changedSubOf c).filterMap fun s =>
    match frozenBlockers c P.Context (fun T => c.P.any (·.type == T)) s with
    | [] => none
    | bs => some (kv .contextType s.id bs)

/-- The version of `x` in `post` whose transaction interval contains `t`. -/
def versionAt (g : Graph) (x : Id) (t : Timestamp) : Option Element :=
  g.find? fun v => v.id == x && v.tx.contains t

/-- The ends whose intervals a link exceeds. -/
def exceeded (post : Graph) (S : List Element) (e : Element) : List Id :=
  match e.link with
  | none => []
  | some (s, o) =>
    let within (x : Id) (validToo : Bool) : Bool :=
      match versionAt post x e.tx.start with
      | some v => (!validToo || e.valid.sub v.valid) && e.tx.sub v.tx
      | none => false
    let key := PS.isKeyLink S e
    (if within s true then [] else [s]) ++
    (match o with | .ref x => if within x (!key) then [] else [x] | .val _ => [])

/-- [[kernel-invariants#^containment]] -/
def containment : List Violation :=
  violIf (N' c) (fun e => !(exceeded c.post c.P e).isEmpty) (fun e => kv .containment e.id (exceeded c.post c.P e))

/-- [[kernel-invariants#^type-in-use]] -/
def typeInUse : List Violation :=
  c.C.filterMap fun x =>
    if PS.isType c.G x then
      match survivors c (fun y => y.type == x ||
          ((y.type == P.domain || y.type == P.range) && y.object? == some (.ref x))) with
      | [] => none
      | bs => some (kv .typeInUse x bs)
    else none

/-- The type a `key` link or a `card` link on a `key` link marks. -/
def markedType (S : List Element) (e : Element) : Option Id :=
  if e.type == P.key then e.subject?
  else if e.type == P.card then match e.subject? with
    | some k => match PS.find S k with
      | some ke => if ke.type == P.key then ke.subject? else none
      | none => none
    | none => none
  else none

/-- A changed mark on `t` is blocked: `t` has an instance in some version, or
(for an asserted `key` link `t → l`) `l` types a live link that is not a key
link of its subject after the delta. -/
def markBlocked (e : Element) (asserted : Bool) (t : Id) : Bool :=
  c.g.any (·.type == t) ||
  (asserted && e.type == P.key && match e.link with
    | some (_, .ref l) => c.P.any fun x => x.isLink && x.type == l && !PS.isKeyLink c.P x
    | _ => false)

/-- [[kernel-invariants#^key-mark]] -/
def keyMark : List Violation :=
  let changed := (N' c).map (fun e => (e, true, markedType c.P e)) ++
    (c.G.filter fun e => c.C.contains e.id).map fun e => (e, false, markedType c.G e)
  changed.filterMap fun (e, a, t?) => match t? with
    | some t => if markBlocked c e a t then some (kv .keyMark e.id [t]) else none
    | none => none

/-- `e` is a correct content-addressed element and has the right key links. -/
def keyHashOk (H : Bytes → Bytes) (S : List Element) (e : Element) : Bool :=
  let M := PS.marks S
  let markedOk := match e.link with
    | some _ => !PS.isMarkedLinkType S e.type || PS.isKeyLink S e
    | none => true
  let countsOk := (M e.type).all fun L =>
    let n := (S.filter fun l => l.subject? == some e.id && l.type == L).length
    let (lo, hi) := markCard S e.type L
    decide (lo ≤ n) && match hi with | some h => decide (n ≤ h) | none => true
  let idOk :=
    if e.isAtom && !(M e.type).isEmpty then
      e.valid == Interval.always &&
      e.id == contentId H e.home e.type (entriesF S M (fun _ => true) (S.length + 1) e.id e.type)
    else if PS.isKeyLink S e then
      e.valid == Interval.always &&
      (match e.link with
        | some (s, _) => (match PS.find S s with | some se => se.home == e.home | none => false) &&
          e.id == keyLinkId H s (keyEntryOf S M (fun _ => true) e)
        | none => false)
    else true
  markedOk && countsOk && idOk

/-- [[kernel-invariants#^key-hash]] -/
def keyHash : List Violation := violIf (N' c) (fun e => !keyHashOk c.H c.P e) (fun e => kv .keyHash e.id [])

/-- [[kernel-invariants#^id-collision]] -/
def idCollision : List Violation :=
  violIf (N' c) (fun e => PS.isContentAddressed c.P e &&
      c.g.any fun v => v.id == e.id &&
        keyContent c.g c.marks (fun l => l.tx.start == v.tx.start) v !=
        keyContent c.post c.marks (fun l => l.tx.start == c.t) e)
    (fun e => kv .idCollision e.id [])

/-- [[kernel-invariants#^key-stable]] -/
def keyStable : List Violation :=
  violIf (N' c) (fun e => PS.isKeyLink c.P e && match e.subject? with
      | some s => !(c.nIds).contains s | none => false)
    (fun e => kv .keyStable e.id ((e.subject?).toList)) ++
  violIf (c.G.filter fun e => c.C.contains e.id) (fun e => PS.isKeyLink c.G e && match e.subject? with
      | some s => !c.C.contains s | none => false)
    (fun e => kv .keyStable e.id ((e.subject?).toList))

/-- [[kernel-invariants#^duplicate-id]] -/
def duplicateId : List Violation :=
  let n' := N' c
  violIf (dedupIds (n'.map (·.id))) (fun x =>
      (c.g.isLive x && !c.C.contains x) || (n'.filter (·.id == x)).length > 1)
    (fun x => kv .duplicateId x [])

/-- [[kernel-invariants#^no-update]] -/
def noUpdate : List Violation :=
  violIf (N' c) (fun e => c.g.any fun v => v.id == e.id &&
      !(v.home == e.home && v.type == e.type && v.link == e.link))
    (fun e => kv .noUpdate e.id [])

/-- Every kernel violation of the candidate, as a set. -/
def all : List Violation :=
  sortViolations (unknownId c ++ malformed c ++ danglingRef c ++ idKind c ++ layer c ++ prelude c ++
    metaShape c ++ subCycle c ++ home c ++ homeInUse c ++ memberType c ++ contextType c ++
    containment c ++ typeInUse c ++ keyMark c ++ keyHash c ++ keyStable c ++ idCollision c ++
    duplicateId c ++ noUpdate c)

end Rules

/-! ## Commit -/

structure CommitResult where
  tx : Timestamp
  asserted : List Id
  retracted : List Id
  noops : List Id
  deriving DecidableEq, Repr, Inhabited

/-- Transaction time: `max(clock, last + 1)` ([[openspec:store#Transaction time]]). -/
def txTime (g : Graph) (clock : Timestamp) : Timestamp := max clock (g.lastTx + 1)

/-- Commit `d` on `g`: normalise, cascade, run every check, apply. A delta
that changes no version takes no transaction time. -/
def commit (H : Bytes → Bytes) (g : Graph) (d : Delta) (clock : Timestamp) :
    Except (List Violation) (Graph × CommitResult) :=
  let t := txTime g clock
  let c := mkCand H g d t
  match Rules.all c with
  | _ :: _ => .error (Rules.all c)
  | [] =>
    if c.N.isEmpty && c.C.isEmpty then .ok (g, ⟨g.lastTx, [], [], c.noops⟩)
    else .ok (c.post, ⟨t, sortIds (c.N.map (·.id)), c.C, c.noops⟩)

/-! ## As-of views and scans -/

inductive AsOf
  | tx (t : Timestamp)
  | bitemporal (valid tx : Timestamp)
  deriving DecidableEq, Repr

def AsOf.txTime : AsOf → Timestamp
  | .tx t => t
  | .bitemporal _ t => t

def visible (a : AsOf) (e : Element) : Bool :=
  match a with
  | .tx t => e.tx.contains t
  | .bitemporal v t => e.tx.contains t && e.valid.contains v

/-- The elements visible in the view `a` of `g`. -/
def view (g : Graph) (a : AsOf) : List Element := g.filter (visible a)

inductive Shape | atom | link deriving DecidableEq, Repr

inductive TyFilter
  | exact (t : Id)
  | withSubtypes (t : Id)
  deriving DecidableEq, Repr

/-- A scan pattern: any combination of the six constraints (`memberOf = none` scans All). -/
structure ScanPattern where
  shape : Option Shape := none
  home : Option Id := none
  type : Option TyFilter := none
  subject : Option Id := none
  object : Option Term := none
  memberOf : Option Id := none
  deriving DecidableEq, Repr

def ScanPattern.matches (V : List Element) (p : ScanPattern) (e : Element) : Bool :=
  (match p.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) &&
  (match p.home with | none => true | some h => e.home == h) &&
  (match p.type with
    | none => true
    | some (.exact t) => e.type == t
    | some (.withSubtypes t) => PS.descends V e.type t) &&
  (match p.subject with | none => true | some s => e.subject? == some s) &&
  (match p.object with | none => true | some o => e.object? == some o) &&
  (match p.memberOf with | none => true | some m => memberB V m e.id)

/-- The visible versions matching every constraint of `p`. -/
def scan (g : Graph) (a : AsOf) (p : ScanPattern) : List Element :=
  let V := view g a
  V.filter (p.matches V)

/-- Point lookup. -/
def lookup (g : Graph) (a : AsOf) (x : Id) : Option Element := (view g a).find? (·.id == x)

end Metastrudel

namespace Metastrudel

/-- `commit` with some rules switched off. Used only by `metastrudel-ref
check-small` to show that the model check notices a missing rule. -/
def commitWith (disabled : List RuleId) (H : Bytes → Bytes) (g : Graph) (d : Delta) (clock : Timestamp) :
    Except (List Violation) (Graph × CommitResult) :=
  let t := txTime g clock
  let c := mkCand H g d t
  match (Rules.all c).filter fun v => !disabled.any (fun r => v.rule == .kernel r) with
  | _ :: _ => .error ((Rules.all c).filter fun v => !disabled.any (fun r => v.rule == .kernel r))
  | [] =>
    if c.N.isEmpty && c.C.isEmpty then .ok (g, ⟨g.lastTx, [], [], c.noops⟩)
    else .ok (c.post, ⟨t, sortIds (c.N.map (·.id)), c.C, c.noops⟩)

end Metastrudel
