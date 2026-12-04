import Metastrudel.Codec
import Metastrudel.Scenarios

/-!
# Codec scenario checks

One `#guard` (or a few) per scenario of the `query-codec` requirements that
`encode`, `decode`, `decodeClause` and `clausesOf` decide (task 3.2). The
surface spellings in the scenarios are written here as canonical programs;
the surface itself is checked once `normalize` exists (task 3.4).
-/
namespace Metastrudel.Query.CodecTests

open Examples (lib owns)

/-- A library predicate of `lib`. -/
def P (n : String) (k : Nat) : Id := localId blake3 lib (.pred n k)
def F (n : String) : Id := localId blake3 lib (.sym n)

def els (h : Id) (q : Program) (ls : List Local) : List Element := (encode blake3 h q ls).map toElement
def dec (q : Program) (ls : List Local) : Except CodecError Program :=
  decode blake3 lib (rootId blake3 lib q) (els lib q ls)
def decLs (q : Program) (ls : List Local) : Except CodecError (List Local) :=
  decodeLocals blake3 lib (rootId blake3 lib q) (els lib q ls)

/-- The code and place of an error, or `none` on success. -/
def errOf {α} : Except CodecError α → Option (CodecErrorCode × ErrorAt)
  | .error e => some (e.code, e.at_)
  | .ok _ => none

def linksOn (g : List Element) (x : Id) : List Element := g.filter (·.subject? == some x)
def typesOn (g : List Element) (x : Id) : List Id := (linksOn g x).map (·.type)

def pred (n : String) (k : Nat) : Local := .pred n k
def v (i : Nat) : Term := .var i

/-! ## Programs -/

def ownerT : Id := 70102
def scopeM : Id := 70103

/-- `owners X :- owns E, owner E X.`, with owns an atom type (`of q.here E owns`)
and owner a link type (`q:isa` sugar). -/
def ownersSpec : Program :=
  ⟨[.mk (P "owners" 1) [v 0]
     [.call 32898 [.const 32900, v 1, .const owns],
      .match_ ⟨none, none, some (.const ownerT), some (.var 1), some (.var 0), true, none⟩]]⟩

def fact : Program := ⟨[.mk (P "p" 1) [.val (.int 1)] []]⟩

def disj : Program :=
  ⟨[.mk (P "p" 1) [v 0] [.or [.call (P "a" 1) [v 0]] [.call (P "b" 1) [v 0], .call (P "c" 1) [v 0]]]]⟩

def assumed : Clause := .mk (P "q" 1) [v 0] [.call (P "r" 1) [v 0]]
def hypQ : Program := ⟨[.mk (P "p" 1) [v 0] [.hyp [assumed] [.call (P "s" 1) [v 0]]]]⟩

def piQ : Program := ⟨[.mk (P "p" 1) [v 0] [.pi 1 [.call (P "q" 2) [v 0, v 1]]]]⟩

def blocks : Program :=
  ⟨[.mk (P "p" 1) [v 0]
     [.not [.call (P "a" 1) [v 0]], .sigma 1 [.call (P "a" 1) [v 1]],
      .within (.const scopeM) [.call (P "a" 1) [v 0]], .within (.var 0) [.call (P "a" 1) [v 0]]]]⟩

/-- `len [A, B] 2.` -/
def listQ : Program :=
  ⟨[.mk (P "len" 2) [.app 32916 [v 0, .app 32916 [v 1, .const 32915]], .val (.int 2)] []]⟩

def lamQ : Program := ⟨[.mk (P "p" 1) [v 0] [.call (P "q" 1) [.lam 1 (v 1)], .call (P "q" 1) [.app (F "f") [v 0]]]]⟩

/-- `p X :- el E H owns S O, el E _ owns _ 5.` -/
def matchQ : Program :=
  ⟨[.mk (P "p" 1) [v 0]
     [.match_ ⟨some (v' 1), some (v' 2), some (.const owns), some (v' 3), some (v' 4), false, some .link⟩,
      .match_ ⟨some (v' 1), none, some (.const owns), none, some (.val (.int 5)), false, some .link⟩]]⟩
where v' (i : Nat) : Slot := .var i

def adHocQ : Program := ⟨[.mk answer [v 0] [.call (P "a" 1) [v 0]]]⟩

/-- A query over queries: the constant is the `q:Var` with index 0 of `lib`. -/
def metaQ : Program := ⟨[.mk (P "p" 1) [v 0] [.call (P "q" 2) [v 0, .const (varId blake3 lib 0)]]]⟩

def reach1 : Program := ⟨[.mk (P "reach" 2) [v 0, v 1] [.call (P "edge" 2) [v 0, v 1]]]⟩
def reach2 : Program :=
  ⟨[.mk (P "reach" 2) [v 0, v 1] [.call (P "edge" 2) [v 0, v 2], .call (P "reach" 2) [v 2, v 1]]]⟩

def cases : List (Program × List Local) :=
  [(ownersSpec, [pred "owners" 1]),
   (Examples.ownersQ, [Examples.ownersL, Examples.ownerL]),
   (fact, [pred "p" 1]),
   (disj, [pred "p" 1, pred "a" 1, pred "b" 1, pred "c" 1]),
   (hypQ, [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1]),
   (piQ, [pred "p" 1, pred "q" 2]),
   (blocks, [pred "p" 1, pred "a" 1]),
   (listQ, [pred "len" 2]),
   (lamQ, [pred "p" 1, pred "q" 1, .sym "f"]),
   (matchQ, [pred "p" 1]),
   (adHocQ, [pred "a" 1]),
   (metaQ, [pred "p" 1, pred "q" 2]),
   (reach1, [pred "reach" 2, pred "edge" 2]),
   (reach2, [pred "reach" 2, pred "edge" 2]),
   (⟨[]⟩, [])]

/-! ## Every case is good, and decode inverts encode -/

-- @tg: verifies:: [[openspec:query-codec#Decode inverts encode#Round trip]] {level: unit}
#guard cases.all fun (q, ls) => q.isNormal && isEncodable blake3 lib ls q && isLocalsOk blake3 lib ls q
#guard cases.all fun (q, ls) => (dec q ls).toOption == some q && (decLs q ls).toOption == some ls
-- every clause decodes on its own
#guard cases.all fun (q, ls) => !adHoc q → q.clauses.all fun c =>
  (decodeClause blake3 lib (clauseId blake3 lib c) (els lib q ls)).toOption == some c
-- encode emits each Element once, homed in lib and timeless
#guard cases.all fun (q, ls) => let es := encode blake3 lib q ls
  es.Nodup && es.all fun e => e.home == lib && e.valid == some Interval.always

-- @tg: verifies:: [[openspec:query-codec#Program locals#Locals are decoded]] {level: unit}
#guard (decLs ownersSpec [pred "owners" 1]).toOption == some [pred "owners" 1]

-- @tg: verifies:: [[openspec:query-codec#Decode inverts encode#Extra elements are ignored]] {level: unit}
#guard
  let c := clauseId blake3 lib (ownersSpec.clauses.headD default)
  let extra : List Element :=
    [⟨70900, lib, Q.hints, some (c, .val (strV "X E")), Interval.always, preludeTx⟩,
     ⟨70901, lib, P.Node, none, Interval.always, preludeTx⟩]
  (decode blake3 lib (rootId blake3 lib ownersSpec) (extra ++ els lib ownersSpec [pred "owners" 1])).toOption ==
    some ownersSpec

/-! ## Program and clause structure -/

-- @tg: verifies:: [[openspec:query-codec#Program and clause structure#A clause is a context of its goals]] {level: unit}
#guard typesOn (els lib ownersSpec [pred "owners" 1]) (clauseId blake3 lib (ownersSpec.clauses.headD default)) ==
  [Q.head, Q.body, Q.body]

-- @tg: verifies:: [[openspec:query-codec#Program and clause structure#Goal order is identity]] {level: unit}
#guard clauseId blake3 lib (.mk (P "p" 1) [v 0] [.call (P "a" 1) [v 0], .call (P "b" 1) [v 0]]) !=
  clauseId blake3 lib (.mk (P "p" 1) [v 0] [.call (P "b" 1) [v 0], .call (P "a" 1) [v 0]])

-- @tg: verifies:: [[openspec:query-codec#Program and clause structure#Empty body]] {level: unit}
#guard typesOn (els lib fact [pred "p" 1]) (clauseId blake3 lib (fact.clauses.headD default)) == [Q.head]

/-! ## Goal blocks -/

-- @tg: verifies:: [[openspec:query-codec#Goal blocks#Disjunction branches]] {level: unit}
#guard
  let g := els lib disj [pred "p" 1, pred "a" 1, pred "b" 1, pred "c" 1]
  let l := contentId blake3 lib Q.And (bodyEntries blake3 lib 1 [.call (P "a" 1) [v 0]])
  let r := contentId blake3 lib Q.And (bodyEntries blake3 lib 1 [.call (P "b" 1) [v 0], .call (P "c" 1) [v 0]])
  let o := goalId blake3 lib (.or [.call (P "a" 1) [v 0]] [.call (P "b" 1) [v 0], .call (P "c" 1) [v 0]])
  typesOn g (clauseId blake3 lib (disj.clauses.headD default)) == [Q.head, Q.body] &&
  (linksOn g o).map (·.link) == [some (o, .ref l), some (o, .ref r)] &&
  typesOn g l == [Q.body] && typesOn g r == [Q.body, Q.body]

-- @tg: verifies:: [[openspec:query-codec#Goal blocks#Hypothetical clause]] {level: unit}
#guard
  let g := els lib hypQ [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1]
  let hy := goalId blake3 lib (.hyp [assumed] [.call (P "s" 1) [v 0]])
  typesOn g hy == [Q.assume, Q.body] &&
  (linksOn g hy).any (·.link == some (hy, .ref (clauseNodeId blake3 lib Q.HypClause assumed))) &&
  (g.filter (·.type == Q.HypClause)).length == 1 && (g.filter (·.type == Q.Clause)).length == 1

/-- `p X :- (q X :- r X) => s X.` with the assumed clause stored as a `q:Clause`. -/
def wrongAssume : List Element × Id × Id :=
  let H := blake3
  let ic := clauseNodeId H lib Q.Clause assumed
  let hyEs := [refAt Q.assume ic 1, refAt Q.body (goalId H lib (.call (P "s" 1) [v 0])) 1]
  let hy := contentId H lib Q.Hyp hyEs
  let clEs := [refE Q.head (goalId H lib (.call (P "p" 1) [v 0])), refAt Q.body hy 1]
  let cl := contentId H lib Q.Clause clEs
  let rootEs := [refAt Q.clause cl 1]
  let es := nodeEls H lib Q.Program rootEs ++ nodeEls H lib Q.Clause clEs ++ callEls H lib (P "p" 1) [v 0] ++
    nodeEls H lib Q.Hyp hyEs ++ clauseEls H lib Q.Clause assumed ++ callEls H lib (P "s" 1) [v 0] ++
    [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1].flatMap (localEls H lib)
  (es.map toElement, contentId H lib Q.Program rootEs, hy)

-- @tg: verifies:: [[openspec:query-codec#Goal blocks#Assumed clause in the wrong type]] {level: unit}
#guard errOf (decode blake3 lib wrongAssume.2.1 wrongAssume.1) == some (.malformedNode, .id wrongAssume.2.2)

/-! ## Match atoms -/

def matchTypes (m : MatchPat) : List Id :=
  let q : Program := ⟨[.mk (P "p" 1) [v 0] [.match_ m]]⟩
  typesOn (els lib q [pred "p" 1]) (goalId blake3 lib (.match_ m))

-- @tg: verifies:: [[openspec:query-codec#Match atoms#Link-type sugar matches subtypes]] {level: unit}
#guard matchTypes ⟨none, none, some (.const ownerT), some (.var 1), some (.var 0), true, none⟩ ==
  [Q.isa, Q.subject, Q.object]

-- @tg: verifies:: [[openspec:query-codec#Match atoms#Full element pattern is exact]] {level: unit}
#guard matchTypes ⟨some (.var 1), some (.var 2), some (.const owns), some (.var 3), some (.var 4), false, some .link⟩ ==
  [Q.id_, Q.home_, Q.type_, Q.subject, Q.object, Q.shape]

-- @tg: verifies:: [[openspec:query-codec#Match atoms#Wildcard slot]] {level: unit}
#guard matchTypes ⟨some (.var 1), none, some (.const owns), none, none, false, some .link⟩ ==
  [Q.id_, Q.type_, Q.shape]

/-! ## Call atoms and argument positions -/

-- @tg: verifies:: [[openspec:query-codec#Call atoms and argument positions#Argument order is identity]] {level: unit}
#guard
  let a : Goal := .call (P "reach" 2) [v 0, v 1]
  let b : Goal := .call (P "reach" 2) [v 1, v 0]
  let q : Program := ⟨[.mk (P "p" 2) [v 0, v 1] [a], .mk (P "p" 2) [v 0, v 1] [b]]⟩
  let g := els lib q [pred "p" 2, pred "reach" 2]
  let argIds (x : Id) : List Id := ((linksOn g x).filter (·.type == Q.arg)).map (·.id)
  let as := argIds (goalId blake3 lib a)
  let bs := argIds (goalId blake3 lib b)
  goalId blake3 lib a != goalId blake3 lib b && as.length == 2 && as.all (fun i => !bs.contains i)

-- @tg: verifies:: [[openspec:query-codec#Call atoms and argument positions#Comparison is a builtin Call]] {level: unit}
#guard
  let cmp : Goal := .call 32904 [v 0, .val (strV "")]
  let q : Program := ⟨[.mk (P "p" 1) [v 0] [cmp]]⟩
  let g := els lib q [pred "p" 1]
  let c := goalId blake3 lib cmp
  let posOfLink (l : Element) := (linksOn g l.id).map (·.link.map (·.2))
  (linksOn g c).any (·.link == some (c, .ref 32904)) &&
  (linksOn g c).any (fun l => l.link == some (c, .ref (varId blake3 lib 0)) && posOfLink l == [some (.val (.int 1))]) &&
  (linksOn g c).any (fun l => l.link == some (c, .val (strV "")) && posOfLink l == [some (.val (.int 2))])

/-! ## Terms are nodes -/

-- @tg: verifies:: [[openspec:query-codec#Terms are nodes#A constant is shared within a home]] {level: unit}
#guard
  let other : Program := ⟨[.mk (P "t" 1) [v 0] [.call 32898 [.const 32900, v 0, .const owns]]]⟩
  let g := (els lib ownersSpec [pred "owners" 1] ++ els lib other [pred "t" 1]).eraseDups
  (g.filter fun e => e.type == Q.Const && (linksOn g e.id).any (·.link == some (e.id, .ref owns))).length == 1

-- @tg: verifies:: [[openspec:query-codec#Terms are nodes#A query over queries]] {level: unit}
#guard
  let g := els lib metaQ [pred "p" 1, pred "q" 2]
  (g.any (·.id == varId blake3 lib 0)) &&
  (dec metaQ [pred "p" 1, pred "q" 2]).toOption == some metaQ

-- @tg: verifies:: [[openspec:query-codec#Terms are nodes#List terms]] {level: unit}
#guard
  let g := els lib listQ [pred "len" 2]
  let inner := termObj blake3 lib (.app 32916 [v 1, .const 32915])
  let outer := termObj blake3 lib (.app 32916 [v 0, .app 32916 [v 1, .const 32915]])
  match outer, inner with
  | .ref o, .ref i =>
    (linksOn g o).any (·.link == some (o, .ref 32916)) &&
    (linksOn g o).any (·.link == some (o, .ref i)) &&
    (linksOn g i).any (·.link == some (i, .ref (constId blake3 lib 32915)))
  | _, _ => false

/-! ## Predicates, content ids and roots -/

-- @tg: verifies:: [[openspec:query-codec#Predicates and function symbols#One predicate per name and arity]] {level: unit}
#guard
  let a : Goal := .call (P "reach" 2) [v 0, v 1]
  let b : Goal := .call (P "reach" 1) [v 0]
  let g := els lib ⟨[.mk (P "p" 2) [v 0, v 1] [a, a], .mk (P "p" 2) [v 0, v 1] [b]]⟩
    [pred "p" 2, pred "reach" 2, pred "reach" 1]
  P "reach" 2 != P "reach" 1 && (g.filter (·.type == Q.Pred)).length == 3 &&
  (linksOn g (goalId blake3 lib a)).any (·.link == some (goalId blake3 lib a, .ref (P "reach" 2))) &&
  (linksOn g (goalId blake3 lib b)).any (·.link == some (goalId blake3 lib b, .ref (P "reach" 1)))

-- @tg: verifies:: [[openspec:query-codec#Query content ids#Same program in two libraries]] {level: unit}
#guard rootId blake3 lib reach1 != rootId blake3 70110 reach1

-- @tg: verifies:: [[openspec:query-codec#Root ids are injective#Different programs, different roots]] {level: unit}
#guard rootId blake3 lib ⟨[.mk (P "p" 1) [v 0] [.call (P "a" 1) [v 0]]]⟩ !=
  rootId blake3 lib ⟨[.mk (P "p" 1) [v 0] [.call (P "b" 1) [v 0]]]⟩

/-! ## Alpha-normal form -/

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form#Binders are numbered where they stand]] {level: unit}
#guard piQ.isNormal &&
  (linksOn (els lib piQ [pred "p" 1, pred "q" 2]) (goalId blake3 lib (.pi 1 [.call (P "q" 2) [v 0, v 1]]))).any
    (·.link.map (·.2) == some (.ref (varId blake3 lib 1)))

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form#Non-canonical numbering is rejected]] {level: unit}
#guard
  let c : Clause := .mk (P "p" 1) [v 1] []
  errOf (dec ⟨[c]⟩ [pred "p" 1]) == some (.nonCanonical, .id (clauseId blake3 lib c))

/-! ## Decode rejects malformed graphs -/

-- @tg: verifies:: [[openspec:query-codec#Decode rejects malformed graphs#Missing node]] {level: unit}
#guard
  let ls := [pred "owners" 1]
  let x := varId blake3 lib 1
  errOf (decode blake3 lib (rootId blake3 lib ownersSpec) ((els lib ownersSpec ls).filter (·.id != x))) ==
    some (.missingNode, .id x)

/-- A Call of `p/2` whose arguments are at positions 1 and 3. -/
def gapCall : List Element × Id × Id :=
  let H := blake3
  let cEs := [refE Q.pred (P "q" 2), ⟨Q.arg, .ref (varId H lib 0), [posE 1]⟩, ⟨Q.arg, .ref (varId H lib 0), [posE 3]⟩]
  let c := contentId H lib Q.Call cEs
  let clEs := [refE Q.head (goalId H lib (.call (P "p" 1) [v 0])), refAt Q.body c 1]
  let cl := contentId H lib Q.Clause clEs
  let rootEs := [refAt Q.clause cl 1]
  let es := nodeEls H lib Q.Program rootEs ++ nodeEls H lib Q.Clause clEs ++ callEls H lib (P "p" 1) [v 0] ++
    nodeEls H lib Q.Call cEs ++ [pred "p" 1, pred "q" 2].flatMap (localEls H lib)
  (es.map toElement, contentId H lib Q.Program rootEs, c)

-- @tg: verifies:: [[openspec:query-codec#Decode rejects malformed graphs#Gap in positions]] {level: unit}
#guard errOf (decode blake3 lib gapCall.2.1 gapCall.1) == some (.malformedNode, .id gapCall.2.2)

-- @tg: verifies:: [[openspec:query-codec#Decode rejects malformed graphs#Node with a wrong id]] {level: unit}
#guard
  -- the q:Var with index 0 moved to id 70950, and every reference rewritten
  let ls := [pred "p" 1]
  let q : Program := ⟨[.mk (P "p" 1) [v 0] []]⟩
  let x := varId blake3 lib 0
  let mv (y : Id) : Id := if y == x then 70950 else y
  let g := (els lib q ls).map fun e =>
    { e with id := mv e.id, link := e.link.map fun (s, o) => (mv s, match o with | .ref y => .ref (mv y) | o => o) }
  -- the head Call now names 70950, so the clause and root ids change too; decode from the stored root
  let root := (g.find? (·.type == Q.Program)).map (·.id) |>.getD 0
  errOf (decode blake3 lib root g) == some (.malformedNode, .id 70950) ||
  -- or the first node whose key hash no longer matches, if it is read first
  (errOf (decode blake3 lib root g)).map (·.1) == some .malformedNode

-- @tg: verifies:: [[openspec:query-codec#Decode rejects malformed graphs#Node of another home]] {level: unit}
#guard
  let l2 : Id := 70110
  let other : Program := ⟨[.mk (localId blake3 l2 (.pred "t" 1)) [v 0] [.call 32898 [.const 32900, v 0, .const owns]]]⟩
  let fromL2 := els l2 other [.pred "t" 1]
  -- an L1 clause whose Call names the q:Const for owns of L2
  let H := blake3
  let k2 := constId H l2 owns
  let cEs := [refE Q.pred 32898, ⟨Q.arg, .ref (constId H lib 32900), [posE 1]⟩,
    ⟨Q.arg, .ref (varId H lib 0), [posE 2]⟩, ⟨Q.arg, .ref k2, [posE 3]⟩]
  let c := contentId H lib Q.Call cEs
  let clEs := [refE Q.head (goalId H lib (.call (P "p" 1) [v 0])), refAt Q.body c 1]
  let cl := contentId H lib Q.Clause clEs
  let rootEs := [refAt Q.clause cl 1]
  let es := nodeEls H lib Q.Program rootEs ++ nodeEls H lib Q.Clause clEs ++ callEls H lib (P "p" 1) [v 0] ++
    nodeEls H lib Q.Call cEs ++ constEls H lib 32900 ++ localEls H lib (pred "p" 1)
  errOf (decode H lib (contentId H lib Q.Program rootEs) (es.map toElement ++ fromL2)) == some (.malformedNode, .id k2)

-- @tg: verifies:: [[openspec:query-codec#Decode rejects malformed graphs#Both type slots are rejected]] {level: unit}
#guard
  let H := blake3
  let mEs := [⟨Q.type_, .ref (constId H lib owns), []⟩, ⟨Q.isa, .ref (constId H lib owns), []⟩]
  let m := contentId H lib Q.Match mEs
  let clEs := [refE Q.head (goalId H lib (.call (P "p" 1) [v 0])), refAt Q.body m 1]
  let cl := contentId H lib Q.Clause clEs
  let rootEs := [refAt Q.clause cl 1]
  let es := nodeEls H lib Q.Program rootEs ++ nodeEls H lib Q.Clause clEs ++ callEls H lib (P "p" 1) [v 0] ++
    nodeEls H lib Q.Match mEs ++ constEls H lib owns ++ localEls H lib (pred "p" 1)
  errOf (decode H lib (contentId H lib Q.Program rootEs) (es.map toElement)) == some (.malformedNode, .id m)

-- not a program: a clause id as root, or the root in the wrong home
#guard errOf (decode blake3 lib (clauseId blake3 lib (fact.clauses.headD default)) (els lib fact [pred "p" 1])) ==
  some (.notAProgram, .id (clauseId blake3 lib (fact.clauses.headD default)))
#guard errOf (decode blake3 70110 (rootId blake3 lib fact) (els lib fact [pred "p" 1])) ==
  some (.notAProgram, .id (rootId blake3 lib fact))
-- a head that is not a local predicate of the home (a builtin) is malformed
#guard
  let c : Clause := .mk 32898 [v 0, v 1, v 2] []
  errOf (dec ⟨[c]⟩ []) == some (.malformedNode, .id (clauseId blake3 lib c))

/-! ## Decoding one clause and clauses of a predicate -/

-- @tg: verifies:: [[openspec:query-codec#Decoding one clause#Decoding a hypothetical clause as a rule]] {level: unit}
#guard
  let x := clauseNodeId blake3 lib Q.HypClause assumed
  errOf (decodeClause blake3 lib x (els lib hypQ [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1])) ==
    some (.notAClause, .id x)

-- @tg: verifies:: [[openspec:query-codec#Clauses of a predicate#Hypothetical clause is not a rule]] {level: unit}
#guard (clausesOf blake3 lib (P "q" 1) (els lib hypQ [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1])).toOption ==
  some []

-- @tg: verifies:: [[openspec:query-codec#Clauses of a predicate#Clauses of two programs]] {level: unit}
#guard
  let g := els lib reach1 [pred "reach" 2, pred "edge" 2] ++ els lib reach2 [pred "reach" 2, pred "edge" 2]
  let cs := reach1.clauses ++ reach2.clauses
  (clausesOf blake3 lib (P "reach" 2) g).toOption ==
    some (cs.mergeSort fun a b => (clauseId blake3 lib a).raw ≤ (clauseId blake3 lib b).raw) &&
  (clausesOf blake3 lib (P "edge" 2) g).toOption == some []

/-- A stored `q:Clause` atom with every node and key Link of `c` in `h`, except
that its `q:body` positions start at 2, so they are not `1..n`: the head reads,
and decoding fails with `malformed-node` at the clause node (`shiftedClauseId`). -/
def shiftedClauseEls (h : Id) (c : Clause) : List NewElement :=
  match c with
  | .mk p args body =>
    nodeEls blake3 h Q.Clause (refE Q.head (contentId blake3 h Q.Call (refE Q.pred p :: argEntries blake3 h 1 args)) ::
      bodyEntries blake3 h 2 body) ++ callEls blake3 h p args ++ goalElsL blake3 h body

def shiftedClauseId (h : Id) (c : Clause) : Id :=
  match c with
  | .mk p args body =>
    contentId blake3 h Q.Clause (refE Q.head (contentId blake3 h Q.Call (refE Q.pred p :: argEntries blake3 h 1 args)) ::
      bodyEntries blake3 h 2 body)

-- @tg: verifies:: [[openspec:query-codec#Clause heads of a home#Head of a clause the encoder refuses]] {level: unit}
#guard
  let ofC : Clause := .mk 32898 [v 0, v 1, v 2] []
  let g := els lib fact [pred "p" 1] ++ els lib ⟨[ofC]⟩ []
  let x := clauseId blake3 lib (fact.clauses.headD default)
  let y := clauseId blake3 lib ofC
  clauseHeads blake3 lib g == (if x.raw ≤ y.raw then [(x, P "p" 1), (y, 32898)] else [(y, 32898), (x, P "p" 1)]) &&
  -- the head is read without decoding: the of-headed clause does not decode
  errOf (decodeClause blake3 lib y g) == some (.malformedNode, .id y)

-- a clause whose body positions are not 1..n: its head reads, its decode fails
#guard
  let c : Clause := .mk (P "p" 1) [v 0] [.call (P "q" 1) [v 0]]
  let g := (shiftedClauseEls lib c).map toElement
  let x := shiftedClauseId lib c
  clauseHeads blake3 lib g == [(x, P "p" 1)] && errOf (decodeClause blake3 lib x g) == some (.malformedNode, .id x)

/-! ## Encoded programs commit (the Call/arg/pos case of `ScenarioTests`, on the shipped vocabulary) -/

open Sc in
#guard
  let setup : Delta := [atom lib.raw 1 Q.Library.raw, atom owns.raw 1 P.Type_.raw, atom ownerT.raw 1 P.LinkType.raw]
  (outcomes [(setup, 100), (asserts (encode blake3 lib ownersSpec [pred "owners" 1]), 200),
        (asserts (encode blake3 lib reach2 [pred "reach" 2, pred "edge" 2]), 300)]).all isOk

/-! ## Retracting a stored query -/

open Sc in
def libSetup : Delta := [atom lib.raw 1 Q.Library.raw, atom owns.raw 1 P.Type_.raw, atom ownerT.raw 1 P.LinkType.raw]

/-- Commit `steps`, then the Delta of `retractProgram` for `root` computed on
the live Elements of `lib`: the graphs before and after, and whether the
retraction committed. -/
def retractAfter (steps : List (Delta × Timestamp)) (root : Id) : Graph × Graph × Bool :=
  let g := (Sc.run steps).1
  match retractProgram blake3 lib root (homed g lib) with
  | .ok d => match commit blake3 g d 1000 with
    | .ok (g', _) => (g, g', true)
    | .error _ => (g, g, false)
  | .error _ => (g, g, false)

-- @tg: verifies:: [[openspec:query-codec#Retracting a stored query#Retract a program, then its target]] {level: unit}
#guard
  let (_, g', ok) := retractAfter [(libSetup, 100), (asserts (encode blake3 lib ownersSpec [pred "owners" 1]), 200)]
    (rootId blake3 lib ownersSpec)
  ok && (match commit blake3 g' [.retract owns] 2000 with | .ok _ => true | .error _ => false) &&
  -- nothing of the program is left live in the library
  (homed g' lib).all fun e => e.id == lib
-- while the program is live, its target is pinned
#guard
  let g := (Sc.run [(libSetup, 100), (asserts (encode blake3 lib ownersSpec [pred "owners" 1]), 200)]).1
  match commit blake3 g [.retract owns] 2000 with
  | .error vs => vs.any (·.rule.name == "key-stable")
  | .ok _ => false

-- @tg: verifies:: [[openspec:query-codec#Retracting a stored query#Shared nodes stay]] {level: unit}
#guard
  let shared : Clause := .mk (P "p" 1) [v 0] [.call (P "q" 1) [v 0]]
  let p1 : Program := ⟨[shared, .mk (P "p" 1) [v 0] [.call (P "r" 1) [v 0]]]⟩
  let p2 : Program := ⟨[shared]⟩
  let (g, g', ok) := retractAfter [(libSetup, 100),
      (asserts (encode blake3 lib p1 [pred "p" 1, pred "q" 1, pred "r" 1]), 200),
      (asserts (encode blake3 lib p2 [pred "p" 1, pred "q" 1]), 300)] (rootId blake3 lib p1)
  let live (x : Id) := (homed g' lib).any (·.id == x)
  ok && (decode blake3 lib (rootId blake3 lib p2) (homed g' lib)).toOption == some p2 &&
  (decode blake3 lib (rootId blake3 lib p2) (homed g lib)).toOption == some p2 &&
  live (clauseId blake3 lib shared) && live (goalId blake3 lib (.call (P "q" 1) [v 0])) &&
  live (varId blake3 lib 0) && !live (rootId blake3 lib p1) &&
  !live (clauseId blake3 lib (.mk (P "p" 1) [v 0] [.call (P "r" 1) [v 0]])) &&
  !live (localId blake3 lib (pred "r" 1))
-- a root that is not a live program of the home
#guard (retractProgram blake3 lib owns (homed (Sc.run [(libSetup, 100)]).1 lib)).toOption.isNone

/-! ## Why the laws assume what they assume

A hash `Hw` that is blake3 except that the identity bytes of the `q:Var`
nodes 0 and 1 collide. -/

def varBytes (i : Nat) : Bytes := elIdentityBytes lib Q.Var (canonEntries [⟨Q.index, .val (.int i), []⟩])
def Hw (b : Bytes) : Bytes := if b == varBytes 0 || b == varBytes 1 then [7] else blake3 b
def qw : Program := ⟨[.mk (localId Hw lib (pred "p" 2)) [v 0, v 1] []]⟩
def ew : List Element := (encode Hw lib qw [pred "p" 2]).map toElement

-- `CollisionFree` is about key content: the two Var nodes give one atom, so the
-- Elements of the encoding have distinct ids, yet the program is `Good` and
-- does not decode, and its encoding is not key-hash correct.
#guard qw.isNormal && isEncodable Hw lib [pred "p" 2] qw && isLocalsOk Hw lib [pred "p" 2] qw
#guard ((encode Hw lib qw [pred "p" 2]).map (·.id)).Nodup
#guard !decide (CollisionFree Hw lib qw [pred "p" 2])
#guard (decode Hw lib (rootId Hw lib qw) ew).toOption.isNone
#guard !((encode Hw lib qw [pred "p" 2]).all fun e => Rules.keyHashOk Hw (base ++ ew) (toElement e))

-- `CollisionFreeIn`: a hash that collides the `q:Var` 0 node with the `q:Const`
-- of `owns`. A program with `X0` is committed; a fact naming `owns` is
-- `CollisionFree` on its own, but its Const atom meets the Var atom in the graph.
def Hc (b : Bytes) : Bytes :=
  if b == varBytes 0 || b == elIdentityBytes lib Q.Const (canonEntries [refE Q.target owns]) then [7] else blake3 b
def qa : Program := ⟨[.mk (localId Hc lib (pred "a" 1)) [v 0] []]⟩
def qb : Program := ⟨[.mk (localId Hc lib (pred "b" 1)) [.const owns] []]⟩
#guard decide (CollisionFree Hc lib qa [pred "a" 1]) && decide (CollisionFree Hc lib qb [pred "b" 1])
#guard
  let (g, os) := Sc.replay Hc [(libSetup, 100), (asserts (encode Hc lib qa [pred "a" 1]), 200)]
  os.all Sc.isOk && match commit Hc g (asserts (encode Hc lib qb [pred "b" 1])) 300 with
    | .ok _ => false
    | .error _ => true

-- `RootUnreferenced`: another program of the home holds a `q:Const` whose target
-- is the root; the root is retracted, the Const's key Link with it: `key-stable`.
def pr1 : Program := ⟨[.mk (P "p" 1) [v 0] [.call (P "q" 1) [v 0]]]⟩
def pr2 : Program := ⟨[.mk (P "r" 1) [.const (rootId blake3 lib pr1)] []]⟩
def gr : Graph := (Sc.run [(libSetup, 100), (asserts (encode blake3 lib pr1 [pred "p" 1, pred "q" 1]), 200),
  (asserts (encode blake3 lib pr2 [pred "r" 1]), 300)]).1
#guard WF.check blake3 gr
#guard gr.all fun e => !(e.live && e.home != lib) || (homed gr lib).all fun x =>
  e.home != x.id && e.type != x.id && e.subject? != some x.id && e.object? != some (.ref x.id)
#guard !(gr.all fun e => !(e.live && e.home == lib && e.object? == some (.ref (rootId blake3 lib pr1))))
#guard match retractProgram blake3 lib (rootId blake3 lib pr1) (homed gr lib) with
  | .ok d => match commit blake3 gr d 1000 with
    | .ok _ => false
    | .error vs => vs.all fun v => v.rule == .kernel .keyStable
  | .error _ => false

end Metastrudel.Query.CodecTests
