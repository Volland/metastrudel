import Metastrudel.Plan
import Metastrudel.History
import Metastrudel.Scenarios

/-!
# Query engine scenarios

One `#guard` per scenario of the query requirements that `eval` decides, run
against `eval` over graphs built by kernel commits (`Sc.run`).
-/
namespace Metastrudel.Eval.Tests
open Metastrudel.Sc

/-! ## Vocabulary -/

def person := 70000
def alice := 70001
def bob := 70002
def nameT := 70003
def team42 := 70004
def team7 := 70005
def carol := 70006
def employee := 70007
def manager := 70008
def owns := 70009
def owner := 70011
def item := 70012
def dave := 70013
def age := 70014
def laptop := 70015
def phone := 70016
def dependsOn := 70017
def fromT := 70018
def toT := 70019
def e1 := 70020
def e2 := 70021
def dep := 70022

def r (n : Nat) : Term := .ref ⟨n⟩
def str (s : String) : Term := .val (.ofString s)
def t (n : Nat) : Slot := .term (r n)
def x : Slot := .var 0
def y : Slot := .var 1
def z : Slot := .var 2
def w : Slot := .var 3

/-- `el I H T S O` with an exact type. -/
def el (i h ty s o : Slot) (shape : Option Shape := none) : Goal :=
  .match_ { shape, id := i, home := h, type := ty, subject := s, object := o }
/-- `el X _ T _ _` with the closure flag. -/
def isa (i : Slot) (ty : Nat) : Goal := .match_ { id := i, type := t ty, withSubtypes := true }
/-- A link-type atom `l S O`: a Link Match of type `l` with the closure flag. -/
def lk (l : Nat) (s o : Slot) : Goal :=
  .match_ { shape := some .link, type := t l, subject := s, object := o, withSubtypes := true }

def now : AsOf := .tx 1000

/-- The schema: Person, Employee `sub_of` Person, the link types, two teams. -/
def schema : Delta :=
  [atom person 1 2, atom employee 1 2, link 70030 1 12 employee (r person),
   atom nameT 1 7, atom manager 1 3, atom owns 1 2, atom owner 1 3, atom item 1 3, atom age 1 7,
   atom dependsOn 1 2, atom fromT 1 3, atom toT 1 3,
   atom team42 1 10, atom team7 1 10]

def graphOf (d : Delta) : Graph := (Sc.run [(schema, 1), (d, 2)]).1

/-- Both commits of a test graph succeed, so an empty answer set is never an
empty graph's. -/
def commits (d : Delta) : Bool := (Sc.run [(schema, 1), (d, 2)]).2.all Sc.isOk

def answers (g : Graph) (q : Query) (s : Scope := .all) : List Answer :=
  eval g now s (Query.annotate q)

/-! ## Answers are sets, Match semantics -/

-- @tg: verifies:: [[openspec:query#Answers are sets#Two witnesses give one Answer]] {level: unit}
#guard answers (graphOf [atom alice 1 person, link 70040 1 nameT alice (str "Alice"), link 70041 1 nameT alice (str "Ally")])
  ⟨[0], [lk nameT x y]⟩ == [[(0, r alice)]]

def ownsG := graphOf
  [atom alice 1 person, atom bob 1 person, atom laptop 1 person, atom phone 1 person,
   atom e1 1 owns, link 70042 1 owner e1 (r alice), link 70043 1 item e1 (r laptop),
   atom e2 1 owns, link 70044 1 owner e2 (r bob), link 70045 1 item e2 (r phone)]

-- @tg: verifies:: [[openspec:query#Match semantics#Shared variable joins two Matches]] {level: unit}
#guard answers ownsG ⟨[0, 1], [lk owner z x, lk item z y]⟩ ==
  [[(0, r alice), (1, r laptop)], [(0, r bob), (1, r phone)]]

def subG := graphOf [atom alice 1 person, atom bob 1 employee]

-- @tg: verifies:: [[openspec:query#Match semantics#Subtype closure in the type slot]] {level: unit}
#guard answers subG ⟨[0], [isa x person]⟩ == [[(0, r alice)], [(0, r bob)]] &&
  answers subG ⟨[0], [el x .any (t person) .any .any]⟩ == [[(0, r alice)]]

/-! ## Match field equality -/

-- @tg: verifies:: [[openspec:query#Match field equality#Value slot does not match another Primitive]] {level: unit}
#guard answers (graphOf [atom alice 1 person, link 70046 1 age alice (.val (.int 1))])
  ⟨[0], [el x .any (t age) .any (.term (.val (Value.mkDec 10 1)))]⟩ == []

-- @tg: verifies:: [[openspec:query#Match field equality#Variable in an id slot never takes a Value]] {level: unit}
#guard answers (graphOf [atom alice 1 person, link 70047 1 nameT alice (str "Alice")])
  ⟨[0], [lk nameT x y, el y .any .any .any .any]⟩ == []

-- @tg: verifies:: [[openspec:query#Match field equality#Atom has no subject]] {level: unit}
#guard answers (graphOf [atom alice 1 person]) ⟨[0], [el (t alice) .any .any x .any]⟩ == []

/-! ## Scopes -/

-- @tg: verifies:: [[openspec:query#Subtype closure in a Match#Closure ignores the Match's scope]] {level: unit}
#guard answers (graphOf [atom bob team42 employee])
  ⟨[0], [.scoped (t team42) [isa x person]]⟩ == [[(0, r bob)]]

-- @tg: verifies:: [[openspec:query#Scope of a goal#Inner scope replaces the outer one]] {level: unit}
#guard answers (graphOf [atom alice team42 person])
  ⟨[], [.scoped (t team42) [.scoped (t team7) [el (t alice) .any .any .any .any]]]⟩ == []

def teamsG := graphOf
  [atom alice team42 person, atom bob team7 person, atom carol team7 person, link 70048 team42 11 team42 (r carol)]

-- @tg: verifies:: [[openspec:query#Members in a scope#Scoped query sees only members]] {level: unit}
#guard answers teamsG ⟨[0], [.scoped (t team42) [el x .any (t person) .any .any]]⟩ == [[(0, r alice)], [(0, r carol)]]

-- @tg: verifies:: [[openspec:query#Members in a scope#Link member on an outside subject]] {level: unit}
#guard answers (graphOf [atom dave team7 person, link 70049 team42 nameT dave (str "Dave")])
  ⟨[0, 1], [.scoped (t team42) [lk nameT x y]]⟩ == [[(0, r dave), (1, str "Dave")]]

-- @tg: verifies:: [[openspec:query#Scope terms#Scope from a variable]] {level: unit}
#guard answers (graphOf [atom alice team7 person, atom dep 1 dependsOn,
    link 70050 1 fromT dep (r team42), link 70051 1 toT dep (r team7)])
  ⟨[1, 0], [lk toT z y, .scoped y [el x .any (t person) .any .any]]⟩ == [[(0, r alice), (1, r team7)]]

-- @tg: verifies:: [[openspec:query#Scope terms#Value as a scope]] {level: unit}
#guard answers (graphOf [atom alice 1 person, link 70052 1 nameT alice (str "team42")])
  ⟨[0], [lk nameT (t alice) y, .scoped y [el x .any .any .any .any]]⟩ == []

-- @tg: verifies:: [[openspec:query#Scope terms#Non-Context id as a scope]] {level: unit}
#guard answers ownsG ⟨[1, 0], [lk owner z y, .scoped y [el x .any .any .any .any]]⟩ == []

/-! ## Negation -/

def mgrG := graphOf [atom alice team42 person, atom bob team42 person, link 70053 team7 manager alice (r bob)]

-- @tg: verifies:: [[openspec:query#Negation is scoped absence#Absence within the scope]] {level: unit}
#guard answers mgrG ⟨[0], [.scoped (t team42) [el x .any (t person) .any .any, .not [] [lk manager x y]]]⟩ ==
  [[(0, r alice)], [(0, r bob)]]

-- @tg: verifies:: [[openspec:query#Negation is scoped absence#Absence in All]] {level: unit}
#guard answers mgrG ⟨[0], [el x .any (t person) .any .any, .not [] [lk manager x y]]⟩ == [[(0, r bob)]]

/-! ## Comparisons and equality -/

-- @tg: verifies:: [[openspec:query#Comparisons#Different Primitives are not ordered]] {level: unit}
#guard !cmp .lt (.val (.int 1)) (.val (Value.mkDec 20 1)) && !cmp .lt (.val (Value.mkDec 20 1)) (.val (.int 1))

-- @tg: verifies:: [[openspec:query#Comparisons#Disequality filters empty names]] {level: unit}
#guard answers (graphOf [atom alice 1 person, atom bob 1 person,
    link 70054 1 nameT alice (str "Alice"), link 70055 1 nameT bob (str "")])
  ⟨[0, 1], [lk nameT x y, .cmp .ne y (.term (str ""))]⟩ == [[(0, r alice), (1, str "Alice")]]

-- @tg: verifies:: [[openspec:query#Equality binds#Equality binds a variable]] {level: unit}
#guard (Query.annotate ⟨[0], [.cmp .eq x (t alice), el x .any (t person) .any .any]⟩).safe &&
  answers subG ⟨[0], [.cmp .eq x (t alice), el x .any (t person) .any .any]⟩ == [[(0, r alice)]]

-- @tg: verifies:: [[openspec:query#Equality binds#Equal decimals in different spellings]] {level: unit}
#guard cmp .eq (.val (Value.mkDec 10 1)) (.val (Value.mkDec 100 2))

/-! ## Bound variables and safety -/

-- name X N, not (manager X Y, Y != N): X and N bound, Y bound only inside.
-- @tg: verifies:: [[openspec:query#Bound variables#Bound variables flow into a negation]] {level: unit}
#guard boundSet [] [lk nameT x y, .not [2] [lk manager x z, .cmp .ne z y]] == [0, 1] &&
  boundSet [0, 1] [lk manager x z, .cmp .ne z y] == [0, 1, 0, 2]

-- @tg: verifies:: [[openspec:query#Bound variables#Equality binds in any order]] {level: unit}
#guard (boundSet [] [el x .any (t person) .any .any, .not [1] [lk manager x y], .cmp .eq z x]).contains 2

-- @tg: verifies:: [[openspec:query#Safe queries#Answer variable only under negation]] {level: unit}
#guard !(Query.annotate ⟨[1], [el x .any (t person) .any .any, .not [] [lk manager x y]]⟩).safe &&
  Query.prepare [] ⟨[1], [el x .any (t person) .any .any, .not [] [lk manager x y]]⟩ == .error (.unsafeVariable 1)

-- @tg: verifies:: [[openspec:query#Safe queries#Comparison on an unbound variable]] {level: unit}
#guard !(Query.annotate ⟨[0], [el x .any (t person) .any .any, .cmp .ne y (.term (str ""))]⟩).safe &&
  Query.prepare [] ⟨[0], [el x .any (t person) .any .any, .cmp .ne y (.term (str ""))]⟩ == .error (.unsafeVariable 1)

-- @tg: verifies:: [[openspec:query#Safe queries#Scope variable bound only inside its own scope]] {level: unit}
#guard !(Query.annotate ⟨[0], [.scoped x [el x .any (t 10) .any .any]]⟩).safe &&
  Query.prepare [] ⟨[0], [.scoped x [el x .any (t 10) .any .any]]⟩ == .error (.unsafeVariable 0)

-- a scoped body sees only what the other goals bind (found by the query differential)
-- @tg: verifies:: [[openspec:query#Safe queries#Scope variable bound only inside a nested scope]] {level: unit}
#guard !(Query.annotate ⟨[0], [.scoped (t team42) [.scoped x [el .any x (t person) .any .any]]]⟩).safe &&
  Query.prepare [] ⟨[0], [.scoped (t team42) [.scoped x [el .any x (t person) .any .any]]]⟩ == .error (.unsafeVariable 0)

-- two scopes whose variables each other bind: no order runs either Match
-- @tg: verifies:: [[openspec:query#Safe queries#Scope variables bound in each other's scopes]] {level: unit}
#guard let q : Query := ⟨[0, 1], [.scoped x [el .any .any (t person) y .any], .scoped y [el x .any .any .any .any]]⟩
  !q.annotate.safe && Query.prepare [] q == .error (.unsafeVariable 0) && q.annotate.stuck == some 0

-- the Lean front door refuses a Call before it judges safety
-- @tg: verifies:: [[openspec:query#Calls need a reasoner#Derived typing is refused]] {level: unit}
#guard Query.prepare [] ⟨[0], [el x .any (t person) .any .any, .call Builtin.of [.any, x, t person] .all]⟩ ==
  .error (.callNeedsReasoner Builtin.of)

-- @tg: verifies:: [[openspec:query#Safe queries have plans#Negation before its binder is safe]] {level: unit}
#guard let q := Query.annotate ⟨[0], [.not [] [lk manager x y], el x .any (t person) .any .any]⟩
  q.safe && planOk q (canonicalPlan q) &&
  answers mgrG q == answers mgrG ⟨[0], [el x .any (t person) .any .any, .not [] [lk manager x y]]⟩

-- @tg: verifies:: [[openspec:query#Safe queries have plans#Safe query with a scoped Match has a plan]] {level: unit}
#guard let q := Query.annotate ⟨[1, 0], [.scoped y [el x .any (t person) .any .any], lk toT z y]⟩
  let p := canonicalPlan q
  q.safe && planOk q p && p.steps.map Step.goalIx == [1, 0]

/-! ## Plans -/

-- The negation placed before its binder fails `planOk`; after it, it passes.
def personM : Match := { type := t person, id := x }
def mgrM : Match := { shape := some .link, type := t manager, subject := x, object := y, withSubtypes := true }
def negQ : Query := Query.annotate ⟨[0], [.match_ personM, .not [] [.match_ mgrM]]⟩
def negStep : Step := .not 1 [1] [.match_ 0 mgrM (.scan [.type, .subject])]
def personStep : Step := .match_ 0 personM (.scan [.type])

-- @tg: verifies:: [[openspec:query#Valid plans#Negation placed too early]] {level: unit}
#guard !planOk negQ ⟨[0], [negStep, personStep]⟩ && planOk negQ ⟨[0], [personStep, negStep]⟩

-- @tg: verifies:: [[openspec:query#Lean query semantics#Reference answers a negation written first]] {level: unit}
#guard answers mgrG ⟨[0], [.not [] [lk manager x y], el x .any (t person) .any .any]⟩ == [[(0, r bob)]]

/-! ## Time and arguments -/

def timeG : Graph := (Sc.run [(schema, 1), ([atom alice 1 person], 2), ([retract alice], 5)]).1

-- @tg: verifies:: [[openspec:query#Query time#Query as of a past transaction time]] {level: unit}
#guard eval timeG (.tx 3) .all ⟨[0], [el x .any (t person) .any .any]⟩ == [[(0, r alice)]] &&
  eval timeG (.tx 6) .all ⟨[0], [el x .any (t person) .any .any]⟩ == []

def validG : Graph := (Sc.run [(schema, 1), ([atom alice 1 person, link 70056 1 nameT alice (str "Alice") (some ⟨10, none⟩)], 2)]).1

-- valid from 10 ("March"), asked at valid time 5 ("February") and at 15
-- @tg: verifies:: [[openspec:query#Query time#Bitemporal query filters on valid time]] {level: unit}
#guard eval validG (.bitemporal 5 3) .all ⟨[0], [lk nameT (t alice) x]⟩ == [] &&
  eval validG (.bitemporal 15 3) .all ⟨[0], [lk nameT (t alice) x]⟩ == [[(0, str "Alice")]]

def argsOf (ρ : Answer) (q : Query) : Except EvalError (List Answer) := evalArgs ownsG now .all ρ (Query.annotate q)

-- @tg: verifies:: [[openspec:query#Query arguments#Owner given as an argument]] {level: unit}
#guard argsOf [(0, r alice)] ⟨[0, 1], [lk owner z x, lk item z y]⟩ == .ok [[(0, r alice), (1, r laptop)]]

-- @tg: verifies:: [[openspec:query#Unknown arguments are refused#Argument for an unknown variable]] {level: unit}
#guard argsOf [(2, r e1)] ⟨[0, 1], [lk owner z x, lk item z y]⟩ == .error (.unknownArgument 2)

-- @tg: verifies:: [[openspec:query#Unknown arguments are refused#Value argument in an id slot]] {level: unit}
#guard argsOf [(2, str "e1")] ⟨[2, 0], [lk owner z x]⟩ == .ok []

/-! Every test graph commits. -/
#guard [ [atom alice 1 person, link 70040 1 nameT alice (str "Alice"), link 70041 1 nameT alice (str "Ally")],
  [atom alice 1 person, atom bob 1 employee],
  [atom alice 1 person, link 70046 1 age alice (.val (.int 1))],
  [atom alice 1 person, link 70047 1 nameT alice (str "Alice")],
  [atom alice 1 person], [atom bob team42 employee], [atom alice team42 person],
  [atom dave team7 person, link 70049 team42 nameT dave (str "Dave")],
  [atom alice team7 person, atom dep 1 dependsOn, link 70050 1 fromT dep (r team42), link 70051 1 toT dep (r team7)],
  [atom alice 1 person, link 70052 1 nameT alice (str "team42")],
  [atom alice team42 person, atom bob team42 person, link 70053 team7 manager alice (r bob)],
  [atom alice 1 person, atom bob 1 person, link 70054 1 nameT alice (str "Alice"), link 70055 1 nameT bob (str "")],
  [atom alice team42 person, atom bob team7 person, atom carol team7 person, link 70048 team42 11 team42 (r carol)],
  [atom alice 1 person, atom bob 1 person, atom laptop 1 person, atom phone 1 person,
   atom e1 1 owns, link 70042 1 owner e1 (r alice), link 70043 1 item e1 (r laptop),
   atom e2 1 owns, link 70044 1 owner e2 (r bob), link 70045 1 item e2 (r phone)]].all commits
#guard (Sc.run [(schema, 1), ([atom alice 1 person], 2), ([retract alice], 5)]).2.all Sc.isOk
#guard (Sc.run [(schema, 1), ([atom alice 1 person, link 70056 1 nameT alice (str "Alice") (some ⟨10, none⟩)], 2)]).2.all Sc.isOk

/-! ## History scans -/

section History
open Metastrudel.History

def atoms : HistoryPattern := { shape := some .atom }

/-- alice asserted at 2 and retracted at 4, bob asserted at 3. -/
def histG : Graph := (Sc.run [(schema, 1), ([atom alice 1 person], 2), ([atom bob 1 person], 3), ([retract alice], 4)]).1

def evs (l : List Event) : List (Timestamp × Nat × Nat) := l.map fun ev => (ev.time, ev.kind.rank, ev.e.id.raw)

-- @tg: verifies:: [[openspec:store#History scans#Assert and retract in range]] {level: unit}
#guard evs (history histG 2 5 atoms) == [(2, 1, alice), (3, 1, bob), (4, 0, alice)]

def corrG : Graph := (Sc.run [(schema, 1), ([atom alice 1 person (some ⟨0, none⟩)], 2),
  ([retract alice, atom alice 1 person (some ⟨5, none⟩)], 3)]).1

-- @tg: verifies:: [[openspec:store#History scans#Valid-time correction in one commit]] {level: unit}
#guard let h := history corrG 3 4 atoms
  evs h == [(3, 0, alice), (3, 1, alice)] && h.map (·.e.valid.start) == [0, 5]

/-- One page of at most `limit` events, from the start or after a cursor. -/
def page (g : Graph) (lo hi : Timestamp) (p : HistoryPattern) (limit : Nat) : Option Cursor → List Event
  | none => (history g lo hi p).take limit
  | some c => (historyAfter g c hi p).take limit

/-- Read pages, resuming from each page's last event, until one is empty. -/
def pages (g : Graph) (lo hi : Timestamp) (p : HistoryPattern) (limit : Nat) : Nat → Option Cursor → List (List Event)
  | 0, _ => []
  | f + 1, c =>
    let pg := page g lo hi p limit c
    match pg.getLast? with
    | none => []
    | some ev => pg :: pages g lo hi p limit f (some (cursorOf ev))

def ids (lo hi : Nat) : List Nat := (List.range (hi - lo)).map (· + lo)

/-- 20 atoms, then one commit of 100 asserts and 10 retracts: 110 events. -/
def longG : Graph := (Sc.run [(schema, 1), ((ids 80000 80020).map (atom · 1 person), 2),
  ((ids 80100 80200).map (atom · 1 person) ++ (ids 80000 80010).map retract, 3)]).1

-- @tg: verifies:: [[openspec:store#History scans are streamed#Resuming a limited history scan]] {level: unit}
#guard let ps := pages longG 3 4 atoms 50 10 none
  ps.map List.length == [50, 50, 10] && ps.flatten == history longG 3 4 atoms

#guard (Sc.run [(schema, 1), ([atom alice 1 person], 2), ([atom bob 1 person], 3), ([retract alice], 4)]).2.all Sc.isOk
#guard (Sc.run [(schema, 1), ([atom alice 1 person (some ⟨0, none⟩)], 2),
  ([retract alice, atom alice 1 person (some ⟨5, none⟩)], 3)]).2.all Sc.isOk
#guard (Sc.run [(schema, 1), ((ids 80000 80020).map (atom · 1 person), 2),
  ((ids 80100 80200).map (atom · 1 person) ++ (ids 80000 80010).map retract, 3)]).2.all Sc.isOk
end History

end Metastrudel.Eval.Tests
