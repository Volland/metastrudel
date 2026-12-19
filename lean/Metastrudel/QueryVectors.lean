import Metastrudel.EvalTests
import Metastrudel.Vectors

/-!
# Query engine vectors (format 2)

Task 4.2 of add-query-engine: one named format 2 vector per scenario of
`specs/query` and of the new `store` requirements that a `queries`,
`planChecks` or `history` entry decides. Each vector commits the schema of
`EvalTests` at 1 and the scenario's GIVEN at 2 (or more commits), and asks its
entries after the last commit; the expected reply is the reference's.

Scenarios about the decoded form (conversion), the planner's choices, the
executor's streaming, outcomes and budgets, and read bounds are decided by Rust
unit and integration tests, not by vectors.
-/
namespace Metastrudel.QueryVectors
open Metastrudel Metastrudel.Js Metastrudel.Vectors Metastrudel.Eval Metastrudel.Eval.Tests
open Metastrudel.Sc (atom link retract)

/-- A `queries` entry, as of the last commit unless `tx` is given. -/
def qe (name : String) (q : Query) (tx : Option Int := none) (valid : Option Int := none)
    (scope : Option Id := none) (args : Answer := []) : QueryQ :=
  { name := name, asOf := ⟨tx, valid⟩, scope := scope, args := args, query := q }

/-- A `planChecks` entry, as of the last commit. -/
def pe (name : String) (q : Query) (p : Plan) : PlanQ := { name := name, asOf := ⟨none, none⟩, query := q, plan := p }

/-- No entries. -/
def noQ : CommitQ := {}

/-- A vector over `steps` with `e` asked after the last commit. -/
def onSteps (cap req scen : String) (cs : List (Delta × Timestamp)) (e : CommitQ) : Named :=
  let r : Request := { format := 2, commits := cs, queries := (List.replicate (cs.length - 1) noQ) ++ [e] }
  ⟨cap, req, scen, r⟩

/-- A query vector over the schema and the GIVEN delta `d`. -/
def qv (req scen : String) (d : Delta) (qs : List QueryQ) (ps : List PlanQ := []) : Named :=
  onSteps "query" req scen [(schema, 1), (d, 2)] { queries := qs, planChecks := ps }

/-! ## GIVEN graphs -/

def ownsD : Delta :=
  [atom alice 1 person, atom bob 1 person, atom laptop 1 person, atom phone 1 person,
   atom e1 1 owns, link 70042 1 owner e1 (r alice), link 70043 1 item e1 (r laptop),
   atom e2 1 owns, link 70044 1 owner e2 (r bob), link 70045 1 item e2 (r phone)]
def subD : Delta := [atom alice 1 person, atom bob 1 employee]
def teamsD : Delta :=
  [atom alice team42 person, atom bob team7 person, atom carol team7 person, link 70048 team42 11 team42 (r carol)]
def mgrD : Delta := [atom alice team42 person, atom bob team42 person, link 70053 team7 manager alice (r bob)]
def depD : Delta :=
  [atom alice team7 person, atom dep 1 dependsOn, link 70050 1 fromT dep (r team42), link 70051 1 toT dep (r team7)]

def personX : Goal := el x .any (t person) .any .any

/-! ## Plans -/

def ownerM : Match := { shape := some .link, type := t owner, subject := z, object := x, withSubtypes := true }
def itemM : Match := { shape := some .link, type := t item, subject := z, object := y, withSubtypes := true }
def joinQ : Query := ⟨[0, 1], [.match_ ownerM, .match_ itemM]⟩
def ownerFirst : Plan := ⟨[0, 1], [.match_ 0 ownerM (.scan [.type]), .match_ 1 itemM (.scan [.type, .subject])]⟩
def itemFirst : Plan := ⟨[0, 1], [.match_ 1 itemM (.scan [.type]), .match_ 0 ownerM (.scan [.type, .subject])]⟩

#guard planOk joinQ.annotate ownerFirst && planOk joinQ.annotate itemFirst

def scopedQ : Query := ⟨[1, 0], [.scoped y [personX], lk toT z y]⟩

/-! ## Query vectors -/

def queryVectors : List Named := [
  qv "Answers are sets" "Two witnesses give one Answer"
    [atom alice 1 person, link 70040 1 nameT alice (str "Alice"), link 70041 1 nameT alice (str "Ally")]
    [qe "named" ⟨[0], [lk nameT x y]⟩],
  qv "Match semantics" "Shared variable joins two Matches" ownsD [qe "owns" ⟨[0, 1], [lk owner z x, lk item z y]⟩],
  qv "Match semantics" "Subtype closure in the type slot" subD
    [qe "closure" ⟨[0], [isa x person]⟩, qe "exact" ⟨[0], [personX]⟩],
  qv "Match field equality" "Value slot does not match another Primitive"
    [atom alice 1 person, link 70046 1 age alice (.val (.int 1))]
    [qe "decimal" ⟨[0], [el x .any (t age) .any (.term (.val (Value.mkDec 10 1)))]⟩],
  qv "Match field equality" "Variable in an id slot never takes a Value"
    [atom alice 1 person, link 70047 1 nameT alice (str "Alice")]
    [qe "value-id" ⟨[0], [lk nameT x y, el y .any .any .any .any]⟩],
  qv "Match field equality" "Atom has no subject" [atom alice 1 person]
    [qe "subject" ⟨[0], [el (t alice) .any .any x .any]⟩],
  qv "Subtype closure in a Match" "Closure ignores the Match's scope" [atom bob team42 employee]
    [qe "scoped-closure" ⟨[0], [.scoped (t team42) [isa x person]]⟩],
  qv "Subtype closure in a Match" "Closure on an open type slot is refused" subD
    [qe "open-closure" ⟨[0], [.match_ { id := x, withSubtypes := true }]⟩],
  qv "Scope of a goal" "Inner scope replaces the outer one" [atom alice team42 person]
    [qe "inner" ⟨[], [.scoped (t team42) [.scoped (t team7) [el (t alice) .any .any .any .any]]]⟩],
  qv "Members in a scope" "Scoped query sees only members" teamsD
    [qe "members" ⟨[0], [.scoped (t team42) [personX]]⟩],
  qv "Members in a scope" "Link member on an outside subject"
    [atom dave team7 person, link 70049 team42 nameT dave (str "Dave")]
    [qe "link-member" ⟨[0, 1], [.scoped (t team42) [lk nameT x y]]⟩],
  qv "Scope terms" "Scope from a variable" depD [qe "from-variable" ⟨[1, 0], [lk toT z y, .scoped y [personX]]⟩],
  qv "Scope terms" "Value as a scope" [atom alice 1 person, link 70052 1 nameT alice (str "team42")]
    [qe "value-scope" ⟨[0], [lk nameT (t alice) y, .scoped y [el x .any .any .any .any]]⟩],
  qv "Scope terms" "Non-Context id as a scope" ownsD
    [qe "non-context" ⟨[1, 0], [lk owner z y, .scoped y [el x .any .any .any .any]]⟩],
  qv "Negation is scoped absence" "Absence within the scope" mgrD
    [qe "within" ⟨[0], [.scoped (t team42) [personX, .not [] [lk manager x y]]]⟩],
  qv "Negation is scoped absence" "Absence in All" mgrD [qe "all" ⟨[0], [personX, .not [] [lk manager x y]]⟩],
  qv "Comparisons" "Different Primitives are not ordered" [atom alice 1 person, link 70046 1 age alice (.val (.int 1))]
    [qe "lt" ⟨[0], [lk age x y, .cmp .lt y (.term (.val (Value.mkDec 20 1)))]⟩,
     qe "gt" ⟨[0], [lk age x y, .cmp .lt (.term (.val (Value.mkDec 20 1))) y]⟩],
  qv "Comparisons" "Disequality filters empty names"
    [atom alice 1 person, atom bob 1 person, link 70054 1 nameT alice (str "Alice"), link 70055 1 nameT bob (str "")]
    [qe "non-empty" ⟨[0, 1], [lk nameT x y, .cmp .ne y (.term (str ""))]⟩],
  qv "Equality binds" "Equality binds a variable" subD [qe "eq" ⟨[0], [.cmp .eq x (t alice), personX]⟩],
  qv "Equality binds" "Equal decimals in different spellings"
    [atom alice 1 person, link 70046 1 age alice (.val (Value.mkDec 10 1))]
    [qe "spellings" ⟨[0], [lk age x y, .cmp .eq y (.term (.val (Value.mkDec 100 2)))]⟩],
  qv "Bound variables" "Equality binds in any order" mgrD
    [qe "any-order" ⟨[2], [personX, .not [] [lk manager x y], .cmp .eq z x]⟩],
  qv "Safe queries" "Answer variable only under negation" mgrD
    [qe "unsafe" ⟨[1], [personX, .not [] [lk manager x y]]⟩],
  qv "Safe queries" "Comparison on an unbound variable" mgrD
    [qe "unsafe" ⟨[0], [personX, .cmp .ne y (.term (str ""))]⟩],
  qv "Safe queries" "Scope variable bound only inside its own scope" mgrD
    [qe "unsafe" ⟨[0], [.scoped x [el x .any (t 10) .any .any]]⟩],
  qv "Safe queries" "Scope variable bound only inside a nested scope" mgrD
    [qe "unsafe" ⟨[0], [.scoped (t team42) [.scoped x [el .any x (t person) .any .any]]]⟩],
  qv "Safe queries" "Scope variables bound in each other's scopes" mgrD
    [qe "unsafe" ⟨[0, 1], [.scoped x [el .any .any (t person) y .any], .scoped y [el x .any .any .any .any]]⟩],
  qv "Safe queries have plans" "Negation before its binder is safe" mgrD
    [qe "negation-first" ⟨[0], [.not [] [lk manager x y], personX]⟩,
     qe "negation-last" ⟨[0], [personX, .not [] [lk manager x y]]⟩],
  qv "Safe queries have plans" "Safe query with a scoped Match has a plan" depD []
    [pe "canonical" scopedQ (canonicalPlan scopedQ.annotate)],
  qv "Calls need a reasoner" "Derived typing is refused" subD
    [qe "of" ⟨[0], [personX, .call Builtin.of [.any, x, t person] .all]⟩],
  onSteps "query" "Query time" "Query as of a past transaction time"
    [(schema, 1), ([atom alice 1 person], 2), ([retract alice], 5)]
    { queries := [qe "at-3" ⟨[0], [personX]⟩ (tx := some 3), qe "at-5" ⟨[0], [personX]⟩ (tx := some 5)] },
  qv "Query time" "Bitemporal query filters on valid time"
    [atom alice 1 person, link 70056 1 nameT alice (str "Alice") (some ⟨10, none⟩)]
    [qe "february" ⟨[0], [lk nameT (t alice) x]⟩ (tx := some 2) (valid := some 5),
     qe "march" ⟨[0], [lk nameT (t alice) x]⟩ (tx := some 2) (valid := some 15)],
  ⟨"query", "Answers as of the past are stable", "Later retract leaves a past run unchanged",
    { format := 2, commits := [(schema, 1), ([atom alice 1 person], 2), ([retract alice], 5)],
      queries := [noQ, { queries := [qe "before" ⟨[0], [personX]⟩ (tx := some 2)] },
                      { queries := [qe "after" ⟨[0], [personX]⟩ (tx := some 2)] }] }⟩,
  qv "Query arguments" "Owner given as an argument" ownsD
    [qe "argument" ⟨[0, 1], [lk owner z x, lk item z y]⟩ (args := [(0, r alice)])],
  qv "Unknown arguments are refused" "Argument for an unknown variable" ownsD
    [qe "unknown" ⟨[0, 1], [lk owner z x, lk item z y]⟩ (args := [(2, r e1)])],
  qv "Unknown arguments are refused" "Value argument in an id slot" ownsD
    [qe "value-id" ⟨[2, 0], [lk owner z x]⟩ (args := [(2, str "e1")])],
  qv "Lean query semantics" "Reference answers a negation written first" mgrD
    [qe "negation-first" ⟨[0], [.not [] [lk manager x y], personX]⟩],
  qv "Valid plans" "Negation placed too early" mgrD []
    [pe "too-early" negQ ⟨[0], [negStep, personStep]⟩, pe "after-binder" negQ ⟨[0], [personStep, negStep]⟩],
  qv "Plans preserve answers" "Two join orders, one answer set" ownsD []
    [pe "owner-first" joinQ ownerFirst, pe "item-first" joinQ itemFirst]]

/-! ## Store vectors (history scans) -/

section Hist
open Metastrudel.History

def atomsP : ScanPattern := { shape := some .atom }

def he (name : String) (lo hi : Int) (p : ScanPattern := atomsP) (limit : Nat := 10000)
    (after : Option Cursor := none) : HistoryQ :=
  { name := name, lo := lo, hi := hi, pattern := p, limit := limit, after := after }

def histSteps : List (Delta × Timestamp) :=
  [(schema, 1), ([atom alice 1 person], 2), ([atom bob 1 person], 3), ([retract alice], 4)]

def longSteps : List (Delta × Timestamp) :=
  [(schema, 1), ((ids 80000 80020).map (atom · 1 person), 2),
   ((ids 80100 80200).map (atom · 1 person) ++ (ids 80000 80010).map retract, 3)]

/-- The cursor of the `n`-th event (from 1) of the last commit of `longSteps`. -/
def longCursor (n : Nat) : Option Cursor :=
  ((history longG 3 4 atoms).drop (n - 1)).head?.map cursorOf

def sv (req scen : String) (cs : List (Delta × Timestamp)) (hs : List HistoryQ) : Named :=
  onSteps "store" req scen cs { history := hs }

def storeVectors : List Named := [
  sv "History scans" "Assert and retract in range" histSteps [he "atoms" 2 5],
  sv "History scans" "Valid-time correction in one commit"
    [(schema, 1), ([atom alice 1 person (some ⟨0, none⟩)], 2), ([retract alice, atom alice 1 person (some ⟨5, none⟩)], 3)]
    [he "correction" 3 4],
  sv "History scans are streamed" "Resuming a limited history scan" longSteps
    [he "unlimited" 3 4, he "page-1" 3 4 (limit := 50), he "page-2" 3 4 (limit := 50) (after := longCursor 50),
     he "page-3" 3 4 (limit := 50) (after := longCursor 100), he "page-4" 3 4 (limit := 50) (after := longCursor 110)],
  sv "History scan limits" "Range past the last commit" histSteps [he "last-plus-1" 2 5, he "last-plus-2" 2 6],
  sv "History scan limits" "Member-scoped history is refused" histSteps
    [he "member" 2 5 { memberOf := some ⟨team42⟩ }, he "closure" 2 5 { type := some (.withSubtypes ⟨person⟩) }],
  sv "Format 2 vectors" "History entry replay" histSteps [he "persons" 1 5 { type := some (.exact ⟨person⟩) }]]

end Hist

def all : List Named := queryVectors ++ storeVectors

end Metastrudel.QueryVectors
