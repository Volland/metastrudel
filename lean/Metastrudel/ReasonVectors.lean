import Metastrudel.Datalog.Solve

/-!
# Reasoning vectors (format 1, task 3.2 of `add-reasoning`)

One vector per scenario of `specs/reasoning` whose THEN the Datalog-side
reference decides: a solve's rule base, routes, strata, notes, error or
answer set ([[openspec:reasoning#Reasoning test vectors]]). Each vector
commits the schema at 100, the scenario's data at 200 and the rule set
(`q:` elements, encoded by the codec from source text in library L) at 300,
then asks its solves; the expected reply is the reference's. Clauses the
encoder refuses (a head that Calls `of` or another library's predicate, body
positions that are not `1..n`) are written as raw element commits. `metastrudel-ref gen`
writes each to `testvectors/v1/reasoning/<requirement>/<scenario>.json`.

A scenario whose THEN needs a lean-elpi run (task 3.4), a Rust engine
property (budgets, slices, cancellation, threads, counters, the FFI), a
hand-built view that no commit can build (External refinements use the
reserved link type 34, which no committed graph holds before M6), or a
comparison of two evaluators (covered by `check-small --reasoning`) has no
vector.
-/
namespace Metastrudel.ReasonVectors

open Lean Metastrudel Metastrudel.Js Metastrudel.Query
open Metastrudel.Sc (atom link retract ref)

/-! ## The fixture -/

def L : Id := 74000
def L2 : Id := 74001
def person := 74002
def employee := 74003
def robot := 74004
def dependsOn := 74005
def manager := 74006
def knows := 74007
def move := 74008
def valT := 74009
def team42 := 74010
def team7 := 74011
def a := 74012
def b := 74013
def c := 74014
def d := 74015
def alice := 74016
def bob := 74017
def team := 74018
def agent := 74019
def ageT := 74020

/-- Types, link types, two Contexts and two libraries. -/
def schema : Delta :=
  [atom L.raw 1 Q.Library.raw, atom L2.raw 1 Q.Library.raw,
   atom person 1 2, atom employee 1 2, link 74100 1 12 employee (ref person), atom robot 1 2,
   atom dependsOn 1 3, atom manager 1 3, atom knows 1 3, atom move 1 3, atom valT 1 3,
   atom team42 1 10, atom team7 1 10, atom ageT 1 2]

/-- The names the rule texts use. -/
def names : NameTable :=
  [("person", ⟨person⟩, P.Type_), ("employee", ⟨employee⟩, P.Type_), ("robot", ⟨robot⟩, P.Type_),
   ("depends_on", ⟨dependsOn⟩, P.LinkType), ("manager", ⟨manager⟩, P.LinkType), ("knows", ⟨knows⟩, P.LinkType),
   ("move", ⟨move⟩, P.LinkType), ("val", ⟨valT⟩, P.LinkType), ("team42", ⟨team42⟩, P.Context),
   ("team7", ⟨team7⟩, P.Context), ("a", ⟨a⟩, P.Node), ("b", ⟨b⟩, P.Node), ("c", ⟨c⟩, P.Node),
   ("alice", ⟨alice⟩, P.Node), ("bob", ⟨bob⟩, P.Node), ("age", ⟨ageT⟩, P.Type_),
   ("agent", ⟨agent⟩, P.Parameter)]

/-- The `q:` elements of a rule text in home `h` (empty when it does not compile). -/
def prog (text : String) (h : Id := L) : Delta := CodecVectors.progDelta text h names

/-- The `q:` elements of a program given as clauses, with its local predicates. -/
def progAst (cs : List Query.Clause) (ls : List Local) (h : Id := L) : Delta := asserts (encode blake3 h ⟨cs⟩ ls)

def pred (n : String) (k : Nat) (h : Id := L) : Id := localId blake3 h (.pred n k)

def v (i : Nat) : Query.Term := .var i
def k (x : Nat) : Query.Term := .const ⟨x⟩

/-- A solve of `p args` in `scope` (All when none) as of `tx` (the last commit when none). -/
def sv (name : String) (p : Id) (args : List Query.Term) (scope : Option Nat := none) (tx : Option Int := none) : SolveQ :=
  { name, asOf := ⟨tx, none⟩, scope := scope.map (⟨·⟩), pred := p, args }

structure RV where
  requirement : String
  scenario : String
  commits : List (Delta × Timestamp)
  solves : List SolveQ

def RV.request (x : RV) : Request := { commits := x.commits, solves := x.solves }

/-- Schema at 100, data at 200, rules at 300 (rules may name data as constants). -/
def rv (req scen : String) (rules data : Delta) (solves : List SolveQ) : RV :=
  ⟨req, scen, [(schema, 100), (data, 200), (rules, 300)], solves⟩

/-! ## Rule texts -/

def reachText : String := "reach X Y :- depends_on X Y.\nreach X Z :- reach X Y, depends_on Y Z."
def reach : Id := pred "reach" 2

def fiveSCCs : String :=
  "p1 X :- depends_on X Y.\np2 X :- p1 X.\np3 X :- p2 X, not (p1 X).\np4 X :- p3 X, pi y\\ p4 y.\np5 X :- p4 X."
def reachStep : String :=
  "reach X Y :- step X Y.\nreach X Z :- step X Y, reach Y Z.\nstep X Y :- depends_on X Y.\nother X :- knows X Y."
def hypText : String := "s X :- (q X :- r X) => q X."
def staffText : String := "staff X :- el X _ _, person X.\ng X :- team42 |- staff X."
def selfText : String := "self X :- el X _ q.here _ _."
def inBothText : String := "in_both X :- team42 |- person X, team7 |- person X."
def atomScope : String := "t X :- M = alice, M |- person X."
def hypPi : String := "p X :- pi x\\ (q x => r x)."
def arith : String := "p N :- q M, N is M + 1."
def allThree : String := "p N :- q M, N is M + 1, !, pi x\\ r x."
def negAfter : String := "p X :- r X, not (q X).\nr a.\nr b.\nq b."
def negBefore : String := "p X :- not (q X), r X."
def headUnbound : String := "p X Y :- r X."
def eqBinds : String := "p X :- X = alice, not (q X).\nq bob."
def lonely : String := "knows_someone X :- knows X Y.\nlonely X :- person X, not (knows_someone X)."
def winText : String := "win X :- move X Y, not (win Y)."
def managed : String := "managed X :- manager X M.\nunmanaged X :- person X, not (managed X)."
def reachRev : String := "reach X Z :- reach X Y, depends_on Y Z.\nreach X Y :- depends_on X Y."
def values : String := "v X :- X = 1.\nv X :- val Y X."
def safeText : String := reachText ++ "\nsafe X :- pi y\\ (trusted y => reach X y)."
def mixedText : String := "p X :- q X.\nq X :- pi y\\ r X y."
def agentText : String := "ag X :- of q.here X agent.\nag42 X :- team42 |- of q.here X agent."
def ageText : String := "is_age N :- age N.\nadult_age N :- age N, 18 =< N."
def pmText : String := "pm X :- person X, el X _ _."
def decLt : String := "t :- metastrudel.dec \"1.5\" < metastrudel.dec \"10\"."
def crossLt : String := "t :- 5 < metastrudel.dec \"1.0\"."
def staffOf : String := "staff X :- employee X."
def decEq : String := "t :- metastrudel.dec \"1.0\" = metastrudel.dec \"1.00\"."

def texts : List String :=
  [reachText, fiveSCCs, reachStep, hypText, staffText, selfText, inBothText, atomScope, hypPi, arith, allThree,
   negAfter, negBefore, headUnbound, eqBinds, lonely, winText, managed, reachRev, values, safeText, mixedText,
   agentText, ageText, pmText, decLt, crossLt, decEq, staffOf]

-- every rule text compiles in L
#guard texts.all fun t => (CodecVectors.compiled t L names).isSome

/-! ## Data -/

/-- `depends_on` a→b, b→c and c→d in team42. -/
def chain3 : Delta :=
  [atom a team42 8, atom b team42 8, atom c team42 8, atom d team42 8,
   link 74200 team42 dependsOn a (ref b), link 74201 team42 dependsOn b (ref c), link 74202 team42 dependsOn c (ref d)]

/-- One `depends_on` Link, a→b, in team42; none in team7. -/
def oneLink : Delta := [atom a team42 8, atom b team42 8, link 74200 team42 dependsOn a (ref b)]

/-- `depends_on` a→b, b→c and c→a in team42. -/
def cycle3 : Delta :=
  [atom a team42 8, atom b team42 8, atom c team42 8,
   link 74200 team42 dependsOn a (ref b), link 74201 team42 dependsOn b (ref c), link 74202 team42 dependsOn c (ref a)]

/-- alice an Employee homed in team42, bob a Person homed in team7. -/
def people : Delta := [atom alice team42 employee, atom bob team7 person]

/-- Team with the Parameter Agent; team42 binds Agent → Person, team7 Agent → Robot; alice a Person. -/
def agentData : Delta :=
  [atom team 1 4, atom agent team 5, link 74230 team42 18 team42 (ref team), link 74231 team42 agent 74230 (ref person),
   link 74232 team7 18 team7 (ref team), link 74233 team7 agent 74232 (ref robot), atom alice 1 person]

/-- Age `refines` Int within 0..150; stored Int Values 30 and 151 besides. -/
def ageData : Delta :=
  [link 74240 1 13 ageT (ref 22), link 74241 1 29 ageT (.val (.int 0)), link 74242 1 30 ageT (.val (.int 150)),
   atom alice 1 person, link 74243 1 valT alice (.val (.int 30)), link 74244 1 valT alice (.val (.int 151))]

/-- The clauses of a rule text compiled in L (empty when it does not compile). -/
def clausesOfText (text : String) : List Query.Clause :=
  match CodecVectors.compiled text L names with
  | some (q, _, _) => q.clauses
  | none => []

/-- `p X :- depends_on X Y.` stored in L as one `q:Clause` whose body positions
start at 2, beside the `q:Pred` p/1: its head reads (p, a predicate of L), and
decoding it fails with `malformed-node` at the clause. -/
def corruptClause : Query.Clause := (clausesOfText "p X :- depends_on X Y.").headD default
def corrupt : Delta :=
  asserts (localEls blake3 L (.pred "p" 1) ++ CodecTests.shiftedClauseEls L corruptClause).eraseDups

/-- `reach X Y :- depends_on X Y.` with its head Calling `reach` of L, written
as raw element commits homed in L2 (the encoder refuses the head, and
`encode` itself does not check it). -/
def farReach : Query.Clause := (clausesOfText "reach X Y :- depends_on X Y.").headD default
def foreignRules : Delta := prog reachText ++ asserts (encode blake3 L2 ⟨[farReach]⟩ [])

/-- `staff X :- employee X.` in L, and in L the raw clause `of S X employee :-
of S X person.`, whose head Calls `of` (the encoder refuses it). Were it
collected, bob (a Person, not an Employee) would be staff. -/
def typingC : Query.Clause :=
  .mk Eval.Builtin.of [v 0, v 1, k employee] [.call Eval.Builtin.of [v 0, v 1, k person]]
def typingRules : Delta := prog staffOf ++ asserts (encode blake3 L ⟨[typingC]⟩ [])

/-- The clause ids of a program text, read off its encoding (for retracting one program). -/
def retractText (text : String) (g : Graph) : Delta :=
  CodecVectors.retractDelta g (CodecVectors.rootOf text L names) L

def reach1Text : String := "reach X Y :- depends_on X Y."
def reach2Text : String := "reach X Z :- reach X Y, depends_on Y Z."

/-- The past-rules history: both clauses (as two programs) and a chain at 200, the
recursive clause retracted at 300. -/
def pastRules : List (Delta × Timestamp) :=
  let c1 := [(schema, 100), (prog reach1Text ++ prog reach2Text ++
    [atom a team42 8, atom b team42 8, atom c team42 8,
     link 74200 team42 dependsOn a (ref b), link 74201 team42 dependsOn b (ref c)], 200)]
  c1 ++ [(retractText reach2Text (Sc.run c1).1, 300)]

/-! ## Vectors -/

def ab := [k a, v 0]

-- @tg: implements:: [[openspec:reasoning#Reasoning test vectors]] {confidence: partial}
def all : List RV := [
  rv "Reasoner interface" "One call, both reasoners" (prog reachText) chain3 [sv "reach-a-Y" reach ab team42],
  rv "Naive evaluator in the reference" "Reference answers a solve request" (prog reachText) chain3
    [sv "reach-a-Y" reach ab team42],
  rv "Exactly two engines" "Every SCC gets a route" (prog fiveSCCs) chain3 [sv "p5" (pred "p5" 1) [v 0] team42],
  rv "Predicate definitions are homed with their predicate" "Reachable predicates only" (prog reachStep) chain3
    [sv "reach-a-Y" reach ab team42],
  rv "Hypothetical clauses are not rules" "Hypothetical clause is not a rule" (prog hypText) []
    [sv "q-X" (pred "q" 1) [v 0]],
  rv "Rule sets read the caller's scope" "Same call, two scopes" (prog reachText) oneLink
    [sv "team42" reach ab team42, sv "team7" reach ab team7],
  rv "Rule sets read the caller's scope" "Members include Membership objects" (prog "here X :- el X _ _.")
    [atom alice 1 8, link 74210 team42 11 team42 (ref alice)] [sv "here-X" (pred "here" 1) [v 0] team42],
  rv "q.here in a clause is the scope of the Call" "q.here in a clause is the Call's scope" (prog staffText)
    [atom alice team42 person, atom bob team7 person] [sv "g-X" (pred "g" 1) [v 0]],
  rv "q.here in a clause is the scope of the Call" "q.here in a Match slot in scope All" (prog selfText) people
    [sv "self-X" (pred "self" 1) [v 0]],
  rv "Scoped goals in clauses" "Scoped goal inside a clause" (prog inBothText) people
    [sv "in-both-X" (pred "in_both" 1) [v 0]],
  rv "Scoped goals in clauses" "Scope bound to an atom" (prog atomScope) people [sv "t-X" (pred "t" 1) [v 0]],
  ⟨"Rules and facts are read from one view", "Past view uses past rules", pastRules,
    [sv "as-of-250" reach ab (tx := some 250), sv "last" reach ab]⟩,
  ⟨"Rules and facts are read from one view", "Later commit does not change answers",
    [(schema, 100), (prog reachText ++ oneLink, 200), ([atom c team42 8, link 74201 team42 dependsOn b (ref c)], 300)],
    [sv "as-of-200" reach ab (tx := some 200), sv "last" reach ab]⟩,
  rv "Datalog fragment" "Recursive path is in the fragment" (prog reachText) chain3 [sv "reach-a-Y" reach ab team42],
  rv "Datalog fragment" "Hypothetical implication is outside" (prog hypPi) [] [sv "p-X" (pred "p" 1) [v 0]],
  rv "Datalog fragment" "Arithmetic is outside" (prog arith) [] [sv "p-N" (pred "p" 1) [v 0]],
  rv "Fragment reasons" "The first reason in precedence is reported" (prog allThree) [] [sv "p-N" (pred "p" 1) [v 0]],
  rv "Ordered safety" "Negation after its binder is safe" (prog negAfter) [atom a 1 8, atom b 1 8]
    [sv "p-X" (pred "p" 1) [v 0]],
  rv "Ordered safety" "Negation before its binder is outside the fragment" (prog negBefore) []
    [sv "p-X" (pred "p" 1) [v 0]],
  rv "Ordered safety" "Unbound head variable" (prog headUnbound) [] [sv "p-X-Y" (pred "p" 2) [v 0, v 1]],
  rv "Equality binds in clauses" "Equality binds" (prog eqBinds) [atom alice 1 8, atom bob 1 8]
    [sv "p-X" (pred "p" 1) [v 0]],
  rv "Stratification" "Negation on a lower stratum" (prog lonely)
    [atom alice 1 person, atom bob 1 person, link 74220 1 knows alice (ref bob)] [sv "lonely-X" (pred "lonely" 1) [v 0]],
  rv "Stratification" "Negative cycle" (prog winText) [atom a 1 8, atom b 1 8, link 74220 1 move a (ref b)]
    [sv "win-X" (pred "win" 1) [v 0]],
  rv "Negation is scoped absence in rule sets" "Absence in an open context" (prog managed)
    [atom alice team7 person] [sv "unmanaged-X" (pred "unmanaged" 1) [v 0] team7],
  rv "Negation is scoped absence in rule sets" "A link outside the scope does not count" (prog managed)
    [atom alice team7 person, atom bob team42 person, link 74220 team42 manager alice (ref bob)]
    [sv "team7" (pred "unmanaged" 1) [v 0] team7, sv "team42" (pred "unmanaged" 1) [v 0] team42],
  rv "Least-fixpoint semantics" "Transitive closure" (prog reachText) cycle3 [sv "reach-X-Y" reach [v 0, v 1] team42],
  rv "Least-fixpoint semantics" "Clause order does not matter" (prog reachText ++ prog reachRev L2) cycle3
    [sv "in-order" reach [v 0, v 1] team42, sv "permuted" (pred "reach" 2 L2) [v 0, v 1] team42],
  rv "Answers stay in the active domain" "No new values" (prog values)
    [atom alice 1 8, link 74250 1 valT alice (.val (.ofString "x")), link 74251 1 valT alice (.val (.int 2))]
    [sv "v-X" (pred "v" 1) [v 0]],
  rv "Static routing per SCC" "Higher-order caller of a Datalog predicate" (prog safeText) chain3
    [sv "safe-X" (pred "safe" 1) [v 0] team42],
  rv "Static routing per SCC" "Datalog never depends on lean-elpi" (prog mixedText) [] [sv "p-X" (pred "p" 1) [v 0]],
  ⟨"Static routing per SCC", "Routing ignores data", [(schema, 100), (prog reachText, 200), (chain3, 300)],
    [sv "no-data" reach ab team42 (tx := some 200), sv "data" reach ab team42]⟩,
  rv "Demand-driven evaluation" "Undemanded scopes are not evaluated" (prog reachText)
    (oneLink ++ [atom c team7 8, link 74203 team7 dependsOn a (ref c)]) [sv "reach-a-Y" reach ab team42],
  rv "Reasoning errors" "Unknown predicate" (prog reachText) [atom alice 1 8] [sv "alice-X" ⟨alice⟩ [v 0]],
  rv "Undecodable clauses fail the solve" "Corrupt stored clause" corrupt [] [sv "p-X" (pred "p" 1) [v 0]],
  rv "Predicate definitions are homed with their predicate" "A clause in another library is ignored" foreignRules
    chain3 [sv "reach-a-Y" reach ab team42],
  rv "Typing clauses do not extend the typing predicate" "Typing clause is not collected" typingRules people
    [sv "staff-X" (pred "staff" 1) [v 0]],
  rv "Derived typing predicate" "Subtype counts" [] people
    [sv "person-X" Eval.Builtin.of [k Eval.Builtin.here.raw, v 0, k person] team42],
  rv "Derived typing predicate" "Parameter typed through the scope's Binding" (prog agentText) agentData
    [sv "team42" (pred "ag" 1) [v 0] team42, sv "team7" (pred "ag" 1) [v 0] team7, sv "all" (pred "ag" 1) [v 0]],
  rv "Derived typing predicate" "Value typed by a refinement" (prog ageText) ageData
    [sv "age-30" (pred "is_age" 1) [.val (.int 30)], sv "age-151" (pred "is_age" 1) [.val (.int 151)],
     sv "adult-age-N" (pred "adult_age" 1) [v 0]],
  rv "Typing predicate scope and domain" "Non-member is typed by its declared type" (prog pmText) [atom bob 1 person]
    [sv "person-X" Eval.Builtin.of [k Eval.Builtin.here.raw, v 0, k person] team42,
     sv "person-member-X" (pred "pm" 1) [v 0] team42],
  rv "Typing predicate scope and domain" "Unbound element ranges over the active domain" []
    [atom alice 1 8, link 74250 1 valT alice (.val (.int 1)), link 74251 1 valT alice (.val (.int 2))]
    [sv "int-X" Eval.Builtin.of [k P.Root.raw, v 0, k P.Int_.raw]],
  rv "Typing in scope All is typing in Root" "Typing in All is typing in Root" (prog agentText) agentData
    [sv "agent-X" (pred "ag" 1) [v 0], sv "team42-agent-X" (pred "ag42" 1) [v 0]],
  rv "Value comparisons agree across engines" "Dec compares by value" (prog decLt) [] [sv "t" (pred "t" 0) []],
  rv "Value comparisons agree across engines" "Cross-primitive comparison" (prog crossLt) [] [sv "t" (pred "t" 0) []],
  rv "Values reach lean-elpi in normal form" "Equal Decs in different spellings" (prog decEq) []
    [sv "t" (pred "t" 0) []]]

/-- The `reach a Y` request of "Reference answers a solve request", as `serve`
receives it: three commits, then one solve in team42. -/
def reachRequest : Request :=
  { commits := [(schema, 100), (chain3, 200), (prog reachText, 300)], solves := [sv "reach-a-Y" reach ab team42] }

/-- The reply `serve` must give it: one datalog route, its stratum, and each
answer once. `metastrudel-ref gen` checks it on the request parsed back from
its JSON (a `#guard` would replay the commits in the interpreter, for minutes). -/
def reachAnswered (reply : Json) : Bool :=
  let j := (reply.getObjValD "solves").getObjValD "reach-a-Y"
  j.getObjValD "outcome" == Json.str "complete" &&
    j.getObjValD "routes" == Datalog.Solve.routesJ [([reach], .datalog)] &&
    j.getObjValD "strata" == Datalog.Solve.strataJ [[[reach]]] &&
    j.getObjValD "answers" == Datalog.Solve.tuplesJ ([b, c, d].map fun y => [.ref ⟨a⟩, .ref ⟨y⟩])

/-- `serve`'s path on the `reach a Y` request: its JSON parses back, and
`runAll` answers it as `reachAnswered` requires. -/
-- @tg: verifies:: [[openspec:reasoning#Naive evaluator in the reference#Reference answers a solve request]] {level: unit}
def serveAnswersReach : Bool :=
  match parseRequest (requestJ reachRequest) with
  | .ok r => reachAnswered (Datalog.Solve.runAll r)
  | .error _ => false

end Metastrudel.ReasonVectors
