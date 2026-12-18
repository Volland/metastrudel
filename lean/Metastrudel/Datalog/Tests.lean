import Metastrudel.Datalog.Route
import Metastrudel.Elpi.Compile
import Metastrudel.Elpi.Scan
import Metastrudel.Elpi.Builtins
import Metastrudel.Elpi.Solve
import Metastrudel.CodecTests

/-!
# Reasoning scenario checks

`#guard`s for the scenarios of `specs/reasoning` that `answers`, `ofB`,
`ruleBase`, `route`, `notes`, `extUnderNeg` and `toRunnable` decide, on
hand-built views.
-/
namespace Metastrudel.Datalog.Tests

open Examples (reach dependsOn reach1 reach2 lib p q r win negBefore winP)

/-! ## A hand-built view -/

/-- One version, visible from time 0 on. -/
def el (id home ty : Id) (link : Option (Id × Term) := none) : Element :=
  ⟨id, home, ty, link, ⟨0, none⟩, ⟨0, none⟩⟩

def now : AsOf := .tx 0

def team42 : Id := 70300
def team7 : Id := 70301
def a : Id := 70302
def b : Id := 70303
def c : Id := 70304
def person : Id := 70306
def employee : Id := 70307
def alice : Id := 70308
def bob : Id := 70309
def staff : Id := 70311
def self : Id := 70312
def inBoth : Id := 70313
def goalP : Id := 70314
def emailT : Id := 70315
def validEmail : Id := 70316
def suspicious : Id := 70317
def safe : Id := 70318
def trusted : Id := 70319

def contexts : List Element := [el team42 P.Root P.Context, el team7 P.Root P.Context]

def types : List Element :=
  [el dependsOn P.Root P.LinkType, el person P.Root P.Type_, el employee P.Root P.Type_,
   el 70330 P.Root P.sub_of (some (employee, .ref person))]

/-- `depends_on` a→b, b→c and c→a in team42. -/
def cycleG : Graph :=
  contexts ++ types ++ [el a team42 person, el b team42 person, el c team42 person,
    el 70320 team42 dependsOn (some (a, .ref b)), el 70321 team42 dependsOn (some (b, .ref c)),
    el 70322 team42 dependsOn (some (c, .ref a))]

/-- A goal clause `goal args :- body`. -/
def goal (args : List DTerm) (body : List Lit) : DClause := ⟨goalP, args, body, 0⟩

def X : DTerm := .var 0
def Y : DTerm := .var 1

def reachP : List DClause := Examples.lowerAll [reach1, reach2]

-- @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics#Transitive closure]] {level: unit}
#guard answers reachP cycleG now (.ctx team42) (goal [X, Y] [.call reach [X, Y]]) ==
  normTuples ([a, b, c].flatMap fun x => [a, b, c].map fun y => [.ref x, .ref y])

-- @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics#Clause order does not matter]] {level: unit}
#guard answers reachP cycleG now (.ctx team42) (goal [X, Y] [.call reach [X, Y]]) ==
  answers reachP.reverse cycleG now (.ctx team42) (goal [X, Y] [.call reach [X, Y]])

/-- One `depends_on` Link, a→b, homed in team42; none in team7. -/
def oneLinkG : Graph :=
  contexts ++ types ++ [el a team42 person, el b team42 person,
    el 70320 team42 dependsOn (some (a, .ref b))]

-- @tg: verifies:: [[openspec:reasoning#Rule sets read the caller's scope#Same call, two scopes]] {level: unit}
#guard answers reachP oneLinkG now (.ctx team42) (goal [Y] [.call reach [.ref a, Y]]) == [[.ref b]] &&
  answers reachP oneLinkG now (.ctx team7) (goal [Y] [.call reach [.ref a, Y]]) == []

-- @tg: verifies:: [[openspec:reasoning#Demand-driven evaluation#Undemanded scopes are not evaluated]] {level: unit}
#guard demanded reachP oneLinkG now (.ctx team42) (goal [Y] [.call reach [.ref a, Y]]) == [(.ctx team42, reach)]

/-! ## `q.here`, scoped goals and `of` -/

/-- alice (an Employee) homed in team42, bob (a Person) homed in team7. -/
def peopleG : Graph :=
  contexts ++ types ++ [el alice team42 employee, el bob team7 person]

def personOf (x : DTerm) : Lit := .call Eval.Builtin.of [.here, x, .ref person]

/-- A Match `el X _ _` (any Element with id X). -/
def elX : Lit := .match_ ⟨some X, none, none, none, none, false, none⟩

/-- `staff X :- el X _ _, person X.` -/
def staffP : List DClause := [⟨staff, [X], [elX, personOf X], lib⟩]

-- @tg: verifies:: [[openspec:reasoning#q.here in a clause is the scope of the Call#q.here in a clause is the Call's scope]] {level: unit}
#guard answers staffP peopleG now .all (goal [X] [.scoped (.ref team42) [.call staff [X]]]) == [[.ref alice]]

/-- `self X :- el X _ q.here.` -/
def selfP : List DClause := [⟨self, [X], [.match_ ⟨some X, none, some .here, none, none, false, none⟩], lib⟩]

-- @tg: verifies:: [[openspec:reasoning#q.here in a clause is the scope of the Call#q.here in a Match slot in scope All]] {level: unit}
#guard answers selfP peopleG now .all (goal [X] [.call self [X]]) == []

/-- `in_both X :- team42 |- person X, team7 |- person X.` -/
def inBothP : List DClause :=
  [⟨inBoth, [X], [.scoped (.ref team42) [personOf X], .scoped (.ref team7) [personOf X]], lib⟩]

-- @tg: verifies:: [[openspec:reasoning#Scoped goals in clauses#Scoped goal inside a clause]] {level: unit}
#guard answers inBothP peopleG now .all (goal [X] [.call inBoth [X]]) == [[.ref alice], [.ref bob]] &&
  (answers inBothP peopleG now .all (goal [X] [.call inBoth [X]])).all fun ts =>
    ts.all fun t => ofB peopleG now (.ctx team42) t person && ofB peopleG now (.ctx team7) t person

-- @tg: verifies:: [[openspec:reasoning#Scoped goals in clauses#Scope bound to an atom]] {level: unit}
#guard answers [] peopleG now .all (goal [X] [elX, .scoped (.ref alice) [personOf X]]) == []

-- @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Subtype counts]] {level: unit}
#guard ofB peopleG now (.ctx team42) (.ref alice) person &&
  (answers [] peopleG now (.ctx team42) (goal [X] [personOf X])).contains [.ref alice]

-- @tg: verifies:: [[openspec:reasoning#Typing predicate scope and domain#Non-member is typed by its declared type]] {level: unit}
#guard (answers [] peopleG now (.ctx team42) (goal [X] [personOf X])).contains [.ref bob] &&
  !(answers [] peopleG now (.ctx team42) (goal [X] [personOf X, elX])).contains [.ref bob]

/-- Stored Int Values 1 and 2, and a Str. -/
def valuesG : Graph :=
  contexts ++ types ++ [el alice team42 person, el 70331 P.Root P.LinkType,
    el 70332 team42 70331 (some (alice, .val (.int 1))), el 70333 team42 70331 (some (alice, .val (.int 2))),
    el 70334 team42 70331 (some (alice, .val (.ofString "x")))]

-- @tg: verifies:: [[openspec:reasoning#Typing predicate scope and domain#Unbound element ranges over the active domain]] {level: unit}
#guard answers [] valuesG now .all (goal [X] [.call Eval.Builtin.of [.here, X, .ref P.Int_]]) ==
  [[.val (.int 1)], [.val (.int 2)]]

/-! ## External refinements -/

/-- Email refines Str with `External(validEmail, commit)`. -/
def emailG : Graph :=
  contexts ++ [el emailT P.Root P.Type_, el validEmail P.Root P.Type_,
    el 70340 P.Root P.refines (some (emailT, .ref P.Str)),
    el 70341 P.Root Typing.extLinkType (some (emailT, .ref validEmail))]

-- @tg: verifies:: [[openspec:reasoning#External refinements in the typing predicate fail closed#External refinement is not assumed]] {level: unit}
#guard !ofB emailG now .all (.val (.ofString "a@b.c")) emailT && ofB emailG now .all (.val (.ofString "a@b.c")) P.Str

/-- `suspicious X :- str X, not (email X).` -/
def suspiciousRB : RuleBase :=
  { goal := .mk goalP [.var 0] [.call suspicious [.var 0]],
    clauses := [⟨lib, .mk suspicious [.var 0]
      [.call Eval.Builtin.of [.const Eval.Builtin.here, .var 0, .const P.Str],
       .not [.call Eval.Builtin.of [.const Eval.Builtin.here, .var 0, .const emailT]]]⟩] }

-- @tg: verifies:: [[openspec:reasoning#External refinements under negation are refused#External refinement under negation is refused]] {level: unit}
#guard extUnderNegHit suspiciousRB (view emailG now) == some (suspicious, emailT) &&
  !extUnderNeg { suspiciousRB with clauses := [] } (view emailG now)

/-! ## Routing and notes -/

def rbOf (cs : List Query.Clause) : RuleBase :=
  { goal := .mk goalP [] [], clauses := cs.map (⟨lib, ·⟩) }

/-- `safe X :- pi y\ (trusted y => reach X y).` -/
def safeC : Query.Clause :=
  .mk safe [.var 0] [.pi 1 [.hyp [.mk trusted [.var 1] []] [.call reach [.var 0, .var 1]]]]

-- @tg: verifies:: [[openspec:reasoning#Static routing per SCC#Higher-order caller of a Datalog predicate]] {level: unit}
#guard route (rbOf [reach1, reach2, safeC]) == [([reach], .datalog), ([safe], .leanElpi)]

-- @tg: verifies:: [[openspec:reasoning#Static routing per SCC#Datalog never depends on lean-elpi]] {level: unit}
#guard route (rbOf [.mk p [.var 0] [.call q [.var 0]], .mk q [.var 0] [.pi 1 [.call r [.var 0, .var 1]]]]) ==
  [([r], .datalog), ([q], .leanElpi), ([p], .leanElpi)]

/-- `win X :- move X Y, not (win Y).` -/
def winC : Query.Clause :=
  .mk win [.var 0] [Examples.link Examples.move (.var 0) (.var 1), .not [.call win [.var 1]]]

-- @tg: verifies:: [[openspec:reasoning#Router notes#A note does not fail the solve]] {level: unit}
#guard route (rbOf [winC]) == [([win], .leanElpi)] && notes (rbOf [winC]) == [.notStratified [win]]

-- the `floundering-risk` note of "Negation before its binder", with the variable
#guard notes (rbOf [negBefore]) == [.fragment lib p .unsafeVariable, .flounderingRisk lib p [0]]

/-! ## Rule bases from stored clauses -/

open Query.CodecTests (els hypQ fact pred) in
-- @tg: verifies:: [[openspec:reasoning#Hypothetical clauses are not rules#Hypothetical clause is not a rule]] {level: unit}
#guard
  let V := els Query.Examples.lib hypQ [pred "p" 1, pred "q" 1, pred "r" 1, pred "s" 1]
  let pp := Query.CodecTests.P "p" 1
  let qq := Query.CodecTests.P "q" 1
  ((ruleBaseV V (.mk goalP [.var 0] [.call qq [.var 0]])).toOption.map (·.clauses.length) == some 0) &&
  ((ruleBaseV V (.mk goalP [.var 0] [.call pp [.var 0]])).toOption.map
    (·.clauses.map (·.clause.pred)) == some [pp])

open Query.CodecTests (els fact pred shiftedClauseEls shiftedClauseId) in
-- @tg: verifies:: [[openspec:reasoning#Undecodable clauses fail the solve#Corrupt stored clause]] {level: unit}
#guard
  let pp := Query.CodecTests.P "p" 1
  let bad : Query.Clause := .mk pp [.var 0] [.call pp [.var 0]]
  let V := els Query.Examples.lib fact [pred "p" 1] ++ (shiftedClauseEls Query.Examples.lib bad).map Query.toElement
  match ruleBaseV V (.mk goalP [.var 0] [.call pp [.var 0]]) with
  | .error e => e.code == .malformedNode && e.at_ == .id (shiftedClauseId Query.Examples.lib bad)
  | .ok _ => false

open Query.CodecTests (els fact pred shiftedClauseEls) in
-- a malformed clause of a predicate the goal does not reach is never decoded
#guard
  let bad : Query.Clause := .mk (Query.CodecTests.P "q" 1) [.var 0] [.call (Query.CodecTests.P "p" 1) [.var 0]]
  let V := els Query.Examples.lib fact [pred "p" 1, pred "q" 1] ++
    (shiftedClauseEls Query.Examples.lib bad).map Query.toElement
  (ruleBaseV V (.mk goalP [.var 0] [.call (Query.CodecTests.P "p" 1) [.var 0]])).toOption.map
    (·.clauses.map (·.clause)) == some fact.clauses

/-- A second library, holding a clause whose head Calls `p` of `lib`. -/
def lib2 : Id := 70999

open Query.CodecTests (els fact pred) in
-- Supplied clauses (task 7.8): an unstored predicate defined by a supplied
-- clause, a supplied clause of a stored predicate after its stored ones, one
-- homed elsewhere (foreign) and one headed by `of` (typing), both named
-- `supplied`; with none supplied, `ruleBaseV`.
-- @tg: verifies:: [[openspec:reasoning#Solves over supplied clauses#Supplied clauses define a predicate]] {level: unit}
#guard
  let lib := Query.Examples.lib
  let pp := Query.CodecTests.P "p" 1
  let ent : Id := 70998
  let entC : Query.Clause := .mk ent [.var 0] [.call pp [.var 0]]
  let pX : Query.Clause := .mk pp [.val (.int 7)] []
  let ofC : Query.Clause := .mk Eval.Builtin.of [.var 0, .var 1, .var 2] []
  let sup : List RClause := [⟨lib, entC⟩, ⟨lib, pX⟩, ⟨lib2, pX⟩, ⟨lib, ofC⟩]
  let V := els lib fact [pred "p" 1]
  let goal : Query.Clause := .mk goalP [.var 0] [.call ent [.var 0]]
  match ruleBaseVWith V sup goal with
  | .ok rb =>
    rb.clauses.map (·.clause) == [entC] ++ fact.clauses ++ [pX] &&
    rb.foreign == [⟨lib2, pp, supplied⟩] && rb.typing == [⟨lib, Eval.Builtin.of, supplied⟩] &&
    (ruleBaseVWith V [] goal).toOption.map (·.clauses.length) == some 0
  | .error _ => false

open Query.CodecTests (els fact pred) in
-- @tg: verifies:: [[openspec:reasoning#Typing clauses do not extend the typing predicate#Typing clause is not collected]] {level: unit}
-- @tg: verifies:: [[openspec:reasoning#Predicate definitions are homed with their predicate#A clause in another library is ignored]] {level: unit}
#guard
  let lib := Query.Examples.lib
  let pp := Query.CodecTests.P "p" 1
  let ofC : Query.Clause := .mk Eval.Builtin.of [.var 0, .var 1, .var 2] []
  let farC : Query.Clause := .mk pp [.val (.int 2)] []
  -- `encode` does not check heads: these are the raw element commits the encoder refuses
  let V := els lib fact [pred "p" 1] ++ els lib ⟨[ofC]⟩ [] ++ els lib2 ⟨[farC]⟩ []
  match ruleBaseV V (.mk goalP [.var 0] [.call pp [.var 0]]) with
  | .ok rb =>
    rb.clauses.map (·.clause) == fact.clauses &&
    notes rb == [.foreignClause lib2 pp (Query.clauseId blake3 lib2 farC),
      .typingClauseIgnored lib (Query.clauseId blake3 lib ofC)]
  | .error _ => false

/-! ## The lean-elpi encoding -/

/-- `p X :- team42 |- (team7 |- el X _ Person _ _).` -/
def nestedC : Query.Clause :=
  .mk p [.var 0] [.within (.const team42)
    [.within (.const team7) [.match_ ⟨some (.var 0), none, some (.const person), none, none, false, some .link⟩]]]

def scanScope : Elpi.Host.Ast.Goal → Option Elpi.Host.Ast.Term
  | .builtin "metastrudel.scan" [.app (.const "metastrudel.pat") (s :: _), _] => some s
  | _ => none

-- @tg: verifies:: [[openspec:reasoning#lean-elpi program encoding#Innermost scope wins on lean-elpi]] {level: unit}
#guard match (Elpi.toRunnableWith (fun _ => false) (rbOf [nestedC])).clauses.toList with
  | [cl] => scanScope cl.body == some (Query.refTerm team7)
  | _ => false

-- @tg: verifies:: [[openspec:reasoning#Host predicates in the lean-elpi encoding#of goes through metastrudel.call]] {level: unit}
#guard match (Elpi.toRunnableWith (fun _ => false)
    (rbOf [.mk safe [.var 0] [.call Eval.Builtin.of [.const Eval.Builtin.here, .var 0, .const person],
      .pi 1 [.call trusted [.var 1]]]])).clauses.toList with
  | [cl] => cl.body == .conj [.builtin "metastrudel.call" [Query.refTerm Eval.Builtin.of, .var "S",
      Elpi.listTerm [.var "X0", Query.refTerm person]], .pi "X1" (.call (Elpi.predName trusted) [.var "S", .var "X1"])]
  | _ => false

-- routed: a `datalog` predicate is reached through `metastrudel.call`, and has no clause of its own
#guard (Elpi.toRunnable (rbOf [reach1, reach2, safeC])).clauses.toList.map (·.pred) == [Elpi.predName safe]

-- @tg: verifies:: [[openspec:reasoning#Values reach lean-elpi in normal form#Equal Decs in different spellings]] {level: unit}
#guard Elpi.termOfValue (.dec 150 2) == Elpi.termOfValue (.dec 15 1) &&
  Elpi.valueOfTerm (Elpi.termOfValue (.dec 150 2)) == some (.dec 15 1)

-- the scan request round-trips on a sample
#guard Elpi.decodeScan (Elpi.encodeScan
  { shape := some .link, type := some (.withSubtypes person), object := some (.val (.int 3)), memberOf := some team7 }) ==
  some { shape := some .link, type := some (.withSubtypes person), object := some (.val (.int 3)), memberOf := some team7 }

/-! ## Parameters, Bindings and refinements -/

def teamSig : Id := 70350
def agentP : Id := 70351
def robot : Id := 70352
def conf42 : Id := 70353
def conf7 : Id := 70354
def ageT : Id := 70360
def ageLink : Id := 70361
def adultAge : Id := 70362

def agentOf (x : DTerm) : Lit := .call Eval.Builtin.of [.here, x, .ref agentP]

/-- Team has the Parameter Agent; team42 binds it to Person, team7 to Robot; alice is a Person. -/
def bindingG : Graph :=
  contexts ++ types ++ [el robot P.Root P.Type_, el teamSig P.Root P.Signature, el agentP P.Root P.Parameter,
    el conf42 team42 P.conforms_to (some (team42, .ref teamSig)),
    el conf7 team7 P.conforms_to (some (team7, .ref teamSig)),
    el 70355 team42 agentP (some (conf42, .ref person)),
    el 70356 team7 agentP (some (conf7, .ref robot)),
    el alice team42 person]

-- @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Parameter typed through the scope's Binding]] {level: unit}
#guard ofB bindingG now (.ctx team42) (.ref alice) agentP && !ofB bindingG now (.ctx team7) (.ref alice) agentP &&
  !ofB bindingG now .all (.ref alice) agentP

-- @tg: verifies:: [[openspec:reasoning#Typing in scope All is typing in Root#Typing in All is typing in Root]] {level: unit}
#guard !(answers [] bindingG now .all (goal [X] [agentOf X])).contains [.ref alice] &&
  (answers [] bindingG now .all (goal [X] [.scoped (.ref team42) [agentOf X]])).contains [.ref alice]

/-- Age refines Int with `min_value` 0 and `max_value` 150; the stored Int Values are 0, 150, 30 and 151. -/
def ageG : Graph :=
  contexts ++ types ++ [el ageT P.Root P.Type_, el ageLink P.Root P.LinkType, el alice team42 person,
    el 70363 P.Root P.refines (some (ageT, .ref P.Int_)),
    el 70364 P.Root P.min_value (some (ageT, .val (.int 0))),
    el 70365 P.Root P.max_value (some (ageT, .val (.int 150))),
    el 70366 team42 ageLink (some (alice, .val (.int 30))),
    el 70367 team42 ageLink (some (alice, .val (.int 151)))]

def ageOf (x : DTerm) : Lit := .call Eval.Builtin.of [.here, x, .ref ageT]

/-- `adult_age N :- age N, 18 =< N.` -/
def adultAgeP : List DClause := [⟨adultAge, [X], [ageOf X, .cmp .le (.val (.int 18)) X], lib⟩]

-- @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Value typed by a refinement]] {level: unit}
#guard ofB ageG now (.ctx team42) (.val (.int 30)) ageT && !ofB ageG now (.ctx team42) (.val (.int 151)) ageT &&
  answers adultAgeP ageG now (.ctx team42) (goal [X] [.call adultAge [X]]) ==
    [[.val (.int 18)], [.val (.int 30)], [.val (.int 150)]]


/-! ## The host predicates of the lean-elpi reasoner -/

section HostPreds
open _root_.Elpi.Host (ResultTerm HostFn)

def refR (x : Id) : ResultTerm := Elpi.resultOfTerm (.ref x)
def intR (i : Int) : ResultTerm := .int i

/-- Run a host predicate over the reference backend of `P` and `g`, as the engine would. -/
def hostRun (P : List DClause) (g : Graph) (name : String) (args : Array ResultTerm) :
    IO (Array (Array ResultTerm)) := do
  match ← Elpi.hostFn (Elpi.refBackend P g now) name args with
  | .ok rows => pure rows
  | .error m => throw (IO.userError m)

def failsWith (P : List DClause) (g : Graph) (name : String) (args : Array ResultTerm) : IO Bool := do
  match ← Elpi.hostFn (Elpi.refBackend P g now) name args with
  | .ok _ => pure false
  | .error _ => pure true

def elT (i h t s o : ResultTerm) : ResultTerm := .app "metastrudel.el" #[i, h, t, s, o]
def patT (sc sh isa : ResultTerm) : ResultTerm := .app "metastrudel.pat" #[sc, sh, isa]

-- @tg: verifies:: [[openspec:reasoning#Value comparisons agree across engines#Cross-primitive comparison]] {level: unit}
#eval show IO Unit from do
  let t := fun (x y : ResultTerm) => hostRun [] [] "metastrudel.lt" #[x, y]
  let le := fun (x y : ResultTerm) => hostRun [] [] "metastrudel.le" #[x, y]
  unless (← t (intR 1) (intR 2)) == #[#[]] do throw (IO.userError "1 < 2 holds")
  unless (← t (intR 2) (intR 2)).isEmpty do throw (IO.userError "2 < 2 fails")
  unless (← le (intR 2) (intR 2)) == #[#[]] do throw (IO.userError "2 =< 2 holds")
  -- across Primitives and on ids the comparison is false, never an error
  unless (← t (intR 1) (.str "a")).isEmpty do throw (IO.userError "int < str fails")
  unless (← t (refR a) (refR b)).isEmpty do throw (IO.userError "id < id fails")
  unless (← le (.str "a") (.str "b")) == #[#[]] do throw (IO.userError "str order")
  unless (← failsWith [] [] "metastrudel.lt" #[.unbound, intR 1]) do throw (IO.userError "an unbound side is an error")

-- @tg: verifies:: [[openspec:reasoning#Host predicates for stored facts#Scan from lean-elpi equals a store scan]] {level: unit}
#eval show IO Unit from do
  let all := patT (.const "metastrudel.all") .unbound (.const "metastrudel.exact")
  let anyEl := elT .unbound .unbound .unbound .unbound .unbound
  -- team42's members: alice; every Element in All
  let rows ← hostRun [] peopleG "metastrudel.scan" #[patT (refR team42) .unbound (.const "metastrudel.exact"), anyEl]
  unless rows.any (·[0]! == elT (refR alice) (refR team42) (refR employee) (.const "metastrudel.none") (.const "metastrudel.none")) do
    throw (IO.userError s!"alice is a member of team42: {rows}")
  unless !rows.any (·[0]! == elT (refR bob) (refR team7) (refR person) (.const "metastrudel.none") (.const "metastrudel.none")) do
    throw (IO.userError "bob is not a member of team42")
  let every ← hostRun [] peopleG "metastrudel.scan" #[all, anyEl]
  unless every.size == (view peopleG now).length do throw (IO.userError s!"All scans the view: {every.size}")
  -- a closure type: Employee sub_of Person, so alice is a Person
  let isaPerson := patT (.const "metastrudel.all") .unbound (.app "metastrudel.isa" #[refR person])
  let rows ← hostRun [] peopleG "metastrudel.scan" #[isaPerson, anyEl]
  unless rows.any (·[0]! == elT (refR alice) (refR team42) (refR employee) (.const "metastrudel.none") (.const "metastrudel.none")) &&
      rows.any (·[0]! == elT (refR bob) (refR team7) (refR person) (.const "metastrudel.none") (.const "metastrudel.none")) do
    throw (IO.userError "an Employee and a Person are both Persons")
  -- the exact type reads the Type slot
  let rows ← hostRun [] peopleG "metastrudel.scan" #[all, elT .unbound .unbound (refR person) .unbound .unbound]
  unless rows.size == 1 do throw (IO.userError s!"exactly one Element has the declared type Person: {rows.size}")
  -- a link has its subject and object; a bound subject excludes atoms
  let rows ← hostRun reachP oneLinkG "metastrudel.scan" #[patT (refR team42) (.const "metastrudel.link") (.const "metastrudel.exact"),
    elT .unbound .unbound .unbound (refR a) .unbound]
  unless rows.size == 1 && rows[0]![0]! == elT (refR 70320) (refR team42) (refR dependsOn) (refR a) (refR b) do
    throw (IO.userError s!"the depends_on link a to b: {rows}")

#eval show IO Unit from do
  unless (← hostRun [] peopleG "metastrudel.get" #[refR alice, .unbound]) ==
      #[#[elT (refR alice) (refR team42) (refR employee) (.const "metastrudel.none") (.const "metastrudel.none")]] do
    throw (IO.userError "get alice")
  -- @tg: verifies:: [[openspec:reasoning#Host predicate payloads are bytes#Unknown id]] {level: unit}
  unless (← hostRun [] peopleG "metastrudel.get" #[refR 99999, .unbound]).isEmpty do throw (IO.userError "no such id")
  unless (← hostRun [] peopleG "metastrudel.member" #[refR team42, refR alice]) == #[#[]] do throw (IO.userError "alice in team42")
  unless (← hostRun [] peopleG "metastrudel.member" #[refR team7, refR alice]).isEmpty do throw (IO.userError "alice not in team7")
  unless (← hostRun [] peopleG "metastrudel.member" #[.const "metastrudel.all", refR alice]) == #[#[]] do throw (IO.userError "everything is in All")

-- @tg: verifies:: [[openspec:reasoning#Datalog predicates are callable from lean-elpi#Relation computed once]] {level: unit}
#eval show IO Unit from do
  let reachR := refR reach
  -- the same call in two scopes: a to b in team42, nothing in team7
  let rows ← hostRun reachP oneLinkG "metastrudel.call" #[reachR, refR team42, .list #[refR a, .unbound]]
  unless rows == #[#[.list #[refR a, refR b]]] do throw (IO.userError s!"reach a Y in team42: {rows}")
  unless (← hostRun reachP oneLinkG "metastrudel.call" #[reachR, refR team7, .list #[refR a, .unbound]]).isEmpty do
    throw (IO.userError "reach a Y in team7")
  -- bound arguments filter
  unless (← hostRun reachP oneLinkG "metastrudel.call" #[reachR, refR team42, .list #[refR b, .unbound]]).isEmpty do
    throw (IO.userError "reach b Y has no tuple")
  -- the builtin of: the scope is the Call's scope argument
  let ofR := refR Eval.Builtin.of
  let rows ← hostRun [] peopleG "metastrudel.call" #[ofR, refR team42, .list #[refR alice, refR person]]
  unless rows == #[#[.list #[refR alice, refR person]]] do throw (IO.userError s!"of alice person: {rows}")
  unless (← hostRun [] peopleG "metastrudel.call" #[ofR, refR team42, .list #[refR alice, refR robot]]).isEmpty do
    throw (IO.userError "alice is not a Robot")

-- the host predicates are declared on a program that loaded their signatures
#eval show IO Unit from do
  match Elpi.Host.loadUnits [("sigs", Elpi.hostSigUnit)] with
  | .error e => throw (IO.userError s!"signatures do not load: {e}")
  | .ok p => match Elpi.declareHosts p with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"declareHosts: {e}")

/-- `p X :- depends_on X _`: a Link of type `depends_on` or a subtype from X, in the scope. -/
def dependsC : Query.Clause :=
  .mk p [.var 0] [.match_ ⟨none, none, some (.const dependsOn), some (.var 0), none, true, none⟩]

-- @tg: verifies:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host#Stored rule set runs]] {level: integration}
-- A compiled rule base runs on lean-elpi in slices, its Matches answered by `metastrudel.scan`
-- over the view: the same call in two scopes, and every slice size, agree.
#eval show IO Unit from do
  let prog := Elpi.withDecls (Elpi.toRunnableWith (fun _ => false) (rbOf [dependsC]))
  let pr ← match _root_.Elpi.Host.loadUnits [("host", Elpi.hostSigUnit), ("rules", prog.print)] with
    | .ok pr => pure pr
    | .error e => throw (IO.userError s!"the compiled program does not load: {e}\n{prog.print}")
  let pr ← match Elpi.declareHosts pr with
    | .ok pr => pure pr
    | .error e => throw (IO.userError s!"declareHosts: {e}")
  let fn := Elpi.hostFn (Elpi.refBackend [] oneLinkG now)
  for (scope, want) in [(team42, [refR a]), (team7, [])] do
    for n in [1, 3, 1000] do
      let q ← match _root_.Elpi.Host.buildGoal pr (Elpi.predName p) #[.value (refR scope), .out "X"] with
        | .ok q => pure q
        | .error e => throw (IO.userError s!"goal: {e}")
      match ← _root_.Elpi.Host.solveSlicedIO fn q n with
      | .error e => throw (IO.userError s!"solve in slices of {n}: {e}")
      | .ok sols =>
        unless sols.toList.map (fun s => s.toList.map (·.2)) == want.map (fun x => [x]) do
          throw (IO.userError s!"p X in scope {scope.raw} in slices of {n}: {sols}")

/-! ### Solve sessions -/

/-- `p X :- depends_on X _, !.` The cut keeps the clause out of the Datalog fragment, so the
rule base routes to lean-elpi. -/
def cutC : Query.Clause :=
  .mk p [.var 0] [.match_ ⟨none, none, some (.const dependsOn), some (.var 0), none, true, none⟩,
    .call Eval.Builtin.cut []]

-- @tg: verifies:: [[openspec:reasoning#Steps used are reported#Steps used do not depend on slicing]] {level: integration}
-- @tg: verifies:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host#Stored rule set runs]] {level: integration}
#eval show IO Unit from do
  let rb := rbOf [cutC]
  unless (Datalog.route rb).any (fun (_, r) => r == .leanElpi) do throw (IO.userError "cutC routes to lean-elpi")
  let fn := Elpi.hostFn (Elpi.refBackend [] oneLinkG now)
  let run (scope : Scope) (n : Nat) : IO (List (List Term) × Nat) := do
    let h ← match ← Elpi.Solve.start fn rb scope p [none] 100000 with
      | .ok h => pure h
      | .error e => throw (IO.userError e)
    let mut sols : List (List Term) := []
    let mut fuel := 0
    repeat
      let (o, u) ← Elpi.Solve.slice h n
      fuel := fuel + u
      match o with
      | .solution a => sols := sols ++ [a]
      | .paused => pure ()
      | .exhausted => break
      | o => throw (IO.userError s!"unexpected slice outcome {repr (match o with | .error m => m | _ => "other")}")
    unless fuel == (← Elpi.Solve.usedOf h) do throw (IO.userError "the session counts the fuel its slices used")
    Elpi.Solve.drop h
    return (sols, fuel)
  let (want, wantFuel) ← run (.ctx team42) 1000000
  unless want == [[.ref a]] do throw (IO.userError s!"p X in team42: {repr want}")
  unless wantFuel > 0 do throw (IO.userError "a solve uses fuel")
  for n in [1, 64, 10000] do
    let (got, fuel) ← run (.ctx team42) n
    unless got == want do throw (IO.userError s!"slices of {n}: {repr got}")
    unless fuel == wantFuel do throw (IO.userError s!"fuel used in slices of {n}: {fuel}, one run {wantFuel}")
  let (none', _) ← run (.ctx team7) 64
  unless none'.isEmpty do throw (IO.userError "p X in team7 has no answer")
  -- a dropped or unknown handle is an error, and dropping twice is harmless
  let h ← match ← Elpi.Solve.start fn rb (.ctx team42) p [none] 1000 with
    | .ok h => pure h
    | .error e => throw (IO.userError e)
  Elpi.Solve.drop h
  Elpi.Solve.drop h
  match (← Elpi.Solve.slice h 10).1 with
  | .error _ => pure ()
  | _ => throw (IO.userError "a dropped handle answers an error")
  -- the step budget of the solve itself
  let h ← match ← Elpi.Solve.start fn rb (.ctx team42) p [none] 1 with
    | .ok h => pure h
    | .error e => throw (IO.userError e)
  match (← Elpi.Solve.slice h 1000).1 with
  | .outOfFuel => pure ()
  | _ => throw (IO.userError "a budget of 1 step runs out")

/-! ### LF sessions -/

/-- A test LF unit: `reach` over the host judgment `link`. -/
def reachLF : String := "#lf
id : type.
a : id.
b : id.
c : id.
link : id -> id -> type.
reach : id -> id -> type.
reach_step : reach X Y <- link X Y.
reach_trans : reach X Z <- link X Y <- reach Y Z.
"

-- @tg: verifies:: [[openspec:reasoning#LF solve session#Proof term with its leaves]] {level: integration}
-- The `link` facts are the `depends_on` Links a to b and b to c of a hand-built view.
#eval show IO Unit from do
  let g : Graph := oneLinkG ++ [el 70321 team42 dependsOn (some (b, .ref c))]
  let name (x : Id) : String := if x == a then "a" else if x == b then "b" else "c"
  let facts := (view g now).filterMap fun e =>
    if e.type == dependsOn then match e.link with
      | some (s, .ref o) => some ("link", [name s, name o])
      | _ => none
    else none
  unless facts.length == 2 do throw (IO.userError s!"two depends_on links in the view: {facts}")
  let h ← match ← Elpi.Solve.startLF reachLF ["link"] facts with
    | .ok h => pure h
    | .error m => throw (IO.userError m)
  match ← Elpi.Solve.solveLF h "reach a c" 100000 with
  | .answer proof leaves _ used =>
    unless leaves.length == 2 && leaves.contains "(lf.leaf link [a, b])" && leaves.contains "(lf.leaf link [b, c])" do
      throw (IO.userError s!"the two link judgments are the leaves: {leaves}")
    unless used > 0 do throw (IO.userError "an LF solve uses fuel")
    unless (proof.splitOn "reach_trans").length > 1 do throw (IO.userError s!"a proof term: {proof}")
  | o => throw (IO.userError s!"reach a c has an answer: {repr (match o with | .error m => m | _ => "none")}")
  -- the answer depends on the facts: with only `link a b`, `reach a c` has none
  let h2 ← match ← Elpi.Solve.startLF reachLF ["link"] (facts.take 1) with
    | .ok h => pure h
    | .error m => throw (IO.userError m)
  match ← Elpi.Solve.solveLF h2 "reach a c" 100000 with
  | .noAnswer => pure ()
  | _ => throw (IO.userError "reach a c needs both links")
  -- the budget bounds the solve
  match ← Elpi.Solve.solveLF h "reach a c" 2 with
  | .error _ => pure ()
  | _ => throw (IO.userError "a budget of 2 steps runs out")
  Elpi.Solve.dropLF h
  match ← Elpi.Solve.solveLF h "reach a c" 100000 with
  | .error _ => pure ()
  | _ => throw (IO.userError "a dropped LF session answers an error")

/-! ### Ordered safety is what `answers_noCall_eq_eval` needs -/

/-- `q X :- X < 3, val _ X`: the comparison is written before the Match that binds X. -/
def cmpFirst : Query.Clause :=
  .mk 0 [.var 0] [.call Eval.Builtin.lt [.var 0, .val (.int 3)],
    .match_ ⟨none, none, some (.const 70331), none, some (.var 0), false, some .link⟩]

/-- The same body with the Match first. -/
def matchFirst : Query.Clause :=
  .mk 0 [.var 0] [.match_ ⟨none, none, some (.const 70331), none, some (.var 0), false, some .link⟩,
    .call Eval.Builtin.lt [.var 0, .val (.int 3)]]

def queryCount (c : Query.Clause) : Nat :=
  match Eval.ofDecoded (.ctx team42) c with
  | .ok q => (Eval.eval valuesG now (.ctx team42) q).length
  | .error _ => 999

def datalogCount (c : Query.Clause) : Nat × Bool :=
  match lower 0 c with
  | .ok d => ((answers [] valuesG now (.ctx team42) d).length, orderedSafe.check d)
  | .error _ => (998, false)

-- @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: unit}
-- the query semantics has two answers (Int 1 and Int 2) either way; Datalog has them only in an ordered safe body
#guard queryCount cmpFirst == 2 && queryCount matchFirst == 2
#guard datalogCount cmpFirst == (0, false) && datalogCount matchFirst == (2, true)


/-! ### Two differences `answers_noCall_eq_eval` must exclude (add-reasoning-proofs 2.0) -/

def queryCountG (G : Graph) (s : Scope) (c : Query.Clause) : Nat :=
  match Eval.ofDecoded s c with
  | .ok q => (Eval.eval G now s q).length
  | .error _ => 999

def datalogCountG (G : Graph) (s : Scope) (c : Query.Clause) : Nat :=
  match lower 0 c with
  | .ok d => (answers [] G now s d).length
  | .error _ => 998

/-- alice and bob homed in team42 and team7. -/
def hereG : Graph := contexts ++ types ++ [el alice team42 person, el bob team7 person]

/-- `q X :- team7 |- el X q.here _ _`, run in team42: `here` is team42 in the query semantics
(the run's scope) and team7 in a clause (the scope of the goal around it). -/
def hereUnderScope : Query.Clause :=
  .mk 0 [.var 0] [.within (.const team7)
    [.match_ ⟨some (.var 0), some (.const Eval.Builtin.here), none, none, none, false, none⟩]]

-- @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: unit}
-- the query semantics reads `here` as the run's scope (no answer), a clause as team7 (bob homed there is a member)
#guard queryCountG hereG (.ctx team42) hereUnderScope == 0 && datalogCountG hereG (.ctx team42) hereUnderScope == 1

/-- Alice is not a Context, yet an Element is homed in her (a graph that is no view of a well-formed store). -/
def notViewG : Graph := contexts ++ types ++ [el alice team42 person, el 70350 alice person]

/-- `q X :- alice |- el X _ _`. -/
def nonContextScope : Query.Clause :=
  .mk 0 [.var 0] [.within (.const alice) [.match_ ⟨some (.var 0), none, none, none, none, false, none⟩]]

-- @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: unit}
-- the query semantics reads the members of a non-Context scope, a clause has none: they agree only on a ViewOk view
#guard queryCountG notViewG (.ctx team42) nonContextScope == 1 && datalogCountG notViewG (.ctx team42) nonContextScope == 0


/-- `q X :- alice |- X = 1`, alice not a Context: the query semantics judges the body in a scope
with no members, where `X = 1` holds; a clause has no answer under a scope that is not a Context. -/
def scopeWithoutMatch : Query.Clause :=
  .mk 0 [.var 0] [.within (.const alice) [.call Eval.Builtin.eq [.var 0, .val (.int 1)]]]

-- @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics]] {level: unit}
-- the two agree when the scoped body has a Match, which a scope with no members cannot satisfy
#guard queryCountG hereG (.ctx team42) scopeWithoutMatch == 1 && datalogCountG hereG (.ctx team42) scopeWithoutMatch == 0

end HostPreds

end Metastrudel.Datalog.Tests
