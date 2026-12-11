import Metastrudel.Datalog.Route
import Metastrudel.Elpi.Compile
import Metastrudel.Elpi.Scan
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

end Metastrudel.Datalog.Tests
