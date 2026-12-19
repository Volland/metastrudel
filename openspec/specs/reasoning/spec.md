# reasoning Specification

## Purpose

Defines how Metastrudel answers Calls of rule-defined predicates: the Datalog fragment and its least-fixpoint semantics in `Datalog.lean`, static routing of each predicate SCC to one of exactly two engines (the native semi-naive Datalog engine and lean-elpi), the agreement law between them, the `Reasoner` interface, budgets, cancellation and errors, and how scope and as-of apply to derived facts. The Lean semantics is normative; both engines must agree with it.

## Requirements

### Requirement: Reasoner interface
`metastrudel-core` SHALL define a `Reasoner` trait whose `solve(rules, goal, scope, view, budget, cancel)` takes a rule base, one Call whose arguments are Terms or variables, a scope (a Context id or All), a `Sync` read view, a `Budget` and a cancellation token, and returns `Solutions` (an answer set, an outcome and the steps used) or a `ReasonError`. A reasoner SHALL read stored facts only through the view.
Verification: unit (one conformance suite, run on both reasoners).

#### Scenario: One call, both reasoners
- **GIVEN** a rule base defining `reach X Y` and a view holding three `depends_on` Links in team42
- **WHEN** `solve` is called on each reasoner with `reach a Y`, scope team42 and the same view
- **THEN** both return `Solutions` with outcome complete and the same answer set

### Requirement: Reasoning crates depend only on the core
`metastrudel-reason-datalog` and `metastrudel-reason-elpi` SHALL depend only on `metastrudel-core`, and the lean-elpi reasoner also on `metastrudel-lean-sys`. Neither SHALL depend on a store crate, a query crate or the other reasoner.
Verification: integration (a `cargo tree` check in CI).

#### Scenario: Reasoning crates stay apart
- **WHEN** the dependency tree of `metastrudel-reason-datalog` and `metastrudel-reason-elpi` is listed
- **THEN** neither contains `metastrudel-store-mem`, `metastrudel-query` or the other reasoning crate

### Requirement: Answers are sets
An answer SHALL be a tuple of Terms, one per goal argument, with every variable bound. `Solutions` SHALL hold each answer once, in no specified order ([[tg.md/adr/0045-query-answers-are-sets]]). A reasoner that would return an answer with an unbound variable SHALL fail with `non-ground-answer` instead.
Verification: proof (`answers_nodup`); differential (compared as sets against `metastrudel-ref`).

#### Scenario: lean-elpi duplicates collapse
- **GIVEN** a rule set where `p a` has two different proofs
- **WHEN** `p X` is solved on lean-elpi
- **THEN** the answer set holds `X = a` once

#### Scenario: Non-ground answer is an error
- **GIVEN** a clause `p X :- true.` routed to lean-elpi
- **WHEN** `p X` is solved
- **THEN** `solve` returns the error `non-ground-answer` naming `p`

### Requirement: Exactly two engines
Every SCC of a rule base SHALL be routed to exactly one of two engines, `datalog` or `lean-elpi`, and no third route SHALL exist. Neither engine SHALL define syntax or a stored form: both take the rule base decoded from the `q:` metagraph ([[tg.md/adr/0015-two-reasoning-engines]], [[tg.md/adr/0016-one-language-one-stored-form]]).
Verification: proof (`Route` has two constructors); unit (router tests).

#### Scenario: Every SCC gets a route
- **WHEN** a rule base with five SCCs is routed
- **THEN** each SCC has exactly one route, `datalog` or `lean-elpi`

### Requirement: Predicate definitions are homed with their predicate
The clauses of a rule-defined predicate p (a `q:Pred`, [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]) SHALL be the visible `q:Clause` atoms of p's home whose head Calls p. A clause homed elsewhere, its head read before decoding, SHALL NOT extend p or fail a solve. A goal's rule base SHALL hold the clauses of every predicate it reaches through Calls ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]).
Verification: proof (`ruleBase_home`); differential.

#### Scenario: A clause in another library is ignored
- **GIVEN** predicate `reach` homed in library L1 with two clauses in L1, and a third clause with head `reach` homed in library L2
- **WHEN** the rule base of `reach a Y` is collected
- **THEN** it holds the two clauses from L1 only, and the router reports `foreign-clause` for the clause in L2

#### Scenario: Reachable predicates only
- **GIVEN** `reach` calls `step`, and an unrelated predicate `other` homed in the same library
- **WHEN** the rule base of `reach a Y` is collected
- **THEN** it holds the clauses of `reach` and `step` and none of `other`

### Requirement: Hypothetical clauses are not rules
Rule bases SHALL be built from the codec's `clausesOf` and `clauseHeads`, and neither Lean nor Rust SHALL select clauses by reading `q:` elements otherwise. A hypothetical clause (a `q:HypClause`, the target of `q:assume`) SHALL never be a clause of any predicate ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]).
Verification: proof (`ruleBase_noHyp`, from the codec's `clausesOf_sound`); differential.

#### Scenario: Hypothetical clause is not a rule
- **GIVEN** a clause `s X :- (q X :- r X) => q X.` homed in library L with `q` and `r`, and no stored clause whose head Calls `q`
- **WHEN** the rule base of `q X` is collected
- **THEN** it holds no clause of `q`: the assumed clause `q X :- r X` is a `q:HypClause` and is not returned by `clausesOf`

### Requirement: Rule sets read the caller's scope
When a predicate is called in scope S, every Match in its clauses SHALL read the members of S, or every visible element when S is All. A Call in two scopes asks two questions, whose answers can differ. The home of a rule set SHALL NOT change which facts it reads ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]).
Verification: proof (`answers_scope_local`, over the scopes in `scopesReached P m`); differential.

#### Scenario: Same call, two scopes
- **GIVEN** `reach` homed in library L, a `depends_on` Link from a to b homed in team42, and none in team7
- **WHEN** `reach a Y` is solved in scope team42 and in scope team7
- **THEN** the answer in team42 is `Y = b`, and the answer set in team7 is empty

#### Scenario: Members include Membership objects
- **GIVEN** alice homed in Root and a Membership Link from team42 to alice
- **WHEN** a clause `here X :- el X _ _.` is called in scope team42
- **THEN** alice is an answer

### Requirement: q.here in a clause is the scope of the Call
Inside a clause, the shipped constant `q.here` SHALL be the scope of the Call being evaluated, for its Matches, its Calls and its uses of `of` alike; only in the clause a run starts from (an ad-hoc goal or the stored query run) SHALL it be the run's scope. In scope All, a Match slot holding `q.here` SHALL match no Element.
Verification: proof (`answers_scope_local`; a `#guard`); differential.

#### Scenario: q.here in a clause is the Call's scope
- **GIVEN** alice of declared type Person, team42 binding nothing, and a clause `staff X :- el X _ _, person X.` homed in library L, whose `person X` is `of q.here X person`
- **WHEN** the query `team42 |- staff X` runs in scope All
- **THEN** the Match and `of` in the clause are both judged in team42, not in All or Root

#### Scenario: q.here in a Match slot in scope All
- **GIVEN** a clause `self X :- el X _ q.here.` homed in library L
- **WHEN** the query `self X` runs in scope All
- **THEN** the Match has no answers, since All is not an id, and the solve completes with no error

### Requirement: Scoped goals in clauses
A goal `M |- G` inside a clause SHALL evaluate G, including its Calls, in scope M alone ([[tg.md/adr/0046-scopes-do-not-accumulate]]). M SHALL be bound when the goal is reached; a scope that is a Value or not a Context in the view SHALL have no members, as in the query semantics.
Verification: proof (`answers_scoped`: the answers of `scoped m body` in any scope equal the answers of `body` in scope `ctx m`, [[tg.md/adr/0046-scopes-do-not-accumulate]]); differential.

#### Scenario: Scoped goal inside a clause
- **GIVEN** a clause `in_both X :- team42 |- person X, team7 |- person X.`
- **WHEN** `in_both X` is solved in scope All
- **THEN** the answers are exactly the elements for which `of` holds with type `person` both in team42 and in team7

#### Scenario: Scope bound to an atom
- **WHEN** a scoped goal `M |- person X` is reached with M bound to alice
- **THEN** the scoped goal has no answers, and the solve does not fail

### Requirement: Rules and facts are read from one view
A solve SHALL read the rule base and the stored facts from the same resolved view, the one view of its run ([[tg.md/adr/0047-query-time-is-a-run-parameter]]). The answers SHALL depend only on the elements visible in that view: two graphs with the same visible elements give the same answers, and a commit after the view's transaction time SHALL NOT change them.
Verification: proof (`answers_view_congr`, which with `commit_monotone_time` gives the second sentence); differential.

#### Scenario: Past view uses past rules
- **GIVEN** a clause of `reach` retracted at t2, and a view as of t1 < t2
- **WHEN** `reach a Y` is solved in the view as of t1
- **THEN** the retracted clause is part of the rule base, and its answers are included

#### Scenario: Later commit does not change answers
- **GIVEN** answers A for a goal in the view as of t
- **WHEN** a commit at t' > t asserts a new `depends_on` Link and the goal is solved again in the view as of t
- **THEN** the answers equal A

### Requirement: Solves over supplied clauses
A solve MAY take supplied clauses, decoded clauses in no view ([[tg.md/adr/0089-front-end-queries-run-unstored]]). Its rule base SHALL be the view's and the supplied clauses collected as one, with heads checked as for stored clauses, and every reasoning requirement SHALL hold over that union, read from the run's one view. Supplying clauses SHALL commit nothing.
Verification: unit; differential (the same solve with the supplied clauses committed, on `metastrudel-ref`).

#### Scenario: Supplied clauses define a predicate
- **GIVEN** `depends_on` Links from a to b and from b to c homed in team42, and no stored clause of `reach`
- **WHEN** `reach a Y` is solved in team42 with the supplied clauses `reach X Y :- depends_on X Y.` and `reach X Z :- depends_on X Y, reach Y Z.`
- **THEN** the answers are Y = b and Y = c, and the store's last commit is unchanged

#### Scenario: Supplied equals stored
- **GIVEN** a set of clauses C and a goal G
- **WHEN** G is solved with C supplied, and again with C committed and none supplied
- **THEN** the two answer sets are equal

### Requirement: Derived facts are not stored
A derived fact SHALL exist only as an answer of one solve. Reasoners SHALL NOT assert or retract Elements, and a derived fact SHALL have no id, home or time and SHALL NOT be visible to a scan, a kernel check or a later solve. A reasoner MAY keep derived facts in memory during one solve ([[tg.md/adr/0050-derived-facts-are-not-stored]]).
Verification: integration (store statistics before and after a solve).

#### Scenario: A solve writes nothing
- **GIVEN** a store with last commit time t and `versions = n`
- **WHEN** a recursive goal is solved on each reasoner
- **THEN** the last commit time is still t and `versions` is still n

### Requirement: Datalog fragment
A clause SHALL be in the Datalog fragment exactly when it lowers to the first-order IR of `Datalog.lean` and is safe by [[openspec:reasoning#Ordered safety]]. The IR admits Matches, Calls, `=`, `!=`, `<`, `=<`, and `not`, `;` and `M |- G` over IR goals, with variables, `Ref(id)`s and Values as arguments. `pi`, `sigma`, `=>`, cut, CHR, arithmetic and compound terms SHALL lower to a fragment reason.
Verification: proof (`inFragment_check_iff`); differential.

#### Scenario: Recursive path is in the fragment
- **WHEN** the clauses `reach X Y :- depends_on X Y.` and `reach X Z :- reach X Y, depends_on Y Z.` are checked
- **THEN** both are in the fragment

#### Scenario: Hypothetical implication is outside
- **WHEN** a clause whose body contains `pi x\ (q x => r x)` is checked
- **THEN** it is outside the fragment, with reason `higher-order`

#### Scenario: Arithmetic is outside
- **WHEN** a clause whose body contains `N is M + 1` is checked
- **THEN** it is outside the fragment, with reason `function-symbol`

### Requirement: Fragment reasons
The fragment reasons SHALL be exactly, in precedence order: `higher-order` (`pi`, `sigma`), `hypothetical` (`=>`), `cut`, `chr`, `function-symbol` (compound terms and arithmetic), `unsafe-variable` and `unsafe-head` (the last two from [[openspec:reasoning#Ordered safety]]). A clause outside the fragment SHALL carry exactly one reason: the first in this order that applies.
Verification: proof (`inFragment_check_iff`); differential (reasons compared exactly).

#### Scenario: The first reason in precedence is reported
- **WHEN** a clause whose body contains `N is M + 1`, a cut and `pi x\ r x` is checked
- **THEN** its one reason is `higher-order`

### Requirement: Ordered safety
In stored (`q:pos`) order, each variable a `not` shares with outer goals, each variable of `!=`, `<`, `=<`, and the scope of each `M |- G` SHALL be bound by an earlier outside binder (else `unsafe-variable`); each head variable by some binder (else `unsafe-head`). Either puts the clause outside the fragment, noting `floundering-risk` when reordering would fix it ([[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]).
Verification: proof (`orderedSafe_check_iff`); differential.

#### Scenario: Negation after its binder is safe
- **WHEN** `p X :- r X, not (q X).` is checked
- **THEN** it is safe

#### Scenario: Negation before its binder is outside the fragment
- **WHEN** `p X :- not (q X), r X.` is checked
- **THEN** it is outside the fragment with reason `unsafe-variable`, and the router reports `floundering-risk` naming the clause and X

#### Scenario: Unbound head variable
- **WHEN** `p X Y :- r X.` is checked
- **THEN** it is outside the fragment, with reason `unsafe-head` naming Y

### Requirement: Equality binds in clauses
A positive Match or Call SHALL bind its variables, and `X = t` SHALL bind X when exactly one side is unbound; both count as binders for [[openspec:reasoning#Ordered safety]]. With both sides bound, `=` is a test ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]).
Verification: proof (`orderedSafe_check_iff`); differential.

#### Scenario: Equality binds
- **WHEN** `p X :- X = alice, not (q X).` is checked
- **THEN** it is safe, because `X = alice` binds X before the negation

### Requirement: Stratification
A rule base SHALL be stratified when no predicate depends on itself through a `not`. `Datalog.lean` SHALL define `Stratified`, a function `stratify` returning the strata or a negative cycle, and a `Decidable` instance from it. A fragment SCC on a negative cycle SHALL route to lean-elpi, with a `not-stratified` note naming the cycle.
Verification: proof (`stratify_sound`, `stratify_complete`); differential (strata and cycles against `metastrudel-ref`).

#### Scenario: Negation on a lower stratum
- **GIVEN** `knows_someone X :- knows X Y.` and `lonely X :- person X, not (knows_someone X).`
- **WHEN** the rule base of `lonely X` is stratified
- **THEN** `knows_someone` is in a lower stratum than `lonely`

#### Scenario: Negative cycle
- **GIVEN** `win X :- move X Y, not (win Y).`
- **WHEN** the rule base is routed
- **THEN** `win` is routed to lean-elpi, and the router reports `not-stratified` with the cycle `win → win`

### Requirement: Negation is scoped absence in rule sets
`not G` in a clause evaluated in scope S SHALL hold exactly when G has no answer from the members of S in the solve's view, once every predicate G calls is fully evaluated. It SHALL mean the same in open and closed Contexts and in All, and SHALL never be rejected for an open Context ([[tg.md/adr/0010-negation-is-scoped-absence]]).
Verification: proof (`answers_scope_local`); differential.

#### Scenario: Absence in an open context
- **GIVEN** team7 is open, alice is a `person` in team7, no `manager` Link from alice is a member of team7, and the clauses `managed X :- manager X M.` and `unmanaged X :- person X, not (managed X).`
- **WHEN** `unmanaged X` is solved in scope team7
- **THEN** alice is an answer

#### Scenario: A link outside the scope does not count
- **GIVEN** alice is a member of team7 and a `manager` Link from alice is homed in team42 and not a member of team7
- **WHEN** `unmanaged X` is solved in scope team7
- **THEN** alice is an answer

### Requirement: Least-fixpoint semantics
`Datalog.lean` SHALL define the meaning of a stratified rule base in a scope and a view as its perfect model: stratum by stratum, the least set of derived facts closed under the immediate-consequence operator, with lower strata fixed and negation read against them. The definitions SHALL be total and SHALL use only List-based data. The perfect model SHALL be unique and independent of clause order.
Verification: proof (`perfect_unique`, `answers_perm`; `tp_monotone` for each stratum).

#### Scenario: Transitive closure
- **GIVEN** `depends_on` Links a→b, b→c and c→a in team42
- **WHEN** `reach X Y` is evaluated in scope team42
- **THEN** the answers are all nine pairs over a, b and c

#### Scenario: Clause order does not matter
- **WHEN** the clauses of a rule base are permuted
- **THEN** the perfect model is the same

### Requirement: Answers stay in the active domain
Every Term in a derived fact SHALL be a Term of an element visible in the view, of a Value stored in that view, or a constant of the rule base. Evaluation of a stratified fragment rule base SHALL therefore terminate on every finite view.
Verification: proof (`answers_adom`, and the naive evaluator is a total function whose fuel bound is the number of possible tuples, the sum over the demanded (scope, predicate) pairs of |adom|^arity, `naive_fuel_enough`).

#### Scenario: No new values
- **GIVEN** a rule base whose only Value constant is Int 1 and a view whose stored Values are Str "x" and Int 2
- **WHEN** any goal is evaluated
- **THEN** every Value in every answer is Int 1, Str "x" or Int 2

### Requirement: Reasoning extends query semantics
For a goal with no Call, the reasoning semantics SHALL equal the query semantics of the query capability on the same view and scope. For a goal with Calls, answers SHALL be those of the query semantics with each Call replaced by membership in the predicate's perfect-model relation.
Verification: proof (`answers_noCall_eq_eval`, stated against the M3 Lean `eval`).

#### Scenario: Match-only goal
- **WHEN** a goal of two Matches and no Call is evaluated by `answers` and by the query semantics
- **THEN** both give the same set of bindings

### Requirement: Static routing per SCC
At plan time the router SHALL compute the SCCs of the rule base's predicate dependencies (positive and under `not`) and route an SCC to `datalog` exactly when it and every SCC it depends on are in the fragment and stratified; every other SCC routes to `lean-elpi`. The route SHALL depend on the rule base alone. The query body itself stays with the query executor, which hands each Call to the reasoner.
Verification: proof (`route_downward_closed`); differential.

#### Scenario: Higher-order caller of a Datalog predicate
- **GIVEN** `reach` in the fragment, and `safe X :- pi y\ (trusted y => reach X y)`
- **WHEN** the rule base of `safe X` is routed
- **THEN** `reach` routes to `datalog` and `safe` routes to `lean-elpi`

#### Scenario: Datalog never depends on lean-elpi
- **GIVEN** `p X :- q X.` in the fragment and `q` outside it
- **WHEN** the rule base of `p X` is routed
- **THEN** both `p` and `q` route to `lean-elpi`

#### Scenario: Routing ignores data
- **WHEN** one rule base is routed against an empty view and against a view with a million Links
- **THEN** the routes are identical

### Requirement: Routing preserves answers
Evaluating SCCs bottom-up, each by its own least fixpoint with lower relations fixed, SHALL give the same relations as evaluating the whole stratified rule base. A `datalog` predicate called from `lean-elpi` SHALL be answered with its whole relation. Forcing every SCC of a fragment rule base to `lean-elpi` SHALL give the routed answers wherever lean-elpi terminates.
Verification: proof (`sccwise_eq_perfect`); differential.

#### Scenario: SCC-wise equals whole
- **WHEN** a stratified rule base with four SCCs is evaluated SCC by SCC and as a whole
- **THEN** every predicate has the same relation

#### Scenario: Mixed program
- **GIVEN** `safe` on `lean-elpi` calling `reach` on `datalog`
- **WHEN** `safe X` is solved routed, and with `reach` forced to `lean-elpi` on an acyclic graph
- **THEN** both runs return the same answers

### Requirement: Naive evaluator in the reference
`metastrudel-ref` SHALL evaluate stratified fragment rule bases with the naive evaluator of `Datalog.lean`. Its `serve` mode SHALL accept a `solve` request (commits from the prelude, the stored rule set, a goal, a scope, a resolved as-of) and reply with the routes, strata, notes and answer set.
Verification: proof (`naive_isPerfect`); unit (a hand-written request).

#### Scenario: Reference answers a solve request
- **WHEN** `metastrudel-ref serve` receives a `solve` request for `reach a Y` over three commits
- **THEN** it replies with the routes, the strata and the answer set, each answer once

### Requirement: Semi-naive Datalog engine
`metastrudel-reason-datalog` SHALL evaluate `datalog` SCCs stratum by stratum with semi-naive iteration: in each round every clause joins with at least one goal from the previous round's new facts. It SHALL read facts only by scans with `member_of` set to the scope.
Verification: differential; unit (a firing counter).

#### Scenario: Long chain
- **GIVEN** a chain of 1,000 `depends_on` Links in one Context
- **WHEN** `reach X Y` is solved
- **THEN** it returns 500,500 answers, and the number of rule firings is at most the number of answers plus the number of Links

### Requirement: Demand-driven evaluation
Evaluation SHALL be demand-driven: only the (predicate, scope) pairs demanded from the goal's scope, through Calls and the scopes of `M |- G` goals reached, are evaluated, and on every demanded pair the answers SHALL equal the perfect model's. The unit of evaluation and caching SHALL be one (predicate, scope) pair, evaluated at most once per solve as a whole relation.
Verification: proof (`answers_demand`); unit (an evaluation counter).

#### Scenario: Undemanded scopes are not evaluated
- **GIVEN** `reach` homed in library L, and `depends_on` Links in team42 and in team7
- **WHEN** `reach a Y` is solved in scope team42
- **THEN** the engine evaluates (`reach`, team42) once and never (`reach`, team7)

### Requirement: Datalog engine agrees with the reference
On every generated stratified fragment rule base, view and scope, the answer set of `metastrudel-reason-datalog` SHALL equal the answer set of `metastrudel-ref`. The generated cases SHALL cover recursion, mutual recursion, negation over Calls and over Matches, scoped goals with a bound scope variable, value comparisons, every Value primitive and the scope All.
Verification: differential (proptest through `metastrudel-ref-bridge`, 1,000 cases per run).

#### Scenario: Generated programs agree
- **WHEN** the differential test runs 1,000 generated cases
- **THEN** every answer set is equal, and the run reports how many cases used negation, mutual recursion and scoped goals

### Requirement: Engines agree where lean-elpi terminates
On every rule base in the fragment, when lean-elpi exhausts its search within the budget, its answer set SHALL equal the Datalog engine's. When lean-elpi stops for its budget, its answers SHALL be a subset of the Datalog engine's. This is the agreement law of [[tg.md/adr/0015-two-reasoning-engines]].
Verification: differential (generated fragment programs on acyclic and cyclic data, solved by both reasoners with every SCC forced to each engine).

#### Scenario: Terminating program agrees
- **GIVEN** a fragment rule base and acyclic `depends_on` data
- **WHEN** it is solved on both engines with a budget large enough for lean-elpi to finish
- **THEN** the two answer sets are equal

#### Scenario: Left recursion stops on lean-elpi
- **GIVEN** `reach X Z :- reach X Y, depends_on Y Z.` and cyclic data
- **WHEN** it is solved on lean-elpi with a budget of 10,000 steps
- **THEN** lean-elpi returns outcome exhausted, and its answers are a subset of the Datalog answers

### Requirement: lean-elpi runs in-process through Elpi.Host
`metastrudel-reason-elpi` SHALL run lean-elpi in-process, inside `libmetastrudel_lean`, using only lean-elpi's `Elpi.Host` API and no other lean-elpi module. A rule base SHALL reach lean-elpi as `Codec.lean`'s decoding of its stored `q:` elements, never as client text ([[tg.md/adr/0014-rely-on-lean-elpi]]).
Verification: unit (an import check over `lean/Metastrudel/Elpi/`); integration (an in-process solve).

#### Scenario: No engine internals
- **WHEN** the import check runs over `lean/Metastrudel/Elpi/`
- **THEN** every lean-elpi import is `Elpi.Host` or one of its submodules

#### Scenario: Stored rule set runs
- **GIVEN** a rule set stored as `q:` elements in library L
- **WHEN** a goal on one of its predicates is routed to lean-elpi and solved
- **THEN** lean-elpi receives the clauses decoded from the stored elements and returns the answers

### Requirement: lean-elpi program encoding
A rule base routed to lean-elpi SHALL reach it as `toRunnable rb`, a total function in `Elpi/Compile.lean` ([[tg.md/adr/0079-lean-elpi-program-encoding]]). Every rule-defined predicate SHALL take the current scope as an extra first argument, and every Call SHALL pass its scope. `M |- G` SHALL compile G with M in that argument, never with `=>`.
Verification: unit (`#guard`s on `toRunnable`); differential (agreement with nested scopes).

#### Scenario: Innermost scope wins on lean-elpi
- **GIVEN** a clause `p X :- team42 |- (team7 |- el X _ Person _ _).` routed to lean-elpi
- **WHEN** `toRunnable` compiles it and `p X` is solved in scope All
- **THEN** the compiled Match is `metastrudel.scan` with `member_of` team7, the compiled body has no `=>`, and the answers equal the Datalog engine's

### Requirement: Host predicates in the lean-elpi encoding
In `toRunnable`, a Match SHALL become `metastrudel.scan` with the current scope as `member_of`; a Call routed to `datalog`, and every Call of `of`, SHALL become `metastrudel.call` with the current scope; `<` and `=<` SHALL become `metastrudel.lt` and `metastrudel.le`.
Verification: unit (`#guard`s on `toRunnable`).

#### Scenario: of goes through metastrudel.call
- **WHEN** a lean-elpi clause containing `person X` is compiled
- **THEN** the goal becomes `metastrudel.call` of `of` with the clause's current scope, X and Person

### Requirement: Reference host functions
`Elpi/Builtins.lean` SHALL also define Lean host functions for `metastrudel.call` and for `of`, backed by `naive` and `ofB` of `Datalog.lean`, so that `metastrudel-ref` can run a lean-elpi solve whose rule base calls `datalog` predicates or type atoms without Rust. The same budget and error rules as for the Rust `CallHandler` SHALL apply.
Verification: unit (a reference solve of a mixed rule base); differential (reference lean-elpi solves against Rust lean-elpi solves).

#### Scenario: Reference solves a mixed rule base
- **GIVEN** `safe` routed to lean-elpi calling `reach` on datalog and `person X`
- **WHEN** `metastrudel-ref serve` receives a `solve` request for `safe X`
- **THEN** it answers through the Lean host functions, with the same answer set as `RoutedReasoner`

### Requirement: Host predicates for stored facts
lean-elpi SHALL reach stored facts only through the host predicates `metastrudel.scan` (pattern to elements), `metastrudel.get` (id to its visible element, or failure) and `metastrudel.member` (scope and id). Each SHALL read the solve's view synchronously and lazily. Facts SHALL NOT be bulk-loaded for a query; `Host.addFacts` is only for snapshots in tests and offline checks.
Verification: differential (host scans against store scans).

#### Scenario: Scan from lean-elpi equals a store scan
- **WHEN** a lean-elpi goal calls `metastrudel.scan` with a pattern of type `depends_on` and `member_of` team42
- **THEN** its solutions are exactly the elements the view returns for that pattern

### Requirement: Host predicate payloads are bytes
Scan patterns SHALL cross the boundary in a scan request encoding defined by this change, and Elements in the storage encoding, never as JSON. A `metastrudel.get` of an id that is not visible SHALL fail the call, not the solve.
Verification: proof (`decodeScan_encodeScan`); unit.

#### Scenario: Unknown id
- **WHEN** a goal calls `metastrudel.get` with an id that is not visible in the view
- **THEN** the call fails, and the solve continues with the next alternative

### Requirement: Datalog predicates are callable from lean-elpi
A `lean-elpi` SCC SHALL call a `datalog` predicate through the host predicate `metastrudel.call` (predicate, scope, arguments), answered with the rows of its relation, computed at most once per (predicate, scope) in a solve, by a `CallHandler` that `RoutedReasoner` injects into the lean-elpi reasoner. The Datalog engine SHALL never call lean-elpi.
Verification: integration (evaluation counter); proof (`route_downward_closed`).

#### Scenario: Relation computed once
- **GIVEN** `safe` on lean-elpi calls `reach` (on datalog) 50 times in scope team42
- **WHEN** `safe X` is solved
- **THEN** the Datalog engine evaluates `reach` in team42 once

### Requirement: Nested calls draw on the enclosing budget
The work of a `metastrudel.call`, including `of`, SHALL draw on the enclosing solve's budget ([[tg.md/adr/0074-budgets-across-engines]]). If that work runs out of budget, is cancelled or meets a store fault, the host predicate SHALL raise an error, never return zero rows; the lean-elpi solve then ends with that outcome and keeps only the answers it emitted before.
Verification: integration (inner exhaustion under `not`).

#### Scenario: Inner exhaustion is not an empty relation
- **GIVEN** `isolated X :- person X, not (reach X _).` routed to lean-elpi with `reach` on datalog, and a step limit that the evaluation of `reach` exceeds
- **WHEN** `isolated X` is solved
- **THEN** the outcome is exhausted, `metastrudel.call` raised an error instead of returning zero rows, and no answer derived through that negation is returned

### Requirement: Value comparisons agree across engines
The fragment's comparisons `=`, `!=`, `<` and `=<` SHALL mean what they mean in the query semantics: `<` and `=<` hold only between Values of one Primitive, in its order, and are false otherwise. lean-elpi SHALL evaluate `<` and `=<` through the host predicates `metastrudel.lt` and `metastrudel.le`, built on the same Lean function, never with its native `<`.
Verification: proof (`Datalog.lean` and `Elpi/Builtins.lean` call M3's `cmp`); differential.

#### Scenario: Dec compares by value
- **WHEN** `lt (dec 1.5) (dec 10)` is evaluated on both engines
- **THEN** both succeed

#### Scenario: Cross-primitive comparison
- **WHEN** `int 5 < dec 1.0` is evaluated on both engines
- **THEN** both fail, because the two Values have different Primitives

### Requirement: Values reach lean-elpi in normal form
Values SHALL reach lean-elpi in normal form (Dec normalised), through `termOfValue` and back through `valueOfTerm`, so that `=` on lean-elpi is unification, `!=` its negation, and both agree with `cmp` ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]).
Verification: proof (`valueOfTerm_termOfValue`); differential.

#### Scenario: Equal Decs in different spellings
- **WHEN** `dec 1.0 = dec 1.00` is evaluated on both engines
- **THEN** both succeed, because both sides reach each engine as the same normal-form Value

### Requirement: Budgets
Every solve SHALL run within a `Budget`: a step limit, an optional deadline, an optional answer limit and a version limit ([[tg.md/adr/0074-budgets-across-engines]]); the cancellation token and the lean-elpi slice size are not part of it. The default SHALL be 1,000,000 steps, no deadline, no answer limit and 10,000,000 versions. A solve for a Call of a query SHALL draw on the run's budget, not a fresh one.
Verification: unit.

#### Scenario: Default budget
- **WHEN** `solve` is called with the default `Budget`
- **THEN** its step limit is 1,000,000, its version limit 10,000,000, and it has no deadline and no answer limit

### Requirement: Slice size changes nothing
lean-elpi SHALL run in slices of a configured size, by default 10,000 steps. The last slice SHALL run `min(slice, limit − used)` steps, so slice size SHALL change neither the answers, nor the outcome, nor the steps used ([[tg.md/adr/0074-budgets-across-engines]]).
Verification: integration (slice-size independence of answers and outcome).

#### Scenario: Slices do not change answers
- **WHEN** one lean-elpi goal is solved with slices of 1, 100 and 10,000 steps and a step limit large enough to finish
- **THEN** the three answer sets are equal

#### Scenario: Step limit not a multiple of the slice size
- **GIVEN** a lean-elpi goal that needs 10,500 steps to finish, and another that needs 9,500
- **WHEN** each is solved with a step limit of 10,000 and slices of 1,000, 3,000 and 6,000 steps
- **THEN** the first is exhausted after exactly 10,000 steps and the second is complete, with every slice size, and the answers and steps used are equal across slice sizes

### Requirement: Budget steps
On lean-elpi a step SHALL be one unit of fuel. On Datalog a step SHALL be one derived tuple, one version received from the view, or one `Typer` call; these counts are not replayable across engine versions and SHALL NOT decide a certified-checking outcome ([[tg.md/adr/0074-budgets-across-engines]]). A solve SHALL never take a step beyond its step limit: it ends `exhausted` when it would need one.
Verification: unit (step accounting on both engines).

#### Scenario: Step limit on Datalog
- **GIVEN** a goal whose evaluation derives 50,000 tuples
- **WHEN** it is solved on Datalog with a step limit of 10,000
- **THEN** the solve returns outcome exhausted, with steps used equal to 10,000

#### Scenario: Scans count as steps
- **GIVEN** a goal `p X :- el X _ Person _ _, not (q X).` over 20,000 Persons, where `q` derives nothing
- **WHEN** it is solved on Datalog with a step limit of 10,000
- **THEN** the solve returns outcome exhausted, although no tuple of `q` was derived

### Requirement: Cancellation
A caller SHALL be able to cancel a solve from another thread through its cancellation token. The token and the deadline SHALL be checked between lean-elpi slices, and on Datalog at least every 4,096 steps and every 1,024 versions received. A cancelled solve SHALL return outcome cancelled and release its worker; lean-elpi drops it by not resuming.
Verification: integration (cancel from a second thread).

#### Scenario: Cancel a running solve
- **GIVEN** a lean-elpi solve that would not terminate
- **WHEN** another thread cancels its token
- **THEN** `solve` returns outcome cancelled, and the worker accepts a new solve

### Requirement: Solve outcomes
`Solutions` SHALL carry one outcome, named as the query capability names run outcomes: `complete`, `truncated` (answer limit reached), `exhausted` (step limit, version limit or deadline reached), `cancelled` or `failed(StoreError)` (a read through the view failed). When several apply, the first in the order failed, cancelled, exhausted, truncated, complete SHALL win ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]).
Verification: unit; integration (fault injection).

#### Scenario: Answer limit
- **WHEN** a goal with 100 answers is solved with an answer limit of 10
- **THEN** 10 distinct answers are returned with outcome truncated

### Requirement: Partial answers
A lean-elpi solve that is not complete SHALL return the answers emitted so far, each in the complete answer set. An exhausted, cancelled or failed Datalog solve SHALL return no answers, since an unfinished stratum cannot support a `not` above it.
Verification: differential; integration (fault injection).

#### Scenario: Partial lean-elpi answers are sound
- **WHEN** a lean-elpi solve reaches its step limit after 3 answers
- **THEN** the outcome is exhausted, and the 3 answers are in the answer set of the same goal on Datalog

#### Scenario: Store fault
- **GIVEN** a view whose `scan` returns a storage fault on its fifth call
- **WHEN** a goal that scans more than five times is solved on each reasoner
- **THEN** the outcome is `failed` carrying the fault; the Datalog solve returns no answers, and the lean-elpi solve returns only answers emitted before the fault

### Requirement: Reasoning errors
`solve` SHALL fail only with `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound`, `external-under-negation`, `engine`, `host` or `runtime`, each naming the predicate, clause or element concerned. A store fault is not an error: it ends the solve with outcome `failed` ([[openspec:reasoning#Solve outcomes]]).
Verification: unit (one test per error kind on each reasoner that can raise it).

#### Scenario: Unknown predicate
- **WHEN** a goal Calls an element that has no visible clause
- **THEN** `solve` fails with `unknown-predicate` naming that element

#### Scenario: Unknown predicate is reported on both reasoners
- **WHEN** a goal Calls an element with no visible clause, once routed to datalog and once forced to lean-elpi
- **THEN** both fail with `unknown-predicate` naming that element

### Requirement: Undecodable clauses fail the solve
A stored clause of a collected predicate, or one whose head does not read, that does not decode SHALL fail the solve with `engine`, the codec error code and the clause's id. A clause whose head (read before decoding) Calls `of` or another home's predicate SHALL NOT fail a solve. The error is an outcome `error`, not a fault ([[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]).
Verification: unit (a hand-built store with a corrupt `q:Clause`); differential.

#### Scenario: Corrupt stored clause
- **GIVEN** a predicate p in library L with one clause whose body positions are not 1..n
- **WHEN** a goal calling p is solved on either reasoner
- **THEN** the solve fails with `engine`, the code `malformed-node` and the clause's id, and the store is unchanged

### Requirement: Router notes
Router findings SHALL be notes returned with the plan, never errors, and the notes SHALL be exactly: a fragment reason ([[openspec:reasoning#Fragment reasons]]), `floundering-risk`, `not-stratified`, `foreign-clause` and `typing-clause-ignored`, each naming the clause, predicate or cycle concerned.
Verification: unit (one test per note).

#### Scenario: A note does not fail the solve
- **GIVEN** `win X :- move X Y, not (win Y).` over acyclic `move` data
- **WHEN** `win X` is solved
- **THEN** the router returns the note `not-stratified`, and `solve` returns its answers with outcome complete

### Requirement: Lean runtime threading
Every call into the Lean runtime SHALL run on a dedicated pool of OS threads registered with Lean once, owned by `metastrudel-lean-sys`, by default `min(4, available cores)`. A lean-elpi solve SHALL stay on one worker, with its suspended query in a Lean-side handle table; only a `u64` handle crosses the ABI. Host predicates SHALL run on that worker ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]).
Verification: integration; benchmark.

#### Scenario: More solves than workers
- **GIVEN** a pool of 4 workers
- **WHEN** 16 solves are started at once
- **THEN** all 16 complete with the answers each gets alone

### Requirement: Commit path has a reserved worker
One worker of the Lean pool SHALL be reserved for commit-path checks and codec calls, which include rule-base decoding for both routes. The deadline and the cancellation token of a solve SHALL cover its wait for a worker ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]).
Verification: integration.

#### Scenario: Commit path is not starved
- **GIVEN** a pool of 4 workers and 3 offline solves that run for minutes
- **WHEN** a commit-path check asks for a worker
- **THEN** it runs on the reserved worker without waiting for an offline solve

#### Scenario: Deadline covers the wait
- **GIVEN** every worker busy with a long solve
- **WHEN** a solve with a deadline 100 ms away is started
- **THEN** it ends exhausted by the deadline without having run a slice

### Requirement: FFI boundary safety
A Rust panic inside a host predicate SHALL be caught at the boundary and turned into a host error for that call, which fails the solve with `host`; it SHALL never unwind into Lean. A Lean `IO` or `Except` error in a solve SHALL return `runtime` or `engine` and SHALL leave the worker usable. Payloads SHALL cross the ABI as byte buffers.
Verification: integration (a view that panics on its third scan; the next solve on the same worker succeeds).

#### Scenario: Panicking view
- **GIVEN** a view whose `scan` panics on the third call
- **WHEN** a lean-elpi goal makes four scans
- **THEN** `solve` fails with `host`, and the next solve on that worker succeeds

### Requirement: Lean shells have no partial accessors
`Elpi/*.lean` SHALL NOT use `panic!`, `get!`, `[i]!` or other partial accessors, because a compiled Lean panic returns a default value instead of an error. Stack overflow and running out of memory in Lean abort the process; this is documented, and each worker SHALL start with a stack of at least 64 MiB.
Verification: unit (a source check).

#### Scenario: No partial accessors in the shells
- **WHEN** the source check runs over `lean/Metastrudel/Elpi/`
- **THEN** it finds no `panic!`, `get!` or `[i]!`, and it fails on an inserted `xs[0]!`

### Requirement: Derived typing predicate
The shipped builtin `of` (what `p X` Calls) SHALL be M1's derived typing: `of S X T` SHALL hold exactly when `Typed holdsNone V M M X T` ([[openspec:typing#Derived typing]], [[tg.md/adr/0007-one-declared-type]]), with V the solve's view and M the Context of the scope S (also the carrier). It covers declared types, `sub_of`, the Parameters M binds through its `conforms_to` Bindings, Primitives and refinements.
Verification: proof (`of_iff`, through M1's `typed_check_iff`); differential.

#### Scenario: Subtype counts
- **GIVEN** Employee `sub_of` Person and alice of declared type Employee, a member of team42
- **WHEN** `person X` is solved in scope team42
- **THEN** alice is an answer

#### Scenario: Parameter typed through the scope's Binding
- **GIVEN** Team with the Parameter Agent, team42 `conforms_to` Team with the Binding Agent → Person, team7 `conforms_to` Team with the Binding Agent → Robot, and alice of declared type Person
- **WHEN** `agent X` is solved in scope team42, in scope team7 and in scope All
- **THEN** alice is an answer in team42 only

#### Scenario: Value typed by a refinement
- **GIVEN** Age `refines` Int with `min_value` Int 0 and `max_value` Int 150, the clause `adult_age N :- age N, 18 =< N.`, and a view whose stored Int Values are Int 0 and Int 150 (the objects of Age's refinement Links), Int 30 and Int 151
- **WHEN** `age N` is solved with N bound to Int 30, then to Int 151, and `adult_age N` is solved with N unbound
- **THEN** the first holds, the second fails, and the answers of `adult_age N` are exactly Int 18 (a constant of the rule base), Int 30 and Int 150

### Requirement: Typing predicate scope and domain
`of` SHALL NOT require X to be a member of the scope: a Context types an Element outside it as the typing checker does ([[tg.md/adr/0007-one-declared-type]]); a goal that wants members adds a Match such as `el X _ _`. In scope All, M SHALL be Root ([[openspec:reasoning#Typing in scope All is typing in Root]]); in a scope that is not a Context, `of` has no answers. An unbound X SHALL range over the active domain.
Verification: proof (`of_iff`, `answers_adom`); differential.

#### Scenario: Non-member is typed by its declared type
- **GIVEN** bob of declared type Person, visible in the view and not a member of team42
- **WHEN** `person X` is solved in scope team42, and `person X, el X _ _` is solved in scope team42
- **THEN** bob is an answer of the first goal and not of the second

#### Scenario: Unbound element ranges over the active domain
- **GIVEN** a goal `int X` with no constant, and a view whose only stored Int Values are Int 1 and Int 2
- **WHEN** `int X` is solved in scope All
- **THEN** the answers are exactly Int 1 and Int 2

### Requirement: Typing in scope All is typing in Root
In scope All, `of` SHALL judge in Root, which has no `conforms_to` Link: refinements are evaluated over Root's members and no other Context's Bindings apply. A goal that needs a Context's Bindings is scoped to it ([[tg.md/adr/0091-typing-in-scope-all-is-typing-in-root]]).
Verification: proof (`of_iff` with `scopeCtx .all = rootId`); unit (a `#guard`).

#### Scenario: Typing in All is typing in Root
- **GIVEN** the Parameter Agent of Team, team42 `conforms_to` Team binding Agent → Person, and alice of declared type Person
- **WHEN** `agent X` is solved in scope All, and `team42 |- agent X` is solved in scope All
- **THEN** the first has no answer, and the second has alice

### Requirement: Typing clauses do not extend the typing predicate
A stored clause whose head Calls `of` SHALL NOT extend `of`: rule bases collect `q:Pred` clauses only, so `of` stays `Typed` and queries agree with the checker. Such a clause, homed in a library whose predicates the rule base reads, is found by its head alone, never decoded and never fails a solve; it SHALL be reported with a `typing-clause-ignored` note naming its home and `q:Clause` id. User typing rules are M6's.
Verification: proof (`ruleBase_home`, `of_iff`); unit.

#### Scenario: Typing clause is not collected
- **GIVEN** library L holding the clause `staff X :- active_agent X.` and a clause whose head Calls `of` with type `active_agent`
- **WHEN** `staff X` is solved
- **THEN** the `of`-headed clause is not in the rule base, the router reports `typing-clause-ignored` naming it, and the answers are those of `Typed` alone

### Requirement: External refinements in the typing predicate fail closed
`of` SHALL judge every External predicate as not holding (`holdsNone`), before and after M6, whether or not an ElpiChecker is configured and whatever Verdicts exist; a query that wants verdicts reads the `chk:Ledger` ([[tg.md/adr/0071-of-is-fail-closed-after-m6]], [[tg.md/adr/0039-external-refinements-fail-closed]]). So a positive `of` never claims a type the predicate could refuse.
Verification: proof (`of_ext_sound`); unit (`#guard` on a hand-built view).

#### Scenario: External refinement is not assumed
- **GIVEN** a hand-built view in which Email refines Str with `External(validEmail, commit)`
- **WHEN** `email X` and `str X` are evaluated by `Datalog.lean` with X bound to Str "a@b.c"
- **THEN** `email X` fails and `str X` holds, while M1's FastChecker on the same view reports no violation and lists validEmail as deferred

### Requirement: External refinements under negation are refused
Fail-closed holds for positive occurrences only. `solve` SHALL fail with `external-under-negation` when a `not` in the rule base or the goal reaches, directly or through Calls, a Call of `of` whose type has, in the view, an External refinement on itself or on a type it refines ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]).
Verification: proof (`extUnderNeg_check_iff`); unit (`#guard` on a hand-built view).

#### Scenario: External refinement under negation is refused
- **GIVEN** the same view and the clause `suspicious X :- str X, not (email X).`
- **WHEN** `suspicious X` is solved
- **THEN** `solve` fails with `external-under-negation` naming `suspicious` and Email, and returns no answer

### Requirement: Typing predicate evaluation
`of` SHALL route to `datalog` as a leaf SCC. The Datalog engine SHALL compute its rows with M1's Rust `typed` through a `Typer` trait in `metastrudel-core`, which `metastrudel-types` implements and `metastrudel-engine` supplies, calling it at most once per (scope, element, type) in a solve. lean-elpi SHALL reach `of` only through `metastrudel.call`.
Verification: differential (generated views with `sub_of`, Bindings and refinements); integration.

#### Scenario: lean-elpi asks Datalog for of
- **GIVEN** `safe X :- person X, pi y\ (trusted y => reach X y).` routed to lean-elpi
- **WHEN** `safe X` is solved in scope team42
- **THEN** `person X` is answered through `metastrudel.call` from the Datalog engine's `of` relation in team42

### Requirement: Typer takes an explicit External judgment
`Typer::typed` SHALL take an explicit External judgment. `of` SHALL pass `holdsNone`, while the FastChecker passes `holdsAll` with deferral ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]).
Verification: unit (a hand-built Rust view with an External predicate).

#### Scenario: Rust Typer fails closed on an External predicate
- **GIVEN** a hand-built Rust view in which Email refines Str with an External predicate, and Str "a@b.c"
- **WHEN** the Datalog engine evaluates `email X` with X bound to Str "a@b.c", and the FastChecker's `typed` is called with `holdsAll` on the same view
- **THEN** `email X` fails, and the FastChecker's call holds

### Requirement: lean-elpi host API change
Metastrudel SHALL propose to lean-elpi, and depend on a release with, `Elpi.Host.declareHost`, a `HostFn` type (predicate name and argument terms to `IO` rows or an error) and `runSliceIO` (a fuel slice with host predicates, slice-size independent like `runSlice`), and SHOULD propose `loadAst`. Until then its lean-elpi half SHALL NOT use lean-elpi internals ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]).
Verification: unit (import check); integration.

#### Scenario: Host predicate inside a slice
- **WHEN** a goal that calls `metastrudel.scan` is run with `runSliceIO` in slices of 1 step
- **THEN** it returns the same solutions in the same order as one slice with the whole budget

### Requirement: Reasoning over a post-delta view
The lean-elpi reasoner SHALL accept any read view, including the kernel's post-delta view during a commit, and SHALL accept rule bases that are not reachable from a stored goal (a set of clauses loaded by a checker), so that a checker can run typing rules at commit time within a budget. It SHALL NOT write, and it SHALL NOT keep the view after `solve` returns.
Verification: integration (a test checker solves a goal against the post-delta view of a commit and vetoes it).

#### Scenario: Test checker uses the post-delta view
- **GIVEN** a test checker that solves `bad X` on lean-elpi against the post-delta view
- **WHEN** a delta asserts an element for which `bad` holds
- **THEN** the checker sees the asserted element, returns a violation, and the commit is rejected

### Requirement: Reasoning test vectors
`metastrudel-ref` SHALL generate `testvectors/v1/reasoning/`, one vector per scenario a reference can decide, holding the commits, rule set, goal, scope, as-of, routes, strata, notes and expected answer set, in format 1. Both reasoners SHALL replay every vector they can route.
Verification: differential (replay); a determinism check of `metastrudel-ref gen`.

#### Scenario: Corpus replay
- **WHEN** the reasoning vectors are replayed on the Datalog engine and on lean-elpi
- **THEN** every answer set equals the vector's, except where lean-elpi is exhausted, in which case its answers are a subset

### Requirement: Steps used are reported
`Solutions` SHALL report the steps the solve used, counted in the units of [[openspec:reasoning#Budget steps]]. On lean-elpi the steps used SHALL depend only on the rule base, the goal, the scope, the view and the step limit, never on the slice size or the pool size, so the certified checker can record them.
Verification: integration (steps used across slice sizes 1, 64 and 10,000, and pool sizes 1 and 4).

#### Scenario: Steps used do not depend on slicing
- **WHEN** one lean-elpi goal is solved with slices of 1, 64 and 10,000 steps
- **THEN** the three solves report the same steps used and the same outcome

### Requirement: LF solve session
`Elpi/Solve.lean` SHALL accept extra lean-elpi units at `start`, and SHALL offer an LF solve: for a goal under an LF signature loaded as such units, it returns the first answer with its proof term and the host-predicate judgments (leaves) the proof used, within the same budget and step accounting as any lean-elpi solve. Certified checking builds Certificates on it.
Verification: integration (a test LF unit proves one judgment over a hand-built view).

#### Scenario: Proof term with its leaves
- **GIVEN** a test LF unit declaring `reach` over the host judgment `link`, and a view with `depends_on` Links a→b and b→c
- **WHEN** `reach a c` is solved as an LF solve
- **THEN** the session returns one answer, a proof term, and the two `link` judgments it used as leaves

### Requirement: Open proofs are tracked
A Lean statement of the reasoning semantics that is not proved SHALL be a `sorry` counted in `lean/.sorry-baseline`, and the build SHALL fail when the count grows or an `axiom` is declared under `lean/Metastrudel` ([[tg.md/adr/0020-identifier-space]]). Each open statement SHALL be listed with the lemma it misses, and tests SHALL cover its behaviour.
Verification: unit (`scripts/sorry-count.sh`).

#### Scenario: The sorry count cannot grow unnoticed
- **GIVEN** a baseline of 5 and a new `sorry` in `lean/Metastrudel`
- **WHEN** `scripts/sorry-count.sh` runs
- **THEN** it fails and names the count and the baseline

#### Scenario: An axiom is refused
- **WHEN** a file under `lean/Metastrudel` declares an `axiom`
- **THEN** `scripts/sorry-count.sh` fails and prints the declaration
