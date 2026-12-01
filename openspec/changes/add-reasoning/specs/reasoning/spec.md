# Spec Delta

## Purpose

Defines how Metastrudel answers Calls of rule-defined predicates: the Datalog fragment and its least-fixpoint semantics in `Datalog.lean`, static routing of each predicate SCC to one of exactly two engines (the native semi-naive Datalog engine and lean-elpi), the agreement law between them, the `Reasoner` interface, budgets, cancellation and errors, and how scope and as-of apply to derived facts. The Lean semantics is normative; both engines must agree with it.

## ADDED Requirements

### Requirement: Reasoner interface
`metastrudel-core` SHALL define a `Reasoner` trait whose `solve(rules, goal, scope, view, budget)` takes a rule base, one Call whose arguments are Terms or variables, a scope (a Context id or All), a `Sync` read view and a `Budget`, and returns `Solutions` (an answer set and a status) or a `ReasonError`. A reasoner SHALL read stored facts only through the view.
Verification: unit (one conformance suite, run on both reasoners).

#### Scenario: One call, both reasoners
- **GIVEN** a rule base defining `reach X Y` and a view holding three `depends_on` Links in team42
- **WHEN** `solve` is called on each reasoner with `reach a Y`, scope team42 and the same view
- **THEN** both return `Solutions` with status complete and the same answer set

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
The clauses of a rule-defined predicate p SHALL be the `q:Clause` elements visible in the view whose head Calls p (a `q:Pred`, [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]) and whose home is p's home; a clause homed elsewhere SHALL NOT extend p. The rule base of a goal SHALL hold the clauses of every predicate reachable from it through Calls ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]).
Verification: proof (`ruleBase_home`); differential.

#### Scenario: A clause in another library is ignored
- **GIVEN** predicate `reach` homed in library L1 with two clauses in L1, and a third clause with head `reach` homed in library L2
- **WHEN** the rule base of `reach a Y` is collected
- **THEN** it holds the two clauses from L1 only, and the router reports `foreign-clause` for the clause in L2

#### Scenario: Reachable predicates only
- **GIVEN** `reach` calls `step`, and an unrelated predicate `other` homed in the same library
- **WHEN** the rule base of `reach a Y` is collected
- **THEN** it holds the clauses of `reach` and `step` and none of `other`

### Requirement: Rule sets read the caller's scope
When a predicate is called in scope S, every Match in its clauses SHALL read the members of S, or every visible element when S is All. A Call in two scopes asks two questions, whose answers MAY differ. The home of a rule set SHALL NOT change which facts it reads ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]).
Verification: proof (`answers_scope_local`: answers in scope `ctx m` depend only on m's members and on the typing predicate `of` in m); differential.

#### Scenario: Same call, two scopes
- **GIVEN** `reach` homed in library L, a `depends_on` Link from a to b homed in team42, and none in team7
- **WHEN** `reach a Y` is solved in scope team42 and in scope team7
- **THEN** the answer in team42 is `Y = b`, and the answer set in team7 is empty

#### Scenario: Members include Membership objects
- **GIVEN** alice homed in Root and a Membership Link from team42 to alice
- **WHEN** a clause `here X :- el X _ _.` is called in scope team42
- **THEN** alice is an answer

### Requirement: Scoped goals in clauses
A goal `M |- G` inside a clause SHALL evaluate G, including its Calls, in scope M alone ([[tg.md/adr/0046-scopes-do-not-accumulate]]). M SHALL be bound when the goal is reached; a scope that is a Value or not a Context in the view SHALL have no members, as in the query semantics.
Verification: proof (the `scoped` case of `tp` in `Datalog.lean`, covered by `answers_scope_local`); differential.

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

### Requirement: Ordered safety
In stored (`q:pos`) order, every variable that a `not` shares with goals outside it, every variable of `!=`, `<` and `=<`, and the scope of every `M |- G`, SHALL be bound by an earlier positive goal, and every head variable by some positive goal. Otherwise the clause is outside the fragment, with a `floundering-risk` note if reordering would make it safe ([[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]).
Verification: proof (`orderedSafe_check_iff`); differential.

#### Scenario: Negation after its binder is safe
- **WHEN** `p X :- r X, not (q X).` is checked
- **THEN** it is safe

#### Scenario: Negation before its binder is outside the fragment
- **WHEN** `p X :- not (q X), r X.` is checked
- **THEN** it is outside the fragment, and the router reports `floundering-risk` naming the clause and X

#### Scenario: Unbound head variable
- **WHEN** `p X Y :- r X.` is checked
- **THEN** it is outside the fragment, with reason `unsafe-head` naming Y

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
Verification: proof (`answers_adom`, and the naive evaluator is a total function with a fuel bound equal to the number of possible tuples, `naive_fuel_enough`).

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
`metastrudel-reason-datalog` SHALL evaluate `datalog` SCCs stratum by stratum with semi-naive iteration: in each round every clause joins with at least one goal from the previous round's new facts. It SHALL read facts only by scans with `member_of` set to the scope, and SHALL evaluate each (predicate, scope) at most once per solve.
Verification: differential; unit (a firing counter).

#### Scenario: Long chain
- **GIVEN** a chain of 1,000 `depends_on` Links in one Context
- **WHEN** `reach X Y` is solved
- **THEN** it returns 500,500 answers, and the number of rule firings is at most the number of answers plus the number of Links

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
A `lean-elpi` SCC SHALL call a `datalog` predicate through the host predicate `metastrudel.call` (predicate, scope, arguments), answered with the matching rows of its relation, computed at most once per (predicate, scope) in a solve. The Datalog engine SHALL never call lean-elpi.
Verification: integration (evaluation counter); proof (`route_downward_closed`).

#### Scenario: Relation computed once
- **GIVEN** `safe` on lean-elpi calls `reach` (on datalog) 50 times in scope team42
- **WHEN** `safe X` is solved
- **THEN** the Datalog engine evaluates `reach` in team42 once

### Requirement: Value comparisons agree across engines
The fragment's comparisons `=`, `!=`, `<` and `=<` SHALL mean what they mean in the query semantics: `<` and `=<` hold only between Values of one Primitive, in its order, and are false otherwise. lean-elpi SHALL evaluate `<` and `=<` through the host predicates `metastrudel.lt` and `metastrudel.le`, built on the same Lean function, never with its native `<`.
Verification: proof (`Datalog.lean` and `Elpi/Builtins.lean` call M3's `cmp`); differential.

#### Scenario: Dec compares by value
- **WHEN** `lt (dec 1.5) (dec 10)` is evaluated on both engines
- **THEN** both succeed

#### Scenario: Cross-primitive comparison
- **WHEN** `int 5 < dec 1.0` is evaluated on both engines
- **THEN** both fail, because the two Values have different Primitives

### Requirement: Budgets
Every solve SHALL run within a `Budget`: a step limit, a lean-elpi slice size, an optional deadline, an optional answer limit and an optional cancellation token. The default SHALL be 1,000,000 steps, slices of 10,000 steps, no deadline and no answer limit. Slice size SHALL NOT change the answers.
Verification: unit; integration (slice-size independence).

#### Scenario: Slices do not change answers
- **WHEN** one lean-elpi goal is solved with slices of 1, 100 and 10,000 steps and a step limit large enough to finish
- **THEN** the three answer sets are equal

### Requirement: Budget steps
On lean-elpi a step SHALL be one unit of fuel, and the budget, deadline and token SHALL be checked between slices. On Datalog a step SHALL be one derived tuple, duplicates included, checked at least every 4,096 steps and between rounds.
Verification: unit (step accounting on both engines).

#### Scenario: Step limit on Datalog
- **GIVEN** a goal whose evaluation derives 50,000 tuples
- **WHEN** it is solved on Datalog with a step limit of 10,000
- **THEN** the solve returns outcome exhausted after at most 14,096 steps

### Requirement: Cancellation
A caller SHALL be able to cancel a solve from another thread through the budget's token. A cancelled solve SHALL return outcome cancelled within one slice on lean-elpi and within 4,096 steps on Datalog, and SHALL release its worker. lean-elpi needs no flag: the solve is dropped by not resuming.
Verification: integration (cancel from a second thread).

#### Scenario: Cancel a running solve
- **GIVEN** a lean-elpi solve that would not terminate
- **WHEN** another thread cancels its token
- **THEN** `solve` returns outcome cancelled, and the worker accepts a new solve

### Requirement: Solve outcomes
`Solutions` SHALL carry one outcome, named as the query capability names run outcomes: `complete`, `truncated` (answer limit reached), `exhausted` (step limit or deadline reached) or `cancelled`. A lean-elpi solve that is not complete SHALL return the answers found so far, each in the complete answer set. An exhausted or cancelled Datalog solve SHALL return no answers, since an unfinished stratum cannot support a `not` above it.
Verification: differential; unit.

#### Scenario: Partial lean-elpi answers are sound
- **WHEN** a lean-elpi solve reaches its step limit after 3 answers
- **THEN** the outcome is exhausted, and the 3 answers are in the answer set of the same goal on Datalog

#### Scenario: Answer limit
- **WHEN** a goal with 100 answers is solved with an answer limit of 10
- **THEN** 10 distinct answers are returned with outcome truncated

### Requirement: Reasoning errors
`solve` SHALL fail only with `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound`, `store` (a read through the view failed), `engine`, `host` or `runtime`, each naming the predicate, clause or element concerned. Fragment, safety, stratification and foreign-clause findings SHALL be router notes, never errors.
Verification: unit (one test per error kind on each reasoner that can raise it).

#### Scenario: Unknown predicate
- **WHEN** a goal Calls an element that has no visible clause
- **THEN** `solve` fails with `unknown-predicate` naming that element

#### Scenario: Store fault
- **GIVEN** a view whose `scan` returns a storage fault
- **WHEN** a goal that scans is solved on either reasoner
- **THEN** `solve` fails with `store`, carrying the fault

### Requirement: Lean runtime threading
Every call into the Lean runtime SHALL run on a dedicated pool of OS threads registered with Lean once, by default `min(4, available cores)`. A lean-elpi solve SHALL stay on one worker, with its suspended query in a Lean-side handle table; only a `u64` handle crosses the ABI. Host predicates SHALL run on that worker ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]).
Verification: integration; benchmark.

#### Scenario: More solves than workers
- **GIVEN** a pool of 4 workers
- **WHEN** 16 solves are started at once
- **THEN** all 16 complete with the answers each gets alone

### Requirement: FFI boundary safety
A Rust panic inside a host predicate SHALL be caught at the boundary and turned into a host error for that call, which fails the solve with `host`; it SHALL never unwind into Lean. A Lean error or panic in a solve SHALL return `runtime` or `engine` and SHALL leave the worker usable. Payloads SHALL cross the ABI as byte buffers.
Verification: integration (a view that panics on its third scan; the next solve on the same worker succeeds).

#### Scenario: Panicking view
- **GIVEN** a view whose `scan` panics on the third call
- **WHEN** a lean-elpi goal makes four scans
- **THEN** `solve` fails with `host`, and the next solve on that worker succeeds

### Requirement: Derived typing predicate
The shipped builtin `of` (what `p X` Calls) SHALL be M1's derived typing: `of S X T` SHALL hold exactly when `Typed holdsNone V M X T` ([[openspec:typing#Derived typing]], [[tg.md/adr/0007-one-declared-type]]), with V the solve's view and M the scope (the run's scope for `q.here`). It covers declared types, `sub_of`, the Parameters M binds through its `conforms_to` Bindings, Primitives and refinements.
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
- **GIVEN** Age `refines` Int with `min_value` Int 0 and `max_value` Int 150, the clause `adult_age N :- age N, 18 =< N.`, and a view whose only stored Int Values are Int 30 and Int 151
- **WHEN** `age N` is solved with N bound to Int 30, then to Int 151, and `adult_age N` is solved with N unbound
- **THEN** the first holds, the second fails, and the answers of `adult_age N` are exactly Int 18 (a constant of the rule base) and Int 30

### Requirement: Typing predicate scope and domain
`of` SHALL NOT require X to be a member of the scope: a Context types an Element outside it as the typing checker does ([[tg.md/adr/0007-one-declared-type]]); a goal that wants members adds a Match such as `el X _ _`. In scope All, M SHALL be Root, which has no `conforms_to` Link; in a scope that is not a Context, `of` has no answers. An unbound X SHALL range over the active domain.
Verification: proof (`of_iff`, `answers_adom`); differential.

#### Scenario: Non-member is typed by its declared type
- **GIVEN** bob of declared type Person, visible in the view and not a member of team42
- **WHEN** `person X` is solved in scope team42, and `person X, el X _ _` is solved in scope team42
- **THEN** bob is an answer of the first goal and not of the second

#### Scenario: Unbound element ranges over the active domain
- **GIVEN** a goal `int X` with no constant, and a view whose only stored Int Values are Int 1 and Int 2
- **WHEN** `int X` is solved in scope All
- **THEN** the answers are exactly Int 1 and Int 2

### Requirement: Typing clauses do not extend the typing predicate
A stored clause whose head Calls `of` SHALL NOT extend `of`: a rule base collects clauses of `q:Pred` predicates only, so `of` stays equal to `Typed` and queries agree with the typing checker. User typing rules are M6's.
Verification: proof (`ruleBase_home`, `of_iff`); unit.

#### Scenario: Typing clause is not collected
- **GIVEN** a stored clause whose head Calls `of` with type `active_agent`
- **WHEN** `active_agent X` is solved
- **THEN** the clause is not in the rule base, and the answers are those of `Typed` alone

### Requirement: External refinements in the typing predicate fail closed
`of` SHALL judge every External predicate as not holding (`holdsNone`), so it never claims a type that the predicate could refuse, and its answers SHALL NOT depend on whether an ElpiChecker is configured ([[tg.md/adr/0039-external-refinements-fail-closed]], [[tg.md/adr/0060-commit-mode-fails-closed]]). M1 to M5 store no External predicate, so on stored data `of` equals `Typed ext` for every `ext`.
Verification: proof (`of_ext_sound`); unit (`#guard` on a hand-built view).

#### Scenario: External refinement is not assumed
- **GIVEN** a hand-built view in which Email refines Str with `External(validEmail, commit)`
- **WHEN** `email X` and `str X` are evaluated by `Datalog.lean` with X bound to Str "a@b.c"
- **THEN** `email X` fails and `str X` holds, while M1's FastChecker on the same view reports no violation and lists validEmail as deferred

### Requirement: Typing predicate evaluation
`of` SHALL route to `datalog` as a leaf SCC. The Datalog engine SHALL compute its rows with M1's Rust `typed`, the mirror of `typedB`, through a `Typer` trait in `metastrudel-core` that `metastrudel-types` implements and `metastrudel-engine` supplies, so reasoning crates depend only on the core. lean-elpi SHALL reach `of` only through `metastrudel.call`.
Verification: differential (generated views with `sub_of`, Bindings and refinements); integration.

#### Scenario: lean-elpi asks Datalog for of
- **GIVEN** `safe X :- person X, pi y\ (trusted y => reach X y).` routed to lean-elpi
- **WHEN** `safe X` is solved in scope team42
- **THEN** `person X` is answered through `metastrudel.call` from the Datalog engine's `of` relation in team42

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
