# Spec Delta

## Purpose

Defines how Metastrudel answers queries that contain no Call: the meaning of a query as a set of Answers in a scope and as of one view, its Lean semantics, the planner and the executor that must agree with it, and the tests that hold Rust to the Lean reference (`metastrudel-ref`).

## ADDED Requirements

### Requirement: Accepted query form
The engine SHALL run one clause of a decoded program ([[openspec:query-codec#Decoded query interface]]). Its head's distinct variables are the answer variables. Its body's goals SHALL be Matches, comparisons (Calls of the builtins `=`, `!=`, `<`, `=<`), negations, scoped conjunctions `M |- G` and other Calls. The run gives the scope (default All), written `q.here`.
Verification: proof by construction (`Eval.Goal`); unit.

#### Scenario: Default scope is All
- **WHEN** a query runs and the run gives no scope
- **THEN** its scope is All

#### Scenario: Comparison builtin becomes a comparison
- **WHEN** a decoded body holds the Call of the builtin `!=` on N and Str ""
- **THEN** the engine form holds the comparison `N != ""`, not a Call

### Requirement: Unsupported goals are refused
A decoded query that holds a disjunction, `pi`, `sigma`, `=>`, cut, an arithmetic builtin, a compound or λ-term, or a head argument that is not a variable SHALL be refused before planning with an `unsupported-goal` error that names it, and no view SHALL be opened.
Verification: unit (conversion from the `query-codec` form refuses each listed construct).

#### Scenario: Hypothetical goal is refused
- **WHEN** a decoded query whose body holds `G => H` is submitted
- **THEN** it is refused with an `unsupported-goal` error naming that goal, and no view is opened

### Requirement: Answers are sets
An Answer SHALL assign a Term to each answer variable of the query and to nothing else. The result of a query SHALL be the set of its Answers: a run SHALL return each Answer at most once, and the order in which it returns them SHALL NOT be part of the contract. See [[tg.md/adr/0045-query-answers-are-sets]].
Verification: proof (`eval_nodup`); differential (Rust answers have no repeats and equal the `metastrudel-ref` set).

#### Scenario: Two witnesses give one Answer
- **GIVEN** alice with two name Links, "Alice" and "Ally"
- **WHEN** the query with answer variable X and body `name X N` runs
- **THEN** alice is returned exactly once

### Requirement: Match semantics
A Match has five slots (id, home, type, subject, object), each a variable, a Term or `_`, an optional shape and a closure flag on the type slot. It SHALL hold for an assignment exactly when an Element visible in the view and in the Match's scope has every field equal to its slot: a variable takes the field's value, a Term must equal it, and `_` accepts any value.
Verification: proof (`mem_eval_iff`); differential.

#### Scenario: Shared variable joins two Matches
- **GIVEN** an owns edge e1 with owner alice and item laptop, and an owns edge e2 with owner bob and item phone
- **WHEN** the query with answer variables X, A and body `owner E X, item E A` runs
- **THEN** the Answers are exactly {X = alice, A = laptop} and {X = bob, A = phone}

#### Scenario: Subtype closure in the type slot
- **GIVEN** Employee `sub_of` Person, alice of type Person and bob of type Employee
- **WHEN** a Match with type Person and the closure flag runs, and then one without the flag
- **THEN** the first returns alice and bob, and the second returns only alice

### Requirement: Match field equality
An id field SHALL equal only the Term `Ref` of the same id, and a Value only an equal Value of the same Primitive. An Atom SHALL satisfy no Match whose subject or object slot holds a variable or a Term. With the closure flag, the type slot SHALL accept every declared type whose `sub_of` closure in the view contains the slot's type.
Verification: proof (`mem_eval_iff`); differential.

#### Scenario: Value slot does not match another Primitive
- **GIVEN** a Link age from alice to Int 1
- **WHEN** a query asks for Links of type age with object Dec 1.0
- **THEN** it has no Answer

#### Scenario: Variable in an id slot never takes a Value
- **GIVEN** a Link name from alice to Str "Alice"
- **WHEN** the query `name X N, el N _ _ _ _` runs (N in the id slot of the second Match)
- **THEN** it has no Answer

#### Scenario: Atom has no subject
- **GIVEN** the Atom alice
- **WHEN** the query `el alice _ _ S _` runs, with answer variable S
- **THEN** it has no Answer

### Requirement: Scope of a goal
Every goal SHALL be judged in exactly one scope: the scope of the innermost `M |- G` around it, or the run's scope when there is none. A negation SHALL be judged in the scope where it is written. See [[tg.md/adr/0046-scopes-do-not-accumulate]].
Verification: proof (`scope_innermost`; `scope_flatten`: a scoped conjunction has the Answers of its goals with the scope pushed onto each Match).

#### Scenario: Inner scope replaces the outer one
- **GIVEN** alice homed in team42 and not a member of team7
- **WHEN** the query `team42 |- (team7 |- (el alice _ _ _ _))` runs
- **THEN** it has no Answer

### Requirement: Members in a scope
In scope M, a Match SHALL see only Elements that are members of M in the view ([[openspec:kernel#Membership]]), including a Link whose subject or object is outside M when the Link itself is a member. In the scope All it SHALL see every visible Element ([[tg.md/adr/0028-global-view-is-a-scope]]).
Verification: proof (`mem_eval_iff`, with members given by the kernel's `memberB`); differential.

#### Scenario: Scoped query sees only members
- **GIVEN** Persons alice homed in team42, bob homed in team7, and carol homed in team7 and linked into team42 by a Membership Link
- **WHEN** the query `team42 |- (el X _ Person _ _)` runs, with answer variable X
- **THEN** the Answers are alice and carol

#### Scenario: Link member on an outside subject
- **GIVEN** dave homed in team7, and a name Link from dave to Str "Dave" homed in team42
- **WHEN** the query `team42 |- (name X N)` runs
- **THEN** it returns X = dave and N = "Dave"

### Requirement: Scope terms
A scope slot SHALL hold an id or a variable bound by goals outside the scoped conjunction. A scope that is a Value, or an id that is not a Context in the view, SHALL have no members.
Verification: proof (`mem_eval_iff`); differential.

#### Scenario: Scope from a variable
- **GIVEN** a depends_on edge E with a from Link to team42 and a to Link to team7, and the Person alice homed in team7
- **WHEN** the query `to E M, M |- (el X _ Person _ _)` runs, with answer variables M, X
- **THEN** it returns M = team7 and X = alice

#### Scenario: Value as a scope
- **GIVEN** a name Link from alice to Str "team42"
- **WHEN** the query `name alice M, M |- (el X _ _ _ _)` runs
- **THEN** it has no Answer

### Requirement: Negation is scoped absence
A negation `not G` SHALL be satisfied by an assignment exactly when no extension of it to the variables that occur only inside G satisfies G in the negation's scope and view. Whether the scope is a closed or an open Context SHALL NOT change the result. See [[tg.md/adr/0010-negation-is-scoped-absence]].
Verification: proof (`not_iff_absent`); differential.

#### Scenario: Absence within the scope
- **GIVEN** Persons alice and bob homed in team42, and a manager Link from alice to bob homed in team7
- **WHEN** the query `team42 |- (el X _ Person _ _, not (manager X Y))` runs, with answer variable X
- **THEN** the Answers are alice and bob

#### Scenario: Absence in All
- **GIVEN** the same graph
- **WHEN** the query `el X _ Person _ _, not (manager X Y)` runs in the scope All, with answer variable X
- **THEN** the only Answer is bob

#### Scenario: Open and closed contexts answer alike
- **GIVEN** two Contexts with the same members, one conforming to a Signature and one open
- **WHEN** the same negated query runs scoped to each
- **THEN** both give the same Answers

### Requirement: Comparisons
A comparison SHALL be judged on two bound slots. `=` and `!=` SHALL compare Terms by Term equality. `<` and `=<` SHALL hold only between two Values of the same Primitive, in that Primitive's order; between different Primitives, or when either side is an id, they SHALL be false.
Verification: proof (`cmp_iff`, one table lemma per operator); differential.

#### Scenario: Different Primitives are not ordered
- **WHEN** the comparison `Int 1 < Dec 2.0` is judged
- **THEN** it is false, and so is `Dec 2.0 < Int 1`

#### Scenario: Disequality filters empty names
- **GIVEN** name Links from alice to "Alice" and from bob to ""
- **WHEN** the query `name X N, N != ""` runs, with answer variables X, N
- **THEN** the only Answer is X = alice, N = "Alice"

### Requirement: Bound variables
A variable SHALL be bound in a conjunction C when it occurs in a Match of C, or in a Match of a scoped conjunction inside C (not crossing a negation), or when it is bound in the conjunction that contains C.
Verification: proof (`bound_check_iff`).

#### Scenario: Bound variables flow into a negation
- **WHEN** the body `name X N, not (manager X Y, Y != N)` is checked
- **THEN** X and N are bound inside the negation, and Y is bound only there

### Requirement: Safe queries
A query SHALL be safe when every answer variable is bound in the body; every variable of a comparison in C, and every scope variable in C, is bound in C; and every variable that a negation in C shares with the goals outside it is bound in C. An unsafe query SHALL be refused with an `unsafe-variable` error naming the first such variable in goal order, and no view SHALL be opened.
Verification: proof (`safe_check_iff`); unit (the Rust check refuses each scenario).

#### Scenario: Answer variable only under negation
- **WHEN** the query with answer variable Y and body `el X _ Person _ _, not (manager X Y)` is submitted
- **THEN** it is refused with `unsafe-variable` naming Y

#### Scenario: Comparison on an unbound variable
- **WHEN** the query `el X _ Person _ _, N != ""` is submitted
- **THEN** it is refused with `unsafe-variable` naming N

### Requirement: Calls need a reasoner
A query that contains a Call, including the typing predicate `of` that a unary surface atom `p X` stands for, SHALL be refused at planning with a `call-needs-reasoner` error naming the Call's predicate until a Reasoner is supplied (M4). The engine SHALL NOT answer a Call from declared types alone.
Verification: unit.

#### Scenario: Derived typing is refused
- **WHEN** a query whose body holds the Call `of M X Person` is planned with no Reasoner
- **THEN** planning fails with `call-needs-reasoner` naming `of`

### Requirement: Query time
A run SHALL take one as-of time (a transaction time, a bitemporal time, or now), open exactly one read view for it, resolving now once when the view opens, and judge every goal in that view. A transaction time after the last commit SHALL fail the run with the future-view error before any Answer. See [[tg.md/adr/0047-query-time-is-a-run-parameter]].
Verification: differential (as-of runs against `metastrudel-ref`); integration (one view per run).

#### Scenario: Query as of a past transaction time
- **GIVEN** alice asserted at tx t1 and retracted at tx t3
- **WHEN** the query `el X _ Person _ _` runs as of t2 (between t1 and t3) and as of now
- **THEN** the first run returns alice and the second does not

#### Scenario: Bitemporal query filters on valid time
- **GIVEN** a name Link on alice valid from March, asserted at tx t1
- **WHEN** the query `name alice N` runs with valid time February and tx time t1
- **THEN** it has no Answer

#### Scenario: Commit during a run is not seen
- **GIVEN** a run as of now that has returned some of its Answers
- **WHEN** a transaction that asserts a new Person commits, and the run continues
- **THEN** the run's Answers are exactly those of the view it opened, without the new Person

### Requirement: Answers as of the past are stable
For every transaction-time or bitemporal as-of time whose transaction time is no later than the last commit, the Answers of a query SHALL be unchanged by later commits.
Verification: proof (`eval_commit_past`, from `commit_monotone_time`).

#### Scenario: Later retract leaves a past run unchanged
- **GIVEN** the Answers A of a query as of tx t
- **WHEN** a later commit retracts an Element that one of the Answers used, and the query runs again as of t
- **THEN** its Answers equal A

### Requirement: Query arguments
A run MAY supply Terms for some answer variables. Its Answers SHALL be exactly the Answers of the query that agree with those Terms, and each SHALL still assign every answer variable.
Verification: proof (`eval_instantiate`).

#### Scenario: Owner given as an argument
- **GIVEN** the two owns edges of the Match semantics scenario
- **WHEN** the query with answer variables X, A runs with argument X = alice
- **THEN** the only Answer is {X = alice, A = laptop}

### Requirement: Lean query semantics
The Lean module `Eval.lean` SHALL define the Prop `IsAnswer g a s q τ` (graph, as-of, scope, query, Answer), the executable `eval g a s q` and the theorem `mem_eval_iff : Safe q → (τ ∈ eval g a s q ↔ IsAnswer g a s q τ)`, using only total definitions. `metastrudel-ref` SHALL answer queries with `eval`.
Verification: proof (`mem_eval_iff`, `eval_nodup`, `eval_sorted`).

#### Scenario: Reference agrees with the Prop
- **WHEN** `lake build` checks `Eval.lean`
- **THEN** `mem_eval_iff` is proved with no `sorry`, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Valid plans
A plan SHALL be the query's goals reordered within each conjunction, with an access path for each Match (a lookup by id, or a scan with the slots bound when it runs), such that every comparison, negation and scoped Match comes after the goals that bind its variables. The Lean check `planOk q p` SHALL accept exactly such plans.
Verification: proof (`planOk_check_iff`).

#### Scenario: Negation placed too early
- **WHEN** `planOk` is given a plan for `el X _ Person _ _, not (manager X Y)` that puts the negation first
- **THEN** it returns false

### Requirement: Plans preserve answers
Running any plan that `planOk` accepts SHALL give exactly the Answers of the query, whatever statistics produced it. See [[tg.md/adr/0048-statistics-are-advisory]].
Verification: proof (`plan_preserves_answers`: for a safe q and an accepted p, `run g a s p` and `eval g a s q` have the same members); differential (every Rust plan, from store estimates and from random estimates, passes `planOk` in `metastrudel-ref`, and its run equals `eval`).

#### Scenario: Two join orders, one answer set
- **WHEN** the query `owner E X, item E A` is planned once with item Links estimated rare and once with owner Links estimated rare
- **THEN** both plans pass `planOk`, and both runs return the same Answers

### Requirement: Planner order
The planner SHALL be a deterministic function of the query and the view's estimates. It SHALL build each conjunction greedily: place every comparison and negation as soon as its variables are bound; otherwise take, among the Matches whose scope is bound, the one with the least cost, breaking ties by goal position.
Verification: unit (golden plans for fixed estimates); differential (equal estimates give equal plans).

#### Scenario: Selective constant goes first
- **GIVEN** estimates of 100,000 for item Links and 10 for owner Links with object alice
- **WHEN** the query `item E A, owner E alice` is planned
- **THEN** the plan scans owner Links with object alice first, then item Links with subject E

#### Scenario: Ties keep goal order
- **GIVEN** equal estimates for two Matches with no bound slots
- **WHEN** the query is planned
- **THEN** the first Match in the query comes first in the plan

### Requirement: Planner cost and access paths
The cost of a Match SHALL be 1 when its id slot is bound; otherwise the least of e, the estimate of its pattern of constant slots, and, for each slot bound by an earlier variable, e divided by the distinct count of that slot's index key. A Match with a bound id slot SHALL run as a lookup; any other as a scan with every bound slot in its pattern.
Verification: unit (golden costs and access paths).

#### Scenario: Bound id becomes a lookup
- **WHEN** the query `name X N, el X _ _ _ _` is planned
- **THEN** the second Match runs as a lookup of X

### Requirement: Planning cost is bounded
Planning SHALL ask for the estimate of each Match at most once and for the distinct count of each index key at most once, and SHALL read no version other than what those estimates read ([[openspec:store#Planner statistics]]).
Verification: unit (a counting `Stats` and the store's versions-touched counter).

#### Scenario: Planning reads nothing
- **WHEN** a query of 8 Matches with no closure flag is planned against a view of the in-memory store
- **THEN** the versions-touched counter is unchanged, at most 8 estimates were asked, and at most 6 distinct counts

### Requirement: Executor streams answers
The executor SHALL return Answers one at a time as it finds them, pulling versions through streaming scans ([[openspec:store#Streaming scans]]), and SHALL NOT read a whole scan before returning an Answer its first versions yield. Apart from the Answers kept for duplicate removal, its memory SHALL be bounded by the plan's size.
Verification: integration (versions read before the first Answer on a 100,000-Element graph).

#### Scenario: First answer comes early
- **GIVEN** 100,000 Persons, none retracted
- **WHEN** the query `el X _ Person _ _` runs and its first Answer is taken
- **THEN** the store has read at most 66 versions

### Requirement: Run outcomes
A run SHALL end with exactly one outcome: truncated when it has returned as many Answers as its answer limit (it stops even if no further Answer exists); exhausted when it would have to receive a version beyond its version limit; cancelled; otherwise complete. Every run SHALL return only Answers of the query, and a complete run SHALL return all of them.
Verification: differential (inclusion, size and completeness against `metastrudel-ref`).

#### Scenario: Limit returns a subset
- **GIVEN** a query with 50 Answers
- **WHEN** it runs with an answer limit of 10
- **THEN** it returns 10 distinct Answers, each an Answer of the query, and ends truncated

#### Scenario: Limit above the answer count
- **WHEN** a query with 3 Answers runs with an answer limit of 10
- **THEN** it returns 3 Answers and ends complete

### Requirement: Run budgets
A run SHALL accept an optional answer limit and an optional limit on the versions it receives from the store, and SHALL never receive more versions than its version limit.
Verification: integration (a counting view wrapper).

#### Scenario: Version budget ends the run
- **GIVEN** a query whose plan scans 100,000 Persons
- **WHEN** it runs with a limit of 1,000 versions
- **THEN** it receives at most 1,000 versions and ends exhausted, never complete

### Requirement: Cancellation
A run SHALL take a cancellation flag and check it before each Answer and at least once every 1,024 versions received from the store. Once it sees the flag set, it SHALL return no further Answer and SHALL end cancelled.
Verification: integration (a property of the Rust runtime, which the Lean model does not have).

#### Scenario: Cancel during a long scan
- **GIVEN** a run of a query whose plan scans 100,000 Persons
- **WHEN** the flag is set from another thread
- **THEN** the run returns no Answer after that and ends cancelled after receiving at most 1,024 more versions

### Requirement: Index nested-loop bound
For a plan step that probes the store with a lookup, or with a scan pattern that has an indexed constraint, the versions the store reads for that probe SHALL obey the logical index bound ([[openspec:store#Logical indexes]]). The versions a run reads SHALL be at most the sum of that bound over its probes.
Verification: integration (the versions-touched counter on a 100,000-Element graph; a performance requirement).

#### Scenario: Owner's items
- **GIVEN** 100,000 Elements, among them 10 owns edges whose owner is alice, each with one item Link, and no retracted version
- **WHEN** the query `owner E alice, item E A` runs to completion
- **THEN** the store reads at most 744 versions (84 for the owner Links, then at most 66 for each of the 10 item scans)

### Requirement: Query differential testing
Property tests SHALL generate graphs as commits from the prelude and safe queries with no Call (up to 6 goals, 4 variables, nesting depth 2, every comparison, slot kind and scope kind), run each as of generated times on the Rust engine and on `metastrudel-ref`, and require equal answer sets. On a divergence the test SHALL fail and print the shrunk case in vector format.
Verification: differential.

#### Scenario: Divergence is captured
- **WHEN** a generated query gives different answer sets in Rust and in `metastrudel-ref`
- **THEN** the test fails and its output contains a vector that replays the divergence

### Requirement: Query vectors
`metastrudel-ref` SHALL emit a named format 2 vector for each scenario of this capability, holding the commits, the query, the as-of time, any arguments and the expected answer set or error. The Rust engine over every store SHALL reproduce every query vector.
Verification: differential.

#### Scenario: Query vector replay
- **WHEN** a query vector is replayed on a fresh store and its query is run
- **THEN** the answer set, or the error, equals the vector's

### Requirement: Query conformance across stores
A query conformance suite SHALL take a store constructor as a parameter and run every query vector and every query requirement test against that store, so that a new store (M5) is tested by one call.
Verification: integration.

#### Scenario: In-memory store passes query conformance
- **WHEN** the query conformance suite runs against the in-memory store
- **THEN** every test passes
