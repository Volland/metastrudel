# query Specification

## Purpose

Defines how Metastrudel answers queries that contain no Call: the meaning of a query as a set of Answers in a scope and as of one view, its Lean semantics, the planner and the executor that must agree with it, and the tests that hold Rust to the Lean reference (`metastrudel-ref`).

## Requirements

### Requirement: Accepted query form
The engine SHALL run one clause of a decoded program ([[openspec:query-codec#Decoded query interface]]). Its head's distinct variables are the answer variables. Its body's goals SHALL be Matches, comparisons (Calls of the builtins `=`, `!=`, `<`, `=<`, and `>`, `>=` read with their sides swapped), negations, scoped conjunctions `M |- G` and other Calls. The run gives the scope (default All), written `q.here`.
Verification: proof by construction (`Eval.Goal`); unit.

#### Scenario: Default scope is All
- **WHEN** a query runs and the run gives no scope
- **THEN** its scope is All

#### Scenario: Comparison builtin becomes a comparison
- **WHEN** a decoded body holds the Call of the builtin `!=` on N and Str ""
- **THEN** the engine form holds the comparison `N != ""`, not a Call

#### Scenario: Greater-than is read with its sides swapped
- **WHEN** a decoded body holds the Call of the builtin `>` on N and Int 3
- **THEN** the engine form holds the comparison `Int 3 < N`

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
An id field SHALL equal only the Term `Ref` of the same id, and a Value only an equal Value of the same Primitive. An Atom SHALL satisfy no Match whose subject or object slot holds a variable or a Term.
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

### Requirement: Subtype closure in a Match
With the closure flag, the type slot SHALL accept every declared type whose `sub_of` closure in the view contains the slot's type, judged in the whole view whatever the Match's scope. The type slot SHALL then hold an id or a variable bound by other goals; a `_` there SHALL be refused with `unsupported-goal` before planning.
Verification: proof (`mem_eval_iff`); differential; unit (the refusal).

#### Scenario: Closure ignores the Match's scope
- **GIVEN** Employee `sub_of` Person homed in team7, and bob of type Employee homed in team42
- **WHEN** the query `team42 |- (el X _ Person _ _)` runs with the closure flag on the type slot, with answer variable X
- **THEN** the only Answer is X = bob, although the `sub_of` Link is not a member of team42

#### Scenario: Closure on an open type slot is refused
- **WHEN** a query whose body holds a Match with the closure flag and `_` in its type slot is submitted
- **THEN** it is refused with `unsupported-goal` naming that Match, and no view is opened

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
A scope slot of `M |- G` SHALL hold an id or a variable bound in the enclosing conjunction by goals other than G ([[openspec:query#Safe queries]]). A scope that is a Value, or an id that is not a Context in the view, SHALL have no members.
Verification: proof (`mem_eval_iff`; `memberB_nonctx`: in a well-formed graph an id that is not a Context has no members; `view_wf`: every view of a well-formed graph is well-formed); differential.

#### Scenario: Scope from a variable
- **GIVEN** a depends_on edge E with a from Link to team42 and a to Link to team7, and the Person alice homed in team7
- **WHEN** the query `to E M, M |- (el X _ Person _ _)` runs, with answer variables M, X
- **THEN** it returns M = team7 and X = alice

#### Scenario: Value as a scope
- **GIVEN** a name Link from alice to Str "team42"
- **WHEN** the query `name alice M, M |- (el X _ _ _ _)` runs
- **THEN** it has no Answer

#### Scenario: Non-Context id as a scope
- **GIVEN** the Person alice and an owns edge e1 with owner alice
- **WHEN** the query `owner E M, M |- (el X _ _ _ _)` runs, with answer variables M, X
- **THEN** it has no Answer, since alice is not a Context

### Requirement: Negation is scoped absence
A negation `not G` SHALL hold for an assignment exactly when no assignment that differs from it only on the local variables of G (those that occur only inside G) satisfies G in the negation's scope and view, so its truth SHALL NOT depend on its local variables. Whether the scope is a closed or an open Context SHALL NOT change the result. See [[tg.md/adr/0010-negation-is-scoped-absence]].
Verification: proof (`not_iff_absent`, `not_local`); differential.

#### Scenario: Absence within the scope
- **GIVEN** Persons alice and bob homed in team42, and a manager Link from alice to bob homed in team7
- **WHEN** the query `team42 |- (el X _ Person _ _, not (manager X Y))` runs, with answer variable X
- **THEN** the Answers are alice and bob

#### Scenario: Absence in All
- **GIVEN** the same graph
- **WHEN** the query `el X _ Person _ _, not (manager X Y)` runs in the scope All, with answer variable X
- **THEN** the only Answer is bob, whatever Term any assignment gives Y outside the negation

#### Scenario: Open and closed contexts answer alike
- **GIVEN** two Contexts with the same members, one conforming to a Signature and one open
- **WHEN** the same negated query runs scoped to each
- **THEN** both give the same Answers

### Requirement: Comparisons
`!=`, `<` and `=<` SHALL be judged on two bound slots. `=` and `!=` SHALL compare Terms by Term equality. `<` and `=<` SHALL hold only between two Values of the same Primitive, in that Primitive's order; between different Primitives, or when either side is an id, they SHALL be false.
Verification: proof (`cmp_iff`, one table lemma per operator); differential.

#### Scenario: Different Primitives are not ordered
- **WHEN** the comparison `Int 1 < Dec 2.0` is judged
- **THEN** it is false, and so is `Dec 2.0 < Int 1`

#### Scenario: Disequality filters empty names
- **GIVEN** name Links from alice to "Alice" and from bob to ""
- **WHEN** the query `name X N, N != ""` runs, with answer variables X, N
- **THEN** the only Answer is X = alice, N = "Alice"

### Requirement: Equality binds
`X = t` SHALL bind X to the Term of t when exactly one side is an unbound variable, and SHALL otherwise be judged on two bound slots. `=` and `!=` SHALL compare Values in normal form, so that Values equal in the kernel's Value order are equal Terms. See [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]].
Verification: proof (`mem_eval_iff`, `cmp_iff`); differential.

#### Scenario: Equality binds a variable
- **GIVEN** the Persons alice and bob
- **WHEN** the query `X = alice, el X _ Person _ _` runs, with answer variable X
- **THEN** it is accepted, and the only Answer is X = alice

#### Scenario: Equal decimals in different spellings
- **WHEN** the comparison `Dec 1.0 = Dec 1.00` is judged
- **THEN** it is true

### Requirement: Bound variables
A variable SHALL be bound in a conjunction C when it occurs in a Match of C, or in a Match of a scoped conjunction inside C (not crossing a negation), or when it is one side of an `=` in C whose other side is a Term or a variable bound in C, or when it is bound in the conjunction that contains C. Boundness is the least set closed under these rules, so it does not depend on goal order.
Verification: proof (`bound_check_iff`).

#### Scenario: Bound variables flow into a negation
- **WHEN** the body `name X N, not (manager X Y, Y != N)` is checked
- **THEN** X and N are bound inside the negation, and Y is bound only there

#### Scenario: Equality binds in any order
- **WHEN** the body `el X _ Person _ _, not (manager X Y), Z = X` is checked
- **THEN** Z is bound in the body, although its `=` comes last

### Requirement: Safe queries
A query SHALL be safe when the body binds every answer variable; C binds each comparison variable in C; goals of C other than G bind each scope variable of `M |- G`, and goals other than a closure Match its type-slot variables; C binds each variable a negation shares with the rest; and some order runs every goal. An unsafe query SHALL be refused with `unsafe-variable` naming its first such variable, opening no view.
Verification: proof (`safe_check_iff`); unit.

#### Scenario: Answer variable only under negation
- **WHEN** the query with answer variable Y and body `el X _ Person _ _, not (manager X Y)` is submitted
- **THEN** it is refused with `unsafe-variable` naming Y

#### Scenario: Comparison on an unbound variable
- **WHEN** the query `el X _ Person _ _, N != ""` is submitted
- **THEN** it is refused with `unsafe-variable` naming N

#### Scenario: Scope variable bound only inside its own scope
- **WHEN** the query with answer variable M and body `M |- (el M _ Context _ _)` is submitted
- **THEN** it is refused with `unsafe-variable` naming M

#### Scenario: Scope variable bound only inside a nested scope
- **WHEN** the query with answer variable M and body `Team42 |- (M |- (el _ M Person _ _))` is submitted
- **THEN** it is refused with `unsafe-variable` naming M, as a scoped body sees only the variables that goals other than it bind

#### Scenario: Scope variables bound in each other's scopes
- **WHEN** the query with answer variables M and N and body `M |- (el _ _ Person N _), N |- (el M _ _ _ _)` is submitted
- **THEN** it is refused with `unsafe-variable` naming M, as no order binds M or N before the goal that needs it

### Requirement: Safe queries have plans
Safety SHALL NOT depend on goal order, and every safe query SHALL have a plan that `planOk` accepts: `safe_has_plan : Safe q → planOk q (canonicalPlan q) = true`. See [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]].
Verification: proof (`safe_has_plan`); differential (planner totality: the planner returns a plan for every generated safe query).

#### Scenario: Negation before its binder is safe
- **WHEN** the query with answer variable X and body `not (manager X Y), el X _ Person _ _` is submitted
- **THEN** it is accepted, and its Answers equal those of `el X _ Person _ _, not (manager X Y)`

#### Scenario: Safe query with a scoped Match has a plan
- **WHEN** the safe query `to E M, M |- (el X _ Person _ _)` is planned
- **THEN** the planner returns a plan that `planOk` accepts, with the scoped Match after `to E M`

### Requirement: Calls need a reasoner
A query that contains a Call, including the typing predicate `of` that a unary surface atom `p X` stands for, SHALL be refused at planning with a `call-needs-reasoner` error naming the Call's predicate when no Reasoner is supplied. When a Reasoner is supplied, each Call SHALL be planned as a Call step ([[openspec:query#Call steps]]) and SHALL NOT be refused. The engine SHALL NOT answer a Call from declared types alone.
Verification: unit.

#### Scenario: Derived typing is refused
- **WHEN** a query whose body holds the Call `of M X Person` is planned with no Reasoner
- **THEN** planning fails with `call-needs-reasoner` naming `of`

#### Scenario: Derived typing with a reasoner
- **GIVEN** Employee `sub_of` Person, and alice of declared type Employee homed in team42
- **WHEN** the query `team42 |- person X` is planned and run with a Reasoner supplied
- **THEN** the plan holds one Call step for `of` in team42, and the only Answer is X = alice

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
A run MAY supply Terms for some answer variables. They SHALL be substituted into the query before the safety check and planning. Its Answers SHALL be exactly the Answers of the query that agree with those Terms, and each SHALL still assign every answer variable.
Verification: proof (`eval_instantiate`).

#### Scenario: Owner given as an argument
- **GIVEN** the two owns edges of the Match semantics scenario
- **WHEN** the query with answer variables X, A runs with argument X = alice
- **THEN** the only Answer is {X = alice, A = laptop}

### Requirement: Unknown arguments are refused
An argument for a variable that is not an answer variable of the query SHALL be refused with an `unknown-argument` error naming it, before any view is opened. A Value given for a variable that fills an id, home, type or scope slot SHALL NOT be an error: no Element agrees with it, so the run has no Answer.
Verification: unit (the refusal); proof (`eval_instantiate`).

#### Scenario: Argument for an unknown variable
- **WHEN** the query with answer variables X, A and body `owner E X, item E A` runs with argument E = e1
- **THEN** it is refused with `unknown-argument` naming E, and no view is opened

#### Scenario: Value argument in an id slot
- **GIVEN** the owns edges of the Match semantics scenario
- **WHEN** the query with answer variables E, X and body `owner E X` runs with argument E = Str "e1"
- **THEN** it has no Answer and no error

### Requirement: Lean query semantics
`Eval.lean` SHALL define the Prop `IsAnswer g a s q τ` (graph, as-of, scope, query, Answer), and `Plan.lean` the executable `eval g a s q := run g a s (canonicalPlan q)`, with `canonicalPlan` the greedy planner under equal estimates, and `mem_eval_iff : Safe q → (τ ∈ eval g a s q ↔ IsAnswer g a s q τ)`, proved through `SatAll_perm`, all total. `metastrudel-ref` SHALL answer queries with `eval`.
Verification: proof (`mem_eval_iff`, `eval_nodup`, `eval_sorted`).

#### Scenario: Reference agrees with the Prop
- **WHEN** `lake build` checks `Eval.lean` and `Plan.lean`
- **THEN** `mem_eval_iff` is proved with no `sorry`, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Reference answers a negation written first
- **GIVEN** Persons alice and bob, and a manager Link from alice to bob
- **WHEN** `eval` runs the query with answer variable X and body `not (manager X Y), el X _ Person _ _`
- **THEN** it returns exactly bob, as `IsAnswer` does

### Requirement: Valid plans
A plan SHALL be the query's goals reordered within each conjunction, with an access path for each Match (a lookup by id, or a scan with the slots bound when it runs), such that every comparison, negation and scoped Match comes after the goals that bind its variables; an `=` needs one side bound, and binds the other. The Lean check `planOk q p` SHALL accept exactly such plans.
Verification: proof (`planOk_check_iff`).

#### Scenario: Negation placed too early
- **WHEN** `planOk` is given a plan for `el X _ Person _ _, not (manager X Y)` that puts the negation first
- **THEN** it returns false

### Requirement: Plans preserve answers
Running any plan that `planOk` accepts SHALL give exactly the Answers of the query, whatever statistics produced it, for every interpretation of Calls. See [[tg.md/adr/0048-statistics-are-advisory]].
Verification: proof (`plan_preserves_answers`; `plan_preserves_answers_calls`: for safe q, accepted p and finite scope-indexed I, `run g a s I p` and `eval g a s I q` agree); differential (Rust plans pass `planOk` in `metastrudel-ref`; runs equal `eval`, with and without Calls).

#### Scenario: Two join orders, one answer set
- **WHEN** the query `owner E X, item E A` is planned once with item Links estimated rare and once with owner Links estimated rare
- **THEN** both plans pass `planOk`, and both runs return the same Answers

#### Scenario: Two join orders around a Call
- **WHEN** the query `owner E X, reach X Y` is planned once with the Call first and once with the Match first, with a Reasoner supplied
- **THEN** both plans pass `planOk`, and both runs return the same Answers

### Requirement: Planner order
The planner SHALL be a deterministic function of the query and the view's estimates, building each conjunction greedily: place a comparison once its variables are bound (an `=` once one side is) and a negation once the variables it shares with the goals outside it are bound; otherwise take, among the Matches whose scope and closure type slot are bound, the one of least cost, ties by goal position.
Verification: unit (golden plans); differential (equal estimates give equal plans).

#### Scenario: Selective constant goes first
- **GIVEN** estimates of 100,000 for item Links and 10 for owner Links with object alice
- **WHEN** the query `item E A, owner E alice` is planned
- **THEN** the plan scans owner Links with object alice first, then item Links with subject E

#### Scenario: Ties keep goal order
- **GIVEN** equal estimates for two Matches with no bound slots
- **WHEN** the query is planned
- **THEN** the first Match in the query comes first in the plan

### Requirement: Planner cost and access paths
A Match's cost SHALL be 1 when its id slot is a constant or bound; otherwise the least of e and, per slot holding a variable bound by an earlier goal, `max(1, e / distinct(key))`, where e estimates the pattern of the Match's constants (fields, shape, closure, scope) and key is the slot's index key. A Match with a bound id slot SHALL run as a lookup; any other as a scan with every bound slot in its pattern.
Verification: unit (golden costs and access paths).

#### Scenario: Bound id becomes a lookup
- **WHEN** the query `name X N, el X _ _ _ _` is planned
- **THEN** the second Match runs as a lookup of X

### Requirement: Planning cost is bounded
Planning SHALL ask for the estimate of each Match at most once and for the distinct count of each index key at most once, and SHALL read no version other than what those estimates read ([[openspec:store#Planner statistics]]). The `sub_of` closure of each type SHALL be walked at most once per plan and reused by every closure Match on that type.
Verification: unit (a counting `Stats` and the store's versions-touched counter).

#### Scenario: Planning reads nothing
- **WHEN** a query of 8 Matches with no closure flag is planned against a view of the in-memory store
- **THEN** the versions-touched counter is unchanged, at most 8 estimates were asked, and at most 6 distinct counts

#### Scenario: Planning a sugared query reads only the closure
- **GIVEN** a view in which the link type name has 3 subtypes, each declared by one `sub_of` Link, and 100,000 other Elements
- **WHEN** the query `name X N, name Y N` is planned, each link-type atom being a Match of type name with the closure flag ([[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]])
- **THEN** the closure of name is walked once, and the versions-touched counter grows by at most 70

### Requirement: Executor streams answers
The executor SHALL return Answers one at a time as it finds them, pulling versions through streaming scans ([[openspec:store#Streaming scans]]), and SHALL NOT read a whole scan before returning an Answer its first versions yield. Apart from the Answers kept for duplicate removal, its memory SHALL be bounded by the plan's size.
Verification: integration (versions read before the first Answer on a 100,000-Element graph).

#### Scenario: First answer comes early
- **GIVEN** 100,000 Persons, none retracted
- **WHEN** the query `el X _ Person _ _` runs and its first Answer is taken
- **THEN** the store has read at most 66 versions

### Requirement: Run outcomes
A run SHALL end with exactly one outcome: failed, with the store error, when a read returns one; cancelled when it sees its cancellation flag; exhausted when it would receive a version beyond its version limit or its deadline has passed; truncated when it has returned as many Answers as its answer limit, even if no other exists; otherwise complete. A run SHALL return only Answers of the query, and a complete run all of them.
Verification: differential (inclusion, size and completeness).

#### Scenario: Limit returns a subset
- **GIVEN** a query with 50 Answers
- **WHEN** it runs with an answer limit of 10
- **THEN** it returns 10 distinct Answers, each an Answer of the query, and ends truncated

#### Scenario: Limit above the answer count
- **WHEN** a query with 3 Answers runs with an answer limit of 10
- **THEN** it returns 3 Answers and ends complete

#### Scenario: Limit equal to the answer count
- **WHEN** a query with 3 Answers runs with an answer limit of 3
- **THEN** it returns 3 Answers and ends truncated

### Requirement: Outcome precedence
When several outcomes apply at once, the first of failed, cancelled, exhausted, truncated and complete SHALL win. Only a complete run claims that no other Answer exists. See [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].
Verification: integration (a wrapper view that sets the flag at a chosen version).

#### Scenario: Cancellation wins over the version limit
- **GIVEN** a run whose version limit is reached at the same check at which it sees its cancellation flag set
- **WHEN** the run ends
- **THEN** its outcome is cancelled

### Requirement: Store faults end runs
When a read of the view returns a store error, the run SHALL return no further Answer and SHALL end failed with that error. The Answers it returned before the error SHALL be Answers of the query. See [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].
Verification: integration (a fault-injecting wrapper view).

#### Scenario: Store fault ends the run failed
- **GIVEN** a query with 50 Answers, run on a wrapper view whose scan stream ends with a store error after 20 versions
- **WHEN** the run is drained
- **THEN** it ends failed with that store error, never complete, and every Answer it returned is an Answer of the query

### Requirement: Run budgets
A run SHALL accept an answer limit, a limit on the versions it receives from the store, and a deadline, and SHALL never receive more versions than its version limit. The deadline SHALL be checked with the cancellation flag ([[openspec:query#Cancellation]]).
Verification: integration (a counting view wrapper).

#### Scenario: Version budget ends the run
- **GIVEN** a query whose plan scans 100,000 Persons
- **WHEN** it runs with a limit of 1,000 versions
- **THEN** it receives at most 1,000 versions and ends exhausted, never complete

### Requirement: Versions received
A version SHALL count as received when a lookup returns it or a streaming scan yields it to the executor, in every Match step and every negation probe. Versions the store reads internally (batches, index entries) count in the store's versions-touched counter, not here.
Verification: integration (a counting view wrapper).

#### Scenario: Negation probes count as received
- **GIVEN** 100 Persons, each with one manager Link
- **WHEN** the query `el X _ Person _ _, not (manager X Y)` runs with a version limit of 150
- **THEN** it ends exhausted, since the 100 Persons and the probes' manager Links together exceed 150 versions received

### Requirement: Default run limits
By default a run's answer limit SHALL be none, its version limit 10,000,000 and its deadline none; a caller MAY lift or lower each. See [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].
Verification: integration (a wrapper view that yields many versions).

#### Scenario: Default version limit
- **GIVEN** a query whose plan scans Person, run on a wrapper view whose scan yields 10,000,001 Persons
- **WHEN** it runs with no limit given
- **THEN** it receives at most 10,000,000 versions and ends exhausted

### Requirement: Cancellation
A run SHALL take a cancellation flag and check it, and its deadline, before each Answer and at least once every 1,024 versions received from the store. Once it sees the flag set, it SHALL return no further Answer and SHALL end cancelled; once it sees the deadline passed, it SHALL return no further Answer and SHALL end exhausted.
Verification: integration (a property of the Rust runtime, which the Lean model does not have).

#### Scenario: Cancel during a long scan
- **GIVEN** a run of a query whose plan scans 100,000 Persons
- **WHEN** the flag is set from another thread
- **THEN** the run returns no Answer after that and ends cancelled after receiving at most 1,024 more versions

### Requirement: Index nested-loop bound
For a plan step that probes the store with a lookup, or with a scan pattern that has an indexed constraint, the versions the store reads for that probe SHALL obey the logical index bound ([[openspec:store#Logical indexes]]) for its most selective single indexed constraint. A run SHALL read at most the sum of those bounds over its probes.
Verification: integration (versions touched on a 100,000-Element graph).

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

### Requirement: Call steps
With a Reasoner, the executor SHALL answer a Call with one solve per (Call, scope), with every argument unbound, in the run's view, and join its answer set with the run. A Call reached in several scopes, through a scope variable, gets one solve per scope.
Verification: integration (a counting reasoner); differential (runs with Calls against `metastrudel-ref`).

#### Scenario: One solve per scope
- **GIVEN** `reach` defined by clauses, and a query `to E M, M |- reach a Y` whose `to` Links name team42 for three edges and team7 for one
- **WHEN** the query runs with a Reasoner supplied
- **THEN** the reasoner is asked for exactly two solves of `reach`, one in team42 and one in team7

### Requirement: Calls have a scope-indexed interpretation
`IsAnswerI` (and through it `IsAnswer`), `eval` and `run` SHALL take a scope-indexed interpretation of Calls, a set of argument tuples for each (scope, predicate); a Call holds for an assignment exactly when its argument tuple is in the interpretation at the Call's scope and predicate. With a Reasoner, the interpretation SHALL be the perfect model of the rule base read from the run's view ([[openspec:reasoning#Least-fixpoint semantics]]).
Verification: proof (`plan_preserves_answers_calls`).

#### Scenario: A Call means different relations in two scopes
- **GIVEN** `reach` defined by clauses, a `depends_on` Link from a to b homed in team42, and none in team7
- **WHEN** `team42 |- reach a Y` and `team7 |- reach a Y` are each run with a Reasoner supplied
- **THEN** the first has the Answer Y = b and the second has no Answer

### Requirement: Run outcomes compose with solve outcomes
A run with Calls SHALL end with the first of its own outcome and its solves' outcomes, in the order failed, cancelled, exhausted, truncated, complete ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]). Answers returned before a solve ended `exhausted`, `cancelled` or `failed` SHALL be Answers of the query, and the run SHALL NOT be complete.
Verification: integration (fault injection and small budgets on runs with Calls).

#### Scenario: Exhausted solve exhausts the run
- **GIVEN** a query `el X _ Person _ _, reach X Y` whose solve of `reach` runs out of steps
- **WHEN** the run is drained
- **THEN** the run ends exhausted, never complete, and every Answer it returned is an Answer of the query

### Requirement: Calls under negation
A Call inside a query-level `not` SHALL be used only when its solve is complete. When that solve ends `exhausted`, `cancelled` or `failed`, the run SHALL end with that outcome and SHALL emit no Answer that depends on the negation.
Verification: integration (a negated Call with a small budget).

#### Scenario: Unfinished solve under negation
- **GIVEN** the query `el X _ Person _ _, not (reach X b)` and a step limit that the solve of `reach` exceeds
- **WHEN** the run is drained
- **THEN** it ends exhausted and returns no Answer

### Requirement: External typing under query negation is refused
A query-level `not` that reaches, directly or through Calls, a Call of `of` whose type has an External refinement in the view SHALL be refused with `external-under-negation` before any Answer ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]).
Verification: unit.

#### Scenario: External refinement under query-level negation
- **GIVEN** Email refines Str with an External predicate
- **WHEN** the query `name X N, not (email N)` runs with a Reasoner supplied
- **THEN** it is refused with `external-under-negation` naming Email, and returns no Answer

### Requirement: Call budgets
A Call's solve SHALL draw on the run's budget ([[tg.md/adr/0074-budgets-across-engines]]): what is left of the run's step limit (by default 1,000,000 steps per run, shared by all its solves) and of its version limit, and the run's deadline and cancellation flag. Versions a solve receives SHALL count toward the run's version limit. A Call's solve SHALL have no answer limit.
Verification: integration (a counting view wrapper over a run with two Calls).

#### Scenario: Two Calls share the run's versions
- **GIVEN** a query with two Calls whose solves each receive 600 versions
- **WHEN** it runs with a version limit of 1,000
- **THEN** the run ends exhausted and receives at most 1,000 versions in total

### Requirement: Runs with a supplied rule base
A run MAY take supplied clauses with its query clause ([[tg.md/adr/0089-front-end-queries-run-unstored]]) and SHALL pass them to every Call's solve ([[openspec:reasoning#Solves over supplied clauses]]). The query clause SHALL still meet the Accepted query form; disjunction and constant heads stay in the supplied clauses. Without a Reasoner, a body with a Call SHALL be refused as before.
Verification: integration; differential (against the run with the clauses committed).

#### Scenario: Entry predicate in supplied clauses
- **GIVEN** the Persons alice and bob, and the supplied clauses `entry X :- el X _ Person.`
- **WHEN** the query clause `q X :- entry X.` runs with those clauses and a Reasoner supplied
- **THEN** the Answers are X = alice and X = bob, and the store's last commit is unchanged
