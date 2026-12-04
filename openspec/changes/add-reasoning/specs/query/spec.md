# Spec Delta

## Purpose

Extends the query capability of `add-query-engine` with Calls: once a Reasoner is supplied, a Call in a query body is a plan step answered by one solve per (Call, scope), its outcome composes with the run's, and its budget is drawn from the run's.

## MODIFIED Requirements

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

### Requirement: Plans preserve answers
Running any plan that `planOk` accepts SHALL give exactly the Answers of the query, whatever statistics produced it, for every interpretation of Calls. See [[tg.md/adr/0048-statistics-are-advisory]].
Verification: proof (`plan_preserves_answers`; `plan_preserves_answers_calls`: for safe q, accepted p and finite scope-indexed I, `run g a s I p` and `eval g a s I q` agree); differential (Rust plans pass `planOk` in `metastrudel-ref`; runs equal `eval`, with and without Calls).

#### Scenario: Two join orders, one answer set
- **WHEN** the query `owner E X, item E A` is planned once with item Links estimated rare and once with owner Links estimated rare
- **THEN** both plans pass `planOk`, and both runs return the same Answers

#### Scenario: Two join orders around a Call
- **WHEN** the query `owner E X, reach X Y` is planned once with the Call first and once with the Match first, with a Reasoner supplied
- **THEN** both plans pass `planOk`, and both runs return the same Answers

## ADDED Requirements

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
- **GIVEN** the Persons alice and bob, and the supplied clauses `entry X :- el X _ Person _ _.`
- **WHEN** the query clause `q X :- entry X.` runs with those clauses and a Reasoner supplied
- **THEN** the Answers are X = alice and X = bob, and the store's last commit is unchanged
