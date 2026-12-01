---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Planner statistics are advisory, and every valid plan has the same answers

The planner reads cheap estimates from the view through a `Stats` trait, and answers never depend on them: any plan the Lean check accepts has exactly the answers of the query.

## Context and Problem Statement

The M0 design left open the shape of the `Stats` trait the planner needs. M0 has a `Stats` struct with two counters (versions stored, versions touched), used by the index-bound tests.

A cost-based planner needs cardinalities. Exact ones are expensive in a durable store (M5), and sampled ones make plans, and so test results, depend on chance. Proving the Rust planner correct would mean modelling its cost arithmetic in Lean.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="advisory-checked" outcome="chosen">

`Stats` has three operations: `versions()` (all versions stored), `estimate(pattern)` (an upper bound on the versions a scan of the pattern returns in any view, read from index counts and not from versions) and `distinct(key)` (the number of distinct values of one index key). Every read view implements it. Correctness does not rest on the planner: the Lean function `planOk` checks that a plan is a reordering of the query with every variable bound in time, and `plan_preserves_answers` proves that every such plan has the query's answers. Differential tests run `planOk` on every plan the Rust planner makes, including plans made from random estimates. The M0 struct is renamed `Counters` and returned by `Store::counters()`.

</option>

<option id="exact-cardinalities" outcome="rejected">

Stores report exact counts for every pattern. A durable store would maintain a count per key combination, or scan to answer, and the planner still could not be proved optimal.

</option>

<option id="sampling" outcome="rejected">

Estimate by sampling versions at plan time. Plans would vary between runs, planning would read versions, and a failing differential case could not be replayed.

</option>

<option id="rule-based" outcome="rejected">

A fixed heuristic order with no statistics (constants first, then goal order). It is simple, but on skewed data it starts from the largest extent.

</option>

## Decision Outcome

Chosen option: "advisory-checked". The planner is a deterministic function of the query and the estimates, and it is tested, not proved; its output is proved correct whenever `planOk` accepts it.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A wrong estimate can make a run slow, never wrong. A new store (M5) can return coarse estimates and still pass every query test.

</consequence>

<consequence kind="bad">

Renaming the M0 `Stats` struct to `Counters` touches the store trait, the in-memory store and the conformance suite.

</consequence>

<consequence kind="risk">

Upper-bound estimates overstate selective patterns that are mostly retracted history, so a plan can start from a large extent on a graph with much history.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "prove the plan law, test the planner"}
- motivated_by:: [[tg.md/adr/0045-query-answers-are-sets]] {weight: secondary, note: "every plan has the same answer set"}

*Amended 2026-12-01 (closure bound):* an estimate reads no version, except that the estimate of a pattern with a subtype closure on type T walks the `sub_of` Links whose object is in the closure of T, reading at most 2c + 64 versions, where c is the number of those `sub_of` versions, visible or not. Since every link-type atom is a closure Match ([ADR 0044](0044-match-type-slot-exact-or-with-subtypes.md)), this is the common path: the planner walks each type's closure at most once per plan and reuses it. *Amended by [ADR 0076](0076-safety-is-order-free-and-equality-binds.md):* `planOk` accepts an `=` step with one side bound, which binds the other, and every safe query has a plan (`safe_has_plan`).
