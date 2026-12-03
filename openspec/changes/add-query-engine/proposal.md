# Proposal

## Why

Milestone **M3 Query** (`docs/predesign.md` §11): "planner and executor over EDB-only queries, `M |- G` scoping, bitemporal `AsOf`". After M0 the store answers single scan patterns, and after M2 a query exists as a stored `q:` metagraph and as a decoded form, but nothing answers a query. M3 gives queries with no Call a meaning in Lean, and a Rust planner and executor that agree with it.

The M0 design deferred three things to M3: time-range scans with the transaction-time index (predesign §5.4), the shape of the `Stats` trait the planner needs (M0 design, Open Questions), and the scan semantics a planner relies on. Four questions had no answer in any ADR, and each would be hard to change once stored queries and tests depend on it: whether answers are sets or bags, whether nested scopes add up, where the query time lives, and whether a plan's correctness may depend on statistics. ADRs 0045–0049 answer them.

## What Changes

- **ADRs 0045–0049** (`tg.md/adr/`, accepted): [[tg.md/adr/0045-query-answers-are-sets]], [[tg.md/adr/0046-scopes-do-not-accumulate]], [[tg.md/adr/0047-query-time-is-a-run-parameter]], [[tg.md/adr/0048-statistics-are-advisory]] (amended: the closure bound), [[tg.md/adr/0049-history-scans-on-a-transaction-time-index]] (amended: streamed history with a resume cursor).
- **ADRs 0075 and 0076** (status `accepted`): [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] (the `failed` outcome, outcome precedence, default limits, fallible reads from M3 on) and [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] (`=` binds; scope variables bound outside their scope).
- **Lean** (`lean/Metastrudel/`):
  - `Eval.lean`: the engine's query form (`Eval.Query`, `Eval.Goal`, `Eval.Match`, `Slot`, `Answer`), the conversion from the decoded form of `query-codec`, the Props `IsAnswer`, `Bound` and `Safe` with their Bool checks, the executable `eval`, and the semantic laws.
  - `Plan.lean`: `Plan`, `Access`, `planOk`, `run` and `plan_preserves_answers`.
  - `History.lean`: `Event`, `HistoryPattern`, `history` and `mem_history_iff`.
  - `Ref.lean` / `Json.lean`: `metastrudel-ref` answers queries, checks plans and runs history scans; vector format 2.
- **Rust** (`crates/`):
  - `metastrudel-core`: the engine query types in `query` (unless `query-codec` already provides them there), the `Stats` trait and `IndexKey`, `Counters` (the M0 `Stats` struct, renamed), fallible reads on `ReadView` (`get` and streaming `scan` return results, [[tg.md/adr/0058-store-reads-are-fallible]]), `HistoryPattern`, `Event`, `HistoryCursor` and the streamed `Store::history`.
  - `metastrudel-query` (new): the planner and the executor, depending only on `metastrudel-core`.
  - `metastrudel-store-mem`: the transaction-time index, history scans, streaming scans and estimates.
  - `metastrudel-store-conformance`: tests for the new store requirements and format 2 vectors.
  - `metastrudel-query-conformance` (new, test library): the query conformance suite, generic over `S: OpenStore`.
  - `metastrudel-ref-bridge`: query, plan-check and history requests.
- **`testvectors/v2/`**: format 2 vectors for every `query` scenario and the new `store` scenarios. Format 2 is shared with `add-typing` (M1), and the final review pass merges the two texts of its requirement. `testvectors/v1/` stays as it is and still replays.
- **Out of scope:** Calls and rules (M4: a query with a Call other than a comparison is refused with `call-needs-reasoner`); disjunction, `pi`, `sigma`, `=>`, cut and arithmetic (refused with `unsupported-goal`); temporal goals that join two views (deferred in ADR 0047); history as a query goal and a valid-time index (deferred in ADR 0049); ordering and pagination of answers; the open-world note on negation that [[concept-model#Concept model#Scope and absence]] allows (not emitted in M3); hash joins and parallel execution; the `amend-valid` operation that the M0 design planned for M3 (moved to Open Questions, since it is a write, not a query).

**Milestone and ADRs realised:** M3. [[tg.md/adr/0010-negation-is-scoped-absence]] (negation as scoped absence), [[tg.md/adr/0011-match-and-call]] (Match as the one scan form), [[tg.md/adr/0016-one-language-one-stored-form]] (the engine consumes the decoded `q:` form and has no syntax of its own), [[tg.md/adr/0023-bitemporal-time-model]] (as-of views), [[tg.md/adr/0026-store-isolation]] (views bounded by the last commit), [[tg.md/adr/0028-global-view-is-a-scope]] (the scope All), and the new ADRs 0045–0049.

**Departures from accepted ADRs:** none. ADR 0046 changes the reading of `M |- G` as `facts_of M => G` in `docs/predesign.md` §7.2, which is history and below the ADRs in precedence ([[tg.md/adr/0027-proof-first-and-source-precedence]]); task 13.3 fixes that text.

**Lean theorems this change states**, all to be proved in this change, with no tracked `sorry`: `eval` is `run` of the canonical plan, so `mem_eval_iff` and `plan_preserves_answers` both rest on `run_iff_isAnswer`. The `sorry` count is reported in tasks:

| Theorem | Law |
|---|---|
| `mem_eval_iff` | the executable `eval g a s q := run g a s (canonicalPlan q)` (graph, as-of, scope, query) agrees with the Prop `IsAnswer` on safe queries |
| `run_iff_isAnswer` | every plan that `planOk` accepts runs to exactly the `IsAnswer` set, through `SatAll_perm` |
| `safe_has_plan` | every safe query has a plan that `planOk` accepts (the canonical plan) |
| `eval_nodup`, `eval_sorted` | `eval` returns a sorted list with no duplicates, read as a set |
| `scope_flatten`, `scope_innermost` | a scoped conjunction equals its Matches with the scope pushed down; the inner scope replaces the outer one |
| `not_iff_absent`, `not_local` | a negation holds exactly when no assignment re-choosing only its local variables satisfies its body in its scope; its truth does not depend on its local variables |
| `annotate_annotated` | `annotate` fills each negation's local variables correctly |
| `memberB_nonctx`, `view_wf` | an id that is not a Context has no members in a well-formed graph; the live set of every graph a store reaches through commits is well-formed as a view (`WF` alone is not enough) |
| `cmp_iff` | each comparison operator, by its table |
| `bound_check_iff`, `safe_check_iff` | the Bool checks agree with `Bound` and `Safe` |
| `eval_commit_past` | answers as of a past time are unchanged by later commits |
| `eval_instantiate` | a run with arguments has exactly the agreeing answers |
| `planOk_check_iff` | the Bool `planOk` agrees with the Prop `ValidPlan` |
| `plan_preserves_answers` | every valid plan has exactly the query's answers |
| `mem_history_iff` | the history scan returns exactly the events in range that match |
| `history_resume` | resuming from a cursor yields exactly the remaining events of the unlimited scan |
| `isAnswer_indep_interp` | for a query with no Call, the interpretation of Calls does not change its answers (the hook M4 fills) |

## Capabilities

### New Capabilities

- `query`: the meaning of a query with no Call (Answers as sets, Match, scopes, negation, comparisons, safety, query time, arguments), its Lean semantics, valid plans and the plan law, the planner's order and cost model, the executor's streaming, budgets and cancellation, the performance bound, and the differential, vector and conformance tests.

### Modified Capabilities

- `store`: adds fallible reads, streaming scans, streamed history scans with their limits and their hold on compaction, the transaction-time index, planner statistics and their bounds, and format 2 vectors; modifies `Logical indexes` (the counters are now `Counters`) and `Lean reference and test vectors` (formats 1 and 2). Merge note: add-typing (M1, which lands first) also MODIFIES `Lean reference and test vectors`; this change's text is the union of both, per [[tg.md/adr/0073-test-vector-format-registry]].

## Interfaces

**Assumed from M2 (`query-codec`).** M2 decodes stored queries in Lean only, into the canonical AST of `Query.lean`, mirrored in `metastrudel-core` ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]); a Match's type is exact or with subtypes ([[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]). M3 needs only: one clause whose head arguments are variables (the answer variables); variables as natural numbers, unique within the clause; `q.here` for the run's scope; and a body of goals, each a Match (five slots, each a variable, a constant id, a Value or absent; an optional shape; `q:type` or `q:isa`), a Call (a predicate id and arguments; comparisons are Calls of the builtins `=`, `!=`, `<`, `=<`), a `q:Not` of a conjunction, or a `q:Within` with a variable or an id as scope. M3 converts this into `Eval.Query` (Lean) and its mirror in `metastrudel_core::query` (Rust), and refuses disjunction, `pi`, `sigma`, `=>`, cut, arithmetic builtins and compound or λ-terms. M3 tests build queries directly in the engine form, so they do not wait for M2's decoder. If M2 stores the type-slot closure flag or comparisons in another way, only the conversion changes.

**Offered to M4 (`add-reasoning`).** `eval`, the comparison function `cmp`, the binding reading of `=` (ADR 0076), fallible reads and the run outcomes (complete, truncated, exhausted, cancelled, failed) with their precedence and default limits (ADR 0075), which `add-reasoning` cites. `Eval.Goal.call` already exists. The Prop semantics takes an interpretation of Calls (`Interp : Id → List Term → Prop`), which M3 never consults because it refuses Calls (`isAnswer_indep_interp`). M4 supplies the least fixpoint from `Datalog.lean`, adds a `Plan` step that hands a Call to a `Reasoner`, and generalises `plan_preserves_answers`. The planner refuses Calls in exactly one place, which M4 replaces. The scope of a Call's evaluation follows ADR 0046.

**Offered to M5 (`add-persistent-stores`).** M3 lands before M5. The store requirements added here (fallible reads, streaming scans, streamed history scans, the transaction-time index, `Stats`) are M5's to implement for redb and SQLite. M5 implements the registry that history scans hold their start in, and proves `history_compact` beside `compact`.

**Offered to M7 (front-ends).** A SPARQL or Cypher subset targets the same decoded form, and `eval` is its meaning. Bag and ordered semantics are not available (ADR 0045); a front-end that needs them must add counting or ordering explicitly.

## Impact

- **New code:** `lean/Metastrudel/{Eval,Plan,History}.lean`; `crates/metastrudel-query`, `crates/metastrudel-query-conformance`; `testvectors/v2/`.
- **Changed code:** `metastrudel-core` (`store.rs`: `Counters`, `Stats`, streaming `scan`, `history`; `query.rs`), `metastrudel-store-mem`, `metastrudel-store-conformance`, `metastrudel-ref-bridge`, `lean/Metastrudel/{Json,Ref,Vectors}.lean`.
- **New dependencies:** none. Rust uses the workspace's `proptest`, `serde` and `serde_json`.
- **Docs and graph sections touched** (from `tg search`):
  - `[[concept-model#Concept model#Scope and absence]]` and `[[concept-model#Concept model#Stored queries]]` gain the innermost-scope rule, Answers as sets and the `query` capability in the `openspec:` frontmatter.
  - `[[decisions]]` gains the local design decisions D5, D7, D8 and D10 of this change as typed `Decision` sections.
  - `docs/predesign.md` §5.4 (the `time` index), §7.2 (`M |- G`), §8.1 (`Stats`, `scan`) and §8.2 (planner and executor signatures) are fixed to match.
  - `CONTEXT.md` gains the glossary additions below.
- **Decisions and constraints binding the area** (`tg cypher` over `constrains` and `motivated_by`): `[[constraints#Constraints#lean-elpi platform]]` (Lean 4.35.0, no Mathlib), `[[constraints#Constraints#lean-elpi trust boundary]]` (bounds [[tg.md/adr/0011-match-and-call]]), the crate dependency rule (`openspec/config.yaml`), and [[tg.md/adr/0027-proof-first-and-source-precedence]].
- **Requirements added:** every requirement of `specs/query` (`[[openspec:query#Accepted query form]]` through `[[openspec:query#Query conformance across stores]]`) and, in `store`, `[[openspec:store#Streaming scans]]`, `[[openspec:store#Drained scans are bounded]]`, `[[openspec:store#Reads are fallible]]`, `[[openspec:store#History scans]]`, `[[openspec:store#History scans are streamed]]`, `[[openspec:store#History scan limits]]`, `[[openspec:store#History scans below the horizon]]`, `[[openspec:store#History scans hold their range]]`, `[[openspec:store#Transaction-time index]]`, `[[openspec:store#Planner statistics]]`, `[[openspec:store#Closure estimates are bounded]]`, `[[openspec:store#Estimates bound scans]]`, `[[openspec:store#Format 2 vectors]]`.
- **Requirements modified:** `[[openspec:store#Logical indexes]]`, `[[openspec:store#Lean reference and test vectors]]`.

## Glossary additions

To be added to `CONTEXT.md` under *Querying* (task 13.1). If `add-query-codec` has already added **Variable**, keep its entry.

**Answer**:
An assignment of a **Term** to each answer variable of a query. The result of a query is the set of its answers: no duplicates and no order.
_Avoid_: binding (a **Binding** fills a **Parameter**), row, tuple, solution, result row

**Variable**:
A named placeholder in a query, filled by an **Answer** or by a witness. Inside the engine a variable is a number unique within one query; its name is only a hint.
_Avoid_: logic variable (in user-facing text), placeholder, slot (a slot is a position of a **Match**)

**Safe**:
A query is safe when every variable it needs is bound somewhere in its conjunction, by a **Match** that is not under a negation or by an `=` whose other side is bound: answer variables, comparison variables, scope variables (bound outside their own scope) and the variables a negation shares with the goals around it. Safety does not depend on goal order; the **Plan** orders the goals.
_Avoid_: range-restricted, well-moded

**Plan**:
The goals of a query reordered within each conjunction, each **Match** with its access path (lookup or scan). Every valid plan has the same **Answers**.
_Avoid_: query plan tree, execution plan, strategy

**Run**:
One execution of a query against one read view, with its own time, arguments, **Budget** and cancellation flag. It ends failed, cancelled, exhausted, truncated or complete; when several apply, the first in that list wins. Only a complete run has returned every **Answer**.
_Avoid_: session, invocation, execution

**History scan**:
A store read that returns the assert and retract events whose transaction time lies in a range.
_Avoid_: changelog, change data capture, time-range query, audit log
