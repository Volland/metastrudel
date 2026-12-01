# Design

## Context

M0 built the kernel twice (Lean and Rust) with a store that answers one scan pattern at a time (`openspec/specs/store`). M2 (`add-query-codec`) defines the `q:` vocabulary, the codec and the decoded query form. M3 answers queries with no Call: Matches, comparisons, negation and scopes, as of one view.

Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: Lean source, then specs, then the kernel invariants, then ADRs, then `docs/predesign.md`. The vocabulary is `CONTEXT.md`, extended by the glossary additions in the proposal.

Motivation: see proposal.md (Why). Requirements: see `specs/query` and `specs/store`.

## Constraints

External rules the design must respect, each a `Constraint` with what it binds:

- **lean-elpi platform** (`[[constraints#Constraints#lean-elpi platform]]`): Lean 4.35.0, no Mathlib. Binds D1, D4, D5 (spec data structures are `List`; no Mathlib finsets).
- **Crate dependency rule** (`openspec/config.yaml`, FIXED CONSTRAINTS): store, query and reasoning crates depend only on `metastrudel-core`. Binds D9: `metastrudel-query` never depends on a store crate, and the shared types (`Stats`, `ScanPattern`, `HistoryPattern`, the engine query form) live in `metastrudel-core`. Test libraries (`metastrudel-store-conformance`, `metastrudel-ref-bridge`, and the new `metastrudel-query-conformance`) follow M0's practice: they are dev-dependencies and ship nothing.
- **Proof-first policy** ([[tg.md/adr/0027-proof-first-and-source-precedence]]): binds D1, D4 and the verification mapping D11. The planner's cost arithmetic is tested, not proved, because its output is proved correct whenever `planOk` accepts it.
- **One language, one stored form** ([[tg.md/adr/0016-one-language-one-stored-form]]): the engine has no syntax of its own and reads only the decoded `q:` form.

## Goals / Non-Goals

**Goals:**

- One Lean semantics of queries with no Call, which is the specification and the executable reference at once, with an agreement theorem.
- A planner whose output is checked by a Lean function, with one theorem that every accepted plan has the query's answers, so planner bugs show up as `planOk` failures in differential tests, never as wrong answers.
- A streaming executor with budgets and cancellation, whose answers equal `eval` on every store.
- The transaction-time index and history scans that M0 deferred, and the `Stats` trait M0 left open.

**Non-Goals:**

- Calls, rules, `pi`, `=>`, cut (M4). The planner refuses a Call with `call-needs-reasoner`.
- Temporal goals across views, history as a query goal, a valid-time index (ADR 0047, ADR 0049).
- Ordering, pagination, aggregation, bag semantics (ADR 0045).
- Hash joins, parallel execution, plan caching. M3 has one join method, the index nested loop.
- The open-world note on negation over an open Context. `[[concept-model#Concept model#Scope and absence]]` allows it; M3 does not emit it.
- `amend-valid` (see Open Questions).

## Decisions

### D1. Lean: one engine form, a Prop semantics and an executable `eval` (`Eval.lean`)

The engine form is independent of M2's AST; `Eval.ofDecoded` converts one clause of M2's `Query.Program` and refuses what M3 does not run: a Call of a comparison builtin becomes `cmp`, a `q:Within` becomes `scoped`, a `q:Not` becomes `not`, and `q.here` becomes the run's scope; disjunction, `pi`, `sigma`, `=>`, cut, arithmetic builtins and compound or λ-terms are refused with `unsupported-goal`. Spec modules use only total definitions.

```lean
namespace Metastrudel.Eval
abbrev Var := Nat
inductive Slot | var (v : Var) | term (t : Term) | any         -- `_` is `any`
inductive ScopeRef | all | slot (s : Slot)                       -- a slot holding a var or `.term (.ref m)`
structure Match where
  shape : Option Shape := none
  id home type subject object : Slot
  closure : Bool := false                                       -- the type slot asks for the sub_of closure
  scope : ScopeRef := .all                                      -- filled by `flatten`, see D2
inductive CmpOp | eq | ne | lt | le
inductive Goal
  | match (m : Match)
  | cmp (op : CmpOp) (a b : Slot)
  | not (body : List Goal)
  | scoped (s : Slot) (body : List Goal)
  | call (pred : Id) (args : List Slot)                         -- refused in M3, filled in M4
structure Query where
  answer : List Var
  body : List Goal
abbrev Answer := List (Var × Term)                              -- sorted by Var, one entry per answer variable
abbrev Interp := Id → List Term → Prop
```

The meaning is a Prop over the view `V := view g a` and a substitution `σ : Var → Option Term`:

- `SatMatch V s σ m`: some `e ∈ V` with `inScope V s e.id` (the kernel's `memberB`, [[openspec:kernel#Membership]]) and every slot agreeing with its field (`Slot.agrees σ (Term.ref e.id)`, and so on; a Value never agrees with an id field; an Atom never agrees with a filled subject or object slot; with `closure`, `PS.descends V e.type t`).
- `SatGoal I V s σ`: by cases. `not body` holds iff `¬ ∃ σ' ⊇ σ, SatAll I V s σ' body`. `scoped (.term (.ref m)) body` is `SatAll I V (.ctx m) σ body`; a scope slot that is a Value has no members. `call p args` is `I p (args.map σ)`.
- `IsAnswer I g a s q τ := ∃ σ, SatAll I (view g a) s σ q.body ∧ τ = restrict σ q.answer ∧ τ total on q.answer`. Without an `I` argument, `IsAnswer` means `IsAnswer (fun _ _ => False)`, and `isAnswer_indep_interp` shows that `I` does not matter for a query with no Call.

The run's scope `s : Scope` (Graph.lean's `ctx Id | all`) is an argument, like the as-of time, because M2 leaves an ad-hoc query's scope to the run (`q.here`). The executable `eval g a s q : List Answer` walks the body left to right. A Match enumerates `V` and extends σ; a comparison, a negation or a scope reads σ and is false when a variable it needs is unbound (`Safe` rules that out). The result is sorted and deduplicated (`eval_sorted`, `eval_nodup`). The agreement theorem is `mem_eval_iff : Safe q → (τ ∈ eval g a q ↔ IsAnswer g a q τ)`.

`Bound` and `Safe` are Props with Bool checks and `bound_check_iff` / `safe_check_iff`, following the spec's definition. Comparisons are one Bool function, `cmp : CmpOp → Term → Term → Bool`, which M4's `Datalog.lean` and `Elpi/Builtins.lean` reuse; `cmp_iff` pins its table: `lt` and `le` use the kernel's Value order only when both sides are Values of the same Primitive.

- *Alternative:* define `eval` only and no Prop. Rejected: the config requires a Prop and its decision procedure side by side, and the Prop is the readable meaning that ADRs cite.
- *Alternative:* evaluate over M2's AST directly. Rejected: M2 and M3 are written concurrently, and M2's AST carries `pi`, `=>` and cut, which every M3 theorem would have to exclude.

### D2. Scopes are pushed onto Matches ([[tg.md/adr/0046-scopes-do-not-accumulate]])

`flatten : ScopeRef → List Goal → List Goal` removes every `scoped` goal: it sets `Match.scope` on each Match inside to the innermost scope, keeps negations (flattening their bodies with the scope they are written in) and leaves the conjunction flat. `scope_flatten` proves that `flatten` preserves `SatAll`, and `scope_innermost` that a nested scope replaces the outer one. After `flatten`, the planner sees one flat conjunction per level, so it may interleave a scoped Match with the rest of the query. The Rust executor passes a Match's scope to the store as the `member_of` field of its `ScanPattern`.

### D3. Safety and negation ([[tg.md/adr/0010-negation-is-scoped-absence]])

Negation is negation-as-failure over the one view and the negation's scope. A query with no Call reads only stored Elements, so it is stratified by construction; there is no stratification check in M3. M4 adds the check for rules.

`Safe` is judged up to reordering, because the planner orders the body. This is a different question from [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]], which judges a rule clause in stored order to decide its route in M4; a query body is not routed and stays with this executor. `Safe` is checked before planning; `unsafe-variable` names the first offending variable in goal order, so the error is deterministic. An unsafe query never opens a view.

### D4. One view per run ([[tg.md/adr/0047-query-time-is-a-run-parameter]])

`eval` takes the graph and one `AsOf` (`Graph.lean`'s `tx` or `bitemporal`); the Rust `Run` takes `AsOf`, including `Now`, opens one view with `Store::view`, and reads only that view. `Now` resolves when the view opens, so all goals see the same time. Vectors and the bridge carry only the resolved form, as in M0. `eval_commit_past` follows from `commit_monotone_time`: a later commit only closes transaction ends at times after the view's, and `eval` reads no transaction interval.

Arguments are a partial `Answer` ρ. `Query.instantiate ρ` replaces the variables of ρ by their Terms; `eval_instantiate` shows that the answers of the instantiated query, each extended by ρ, are exactly the answers of the query that agree with ρ.

### D5. Plans are checked, not trusted ([[tg.md/adr/0048-statistics-are-advisory]])

```lean
inductive Access | lookup | scan (pushed : List SlotName)       -- slots placed in the ScanPattern
inductive Step
  | match (goalIx : Nat) (m : Match) (acc : Access)
  | cmp (goalIx : Nat) (op : CmpOp) (a b : Slot)
  | not (goalIx : Nat) (sub : List Step)
structure Plan where
  answer : List Var
  steps : List Step
def ValidPlan (q : Query) (p : Plan) : Prop := ...                -- steps are a permutation of (flatten q).body per level,
                                                                   -- needed variables bound before each step,
                                                                   -- `lookup` only with a bound id, `pushed` only bound slots
def planOk (q : Query) (p : Plan) : Bool := ...
theorem planOk_check_iff : planOk q p = true ↔ ValidPlan q p
def run (g : Graph) (a : AsOf) (s : Scope) (p : Plan) : List Answer := ...     -- nested loop over `scan`/`lookup` of Graph.lean
theorem plan_preserves_answers : Safe q → planOk q p = true → (τ ∈ run g a s p ↔ τ ∈ eval g a s q)
```

`run` uses the store's own `scan` and `lookup` of `Graph.lean` for each access path, then checks the slots that were not pushed. The proof rests on two facts: a conjunction's meaning does not depend on order (`SatAll_perm`), and a scan with pushed slots returns exactly the Elements that the residual check would accept (`scan_pushed_iff`).

The Rust planner is free in its choices. Differential tests send each Rust plan to `metastrudel-ref`, which runs `planOk`; a planner bug is a `planOk` failure, never a wrong answer.

- *Alternative:* prove the Rust planner's algorithm in Lean. Rejected: the cost arithmetic would be duplicated in Lean for no gain in answer correctness.
- *Alternative:* no Lean plan model; only compare Rust answers with `eval`. Rejected: a planner bug that only shows on large graphs would never reach the small differential cases, while `planOk` catches an invalid order on any graph.

### D6. `Stats` and the cost model ([[tg.md/adr/0048-statistics-are-advisory]])

```rust
pub enum IndexKey { Id, Subject, Object, Home, Type, Member }
pub trait Stats {
    fn versions(&self) -> u64;
    fn estimate(&self, p: &ScanPattern) -> u64;     // ≥ results in any view; reads no version
    fn distinct(&self, key: IndexKey) -> u64;       // ≥ 1
}
pub trait ReadView: Stats { /* as_of, get, scan (streaming), ... */ }
pub struct Counters { pub versions: u64, pub versions_touched: u64 }   // M0's `Stats` struct, renamed
// Store::stats() -> Stats becomes Store::counters() -> Counters
```

The in-memory store keeps a count per key of each of its six indexes (a `HashMap` beside each `BTreeSet`) and the number of distinct keys. `estimate` takes the least count over the pattern's indexed constraints; for a subtype closure it sums the counts of the closure's types (a walk of `sub_of` Links in the by-object index, which reads `sub_of` versions only, so `Planner statistics` excludes closure patterns from "reads no version"; see Risks). Counts only grow, because a retract adds nothing to the six indexes, so an estimate taken after later commits is still an upper bound for an older view.

Cost of a Match: 1 when its id slot is bound; otherwise `e = estimate(constant slots)`, and for each slot bound by an earlier variable, `max(1, e / distinct(key))`; the least of these. The planner calls `estimate` once per Match (its constant pattern never changes) and `distinct` once per key, and caches both. Greedy order, ties by goal position (spec `Planner order`). Negation bodies are planned recursively with the outer bound variables.

### D7. Executor: pull-based nested loops

`metastrudel-query::Executor::run(&Plan, &dyn ReadView, RunOptions) -> Run<'_>`, where `RunOptions { args, answer_limit, version_limit, cancel: Arc<AtomicBool> }` and `Run` is an `Iterator<Item = Answer>` with `fn outcome(&self) -> Option<Outcome>` (`Complete | Truncated | Exhausted | Cancelled`, set when the iterator ends).

- Each Match step is a cursor: `lookup` calls `get`; `scan` opens a streaming scan with the bound slots pushed, then checks the rest. Cursors form a stack, one per step, so memory is bounded by the plan apart from the answer set.
- A negation runs its sub-plan with the current substitution and stops at the first witness.
- Answers are projected onto the answer variables and deduplicated with a `HashSet<Answer>` (ADR 0045).
- A counter of versions received drives the version limit and the cancellation check (every 1,024 versions and before each Answer).

- *Alternative:* push-based (callbacks). Rejected: limits and cancellation are simpler when the caller pulls.
- *Alternative:* hash joins. Deferred: they materialise one side and need memory budgets; the nested loop with index probes meets the M3 bound.

### D8. Streaming scans in the store

`ReadView::scan(&self, p: &ScanPattern) -> Scan<'_>` with `type Scan<'a> = Box<dyn Iterator<Item = Element> + 'a>`, and `scan_all` returning the `Vec` that M0 callers use. The in-memory store takes the read lock per batch of 64 index entries and resumes from the last key; this is sound because index entries are only ever added, a new version's transaction start is after the view's time, and a version visible in the view stays visible when its transaction end is later set. `PostDeltaView` implements `Stats` by counting its overlay.

- *Alternative:* hold the read lock for the life of the iterator. Rejected: a slow consumer would block every commit.

### D9. History scans and the transaction-time index ([[tg.md/adr/0049-history-scans-on-a-transaction-time-index]])

```lean
inductive EventKind | retract | assert deriving DecidableEq, Ord   -- retract sorts first
structure Event where (at : Timestamp) (kind : EventKind) (e : Element)
structure HistoryPattern where (shape : Option Shape) (home type subject : Option Id) (object : Option Term)
def history (g : Graph) (lo hi : Timestamp) (p : HistoryPattern) : List Event   -- sorted by (at, kind, e.id)
theorem mem_history_iff : ev ∈ history g lo hi p ↔ ev.e ∈ g ∧ p.matches ev.e ∧ lo ≤ ev.at < hi ∧ (ev.kind = assert ∧ ev.at = ev.e.tx.start ∨ ev.kind = retract ∧ ev.e.tx.end = some ev.at)
```

Rust: `Store::history(&self, lo, hi, &HistoryPattern) -> Result<Vec<Event>, StoreError>`; the in-memory store adds `by_tx: BTreeSet<(Timestamp, EventKind, Id, Timestamp)>`, with an assert entry on insert and a retract entry when `apply` closes a transaction end. A `HistoryPattern` has no member-of or closure field, so the Rust type makes them unrepresentable; the `unsupported-pattern` error exists for the bridge and the conversion from a `ScanPattern`.

### D10. Crates, the bridge and format 2

- `metastrudel-core::query`: the engine form (`Query`, `Goal`, `Match`, `Slot`, `Var`, `Answer`, `CmpOp`), mirroring `Eval.lean` names, and the conversion from `query-codec`'s decoded form if M2 puts that form in core.
- `metastrudel-query`: `safe`, `Planner`, `Plan`, `Executor`, `Run`. Depends only on `metastrudel-core`.
- `metastrudel-query-conformance`: `run_all<S: OpenStore>(make)`, one function per `query` requirement test, plus replay of every query entry in `testvectors/v2/`.
- `metastrudel-ref serve` gains three request kinds: `query` (commits, query, as-of, arguments → sorted answers or error), `planCheck` (query, plan → `planOk` and `run` answers) and `history` (range, pattern → events). JSON: variables as numbers, Terms as in format 1, answers as arrays of `[var, term]`. Vector files carry `"format": 2`; the harness accepts 1 and 2 and still fails on any other.

### D11. Verification mapping

| Theorem or test | Verifies |
|---|---|
| construction of `Eval.Goal`; unit | Accepted query form |
| unit | Unsupported goals are refused, Calls need a reasoner, Planner cost and access paths, Planning cost is bounded |
| `eval_nodup`, `eval_sorted` | Answers are sets |
| `mem_eval_iff` | Match semantics, Match field equality, Members in a scope, Scope terms, Lean query semantics |
| `scope_flatten`, `scope_innermost` | Scope of a goal |
| `not_iff_absent` | Negation is scoped absence |
| `cmp_iff` | Comparisons |
| `bound_check_iff`, `safe_check_iff` | Bound variables, Safe queries |
| `eval_commit_past` | Answers as of the past are stable |
| `eval_instantiate` | Query arguments |
| `planOk_check_iff` | Valid plans |
| `plan_preserves_answers` | Plans preserve answers |
| `mem_history_iff` | History scans |
| differential (proptest against `metastrudel-ref`) | Query time, Planner order (determinism), Run outcomes, Query differential testing, Query vectors, Streaming scans, Format 2 vectors, Lean reference and test vectors |
| integration | Executor streams answers, Run budgets, Cancellation, Index nested-loop bound, Query conformance across stores, History scan limits, Transaction-time index, Planner statistics, Estimates bound scans, Logical indexes |

Below proof level, and why: budgets, cancellation, streaming and the performance bounds are about the Rust runtime and I/O counts, which the Lean model does not have; the planner's choices are tested because only its output needs to be correct.

## Risks / Trade-offs

- **[`plan_preserves_answers` takes longer than planned]** → It may land as the one tracked `sorry` (task 3.5). Every differential case still runs `planOk` and compares `run` with `eval`, so a wrong plan is caught meanwhile.
- **[Duplicate removal holds every answer in memory]** → Accepted (ADR 0045); the answer limit bounds it. A spill-to-disk set is M5 work.
- **[The list-based `eval` is slow]** → Bound the proptest size (≤ 200 Elements, ≤ 6 goals, ≤ 4 variables). The performance requirements are Rust-only integration tests.
- **[Upper-bound estimates overstate retracted history]** → A selective pattern with much history may be costed high. Accepted for M3 (ADR 0048); a store may count live versions separately later without changing any contract.
- **[Closure estimates read `sub_of` versions]** → The walk reads only `sub_of` Links, which are few; `Estimates read nothing` is tested with patterns without closure, and `Planning cost is bounded` counts the walk for closure patterns separately. If this proves too costly, the store caches the closure per commit.
- **[M2's decoded form differs from the interface assumed here]** → Only `Eval.ofDecoded` and its Rust twin change; all M3 tests build queries in the engine form.
- **[`ReadView` becomes fallible in M5]** (`add-persistent-stores`, [[tg.md/adr/0058-store-reads-are-fallible]]) → Streaming scans then yield `Result<Element, StoreError>`, and a store error ends a run with an error outcome. Whichever change lands second adapts the executor; the M3 contract does not depend on infallible reads.
- **[Batch-wise read locks in the in-memory store]** → A scan sees index entries added by later commits, which it must skip by the visibility filter. The loom model of M0 gains a case: a streaming scan interleaved with a commit returns exactly the view's versions.

## Migration Plan

- `Store::stats() -> Stats` becomes `Store::counters() -> Counters`; `ReadView::scan` returns a stream and `scan_all` the old `Vec`. All callers are in this workspace (conformance suite, store-mem tests, ref-bridge); task 5.2 updates them in one step.
- The format 1 corpus stays and still replays. New vectors go to `testvectors/v2/`. If `add-persistent-stores` lands first and takes format 2, this change takes the next unused number.
- If `add-persistent-stores` (M5) lands first, the new store requirements (streaming scans, history scans, the transaction-time index, statistics) are implemented in every durable store in this change, as that change requires (task 6.4).
- Rollback means reverting the change; no stored data depends on it.

## Open Questions

- `amend-valid`, which the M0 design (D2) planned for M3, is a write operation and does not belong in a query change. Proposed: a separate change after M3; until then a valid-time correction stays a retract and an assert in one delta.
- Resolved by [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]: a Match's type is exact (`q:type`) or with subtypes (`q:isa`), which `Eval.ofDecoded` maps to the closure flag.
- The decoded form's names are M2's (`Query.lean`, [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]); task 0.2 reconciles them with `Eval.ofDecoded` before any Lean code.
- ADRs 0045–0049 are `proposed`; task 0.1 gates the Lean and Rust work on their acceptance.

## Cross-change note: vector format 2

`add-typing` (M1) and `add-query-engine` (M3) both add entries to the vector format. Both only add optional entries, so they share one **format 2** in `testvectors/v2/`: whichever change lands first introduces format 2, and the second adds its optional entries to it without a new version. `add-persistent-stores` (M5) uses format 3.
