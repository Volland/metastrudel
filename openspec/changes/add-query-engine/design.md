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

### D1. Lean: one engine form, a Prop semantics and an executable `eval` (`Eval.lean`, `Plan.lean`)

The engine form is independent of M2's AST; `Eval.ofDecoded` converts one clause of M2's `Query.Program` and refuses what M3 does not run: a Call of a comparison builtin becomes `cmp`, a `q:Within` becomes `scoped`, a `q:Not` becomes `not`, and `q.here` becomes the run's scope; disjunction, `pi`, `sigma`, `=>`, cut, arithmetic builtins and compound or λ-terms are refused with `unsupported-goal`. Spec modules use only total definitions.

```lean
namespace Metastrudel.Eval
abbrev Var := Nat
inductive Slot | var (v : Var) | term (t : Term) | any         -- `_` is `any`
inductive ScopeRef | all | slot (s : Slot)                       -- a slot holding a var or `.term (.ref m)`
structure Match where
  shape : Option Shape := none
  id home type subject object : Slot
  withSubtypes : Bool := false                                  -- `q:isa`: the type slot asks for the sub_of closure
  scope : ScopeRef := .all                                      -- filled by `flatten`, see D2
inductive CmpOp | eq | ne | lt | le
inductive Goal
  | match (m : Match)
  | cmp (op : CmpOp) (a b : Slot)
  | not (locals : List Var) (body : List Goal)                  -- locals: the variables that occur only in body, filled by `annotate`
  | scoped (s : Slot) (body : List Goal)
  | call (pred : Id) (args : List Slot)                         -- refused in M3, filled in M4
structure Query where
  answer : List Var
  body : List Goal
abbrev Answer := List (Var × Term)                              -- sorted by Var, one entry per answer variable
abbrev Interp := Id → List Term → Prop
```

**Conversion from the decoded form (reconciled with `add-query-codec`, task 0.2).** `Eval.ofDecoded` takes one `Query.Clause` (the caller picks it, by its clause id or as the program's only clause) and the run's scope, and reads it as follows.

- A `MatchPat` keeps its slots: an absent slot is `any`, `.const x` is `.term (.ref x)`, `.val v` is `.term (.val v)`, and `withSubtypes` (stored as `q:isa`) is the closure flag. M2 never stores `q:isa` with an absent type slot; the refusal of a closure Match with `_` in its type slot stays for engine-form queries built directly.
- A Call of `=` (32903), `!=` (32904), `<` (32905) or `=<` (32906) becomes `cmp`. M2 also ships `>` (32907) and `>=` (32908): `X > Y` becomes `cmp lt Y X` and `X >= Y` becomes `cmp le Y X`, so no comparison is lost and `cmp` keeps four operators.
- `q:Not` becomes `not` (its `locals` filled by `annotate`), and `q:Within` becomes `scoped` with its slot.
- `q.here` (32900) is the run's scope: as the scope of a `q:Within`, a run in `ctx m` gives `.term (.ref m)` and a run in All drops the `scoped` wrapper. Anywhere else (a Match slot, a comparison, a Call argument) it becomes `.term (.ref m)` in a run in `ctx m`, and a run in All refuses it with `unsupported-goal`, since All is not an id.
- A Call of `of` (32898), the typing predicate that a unary atom `p X` encodes to (`of q.here X p`), and a Call of any other predicate stay `call` and are refused at planning with `call-needs-reasoner` until M4.
- `or`, `pi`, `sigma`, `hyp` (`=>`), Calls of `!` (32897), `fail` (32896), `is` and the arithmetic builtins (32909–32914), compound terms (`app`, including `[]` and `::`), λ-terms and a head argument that is not a variable are refused with `unsupported-goal`.

M4 makes `Interp` scope-indexed (`Scope → Id → List Term → Prop`, add-reasoning's `query` delta, "Calls have a scope-indexed interpretation"); a `call` is then read in the scope of the innermost `M |- …` around it.

`Query.annotate` fills the `locals` of every negation: the variables of its body that occur nowhere else in the query (answer variables included). `Eval.ofDecoded` returns an annotated query, and `Annotated q` (every `locals` is exactly that set) is a hypothesis of every law below; `annotate_annotated` proves it for `annotate`.

The meaning is a Prop over the view `V := view g a` and a substitution `σ : Var → Option Term`:

- `SatMatch V s σ m`: some `e ∈ V` with `inScope V s e.id` (the kernel's `memberB`, [[openspec:kernel#Membership]]) and every slot agreeing with its field (`Slot.agrees σ (Term.ref e.id)`, and so on; a Value never agrees with an id field; an Atom never agrees with a filled subject or object slot; with `withSubtypes`, `PS.descends V e.type t`).
- `SatGoal I V s σ`: by cases. `not locals body` holds iff `¬ ∃ σ', (∀ v ∉ locals, σ' v = σ v) ∧ SatAll I V s σ' body`: only the local variables are re-chosen, so a value σ gives a local variable outside the negation cannot make it hold vacuously, and `not_local` proves that the result does not depend on σ's values on `locals`. `cmp .eq a b` holds iff both slots are bound under σ and equal; a σ that satisfies it with one side unbound in the enclosing goals is how `=` binds. `scoped (.term (.ref m)) body` is `SatAll I V (.ctx m) σ body`; a scope slot that is a Value has no members, and an id that is not a Context has none either (`memberB_nonctx`, from `ViewOk` of the view, which `view_wf` gives for every graph a store reaches through commits; `WF` alone does not, since it lets a client link make `sub_of` a Membership type). `call p args` is `I p (args.map σ)`.
- `IsAnswer I g a s q τ := ∃ σ, SatAll I (view g a) s σ q.body ∧ τ = restrict σ q.answer ∧ τ total on q.answer`. Without an `I` argument, `IsAnswer` means `IsAnswer (fun _ _ => False)`, and `isAnswer_indep_interp` shows that `I` does not matter for a query with no Call.

The run's scope `s : Scope` (Graph.lean's `ctx Id | all`) is an argument, like the as-of time, because M2 leaves an ad-hoc query's scope to the run (`q.here`). The executable `eval g a s q : List Answer` is `run g a s (canonicalPlan q)`, defined in `Plan.lean` after `run`, sorted and deduplicated (`eval_sorted`, `eval_nodup`): `canonicalPlan` is the greedy planner of the spec's `Planner order` with every estimate equal, so it orders the body (a negation written before its binder runs after it) and needs no statistics. The agreement theorem is `mem_eval_iff : Safe q → (τ ∈ eval g a s q ↔ IsAnswer g a s q τ)`. It follows from `run_iff_isAnswer : planOk q p = true → (τ ∈ run g a s p ↔ IsAnswer g a s q τ)`, proved through `SatAll_perm` and `scan_pushed_iff` (D5), and `safe_has_plan : Safe q → planOk q (canonicalPlan q) = true`.

`Bound` and `Safe` are Props with Bool checks and `bound_check_iff` / `safe_check_iff`, following the spec's definition. Comparisons are one Bool function, `cmp : CmpOp → Term → Term → Bool`, which M4's `Datalog.lean` and `Elpi/Builtins.lean` reuse; `cmp_iff` pins its table: `lt` and `le` use the kernel's Value order only when both sides are Values of the same Primitive.

- *Alternative:* define `eval` only and no Prop. Rejected: the config requires a Prop and its decision procedure side by side, and the Prop is the readable meaning that ADRs cite.
- *Alternative:* an `eval` that walks the body left to right. Rejected: `Safe` is judged up to reordering, so `not (manager X Y), el X _ Person _ _` is safe, yet a left-to-right walk meets the negation with X unbound and returns nothing, which made `mem_eval_iff` false.
- *Alternative:* evaluate over M2's AST directly. Rejected: M2 and M3 are written concurrently, and M2's AST carries `pi`, `=>` and cut, which every M3 theorem would have to exclude.

### D2. Scopes are pushed onto Matches ([[tg.md/adr/0046-scopes-do-not-accumulate]])

`flatten : ScopeRef → List Goal → List Goal` removes every `scoped` goal: it sets `Match.scope` on each Match inside to the innermost scope, keeps negations (flattening their bodies with the scope they are written in) and leaves the conjunction flat. `scope_flatten` proves that `flatten` preserves `SatAll`, and `scope_innermost` that a nested scope replaces the outer one. After `flatten`, the planner sees one flat conjunction per level, so it may interleave a scoped Match with the rest of the query. The Rust executor passes a Match's scope to the store as the `member_of` field of its `ScanPattern`.

### D3. Safety and negation ([[tg.md/adr/0010-negation-is-scoped-absence]])

Negation is negation-as-failure over the one view and the negation's scope. A query with no Call reads only stored Elements, so it is stratified by construction; there is no stratification check in M3. M4 adds the check for rules.

`Safe` is judged up to reordering, because the planner orders the body ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]). `Bound` is a least fixpoint: a variable is bound by a Match of the conjunction (or of a scoped conjunction inside it, not crossing a negation), by an `=` whose other side is a Term or bound, or by the enclosing conjunction. A scope variable of `M |- G`, and a variable in the type slot of a closure Match, must be bound by goals other than G or that Match, and a scoped body is judged with only what those other goals bind. That alone does not give the planner an eligible goal: in `M |- (el _ _ T N _), N |- (el M _ _ _ _)` each scope variable is bound by the other goal, inside the other scope. So `Safe` also asks that the eligibility closure of the planner over the flattened body runs every goal (`Query.stuck q = none`, a least fixpoint, so still order-free); `unsafe-variable` then names the first variable the first goal left waits for. The query differential found both cases (task 10.1). With them, every safe query has an eligible goal (`safe_has_plan`). This is a different question from [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]], which judges a rule clause in stored order to decide its route in M4; a query body is not routed and stays with this executor. `Safe` is checked before planning; `unsafe-variable` names the first offending variable in goal order, so the error is deterministic. An unsafe query never opens a view.

### D4. One view per run ([[tg.md/adr/0047-query-time-is-a-run-parameter]])

`eval` takes the graph and one `AsOf` (`Graph.lean`'s `tx` or `bitemporal`); the Rust `Run` takes `AsOf`, including `Now`, opens one view with `Store::view`, and reads only that view. `Now` resolves when the view opens, so all goals see the same time. Vectors and the bridge carry only the resolved form, as in M0. `eval_commit_past` follows from `commit_monotone_time`: a later commit only closes transaction ends at times after the view's, and `eval` reads no transaction interval.

Arguments are a partial `Answer` ρ. A variable of ρ that is not an answer variable is refused with `unknown-argument` before anything else. `Query.instantiate ρ` replaces the variables of ρ by their Terms; then safety is checked and the instantiated query is planned and run, in Lean and in Rust alike, so an argument can make a lookup or a pushed slot out of a scan. `eval_instantiate` shows that the answers of the instantiated query, each extended by ρ, are exactly the answers of the query that agree with ρ. A Value substituted into an id, home, type or scope slot agrees with no Element, so the run has no answer; that is the semantics, not an error.

### D5. Plans are checked, not trusted ([[tg.md/adr/0048-statistics-are-advisory]])

```lean
inductive Access | lookup | scan (pushed : List SlotName)       -- slots placed in the ScanPattern
inductive Step
  | match (goalIx : Nat) (m : Match) (acc : Access)
  | cmp (goalIx : Nat) (op : CmpOp) (a b : Slot)
  | not (goalIx : Nat) (locals : List Var) (sub : List Step)
structure Plan where
  answer : List Var
  steps : List Step
def ValidPlan (q : Query) (p : Plan) : Prop := ...                -- steps are a permutation of (flatten q).body per level,
                                                                   -- needed variables bound before each step
                                                                   -- (an `=` needs one side, and binds the other),
                                                                   -- `lookup` only with a bound id, `pushed` only bound slots
def planOk (q : Query) (p : Plan) : Bool := ...
theorem planOk_check_iff : planOk q p = true ↔ ValidPlan q p
def run (g : Graph) (a : AsOf) (s : Scope) (p : Plan) : List Answer := ...     -- nested loop over `scan`/`lookup` of Graph.lean
def canonicalPlan (q : Query) : Plan := ...                        -- the greedy order with all costs equal
theorem safe_has_plan : Safe q → planOk q (canonicalPlan q) = true
theorem run_iff_isAnswer : planOk q p = true → (τ ∈ run g a s p ↔ IsAnswer g a s q τ)
theorem plan_preserves_answers : Safe q → planOk q p = true → (τ ∈ run g a s p ↔ τ ∈ eval g a s q)
```

`run` uses the store's own `scan` and `lookup` of `Graph.lean` for each access path, then checks the slots that were not pushed. `run_iff_isAnswer` rests on two facts: a conjunction's meaning does not depend on order (`SatAll_perm`), and a scan with pushed slots returns exactly the Elements that the residual check would accept (`scan_pushed_iff`). `mem_eval_iff` is `run_iff_isAnswer` at `canonicalPlan q` with `safe_has_plan`, and `plan_preserves_answers` combines the two, so all three rest on `run_iff_isAnswer`, which must be proved with no `sorry`.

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

The in-memory store keeps a count per key of each of its six indexes (a `HashMap` beside each `BTreeSet`) and the number of distinct keys. `estimate` takes the least count over the pattern's indexed constraints; for a subtype closure it sums the counts of the closure's types (a walk of `sub_of` Links in the by-object index, which reads only the `sub_of` versions whose object is in the closure, at most 2c + 64 for c such versions; see `Closure estimates are bounded` and [[tg.md/adr/0048-statistics-are-advisory]]). The planner walks each type's closure at most once per plan and caches it. A retract adds nothing to the six indexes; compaction (M5) removes only versions closed before the horizon, which no view at or after the horizon can see. So for every view whose transaction time is at or after the horizon, an estimate taken after later commits or compactions is still an upper bound on that view's scan.

Cost of a Match: 1 when its id slot is a constant or bound; otherwise `e = estimate(constant slots)` (the constant id, home, type, subject and object, the shape, the closure, and the scope when constant), and for each slot bound by an earlier variable, `max(1, e / distinct(key))`; the least of these. The spec's `Planner cost and access paths` states the same formula. The planner calls `estimate` once per Match (its constant pattern never changes) and `distinct` once per key, and caches both. Greedy order, ties by goal position (spec `Planner order`): a comparison is placed once its variables are bound (an `=` once one side is), a negation once the variables it shares with the goals outside it are bound. Negation bodies are planned recursively with the outer bound variables.

### D7. Executor: pull-based nested loops

`metastrudel-query::Executor::run(&Plan, &dyn ReadView, RunOptions) -> Run<'_>`, where `RunOptions { answer_limit: Option<u64>, version_limit: Option<u64>, deadline: Option<Instant>, cancel: Arc<AtomicBool> }` (defaults: none, `Some(10_000_000)`, none) and `Run` is an `Iterator<Item = Answer>` with `fn outcome(&self) -> Option<Outcome>` (`Complete | Truncated | Exhausted | Cancelled | Failed(StoreError)`, set when the iterator ends), per [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]. Arguments are not a run option: the caller instantiates the query (`Query::instantiate`, which refuses `unknown-argument`), checks safety and plans it (D4).

- Outcome precedence: failed, cancelled, exhausted, truncated, complete. The executor checks, at each point where it may stop, in that order, so the outcome never depends on which check ran first.
- A version is received when `get` returns it or a scan stream yields it, in any Match step or negation probe; batch reads inside the store are not counted here.

- Each Match step is a cursor: `lookup` calls `get`; `scan` opens a streaming scan with the bound slots pushed, then checks the rest. Cursors form a stack, one per step, so memory is bounded by the plan apart from the answer set.
- A negation runs its sub-plan with the current substitution and stops at the first witness.
- Answers are projected onto the answer variables and deduplicated with a `HashSet<Answer>` (ADR 0045).
- A counter of versions received drives the version limit and the cancellation and deadline checks (every 1,024 versions and before each Answer).
- A stream item that is a store error ends the run at once with `Failed`; the Answers already returned stay Answers of the query.

- *Alternative:* push-based (callbacks). Rejected: limits and cancellation are simpler when the caller pulls.
- *Alternative:* hash joins. Deferred: they materialise one side and need memory budgets; the nested loop with index probes meets the M3 bound.

### D8. Streaming scans in the store

`ReadView::scan(&self, p: &ScanPattern) -> Scan<'_>` with `type Scan<'a> = Box<dyn Iterator<Item = Result<Element, StoreError>> + 'a>`, `ReadView::get` returning `Result<Option<Element>, StoreError>`, and `scan_all` returning `Result<Vec<Element>, StoreError>` for M0 callers. A stream yields results, then at most one error, and ends ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]); the in-memory store never yields an error. The in-memory store takes the read lock per batch of 64 index entries and resumes from the last key. This is sound for a view whose transaction time is at or after the horizon: index entries are added by commits, whose versions start after the view's time; compaction (M5) removes only entries of versions closed before the horizon, which the view cannot see, and the registry of open views keeps the horizon at or below the view's time while it is open; and a version visible in the view stays visible when its transaction end is later set. A scan reads at most 2m + 64 versions, m the versions matching its most selective single indexed constraint (spec `Drained scans are bounded`). `PostDeltaView` implements `Stats` by counting its overlay.

- *Alternative:* hold the read lock for the life of the iterator. Rejected: a slow consumer would block every commit.

### D9. History scans and the transaction-time index ([[tg.md/adr/0049-history-scans-on-a-transaction-time-index]])

```lean
inductive EventKind | retract | assert deriving DecidableEq, Ord   -- retract sorts first
structure Event where (at : Timestamp) (kind : EventKind) (e : Element)
structure HistoryPattern where (shape : Option Shape) (home type subject : Option Id) (object : Option Term)
def history (g : Graph) (lo hi : Timestamp) (p : HistoryPattern) : List Event   -- sorted by (at, kind, e.id)
theorem mem_history_iff : ev ∈ history g lo hi p ↔ ev.e ∈ g ∧ p.matches ev.e ∧ lo ≤ ev.at < hi ∧ (ev.kind = assert ∧ ev.at = ev.e.tx.start ∨ ev.kind = retract ∧ ev.e.tx.end = some ev.at)
```

```lean
structure Cursor where (at : Timestamp) (kind : EventKind) (id : Id) (start : Timestamp)
def historyAfter (g) (c : Cursor) (hi) (p) : List Event        -- the events of `history g c.at hi p` after c, in order
theorem history_resume (h : i < (history g lo hi p).length) :
    historyAfter g (cursorOf (history g lo hi p)[i]) hi p = (history g lo hi p).drop (i + 1)
```

Rust: `Store::history(&self, lo, hi, &HistoryPattern, HistoryOptions { limit: u32 /* default 10_000 */, after: Option<HistoryCursor> }) -> Result<History<'_>, StoreError>`, where `History` is an `Iterator<Item = Result<Event, StoreError>>` that yields at most `limit` events and then `fn cursor(&self) -> Option<HistoryCursor>`, the (time, kind, id, transaction start) of the last event yielded ([[tg.md/adr/0049-history-scans-on-a-transaction-time-index]], amended). `History` and `HistoryCursor` hold a registration of their current start in the store's registry of open views, the one that clamps compaction; dropping both releases it. The in-memory store has no compaction until M5, which implements the registry for every store and proves `history_compact : h ≤ lo → history (compact g h) lo hi p = history g lo hi p` beside `compact`. A range that starts below the horizon fails with the compacted-view error. The in-memory store adds `by_tx: BTreeSet<(Timestamp, EventKind, Id, Timestamp)>`, with an assert entry on insert and a retract entry when `apply` closes a transaction end, and resumes from a cursor by a range read of `by_tx`. A `HistoryPattern` has no member-of or closure field, so the Rust type makes them unrepresentable; the `unsupported-pattern` error exists for the bridge and the conversion from a `ScanPattern`.

### D10. Crates, the bridge and format 2

- `metastrudel-core::query::engine`: the engine form (`Query`, `Goal`, `Match`, `Slot`, `Var`, `Answer`, `CmpOp`), mirroring `Eval.lean` names, and the conversion from `query-codec`'s decoded form, which M2 puts in `metastrudel-core::query` (a submodule beside it, so the names do not collide).
- `metastrudel-query`: `safe`, `Planner`, `Plan`, `Executor`, `Run`. Depends only on `metastrudel-core`.
- `metastrudel-query-conformance`: `run_all<S: OpenStore>(make)`, one function per `query` requirement test, plus replay of every query entry in `testvectors/v2/`.
- `metastrudel-ref serve` gains three request kinds: `query` (commits, query, as-of, arguments → sorted answers or error), `planCheck` (query, plan → `planOk` and `run` answers) and `history` (range, pattern → events). As built, they are optional format 2 entries of a commit, answered after it: `queries` (name, as-of, optional scope Context, arguments, query → `{answers}` or `{error}`), `planChecks` (name, as-of, query, plan → `{planOk, answers}`) and `history` (name, `lo`, `hi`, pattern, limit, resume cursor → `{events, cursor}`, `future-view` or `unsupported-pattern`). A query in the engine form is `{answer, body}`; a goal is `match`, `cmp`, `not` (`locals`, `body`), `scoped` (`scope`, `body`) or `call` (`pred`, `args`); a slot is `{var}`, `{term}` or `"_"`. JSON: variables as numbers, Terms as in format 1, answers as arrays of `[var, term]`. Vector files carry `"format": 2`; the harness accepts 1 and 2 and still fails on any other. Format 2 is shared with `add-typing` (M1); its one merged text is written by the final review pass (see the cross-change note below).

### D11. Verification mapping

| Theorem or test | Verifies |
|---|---|
| construction of `Eval.Goal`; unit | Accepted query form |
| unit | Unsupported goals are refused, Subtype closure in a Match (the refusal), Unknown arguments are refused, Calls need a reasoner, Planner cost and access paths, Planning cost is bounded |
| `eval_nodup`, `eval_sorted` | Answers are sets |
| `mem_eval_iff` (through `run_iff_isAnswer`, `SatAll_perm`, `safe_has_plan`) | Match semantics, Match field equality, Subtype closure in a Match, Equality binds, Members in a scope, Scope terms, Lean query semantics |
| `memberB_nonctx`, `view_wf` | Scope terms |
| `scope_flatten`, `scope_innermost` | Scope of a goal |
| `not_iff_absent`, `not_local`, `annotate_annotated` | Negation is scoped absence |
| `cmp_iff` | Comparisons |
| `bound_check_iff`, `safe_check_iff` | Bound variables, Safe queries |
| `eval_commit_past` | Answers as of the past are stable |
| `eval_instantiate` | Query arguments |
| `planOk_check_iff` | Valid plans |
| `safe_has_plan` | Safe queries have plans |
| `plan_preserves_answers` | Plans preserve answers |
| `mem_history_iff` | History scans |
| `history_resume` | History scans are streamed |
| `history_compact` (M5, beside `compact`) | History scans hold their range |
| differential (proptest against `metastrudel-ref`) | Query time, Planner order (determinism), Run outcomes, Query differential testing, Query vectors, Streaming scans, Format 2 vectors, Lean reference and test vectors, Safe queries have plans (planner totality) |
| integration | Executor streams answers, Outcome precedence, Store faults end runs, Run budgets, Versions received, Default run limits, Cancellation, Index nested-loop bound, Query conformance across stores, Reads are fallible, Drained scans are bounded, History scan limits, History scans below the horizon, History scans hold their range, Transaction-time index, Planner statistics, Closure estimates are bounded, Estimates bound scans, Logical indexes |

Below proof level, and why: budgets, cancellation, streaming and the performance bounds are about the Rust runtime and I/O counts, which the Lean model does not have; the planner's choices are tested because only its output needs to be correct.

## Risks / Trade-offs

- **[`run_iff_isAnswer` takes longer than planned]** → `eval` is now `run` of the canonical plan, so `mem_eval_iff` rests on it and no tracked `sorry` is allowed for it. If it slips, the Lean tasks of section 3 slip with it; every differential case still runs `planOk` and compares `run` with `eval` meanwhile.
- **[Duplicate removal holds every answer in memory]** → Accepted (ADR 0045); the answer limit bounds it. A spill-to-disk set is M5 work.
- **[The list-based `eval` is slow]** → Bound the proptest size (≤ 200 Elements, ≤ 6 goals, ≤ 4 variables). The performance requirements are Rust-only integration tests.
- **[Upper-bound estimates overstate retracted history]** → A selective pattern with much history may be costed high. Accepted for M3 (ADR 0048); a store may count live versions separately later without changing any contract.
- **[Closure estimates read `sub_of` versions]** → Every link-type atom is a closure Match (ADR 0044), so this is the common path. The walk reads only the `sub_of` versions whose object is in the closure, at most 2c + 64, and the planner walks each type's closure once per plan; `Planning a sugared query reads only the closure` and `Closure estimate reads only the closure` test it. If this proves too costly, the store caches the closure per commit.
- **[M2's decoded form differs from the interface assumed here]** → Only `Eval.ofDecoded` and its Rust twin change; all M3 tests build queries in the engine form.
- **[Fallible reads land in M3]** ([[tg.md/adr/0058-store-reads-are-fallible]], [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]) → M3 lands before M5, so this change makes `get` and `scan` return results and adds the `failed` outcome; the in-memory store never fails, so only fault-injecting wrapper views exercise the path until M5's durable stores do.
- **[Batch-wise read locks in the in-memory store]** → A scan sees index entries added by later commits, which it must skip by the visibility filter. The loom model of M0 gains a case: a streaming scan interleaved with a commit returns exactly the view's versions. M5 adds compaction to the same model (a scan interleaved with a compaction clamped by the view).

## Migration Plan

- `Store::stats() -> Stats` becomes `Store::counters() -> Counters`; `ReadView::scan` returns a stream and `scan_all` the old `Vec`. All callers are in this workspace (conformance suite, store-mem tests, ref-bridge); task 5.2 updates them in one step.
- `ReadView::get` and `scan` become fallible (D8); every caller in the workspace propagates the `Result` in the same step (task 5.2).
- The format 1 corpus stays and still replays. New vectors go to `testvectors/v2/` as format 2.
- M3 lands before M5. This change owns streaming scans, history scans and `Stats`; `add-persistent-stores` (M5) implements them for redb and SQLite in its own task group.
- Rollback means reverting the change; no stored data depends on it.

## Open Questions

- `amend-valid`, which the M0 design (D2) planned for M3, is a write operation and does not belong in a query change. Proposed: a separate change after M3; until then a valid-time correction stays a retract and an assert in one delta.
- Resolved by [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]: a Match's type is exact (`q:type`) or with subtypes (`q:isa`), which `Eval.ofDecoded` maps to the closure flag `withSubtypes` (Rust `with_subtypes`).
- The decoded form's names are M2's (`Query.lean`, [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]); task 0.2 reconciles them with `Eval.ofDecoded` before any Lean code.
- ADRs 0045–0049 are accepted. ADRs 0075 and 0076 amend them and are `proposed`; task 0.1 gates the Lean and Rust work on their acceptance.

## Cross-change note: vector format 2

`add-typing` (M1) and `add-query-engine` (M3) both add entries to the vector format. Both only add optional entries, so they share one **format 2** in `testvectors/v2/`: M1 adds a checker name per request and its typing entries, and this change adds history scans and named queries. The final review pass writes one merged MODIFIED text of `Lean reference and test vectors` and the format registry (ADR 0073). `add-persistent-stores` (M5) uses format 3.
