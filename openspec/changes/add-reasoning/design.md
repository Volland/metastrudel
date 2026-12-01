# Design

## Context

M0 built the kernel and the in-memory store. M1 (`add-typing`) defines derived typing `Typed` in `Typing.lean` over any present set, with `typedB` and `typed_check_iff`, and its Rust mirror `metastrudel-types::typed`; M4 reuses it as the builtin `of` (D13), so M1 is a prerequisite. M2 (`add-query-codec`) stores queries and rule sets as `q:` metagraphs and decodes them in Lean; M3 (`add-query-engine`) plans and executes EDB-only queries and states their semantics `eval` in `Eval.lean`. M4 gives Calls of rule-defined predicates a meaning and two engines. The engines and the routing rule are fixed by [[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0015-two-reasoning-engines]] and [[tg.md/adr/0016-one-language-one-stored-form]]; negation by [[tg.md/adr/0010-negation-is-scoped-absence]] and [[tg.md/adr/0028-global-view-is-a-scope]]. Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: `Datalog.lean` is the semantics, the spec follows it, and `docs/predesign.md` §8.3 becomes history.

Motivation: see proposal.md (Why). Requirements: see `specs/reasoning`.

### Constraints the design must respect

Each can become a `Constraint` section with `constrains` edges (task 0.3).

- **lean-elpi platform** (`[[constraints#Constraints#lean-elpi platform]]`): Lean 4.35.0, no Mathlib, only `Elpi.Host`. Binds D6, D7 and D8, and the Lean module split of D1.
- **lean-elpi literal set** (`[[constraints#Constraints#lean-elpi literal set]]`): Values other than Int and Str are tagged applications in the lean-elpi AST. Binds D9 (comparisons) and the host predicates' term mapping in D7.
- **lean-elpi trust boundary** (`[[constraints#Constraints#lean-elpi trust boundary]]`): lean-elpi answers are trusted, not proved. Binds what D11 may claim: proofs stop at `Datalog.lean`; lean-elpi is covered by the agreement law, differentially.
- **Crate dependency rule** (`docs/predesign.md` §4, `openspec/config.yaml`): reasoning crates depend only on `metastrudel-core` traits. Binds D5 and D10.
- **One typing judgment** ([[tg.md/adr/0007-one-declared-type]], [[openspec:typing#Derived typing]]): `M ⊢ x : T` has one definition, M1's `Typed`; queries and the checker must not disagree. Binds D13 and the `of` case of D2.
- **External predicates fail closed** ([[tg.md/adr/0039-external-refinements-fail-closed]], [[tg.md/adr/0060-commit-mode-fails-closed]]): an unjudged External predicate never lets a claim through. Binds the External judgment D13 passes to `Typed`.
- **Spec modules are total** (`openspec/config.yaml`, Lean encoding practices): binds D1–D4; `Elpi/*.lean` are executable shells and may use `IO` and `partial`.

## Goals / Non-Goals

**Goals:**

- One normative semantics for Calls (`Datalog.lean`), with decidable fragment, safety and stratification checks, each in the Prop / Bool / `check_iff` form, and a naive evaluator that `metastrudel-ref` runs.
- One meaning for `x is of type T in M`: the builtin `of` is M1's `Typed` in the run's scope and view (D13).
- A semi-naive Rust Datalog engine and an in-process lean-elpi reasoner behind one `Reasoner` trait, routed statically per SCC, with the agreement law tested on generated programs.
- A threading, budget and cancellation model for lean-elpi that answers predesign open question 3, using only `Elpi.Host`.

**Non-Goals:**

- The ElpiChecker, LF typing rules and certificates (M6). This change offers the interface (D12).
- User typing rules extending `of`, and running External predicates inside `of` (M6). `of` is exactly M1's `Typed` (D13).
- Stored or cached derived facts across solves ([[tg.md/adr/0050-derived-facts-are-not-stored]]).
- Goal-directed Datalog (magic sets, demand transformation), tabling on lean-elpi, and aggregates.
- A Lean model of semi-naive evaluation: the Rust engine is implemented once and tested against the naive reference.

## Decisions

### D1. Datalog.lean: the IR, the fragment and safety

`Datalog.lean` lowers M2's decoded clauses (`Query.Clause`) into a small first-order IR:

```lean
inductive DTerm | var (i : Nat) | ref (id : Id) | val (v : Value)
inductive Lit
  | match_ (m : MatchPat DTerm)          -- five slots, as M2's Match
  | call (p : Id) (args : List DTerm)
  | neg (body : List Lit)                -- variables only inside are existential, as in M3
  | or (l r : List Lit)                  -- `;`, M2's q:Or
  | cmp (op : CmpOp) (a b : DTerm)       -- =, !=, <, =< with M3's `cmp`
  | scoped (m : DTerm) (body : List Lit) -- `M |- G`
structure DClause where head : Id; args : List DTerm; body : List Lit; home : Id
def lower : Query.Clause → Except FragmentReason DClause
```

`lower` maps M2's `q:Not`, `q:Or` and `q:Within` blocks to `neg`, `or` and `scoped`, and fails with a `FragmentReason` (`higher-order` for `pi` and `sigma`, `hypothetical`, `cut`, `chr`, `function-symbol` for `q:Sym` terms and arithmetic) for anything outside the fragment, so `InFragment c := (lower c).isOk ∧ OrderedSafe (lower c)`. `OrderedSafe` walks the body in `q:pos` order with the set of bound variables, as [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] states; `orderedSafe.check` is the same walk as a Bool, and `orderedSafe_check_iff` links them. The Rust `metastrudel-core::reason::fragment` mirrors `lower` and `orderedSafe.check`, not the Props.

- *Alternative:* define the semantics over M2's AST directly. Rejected: every theorem would case-split over the higher-order constructors that the fragment excludes.

### D2. Semantics: scope-indexed perfect model

An interpretation maps each (scope, predicate) to a finite set of tuples, as a duplicate-free `List` (sorted in Lean, so equality is list equality):

```lean
abbrev Interp := List (Scope × Id × List Term)
def facts (g : Graph) (a : AsOf) (s : Scope) (m : MatchPat Term) : List Element  -- M3's scan semantics
def tp (P : List DClause) (g : Graph) (a : AsOf) (lower : Interp) (I : Interp) : Interp
def Stratified (P : List DClause) : Prop      -- no SCC contains a negated dependency
def stratify (P : List DClause) : Except (List Id) (List (List (List Id)))  -- strata of SCCs, or a negative cycle
instance : Decidable (Stratified P) := decidable_of_iff _ (stratify_ok_iff P)
def IsPerfect (P) (g) (a) (I : Interp) : Prop  -- per stratum: least I closed under tp with lower strata fixed
def naive (P) (g) (a) : Interp                 -- per stratum, iterate tp with fuel = |adom|^arity per predicate
def answers (P) (g) (a) (s : Scope) (goal : Goal) : List (List Term)
```

`tp` evaluates a body left to right over substitutions. A `match_` reads `facts g a s` (members of `s`, or every visible element for `all`). `scoped m body` evaluates `body` with the scope set to the context `m` is bound to. A `call` of the builtin `of` with arguments `(s, x, t)` reads no rule: it holds when `ofB g a s x t = true` (D13), with x ranging over the active domain when unbound. `neg body` holds when no extension of the current substitution to the variables local to `body` satisfies it (M3's `not_iff_absent`), reading `lower` for Calls; `or l r` is the union of both branches. Because Calls carry the scope, `p` in team42 and `p` in team7 are separate relations, as [[openspec:reasoning#Rule sets read the caller's scope]] requires. Scopes reached through `scoped` are bounded by the contexts in the active domain, so the interpretation stays finite.

Theorems: `tp_monotone`, `perfect_unique`, `naive_isPerfect`, `naive_fuel_enough`, `answers_nodup`, `answers_perm`, `answers_adom`, `answers_view_congr` (stated as: `view g a = view g' a → answers P g a = answers P g' a`, which with M0's `commit_monotone_time` gives "a later commit does not change answers"), `answers_scope_local`, and `answers_noCall_eq_eval` against M3's `eval`. `answers_scope_local` is stated as: if two graphs have the same members of m and the same `ofB` in m, the answers in scope `ctx m` are equal; Matches and negation read only m's members, and `of` reads the typing view of D13. `naive` is a total function with structural fuel; it is the reference evaluator and is what `metastrudel-ref` runs.

- *Alternative:* well-founded semantics, which also gives meaning to unstratified programs. Rejected: lean-elpi's negation-as-failure does not compute it, so the agreement law would not hold, and the predesign fixes stratified negation.
- *Alternative:* scope as an ordinary first argument added by the decoder. Rejected: it would make every predicate's arity depend on a lowering step, and `answers_scope_local` would need to be stated over that encoding.

### D3. Rule bases are collected from the view ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]])

```lean
def clausesOf (g : Graph) (a : AsOf) (p : Id) : List Query.Clause  -- visible q:Clause, head Calls p, home = home p
def ruleBase (g : Graph) (a : AsOf) (goal : Goal) : RuleBase        -- closure of clausesOf over Calls
theorem ruleBase_home : c ∈ (ruleBase g a goal).clauses → c.home = home g (c.headPred)
```

The rule base is read from the same view as the facts, so a query as of t uses the rules visible at t. A head Call of p in a clause homed elsewhere (possible only by naming p's id explicitly, since a `q:Pred` is keyed by its home, [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]) is reported as a `foreign-clause` note.

Rust never reads the `q:` metagraph itself ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]). `metastrudel-engine` collects a rule base in rounds: for each predicate not yet loaded, scan the elements homed in its home, have `Codec.lean` decode them through the ABI into the canonical AST, keep the clauses whose head is that predicate, and queue the predicates they Call. The result is a `RuleBase` holding the AST clauses and their stored elements. The differential test checks that this loop returns the clauses of Lean's `ruleBase`.

### D4. Routing per SCC

```lean
inductive Route | datalog | leanElpi
def route (rb : RuleBase) : List (List Id × Route)   -- SCCs in dependency order, each with its route
theorem route_downward_closed : (S, .datalog) ∈ route rb → S depends on S' → (S', .datalog) ∈ route rb
theorem sccwise_eq_perfect : Stratified P → evalSCCs P g a = perfectModel P g a
```

An SCC routes to `datalog` exactly when it and every SCC below it are in the fragment and stratified (D1, D2); everything else is `leanElpi`. The query body is not routed: it stays with M3's executor, which hands each Call to the reasoner. A query that needs `pi`, `=>` or cut at top level is written as a clause and Called. `sccwise_eq_perfect` is what lets the Datalog engine evaluate SCC by SCC and lets `metastrudel.call` hand lean-elpi a finished relation. Routing never looks at data, budgets or past runs. Router findings (`floundering-risk`, `not-stratified`, `foreign-clause`, the fragment reason) are notes returned with the plan, not errors.

Rust mirrors `route` in `metastrudel-core::reason::route` (Tarjan's SCC algorithm, deterministic by predicate id). The differential test compares routes, strata and notes with `metastrudel-ref` on generated rule bases.

### D5. The Reasoner trait

```rust
pub trait Reasoner: Send + Sync {
    fn capabilities(&self) -> Caps;   // Caps { route: Route, negation: Stratified | AsFailure, hypothetical: bool, higher_order: bool }
    fn solve(&self, rules: &RuleBase, goal: &Goal, scope: Scope,
             view: &(dyn ReadView + Sync), budget: &Budget) -> Result<Solutions, ReasonError>;
}
pub struct Budget { pub steps: u64, pub slice: u32, pub deadline: Option<Instant>,
                    pub max_answers: Option<u64>, pub cancel: Option<CancelToken> }
pub struct Solutions { pub answers: Vec<Vec<Term>>, pub outcome: Outcome }   // each answer once, no order
pub enum Outcome { Complete, Truncated, Exhausted, Cancelled }               // M3's run outcomes
pub enum ReasonError { UnknownPredicate(Id), Arity { pred: Id, expected: usize, got: usize },
                       NonGroundAnswer(Id), ScopeUnbound(Id), Store(StoreError),
                       Engine(String), Host(String), Runtime(String) }
```

`RuleBase` holds the root goal, the stored `q:` elements of the clauses (for lean-elpi, which decodes them in Lean) and the decoded clauses (for Datalog). `RoutedReasoner` in `metastrudel-engine` implements `Reasoner` by calling `route`, solving `datalog` SCCs on the Datalog engine and the rest on lean-elpi, and serving `metastrudel.call` from a per-solve cache of Datalog relations keyed by (predicate, scope).

The view bound is `ReadView + Sync` because host predicates call it from a Lean worker thread (D8). The in-memory store's views and `PostDeltaView` already satisfy it; the trait test checks that.

- *Alternative:* return a lazy stream of answers. Rejected for M4: Datalog produces relations, and a stream across the Lean boundary would hold a worker between pulls. `max_answers` covers the common "first n" case.

### D6. Datalog engine

`metastrudel-reason-datalog` lowers the decoded clauses with the same `lower`, then evaluates each stratum by semi-naive iteration: relations are `HashSet<Vec<Term>>` with per-predicate delta sets, and each clause is evaluated once per positive Call goal, with that goal reading the previous round's delta and the others the full relation. Matches become `ReadView::scan` calls with `member_of` set to the current scope and the bound slots filled in. The engine counts derived tuples as steps (D10) and checks the budget every 4,096 steps and between rounds. When exhausted or cancelled it returns no answers ([[openspec:reasoning#Solve outcomes]]).

- *Alternative:* return the partial relation on interruption, like lean-elpi. Rejected: a negation above an unfinished stratum would accept answers that the complete run rejects.

### D7. lean-elpi reasoner and host predicates

Lean side, in executable shells:

- `Elpi/Builtins.lean` declares, with `Elpi.Host.declareHost`, the host predicates `metastrudel.scan Pat Elem`, `metastrudel.get Id Elem`, `metastrudel.member Scope Id`, `metastrudel.call Pred Scope Args`, `metastrudel.lt A B` and `metastrudel.le A B`. Each is a `HostFn`. The first four call an `@[extern "metastrudel_host"]` C function with the solve's opaque view handle and a byte buffer: a scan request (version byte `0x01`, a presence bitmap for the six `ScanPattern` fields, then each present field in the identity encoding of ids and Terms) or an id. Rust answers with a count and the storage encoding of each Element; `Builtins.lean` decodes them and maps each Element to the lean-elpi term M2's codec uses. `metastrudel.lt` and `metastrudel.le` call M3's `cmp`, the function `Datalog.lean` uses, so D9 holds by construction.
- `Elpi/Solve.lean` keeps a handle table of `Elpi.Host.Query` values on the worker. `start` decodes the rule base's stored elements through `Codec.lean` to `Elpi.Host.Ast`, loads them (`loadAst` when lean-elpi has it, else `Codec.lean`'s printer and `loadUnits`), builds the goal with `buildGoal` and returns a handle. `slice h n` runs `runSliceIO` and returns a solution (as bytes), `paused`, `exhausted` or an error. `drop h` frees the query.
- `Export.lean` exports these three as `metastrudel_solve_start`, `metastrudel_solve_slice` and `metastrudel_solve_drop`, with byte-buffer payloads only.

Rust side, `metastrudel-reason-elpi`: `solve` takes a worker (D8), starts the query, and loops: send a slice, collect any solution, stop at `exhausted`, at the budget, at the deadline, at the answer limit or on cancellation, then `drop`. Answers are deduplicated before they are returned, and a solution with an unbound variable becomes `NonGroundAnswer`.

What lean-elpi 0.4.2 lacks, and what this design therefore proposes upstream ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]): `declareHost` and `HostFn` on `Elpi.Host` (today `CompiledProgram.declareHost` and `Elpi.Ffi.hostBuiltin` sit outside it, and host predicates work only through the C ABI with JSON terms), and `runSliceIO` (today `runSlice` is pure, so a slice cannot call an `IO` host predicate). `loadAst` is optional. Cancellation needs nothing upstream: it is done by not resuming the next slice, as `tg.md/constraints.md` records.

- *Alternative:* bulk-load the scoped facts with `Host.addFacts` before each solve. Rejected for queries: it copies the whole scope for every query. It remains the way snapshots are loaded for tests and offline checks.

### D8. Threading ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]])

`metastrudel-reason-elpi` starts N worker threads (default `min(4, cores)`), each calling `metastrudel-lean-sys`'s thread registration once. A solve takes a free worker (or waits), and every slice of that solve runs on it. The caller sends `Slice { handle, n, view: *const (dyn ReadView + Sync) }` over a `crossbeam-channel` and blocks on the reply, so the view borrow outlives every host call. Host callbacks run on the worker, call the view directly and catch panics with `catch_unwind`, returning an error buffer ([[openspec:reasoning#FFI boundary safety]]). Async callers use their runtime's blocking section. The benchmark task measures slice sizes of 1,000, 10,000 and 100,000 steps and pool sizes of 1, 4 and 8, and records the defaults it confirms.

### D9. Comparisons

The fragment has `=`, `!=`, `<` and `=<`, with exactly M3's meaning (`cmp` in `Eval.lean`): `<` and `=<` hold only between Values of one Primitive, in its order, and are false across Primitives or on ids. `Datalog.lean` and `Elpi/Builtins.lean` both call `cmp`, so the engines cannot differ. lean-elpi's native `<` is not used, because Dec, Time and the other tagged Values are applications in its AST (`[[constraints#Constraints#lean-elpi literal set]]`) and would not compare by value.

- *Alternative:* the kernel's total order on `Value` (Primitive rank first). Rejected: a Call-free goal would then compare differently in a clause and in a query, and `answers_noCall_eq_eval` would be false.

### D10. Budgets and errors

A lean-elpi step is a fuel unit; a Datalog step is a derived tuple, counting duplicates. Defaults: 1,000,000 steps, slices of 10,000, no deadline, no answer limit; `metastrudel-engine` reads them from `[reasoner]` configuration. The checker budget `elpi_commit_budget_steps` (predesign §10.2) is M6's. Errors are the closed list of [[openspec:reasoning#Reasoning errors]]: `unknown-predicate` (a Call names an element with no visible clause), `arity` (argument count differs from the predicate's), `non-ground-answer`, `scope-unbound` (a scoped goal reached on lean-elpi with its scope unbound), `store` (a `StoreError` from the view, [[tg.md/adr/0058-store-reads-are-fallible]]), `engine` (a lean-elpi error, with its message), `host` (a host predicate failed or panicked) and `runtime` (the Lean runtime). Router findings are notes.

### D11. Verification mapping

Proofs (Lean, no `sorry` except the tracked ones in proposal):

| Theorem | Verifies |
|---|---|
| `inFragment_check_iff` | Datalog fragment |
| `orderedSafe_check_iff` | Ordered safety |
| `stratify_sound`, `stratify_complete` | Stratification |
| `tp_monotone`, `perfect_unique`, `answers_perm` | Least-fixpoint semantics |
| `naive_isPerfect` | Naive evaluator in the reference |
| `naive_fuel_enough`, `answers_adom` | Answers stay in the active domain |
| `answers_nodup` | Answers are sets |
| `answers_view_congr` | Rules and facts are read from one view |
| `answers_scope_local` | Rule sets read the caller's scope, Scoped goals in clauses, Negation is scoped absence in rule sets |
| `answers_noCall_eq_eval` | Reasoning extends query semantics |
| `ruleBase_home` | Predicate definitions are homed with their predicate |
| `route_downward_closed` | Static routing per SCC, Datalog predicates are callable from lean-elpi |
| `sccwise_eq_perfect` | Routing preserves answers |
| `of_iff` | Derived typing predicate, Typing predicate scope and domain, Typing clauses do not extend the typing predicate |
| `of_ext_sound`, `typed_ext_mono` | External refinements in the typing predicate fail closed |
| `decodeScan_encodeScan` | Host predicate payloads are bytes |
| `Route` has two constructors | Exactly two engines |

Differential (proptest through `metastrudel-ref-bridge`): the Rust fragment check, stratifier, router and rule-base collection against `metastrudel-ref`; Datalog answers against the naive evaluator; lean-elpi against Datalog (the agreement law); routed against all-`lean-elpi`. Generators produce rule bases of at most 6 predicates and 12 clauses over at most 60 Elements, covering recursion, mutual recursion, negation, scoped goals, comparisons, every Primitive and the scope All. Below differential: budgets, cancellation, threading and the FFI boundary are about I/O and concurrency, so they are integration tests ([[tg.md/adr/0027-proof-first-and-source-precedence]]).

### D12. What M6 builds on

The ElpiChecker (M6) needs: a solve over the post-delta view, a rule base it supplies itself (typing clauses loaded from a signature, not reached from a stored goal), a budget per commit, and the Lean-side session to add LF units and export proof terms. This change provides the first three through `Reasoner::solve` and `RuleBase::from_clauses`, and the fourth as `Elpi/Solve.lean`, whose `start` takes extra units. A test checker in this change proves the path works ([[openspec:reasoning#Reasoning over a post-delta view]]).

### D13. `of` is M1's `Typed`

The builtin `of` is not given its own case list. `Datalog.lean` imports `Typing.lean` and defines it from M1's judgment:

```lean
def holdsNone : ExtJudge := fun _ _ _ => false
def scopeCtx : Scope → Id | .ctx m => m | .all => rootId          -- Root has no conforms_to Link
def OfHolds (g) (a) (s : Scope) (x : Term) (t : Id) : Prop :=
  IsContext (view g a) s ∧ Typed holdsNone (view g a) (scopeCtx s) x t
def ofB (g) (a) (s) (x) (t) : Bool :=
  isContextB (view g a) s && typedB holdsNone (view g a) (scopeCtx s) x t
theorem of_iff : ofB g a s x t = true ↔ OfHolds g a s x t          -- from M1's typed_check_iff
theorem typed_ext_mono : (∀ r m v, e₁ r m v → e₂ r m v) → Typed e₁ S M x t → Typed e₂ S M x t
theorem of_ext_sound : OfHolds g a s x t → ∀ ext, Typed ext (view g a) (scopeCtx s) x t
```

`IsContext` is true for All and for an id whose element in the view is a Context, so a scope bound to an atom or a Value gives no `of` answers, as a Match there gives none. `tp` evaluates a Call of `of` by `ofB`, enumerating the active domain for an unbound x or t; `answers_adom` therefore covers `of`. `ruleBase` follows Calls of `q:Pred` predicates only, so a stored clause whose head Calls `of` is never collected and `of` stays equal to `Typed`.

Rust: `metastrudel-core::reason` defines `trait Typer: Send + Sync { fn typed(&self, view: &(dyn ReadView + Sync), ctx: Id, t: &Term, ty: Id) -> Result<bool, StoreError>; }`. `metastrudel-types` implements it with its `typed` (the mirror of `typedB`), and `metastrudel-engine` passes it to `RoutedReasoner`, so `metastrudel-reason-datalog` still depends on the core only. `of` is a leaf SCC routed to `datalog`; the Datalog engine fills its relation per (scope, bound arguments) by calling the `Typer`, at most once per solve, and lean-elpi reaches it through `metastrudel.call` like any Datalog predicate. Rust needs no `holdsNone`: no stored Element can carry an External predicate before M6, and the Lean `#guard`s pin the fail-closed case on a hand-built view, as M1 pins deferral.

Test vectors: `metastrudel-ref` generates `of` vectors over views with `sub_of` chains, Parameters bound differently in two Contexts, refinement chains and the scope All; the Datalog engine's `of` rows are compared with them, and the generators of D11 add `of` Calls to rule bodies.

- *Alternative:* keep an M4-only `of` (members, declared type, `sub_of`) and add Bindings and refinements later. Rejected: until "later", `M |- x : T` would mean one thing to the FastChecker and another to queries, and each extension would need its own agreement proof. `motivated_by` [[tg.md/adr/0007-one-declared-type]].
- *Alternative:* require X to be a member of the scope. Rejected: M1's `domain` and `range` rules type endpoints outside M by declared type, `sub_of` and Bindings (ADR 0007), so `of` would disagree with the checker; a goal that wants members adds a Match.
- *Alternative:* judge External predicates as holding (`holdsAll`, the FastChecker's choice). Rejected: the FastChecker pairs `holdsAll` with deferral, and a query has nothing to defer to, so `holdsAll` would fail open. `motivated_by` [[tg.md/adr/0039-external-refinements-fail-closed]], [[tg.md/adr/0060-commit-mode-fails-closed]].
- *Alternative:* evaluate `of` inside lean-elpi with `typedB`. Rejected: `Typed` needs the whole present set, which would have to be copied into Lean per solve; the Rust mirror reads the view directly and is differentially tested by M1.

## Risks / Trade-offs

- **[The lean-elpi release with ADR 0052's change is late]** → The Lean semantics, the Datalog engine, routing and their differential tests do not depend on it, and land first. The lean-elpi tasks (section 6) are gated; the agreement-law tests wait with them.
- **[A lean-elpi release moves past Lean 4.35.0]** → The toolchain bump is its own task with `lake build` and the full differential run; the constraint section is updated in the same change.
- **[`perfect_unique`, `naive_isPerfect` and `sccwise_eq_perfect` take longer than planned]** → They may land as tracked `sorry`s, reported in tasks, like M0's fixpoint lemmas. The differential tests cover them meanwhile.
- **[Recomputing recursive predicates per query is slow on large graphs]** → Accepted for M4 ([[tg.md/adr/0050-derived-facts-are-not-stored]]). The relation cache is per solve; a cross-solve cache needs its own ADR.
- **[Ordered safety surprises users who write Datalog]** → The `floundering-risk` note names the clause and variable, and the DSL docs show the fix (move the binder first).
- **[A host predicate call per Match on lean-elpi is expensive]** → Host calls are synchronous on the worker with no channel hop (D8); the benchmark task measures it.
- **[M1, M2 or M3 interfaces differ from what Impact assumes]** → Task 0.1 reconciles the names before any code; the spec text uses no M1/M2/M3 identifier except `Typed`, `typedB`, `typed`, `eval`, `cmp`, the run outcome names and the `q:` forms named in the predesign and ADRs 0042–0043.
- **[`of` enumerates the active domain for an unbound element]** → Correct but slow on large views. The Datalog engine may narrow the candidates (elements whose declared type is at or below T, or below a Binding object of T in M, and stored Values of T's base Primitive) as long as the differential test against `ofB` holds.
- **[Fail-closed `of` under-reports once M6 stores External predicates]** → Intended: a Value accepted by the ElpiChecker is not answered as having the refined type until a change passes the ElpiChecker's judgment to `of`, which amends [[openspec:reasoning#External refinements in the typing predicate fail closed]].

## Migration Plan

Additive. No stored element changes; derived facts are not stored. Rollback means reverting the change.

## Open Questions

- Whether M1's Rust `typed` already takes a `ReadView`; if it takes a materialised present set, `metastrudel-types` adds a view-based entry point in its own crate (task 0.1).
- The exact names of M2's `q:` forms for `not`, comparisons and scoped goals, and of M3's `eval`: reconciled in task 0.1.
- Default slice size and pool size: 10,000 steps and `min(4, cores)` until the benchmark (task 6.6) confirms or changes them.
- Whether `metastrudel-engine` already exists from M3: if so, `RoutedReasoner` is a module in it; if not, this change creates it.
- ADRs 0050–0054 are `proposed`; task 0.1 sets them to `accepted` or changes them.
