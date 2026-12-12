# Design

## Context

M0 built the kernel and the in-memory store. M1 (`add-typing`) defines derived typing `Typing.Typed ext S M k` in `Typing.lean` over any present set `S : List Element` (with an External judgment `ext : ExtJudge` and a carrier `k`), with `typedB` and `typed_check_iff`, and its Rust mirror `metastrudel-types::typed`; M4 reuses it as the builtin `of` (D13), so M1 is a prerequisite. M2 (`add-query-codec`) stores queries and rule sets as `q:` metagraphs and decodes them in Lean (`Codec.lean`, into the AST of `Query.lean`); M3 (`add-query-engine`) plans and executes EDB-only queries, states their meaning `IsAnswerI`/`IsAnswer` in `Eval.lean`, and defines `run` and `eval` in `Plan.lean`; M5 (`add-persistent-stores`) lands before M4, so M4 takes fallible reads ([[tg.md/adr/0058-store-reads-are-fallible]]) and the `failed` outcome ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]) as given. The milestone order is M3 → M5 → M4. M4 gives Calls of rule-defined predicates a meaning and two engines. The engines and the routing rule are fixed by [[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0015-two-reasoning-engines]] and [[tg.md/adr/0016-one-language-one-stored-form]]; negation by [[tg.md/adr/0010-negation-is-scoped-absence]] and [[tg.md/adr/0028-global-view-is-a-scope]]. Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: `Datalog.lean` is the semantics, the spec follows it, and `docs/predesign.md` §8.3 becomes history.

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

`Datalog.lean` lowers M2's decoded clauses (`Query.Clause`, the output of `Query.clausesOf` in `Codec.lean`) into a small first-order IR:

```lean
inductive DTerm | var (i : Nat) | ref (id : Id) | val (v : Value)
  | here                                 -- `q.here` (32900): the scope of the Call being evaluated
structure DMatch where                   -- M2's `Query.MatchPat` takes no type parameter, so the IR has its own
  id : Option DTerm; home : Option DTerm; ty : Option DTerm; subject : Option DTerm; object : Option DTerm
  withSubtypes : Bool                    -- `q:isa`: the type slot read through the `sub_of` closure, as M3's `typeAgrees`
  shape : Option Query.Shape
inductive Lit
  | match_ (m : DMatch)
  | call (p : Id) (args : List DTerm)
  | neg (body : List Lit)                -- M2's `Goal.not`; variables only inside are existential, as in M3
  | or (l r : List Lit)                  -- `;`, M2's `Goal.or`
  | cmp (op : Eval.CmpOp) (a b : DTerm)  -- =, !=, <, =< with M3's `Eval.cmp`
  | scoped (m : DTerm) (body : List Lit) -- `M |- G`, M2's `Goal.within`
structure DClause where head : Id; args : List DTerm; body : List Lit; home : Id
def lower (h : Id) : Query.Clause → Except FragmentReason DClause   -- h: the home `clausesOf` read
```

`lower` maps M2's `Goal.not`, `Goal.or` and `Goal.within` (the `q:Not`, `q:Or` and `q:Within` blocks) to `neg`, `or` and `scoped`, a `Goal.match_` to `match_` with the five `Option` slots, `withSubtypes` and `shape` copied, and the constant `q.here` (32900), wherever it occurs, to `here`, which evaluation replaces by the scope of the Call being evaluated (D2). Comparisons are Calls of builtins in M2's AST: `lower` maps Calls of `=` (32903), `!=` (32904), `<` (32905) and `=<` (32906) to `cmp .eq`, `.ne`, `.lt` and `.le`, and lowers `>` (32907) and `>=` (32908) as `<` and `=<` with their arguments swapped, exactly as M3's `ofCall` does; they are lowered, not refused. `lower` fails with a `FragmentReason` for anything outside the fragment: `higher-order` for `Goal.pi`, `Goal.sigma` and a `Term.lam`, `hypothetical` for `Goal.hyp` (`=>`), `cut` for a Call of `!` (32897), `chr` (M2's AST has no CHR form today, so the reason is kept for the closed list but not produced), and `function-symbol` for a `Term.app` (a `q:Sym` or arithmetic application) and a Call of `is` (32909). So `InFragment c := (lower h c).isOk ∧ OrderedSafe (lower h c)`. `FragmentReason` is closed: those five plus `unsafe-variable` and `unsafe-head` from `OrderedSafe`, and `reason c` returns the first that applies in that order, so the Rust mirror and `metastrudel-ref` compare reasons exactly. `lower` scans the whole clause for each lowering reason in precedence order before it reports one. `OrderedSafe` walks the body in `q:pos` order with the set of bound variables, as [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] states; `X = t` with exactly one side unbound adds X to the set ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]); `orderedSafe.check` is the same walk as a Bool, and `orderedSafe_check_iff` links them. The Rust `metastrudel-core::reason::fragment` mirrors `lower` and `orderedSafe.check` over the Rust decoded AST (`metastrudel_core::query::{Clause, Goal, MatchPat, Term, Slot}`), not the Props.

- *Alternative:* define the semantics over M2's AST directly. Rejected: every theorem would case-split over the higher-order constructors that the fragment excludes.

### D2. Semantics: scope-indexed perfect model

A fact set maps each (scope, predicate) to a finite set of tuples, as a duplicate-free `List` (sorted in Lean, so equality is list equality). It is named `FactSet`, not `Interp`, because M3's `Eval.Interp` (`Id → List Term → Prop`, read by `SatGoal`'s Call case) is the Prop-level interpretation of Calls; `toInterp : FactSet → Eval.Interp` turns one into the scope-indexed `Eval.Interp` (`Scope → Id → List Term → Prop`) that the `query` delta of this change gives M3's semantics (D14):

```lean
abbrev FactSet := List (Scope × Id × List Term)
def facts (g : Graph) (a : AsOf) (s : Scope) (m : DMatch) : List Element  -- the Elements of `Eval.View g a` that M3's `matchesEl` accepts in s
def tp (P : List DClause) (g : Graph) (a : AsOf) (lower : FactSet) (I : FactSet) : FactSet
def Stratified (P : List DClause) : Prop      -- no SCC contains a negated dependency
def stratify (P : List DClause) : Except (List Id) (List (List (List Id)))  -- strata of SCCs, or a negative cycle
instance : Decidable (Stratified P) := decidable_of_iff _ (stratify_ok_iff P)
def IsPerfect (P) (g) (a) (I : FactSet) : Prop  -- per stratum: least I closed under tp with lower strata fixed
def demanded (P) (g) (a) (s : Scope) (goal : Goal) : List (Scope × Id)  -- pairs reached from the goal
def naive (P) (g) (a) (D : List (Scope × Id)) : FactSet  -- per stratum over D, fuel = Σ_{(s,p) ∈ D} |adom|^arity p
def scopesReached (P) (m : Id) : List Scope   -- ctx m and the scopes of every `scoped` literal reachable from m
def answers (P) (g) (a) (s : Scope) (goal : Goal) : List (List Term)  -- naive over `demanded`
```

`tp` evaluates a body left to right over substitutions. A `match_` reads `facts g a s` (members of `s`, or every visible element for `all`, as M0's `inScope`). `scoped m body` evaluates `body` with the scope set to the context `m` is bound to. A `call` of the builtin `of` with arguments `(s, x, t)` reads no rule: it holds when `ofB g a s x t = true` (D13), with x ranging over the active domain when unbound. `neg body` holds when no extension of the current substitution to the variables local to `body` satisfies it (M3's `Eval.not_iff_absent`), reading `lower` for Calls; `or l r` is the union of both branches. Because Calls carry the scope, `p` in team42 and `p` in team7 are separate relations, as [[openspec:reasoning#Rule sets read the caller's scope]] requires. Inside a clause, `q.here` is the scope the clause is evaluated in, which is the scope of the Call: `tp` evaluating a Call in scope s replaces `here` by s, so `here` is `ref m` in `ctx m`, `here |- G` is G itself, `of here x t` judges in s, and in All a Match slot holding `here` matches no Element (All is not an id). The run's scope fills `q.here` only in a query body, as M3's `ofConst` does. Scopes reached through `scoped` are bounded by the contexts in the active domain, so the fact set stays finite.

Evaluation is demand-driven: `demanded` collects the (scope, predicate) pairs reached from the goal's scope through Calls and through the scopes of `scoped` literals (a scope variable contributes every Context of the active domain that it can be bound to), and `naive` evaluates only those. Its fuel is the sum over the demanded pairs of |adom|^arity, which bounds the tuples it can add. `answers_demand` states that on every demanded pair the result equals the full scope-indexed perfect model, so demand changes cost, not answers. The unit of evaluation and of caching is one (predicate, scope) pair, in Lean, in the Datalog engine and in `RoutedReasoner`.

Theorems: `tp_monotone`, `perfect_unique`, `naive_isPerfect`, `naive_fuel_enough`, `answers_demand`, `answers_nodup`, `answers_perm`, `answers_adom`, `answers_view_congr` (stated as: `view g a = view g' a → answers P g a = answers P g' a`, which with M0's `commit_monotone_time` gives "a later commit does not change answers"), `answers_scope_local`, `answers_scoped`, and `answers_noCall_eq_eval` against M3's `Eval.eval` (`eval g a s q`, the sorted, deduplicated `run` of the canonical plan, on the query `ofDecoded` gives; M3's `mem_eval_iff` links it to `IsAnswer`). A clause may contain `team7 |- G`, so answers in scope m can read team7 as well as m. `answers_scope_local` is therefore stated over `scopesReached P m`: if two graphs agree, for every scope s in `scopesReached P m`, on `IsContext s`, on the members of s and on `ofB` in s, the answers in scope `ctx m` are equal. `answers_scoped` covers the `scoped` case of `tp` ([[tg.md/adr/0046-scopes-do-not-accumulate]]): the answers of `scoped (ref m') body` in any scope s equal the answers of `body` in scope `ctx m'` when m' is a Context, and are empty otherwise. `naive` is a total function with structural fuel; it is the reference evaluator and is what `metastrudel-ref` runs.

- *Alternative:* well-founded semantics, which also gives meaning to unstratified programs. Rejected: lean-elpi's negation-as-failure does not compute it, so the agreement law would not hold, and the predesign fixes stratified negation.
- *Alternative:* scope as an ordinary first argument added by the decoder. Rejected: it would make every predicate's arity depend on a lowering step, and `answers_scope_local` would need to be stated over that encoding.

### D3. Rule bases are collected from the view ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]])

```lean
-- Query.clausesOf blake3 h p (view g a) (Codec.lean, M2, ADR 0078): the live q:Clause atoms (never q:HypClause)
--   homed in h whose head Calls p, decoded, in id order, or the first CodecError among the q:Clause atoms of h
def ruleBase (g : Graph) (a : AsOf) (goal : Goal) : Except CodecError RuleBase  -- closure of Query.clausesOf over Calls; the first CodecError ends it
theorem ruleBase_home : ruleBase g a goal = .ok R → c ∈ R.clauses → c.home = home g (c.headPred)
theorem ruleBase_noHyp : ruleBase g a goal = .ok R → c ∈ R.clauses → PS.typeOf (view g a) c.id = some Q.Clause
  -- from M2's clausesOf_sound (and clausesOf_complete for the converse); M2 has no `clausesOf_spec`
```

M4 does not define its own clause selection: it uses the codec's `clausesOf` ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]), so a clause assumed by `=>` (a `q:HypClause`) is never a global rule of its head predicate. The rule base is read from the same view as the facts, so a query as of t uses the rules visible at t. A head Call of p in a clause homed elsewhere (possible only by naming p's id explicitly, since a `q:Pred` is keyed by its home, [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]) is reported as a `foreign-clause` note, and a clause whose head Calls `of` in a home the rule base reads as a `typing-clause-ignored` note. Both are found by the head alone: collection reads each stored clause's head first (the codec's `clauseHeads`, the `metastrudel_heads` ABI entry point, `Codec::clause_heads` in Rust) and hands `clausesOf` a home's Elements without the clauses whose head Calls anything but the predicate collected, so such a clause is never decoded and never fails a solve, and each note names the clause's `q:Clause` id.

Rust never interprets the `q:` metagraph itself ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]). `metastrudel-engine` collects a rule base in rounds: for each predicate not yet loaded, scan the elements homed in its home, pass them to `Codec::clauses_of(home, pred, elements)` (the `metastrudel_core::query::Codec` trait, implemented by `metastrudel-codec`'s `LeanCodec` over the `metastrudel_clauses` ABI entry point, on the Lean pool, D8), receive the decoded clauses of that predicate as `metastrudel_core::query::Clause` values (the canonical AST), and queue the predicates they Call. The reasoning crates get the `Codec` as a trait object, so they depend on the core only. The result is a `RuleBase` holding the AST clauses and their stored elements. The differential test checks that this loop returns the clauses of Lean's `ruleBase`.

### D4. Routing per SCC

```lean
inductive Route | datalog | leanElpi
def route (rb : RuleBase) : List (List Id × Route)   -- SCCs in dependency order, each with its route
theorem route_downward_closed : (S, .datalog) ∈ route rb → S depends on S' → (S', .datalog) ∈ route rb
theorem sccwise_eq_perfect : Stratified P → evalSCCs P g a = perfectModel P g a
```

An SCC routes to `datalog` exactly when it and every SCC below it are in the fragment and stratified (D1, D2); everything else is `leanElpi`. The query body is not routed: it stays with M3's executor (`metastrudel_query::Executor`), which hands each Call to the reasoner. A query that needs `pi`, `=>` or cut at top level is written as a clause and Called. `sccwise_eq_perfect` is what lets the Datalog engine evaluate SCC by SCC and lets `metastrudel.call` hand lean-elpi a finished relation. Routing never looks at data, budgets or past runs. Router findings are notes returned with the plan, not errors, and the list is closed: the fragment reason, `floundering-risk`, `not-stratified`, `foreign-clause` and `typing-clause-ignored`. Separately from routing, `extUnderNeg rb view goal` (a Bool function in `Datalog.lean` with `extUnderNeg_check_iff`, mirrored in Rust) finds a `not` that reaches a Call of `of` whose type has an External refinement in the view; `solve` then fails with `external-under-negation` before evaluating ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]). The check reads the view's Schema, so it is not part of the route, which still depends on the rule base alone.

Rust mirrors `route` in `metastrudel-core::reason::route` (Tarjan's SCC algorithm, deterministic by predicate id). The differential test compares routes, strata and notes with `metastrudel-ref` on generated rule bases.

### D5. The Reasoner trait

```rust
pub trait Reasoner: Send + Sync {
    fn capabilities(&self) -> Caps;   // Caps { route: Route, negation: Stratified | AsFailure, hypothetical: bool, higher_order: bool }
    fn solve(&self, rules: &RuleBase, goal: &Goal, scope: Scope, view: &(dyn ReadView + Sync),
             budget: &BudgetMeter, cancel: &CancelToken) -> Result<Solutions, ReasonError>;
}
pub struct Budget { pub steps: u64, pub deadline: Option<Instant>,           // ADR 0074; no slice, no token
                    pub max_answers: Option<u64>, pub max_versions: u64 }
pub struct BudgetMeter { /* a Budget plus shared counters of steps used and versions received */ }
pub struct Solutions { pub answers: Vec<Vec<Term>>, pub outcome: Outcome, pub steps_used: u64 }  // each answer once
pub enum Outcome { Complete, Truncated, Exhausted, Cancelled, Failed(StoreError) }  // M3's run outcomes, ADR 0075 (moved to the core)
pub enum ReasonError { UnknownPredicate(Id), Arity { pred: Id, expected: usize, got: usize },
                       NonGroundAnswer(Id), ScopeUnbound(Id), ExternalUnderNegation { pred: Id, ty: Id },
                       Engine(String), Host(String), Runtime(String) }
pub trait CallHandler: Send + Sync {   // injected into the lean-elpi reasoner (X-06)
    fn call(&self, pred: Id, scope: Scope, args: &[Option<Term>], view: &(dyn ReadView + Sync),
            budget: &BudgetMeter, cancel: &CancelToken) -> Result<Vec<Vec<Term>>, CallFailure>;
}   // CallFailure: Exhausted | Cancelled | Failed(StoreError) | Error(ReasonError); never an empty Ok on failure
```

`Outcome` is M3's `metastrudel_query::Outcome` (defined in `metastrudel-query`'s `exec`); this change moves it, unchanged, to `metastrudel-core::query::engine` beside M3's engine form, and `metastrudel-query` re-exports it, so the reasoning crates keep depending on the core only. `CancelToken` wraps the `Arc<AtomicBool>` that M3's `RunOptions::cancel` already carries, so a run and its solves share one flag. `RuleBase` holds the root goal, the stored `q:` elements of the clauses (for lean-elpi, which decodes them in Lean) and the decoded clauses (`metastrudel_core::query::Clause`, for Datalog). `RoutedReasoner` in `metastrudel-engine` (a crate this change creates: M3 shipped its planner and executor as `metastrudel-query`) implements `Reasoner` by calling `route`, solving `datalog` SCCs on the Datalog engine and the rest on lean-elpi, and building the lean-elpi reasoner with a `CallHandler` that serves `metastrudel.call` from a per-solve cache of Datalog relations keyed by (predicate, scope), the one cache unit of D2. A `BudgetMeter` is shared by reference, so a nested `metastrudel.call`, and a Call's solve inside a query run, draw on the enclosing counters ([[tg.md/adr/0074-budgets-across-engines]]). A `CallFailure` makes the host predicate raise an error, never return zero rows; the lean-elpi solve then ends with that outcome (`exhausted`, `cancelled` or `failed`) and keeps only the answers it emitted before.

The view bound is `ReadView + Sync` because host predicates call it from a Lean worker thread (D8). The in-memory store's views and `PostDeltaView` already satisfy it; the trait test checks that.

- *Alternative:* return a lazy stream of answers. Rejected for M4: Datalog produces relations, and a stream across the Lean boundary would hold a worker between pulls. `max_answers` covers the common "first n" case.

### D6. Datalog engine

`metastrudel-reason-datalog` lowers the decoded clauses with the same `lower`, then evaluates each stratum by semi-naive iteration: relations are `HashSet<Vec<Term>>` with per-predicate delta sets, and each clause is evaluated once per positive Call goal, with that goal reading the previous round's delta and the others the full relation. Matches become `ReadView::scan` calls with `member_of` set to the current scope and the bound slots filled in. Evaluation is demand-driven (D2): the engine evaluates only the (predicate, scope) pairs demanded from the goal, each once, as a whole relation. It counts steps as D10 defines them (derived tuples, versions received and `Typer` calls), stops before a step beyond the limit, and checks the deadline and the token every 4,096 steps and 1,024 versions. When exhausted, cancelled or failed it returns no answers ([[openspec:reasoning#Solve outcomes]]).

- *Alternative:* return the partial relation on interruption, like lean-elpi. Rejected: a negation above an unfinished stratum would accept answers that the complete run rejects.

### D7. lean-elpi reasoner and host predicates

Lean side, in executable shells:

- `Elpi/Builtins.lean` declares, with `Elpi.Host.declareHost`, the host predicates `metastrudel.scan Pat Elem`, `metastrudel.get Id Elem`, `metastrudel.member Scope Id`, `metastrudel.call Pred Scope Args`, `metastrudel.lt A B` and `metastrudel.le A B`. Each is a `HostFn`. The first four call an `@[extern "metastrudel_host"]` C function with the solve's opaque view handle and a byte buffer: a scan request (version byte `0x01`, a presence bitmap for the six `ScanPattern` fields, then each present field in the identity encoding of ids and Terms) or an id. Rust answers with a count and the storage encoding of each Element; `Builtins.lean` decodes them and maps each Element to the lean-elpi term M2's codec uses. `metastrudel.lt` and `metastrudel.le` call M3's `cmp`, the function `Datalog.lean` uses, so D9 holds by construction. Values are mapped to lean-elpi terms by `termOfValue` and back by `valueOfTerm`, both total, with `valueOfTerm_termOfValue` proved; `termOfValue` emits the normal form (Dec normalised), so `=` as lean-elpi unification agrees with `cmp` ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]).
- `Elpi/Builtins.lean` also defines Lean host functions for `metastrudel.call` and for `of`, backed by `naive` and `ofB` of `Datalog.lean`, used when `metastrudel-ref` runs a lean-elpi solve: the reference can then judge rule bases that call `datalog` predicates or type atoms with no Rust in the loop. In the Rust reasoner the same host predicate calls the injected `CallHandler` (D5).
- `Elpi/Compile.lean` defines `toRunnable : RuleBase → Elpi.Host.Ast.Program` ([[tg.md/adr/0079-lean-elpi-program-encoding]]): every rule-defined predicate gets the current scope as an extra first argument and every Call passes it; `M |- G` compiles G with M in that argument and never uses `=>`; a Match becomes `metastrudel.scan` with the scope as `member_of`; a Call routed to `datalog`, and every Call of `of`, becomes `metastrudel.call` with the scope; `<` and `=<` become `metastrudel.lt`/`le`; `=` stays unification and `!=` its negation. `#guard`s pin nested `|-` (the innermost scope reaches the scan) and the `of` path.
- `Elpi/Solve.lean` keeps a handle table of `Elpi.Host.Query` values on the worker. `start` decodes the rule base's stored elements through `Codec.lean`, compiles them with `toRunnable`, loads them (`loadAst` when lean-elpi has it, else `Codec.lean`'s printer and `loadUnits`) together with any extra units the caller passes, builds the goal with `buildGoal` and returns a handle. `slice h n` runs `runSliceIO` and returns a solution (as bytes), `paused`, `exhausted` or an error, with the fuel the slice used. `drop h` frees the query. `startLF` and `solveLF` run a goal under LF units and return the first answer with its proof term and its host-judgment leaves, within the same step accounting (D12).
- `Export.lean` exports these three as `metastrudel_solve_start`, `metastrudel_solve_slice` and `metastrudel_solve_drop`, with byte-buffer payloads only.

Rust side, `metastrudel-reason-elpi`: `solve` takes a worker (D8), starts the query, and loops: send a slice of `min(slice, limit − used)` steps, collect any solution, stop at `exhausted`, at the step limit, at the deadline, at the answer limit, on cancellation or on a host failure, then `drop`. Because the last slice is clamped, slice size changes neither the answers nor the outcome nor the steps used ([[tg.md/adr/0074-budgets-across-engines]]). Answers are deduplicated before they are returned, and a solution with an unbound variable becomes `NonGroundAnswer`.

What lean-elpi 0.4.2 lacks, and what this design therefore proposes upstream ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]): `declareHost` and `HostFn` on `Elpi.Host` (today `CompiledProgram.declareHost` and `Elpi.Ffi.hostBuiltin` sit outside it, and host predicates work only through the C ABI with JSON terms), and `runSliceIO` (today `runSlice` is pure, so a slice cannot call an `IO` host predicate). `loadAst` is optional. Cancellation needs nothing upstream: it is done by not resuming the next slice, as `tg.md/constraints.md` records.

- *Alternative:* bulk-load the scoped facts with `Host.addFacts` before each solve. Rejected for queries: it copies the whole scope for every query. It remains the way snapshots are loaded for tests and offline checks.

### D8. Threading ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]])

`metastrudel-lean-sys` owns the Lean worker pool ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]; it shipped with M2 as `metastrudel_lean_sys::pool`, with the lanes `Reserved` and `Offline`, and lean-elpi solves run on `Offline`): N worker threads (default `min(4, cores)`), each registered with Lean once and started with a 64 MiB stack, one of them reserved for commit-path checks and codec calls (decoding and `clausesOf`). `metastrudel-reason-elpi` and the rule-base collector of D3 borrow workers from it, so Datalog solves use the pool too, for decoding. A solve takes a free worker or waits; the deadline and the cancellation token cover the wait, and every slice of that solve runs on the same worker. The caller sends `Slice { handle, n, view: *const (dyn ReadView + Sync) }` over a `crossbeam-channel` and blocks on the reply, so the view borrow outlives every host call. Host callbacks run on the worker, call the view directly and catch panics with `catch_unwind`, returning an error buffer ([[openspec:reasoning#FFI boundary safety]]). On the Lean side only `IO` and `Except` errors are reported: a compiled `panic!` prints and returns a default value, so `Elpi/*.lean` forbids `panic!`, `get!` and `[i]!` (a source check enforces it), and stack overflow or running out of memory aborts the process, which is documented rather than caught. Async callers use their runtime's blocking section. The benchmark task measures slice sizes of 1,000, 10,000 and 100,000 steps and pool sizes of 1, 4 and 8, and records the defaults it confirms.

**Benchmark (2026-12-11, task 6.6).** `cargo test -p metastrudel-reason-elpi --release --test bench -- --ignored --nocapture`, 16 concurrent solves of a chain of 150 nodes, every SCC forced to lean-elpi, wall time for all 16:

| pool (workers) | slice (steps) | scan-heavy, 45,153 steps a solve | recursion-heavy, 902 steps a solve |
|---|---|---|---|
| 1 | 1,000 / 10,000 / 100,000 | 39.6 / 39.2 / 39.3 s | 352 / 383 / 335 ms |
| 4 | 1,000 / 10,000 / 100,000 | 13.0 / 13.3 / 12.8 s | 142 / 139 / 148 ms |
| 8 | 1,000 / 10,000 / 100,000 | 5.4 / 5.5 / 5.6 s | 84 / 81 / 86 ms |

The slice size does not matter between 1,000 and 100,000 steps: a slice costs one call into Lean and the same fuel either way, and the run is dominated by the host calls inside it. The pool size does: three offline workers (pool of 4) run about three times as fast as one, and seven (pool of 8) about seven times, so throughput follows the offline workers up to the core count. The cost of a scan-heavy goal is the host callback (about 55 µs a step: each scan encodes its rows in the wire format and Lean decodes them), not the engine. The defaults stay: slices of 10,000 steps (`DEFAULT_SLICE`), a pool of `min(4, cores)` workers, one of them reserved; a larger pool is a configuration for a machine with the cores for it. Cancellation and the deadline are checked between slices, so a slice of 10,000 steps bounds how late they act.

**Which failures abort the process.** A Rust panic in a host predicate is caught at the boundary (`host_callback`) and becomes a `host` error for that call; a Rust panic in a pool job is caught by the pool and becomes `runtime`; a Lean `IO` error is an exception that `guardedIO` turns into status 4 (`runtime`); a cancelled solve is a status, not an error. Two things abort the process, because Lean offers no way to catch them: a `panic!` (or a partial accessor such as `xs[i]!`, `get!`, `fromUTF8!`) in Lean code, which `scripts/check-elpi-partial.sh` keeps out of `lean/Metastrudel/Elpi/`, and a stack overflow on a Lean worker, which the 64 MiB worker stack makes a matter of terms nested hundreds of thousands deep (the codec bounds term depth at 4,096). A deadline that expires while every offline worker is busy is covered: `Pool::run_until` withdraws the queued job, so the solve ends `exhausted` without running a slice.

### D9. Comparisons

The fragment has `=`, `!=`, `<` and `=<` (and `>` and `>=`, lowered as swapped `<` and `=<`, D1), with exactly M3's meaning (`Eval.cmp` in `Eval.lean`; in Rust `metastrudel_query::exec::cmp`, which this change moves to `metastrudel-core::query::engine` with `Outcome`, D5, so the Datalog engine calls the same function while depending on the core only): `<` and `=<` hold only between Values of one Primitive, in its order, and are false across Primitives or on ids. `X = t` binds X when exactly one side is unbound, in rules as in query bodies ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]); on lean-elpi it is unification over normal-form Values (D7). `Datalog.lean` and `Elpi/Builtins.lean` both call `cmp`, so the engines cannot differ. lean-elpi's native `<` is not used, because Dec, Time and the other tagged Values are applications in its AST (`[[constraints#Constraints#lean-elpi literal set]]`) and would not compare by value.

- *Alternative:* the kernel's total order on `Value` (Primitive rank first). Rejected: a Call-free goal would then compare differently in a clause and in a query, and `answers_noCall_eq_eval` would be false.

### D10. Budgets and errors

One Budget concept across engines ([[tg.md/adr/0074-budgets-across-engines]]): a step limit, a deadline, an answer limit and a version limit; the cancel token is passed beside it and the slice size is reasoner configuration. A lean-elpi step is a fuel unit. A Datalog step is a derived tuple, a version received from the view, or a `Typer` call, so scans, empty joins, negation probes and typing work are all bounded; these counts depend on evaluation order and are not replayable across engine versions, and M6 never decides an outcome on them, since it judges on lean-elpi only. A solve never takes a step beyond its limit. The deadline and the token are checked at least every 4,096 steps and every 1,024 versions received, and between slices. Defaults: 1,000,000 steps, no deadline, no answer limit, 10,000,000 versions, slices of 10,000; `metastrudel-engine` reads them from `[reasoner]` configuration. Nested work (`metastrudel.call`, `of` from lean-elpi, a Call's solve inside a query run) draws on the enclosing `BudgetMeter`. There is no separate commit budget: the predesign's `elpi_commit_budget_steps` is dropped, and M6 sizes each obligation's Budget from its External predicate's mode.

Errors are the closed list of [[openspec:reasoning#Reasoning errors]]: `unknown-predicate` (a Call names an element with no visible clause), `arity` (argument count differs from the predicate's), `non-ground-answer`, `scope-unbound` (a scoped goal reached on lean-elpi with its scope unbound), `external-under-negation` (D4, D13), `engine` (a lean-elpi error with its message, or a stored clause of the rule base that does not decode, with the `CodecError` code and the clause id: deterministic in the data, so an outcome `error` under [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]], not a fault), `host` (a host predicate failed or panicked) and `runtime` (the Lean runtime). A store fault is not an error: it ends the solve with outcome `failed(StoreError)` ([[tg.md/adr/0058-store-reads-are-fallible]], [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]). When several outcomes apply, the first of failed, cancelled, exhausted, truncated, complete wins. Router findings are notes (D4).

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
| `answers_demand` | Demand-driven evaluation |
| `answers_nodup` | Answers are sets |
| `answers_view_congr` | Rules and facts are read from one view |
| `answers_scope_local` | Rule sets read the caller's scope, q.here in a clause is the scope of the Call, Negation is scoped absence in rule sets |
| `answers_scoped` | Scoped goals in clauses |
| `answers_noCall_eq_eval` | Reasoning extends query semantics |
| `ruleBase_home` | Predicate definitions are homed with their predicate |
| `ruleBase_noHyp` | Hypothetical clauses are not rules |
| `route_downward_closed` | Static routing per SCC, Datalog predicates are callable from lean-elpi |
| `sccwise_eq_perfect` | Routing preserves answers |
| `of_iff` | Derived typing predicate, Typing predicate scope and domain, Typing clauses do not extend the typing predicate |
| `of_ext_sound`, `typed_ext_mono` | External refinements in the typing predicate fail closed |
| `extUnderNeg_check_iff` | External refinements under negation are refused |
| `decodeScan_encodeScan` | Host predicate payloads are bytes |
| `valueOfTerm_termOfValue` | Values reach lean-elpi in normal form |
| `plan_preserves_answers_calls` | `query`: Plans preserve answers, Calls have a scope-indexed interpretation |
| `Route` has two constructors | Exactly two engines |

Differential (proptest through `metastrudel-ref-bridge`): the Rust fragment check, stratifier, router and rule-base collection against `metastrudel-ref`; Datalog answers against the naive evaluator; lean-elpi against Datalog (the agreement law); routed against all-`lean-elpi`. Generators produce rule bases of at most 6 predicates and 12 clauses over at most 60 Elements, covering recursion, mutual recursion, negation, scoped goals, comparisons, every Primitive and the scope All. Below differential: budgets, cancellation, threading and the FFI boundary are about I/O and concurrency, so they are integration tests ([[tg.md/adr/0027-proof-first-and-source-precedence]]). `toRunnable` is pinned by `#guard`s and by the agreement proptests with nested scopes.

### D12. What M6 builds on

The ElpiChecker (M6) needs: a solve over the post-delta view, a rule base it supplies itself (typing clauses loaded from a signature, not reached from a stored goal), a Budget per obligation, the steps each solve used, and the Lean-side session to add LF units and export proof terms. This change provides the first three through `Reasoner::solve` and `RuleBase::from_clauses`, the fourth as `Solutions::steps_used` ([[openspec:reasoning#Steps used are reported]]), and the fifth as `Elpi/Solve.lean`, whose `start` takes extra units and whose `solveLF` returns a proof term with its leaves ([[openspec:reasoning#LF solve session]]). M6 uses M4's outcome names (`complete`, `truncated`, `exhausted`, `cancelled`, `failed`) and sizes each Budget from the obligation's mode; there is no `elpi_commit_budget_steps`. `metastrudel-ref` judges predicates that use type atoms or `datalog` predicates through the Lean host functions of D7. A test checker in this change proves the path works ([[openspec:reasoning#Reasoning over a post-delta view]]).

### D13. `of` is M1's `Typed`

The builtin `of` is not given its own case list. `Datalog.lean` imports `Typing.lean` and defines it from M1's judgment:

```lean
open Typing (ExtJudge holdsNone Typed typedB typed_check_iff typed_ext_mono)   -- all M1's, unchanged
def scopeCtx : Scope → Id | .ctx m => m | .all => P.Root          -- Root has no conforms_to Link (ADR 0091)
def isContextB (V : List Element) : Scope → Bool | .all => true | .ctx m => PS.isContext V m
def IsContext (V : List Element) (s : Scope) : Prop := isContextB V s = true
def OfHolds (g) (a) (s : Scope) (x : Term) (t : Id) : Prop :=
  IsContext (view g a) s ∧ Typed holdsNone (view g a) (scopeCtx s) (scopeCtx s) x t
def ofB (g) (a) (s) (x) (t) : Bool :=
  isContextB (view g a) s && typedB holdsNone (view g a) (scopeCtx s) (scopeCtx s) x t
theorem of_iff : ofB g a s x t = true ↔ OfHolds g a s x t          -- from M1's typed_check_iff
-- M1 already proves: typed_ext_mono : (∀ o, ext o = true → ext' o = true) → Typed ext S M k t T → Typed ext' S M k t T
theorem of_ext_sound : OfHolds g a s x t → ∀ ext, Typed ext (view g a) (scopeCtx s) (scopeCtx s) x t
```

M1's `Typed ext S M k` takes, besides the External judgment `ext : ExtJudge` (`Obligation → Bool`, with `holdsAll` and `holdsNone` in `Typing.lean`), a carrier `k` that only the Obligations handed to `ext` name. `of` has no carrier Link, so it passes the scope's Context; since `holdsNone` reads no field of an Obligation, M1's `typed_carrier_irrel` makes the choice immaterial. `IsContext` and `isContextB` are defined here over M0's `PS.isContext`. `of_ext_sound` follows from `holdsNone` being the least judgment and M1's `typed_ext_mono`; this change proves `of_ext_sound` and `of_iff`, not `typed_ext_mono`.

`IsContext` is true for All and for an id whose element in the view is a Context, so a scope bound to an atom or a Value gives no `of` answers, as a Match there gives none. In scope All, `of` judges in Root, so refinements are evaluated over Root's members and only Root's (absent) Bindings apply; a goal that needs a Context's Bindings is scoped to it ([[tg.md/adr/0091-typing-in-scope-all-is-typing-in-root]]). The scope s of a Call of `of` in a clause is the scope of the Call being evaluated (`q.here`, D2). `tp` evaluates a Call of `of` by `ofB`, enumerating the active domain for an unbound x or t; `answers_adom` therefore covers `of`. `ruleBase` follows Calls of `q:Pred` predicates only, so a stored clause whose head Calls `of` is never collected and `of` stays equal to `Typed`.

Rust: `metastrudel-core::reason` defines `trait Typer: Send + Sync { fn typed(&self, view: &(dyn ReadView + Sync), ctx: Id, t: &Term, ty: Id, ext: ExtJudgment) -> Result<bool, StoreError>; }`, where `ExtJudgment` is the explicit External judgment (`HoldsNone`, or `HoldsAll` as the FastChecker uses with deferral). The core cannot name `metastrudel-types`' `Obligation`, so `ExtJudgment` is a plain enum that the implementation maps to M1's `holds_none` and `holds_all`. M1's Rust `typed` is `pub fn typed(ext: ExtJudge, s: &Ps, m: Id, k: Id, t: &Term, ty: Id) -> bool` (`ExtJudge<'a> = &'a dyn Fn(&Obligation) -> bool`): it reads a present set `Ps` (a `metastrudel_core::kernel::Present` with memo tables), not a `ReadView`, and cannot fail. So `metastrudel-types` adds, in this change, a view-based `Typer` implementation: it reads the view's visible Elements once per solve (a store fault becomes `Err(StoreError)`), builds a `Present` and one `Ps` from them, and calls `typed` with the carrier set to `ctx`, as D13's Lean `ofB` does. `metastrudel-engine` passes it to `RoutedReasoner`, so `metastrudel-reason-datalog` still depends on the core only. `of` always passes `HoldsNone`, before and after M6 ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]); a Rust unit test on a hand-built view with an External predicate checks that `of` fails and the FastChecker's `HoldsAll` call holds. `of` is a leaf SCC routed to `datalog`; the `of` relation of a scope is one (predicate, scope) cache entry (D2), filled on demand, so the `Typer` is called at most once per (scope, element, type) in a solve, each call a step. lean-elpi reaches it through `metastrudel.call` like any Datalog predicate.

Fail-closed holds for positive occurrences only: under `not`, a `holdsNone` `of` would over-report (`suspicious X :- str X, not (email X)` would flag every valid email). So `of_ext_sound` is stated for positive occurrences, and `solve` refuses a rule base or goal in which a `not` reaches an `of` whose type has an External refinement, with `external-under-negation` (D4); the query delta refuses the same at query level.

Test vectors: `metastrudel-ref` generates `of` vectors over views with `sub_of` chains, Parameters bound differently in two Contexts, refinement chains and the scope All; the Datalog engine's `of` rows are compared with them, and the generators of D11 add `of` Calls to rule bodies.

- *Alternative:* keep an M4-only `of` (members, declared type, `sub_of`) and add Bindings and refinements later. Rejected: until "later", `M |- x : T` would mean one thing to the FastChecker and another to queries, and each extension would need its own agreement proof. `motivated_by` [[tg.md/adr/0007-one-declared-type]].
- *Alternative:* require X to be a member of the scope. Rejected: M1's `domain` and `range` rules type endpoints outside M by declared type, `sub_of` and Bindings (ADR 0007), so `of` would disagree with the checker; a goal that wants members adds a Match.
- *Alternative:* judge External predicates as holding (`holdsAll`, the FastChecker's choice). Rejected: the FastChecker pairs `holdsAll` with deferral, and a query has nothing to defer to, so `holdsAll` would fail open. `motivated_by` [[tg.md/adr/0039-external-refinements-fail-closed]], [[tg.md/adr/0060-commit-mode-fails-closed]].
- *Alternative:* evaluate `of` inside lean-elpi with `typedB`. Rejected: `Typed` needs the whole present set, which would have to be copied into Lean per solve; the Rust mirror builds it from the view in-process and is differentially tested by M1.

### D14. Calls in queries (the `query` delta)

M3's meaning `IsAnswerI I` (`Eval.lean`) takes an interpretation of Calls with no scope (`Eval.Interp := Id → List Term → Prop`), read only by `SatGoal`'s Call case; `IsAnswer` is `IsAnswerI noCalls`, and `run` and `eval` (`Plan.lean`) take no interpretation, because every Call is refused before planning. That refusal has one place in each language: Lean `Query.prepare` in `Plan.lean` (`EvalError.callNeedsReasoner`), and Rust `metastrudel_query::safe::check` (`EngineError::CallNeedsReasoner`), which both `prepare` and `Planner::plan` call. This change gives the `query` capability a MODIFIED and ADDED delta (`specs/query`): the interpretation becomes scope-indexed (`Scope → Id → List Term → Prop`) and `run` and `eval` take it, filled by `toInterp` of the perfect model (D2); with a Reasoner supplied, `check` no longer refuses Calls, and the executor's Call step runs one solve per (Call, scope) with every argument unbound, joining its answer set with the run. `plan_preserves_answers_calls` generalises M3's `plan_preserves_answers` to every finite scope-indexed interpretation; it is proved in `Plan.lean` by this change.

Outcomes compose ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]): the run ends with the first of its own and its solves' outcomes in the order failed, cancelled, exhausted, truncated, complete. A Call under a query-level `not` is used only when its solve is complete; otherwise the run ends with that solve's outcome and emits nothing that depends on the negation. A Call's solve shares the run's `BudgetMeter` (D5): the run's step limit (default 1,000,000 per run), what is left of its version limit, its deadline and its token, and no answer limit. M3's `RunOptions` has `answer_limit`, `version_limit`, `deadline` and `cancel` but no step limit; this change adds `step_limit` to it and builds the run's `BudgetMeter` from them.

- *Alternative:* push bound arguments into each solve (one solve per binding). Rejected: the number of solves would grow with the run's intermediate results, and their budgets would have no simple sharing rule.

## Risks / Trade-offs

- **[The lean-elpi release with ADR 0052's change is late]** → The Lean semantics, the Datalog engine, routing and their differential tests do not depend on it, and land first. The lean-elpi tasks (section 6) are gated; the agreement-law tests wait with them.
- **[A lean-elpi release moves past Lean 4.35.0]** → The toolchain bump is its own task with `lake build` and the full differential run; the constraint section is updated in the same change.
- **[`perfect_unique`, `naive_isPerfect` and `sccwise_eq_perfect` take longer than planned]** → They may land as tracked `sorry`s, reported in tasks, like M0's fixpoint lemmas. The differential tests cover them meanwhile.
- **[Recomputing recursive predicates per query is slow on large graphs]** → Accepted for M4 ([[tg.md/adr/0050-derived-facts-are-not-stored]]). The relation cache is per solve; a cross-solve cache needs its own ADR.
- **[Ordered safety surprises users who write Datalog]** → The `floundering-risk` note names the clause and variable, and the DSL docs show the fix (move the binder first).
- **[A host predicate call per Match on lean-elpi is expensive]** → Host calls are synchronous on the worker with no channel hop (D8); the benchmark task measures it.
- **[M1, M2 or M3 interfaces differ from what Impact assumes]** → Task 0.1 reconciled the names against the shipped M1, M2 and M3 code; the spec text uses no M1/M2/M3 identifier except `Typed`, `typedB`, `typed`, `holdsNone`, `holdsAll`, `IsAnswerI`, `IsAnswer`, `eval`, `run`, `planOk`, `plan_preserves_answers`, `cmp`, `clausesOf`, `clausesOf_sound`, the run outcome names and the `q:` forms named in the predesign and ADRs 0042–0043.
- **[`of` enumerates the active domain for an unbound element]** → Correct but slow on large views. The Datalog engine may narrow the candidates (elements whose declared type is at or below T, or below a Binding object of T in M, and stored Values of T's base Primitive) as long as the differential test against `ofB` holds.
- **[Fail-closed `of` under-reports once M6 stores External predicates]** → Intended and permanent ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]): a Value accepted by the ElpiChecker is never answered as having the refined type by `of`; a query that wants verdicts reads the `chk:Ledger`. Under `not` the under-report would become an over-report, which is why such goals are refused with `external-under-negation`.
- **[Charging scans and `Typer` calls as Datalog steps exhausts goals that fit the old count]** → The benchmark task (6.6) re-measures the default step limit on scan-heavy goals.

## Migration Plan

Additive. No stored element changes; derived facts are not stored. Rollback means reverting the change.

## Open Questions

- Settled by task 0.1: M1's Rust `typed` takes an explicit External judgment and a carrier but reads a `Ps`, not a `ReadView`, so `metastrudel-types` adds the view-based `Typer` (D13).
- Settled by task 0.1: M2's forms are `Goal.not`, `Goal.or`, `Goal.within`, `Goal.hyp` and Calls of the comparison builtins 32903–32908 (D1); M3's semantics is `IsAnswerI`/`IsAnswer` in `Eval.lean` and `run`/`eval` in `Plan.lean` (D14).
- Default slice size and pool size: 10,000 steps and `min(4, cores)` until the benchmark (task 6.6) confirms or changes them.
- Settled by task 0.1: M3 did not create `metastrudel-engine` (its planner and executor are `metastrudel-query`), so this change creates it for `RoutedReasoner`; the Call step goes into `metastrudel-query`'s executor.
- ADRs 0050–0054 were accepted in `13c06d4`; ADRs 0074, 0079, 0088 and 0091 are accepted (task 0.1).
