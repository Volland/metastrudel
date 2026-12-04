# Proposal

## Why

Milestone **M4 Reasoning** (`docs/predesign.md` §11): after M1 (`add-typing`) defines derived typing `Typed`, M2 (`add-query-codec`) stores queries and rule sets as `q:` metagraphs and M3 (`add-query-engine`) answers EDB-only queries, a Call of a rule-defined predicate still has no meaning and no engine. M4 gives Calls a normative semantics in Lean (`Datalog.lean`: least fixpoint, stratified negation as scoped absence), and runs them on exactly two engines: the native semi-naive Datalog engine for the Datalog fragment, and lean-elpi in-process for everything else. Routing is static per predicate SCC, and the agreement law between the engines is tested differentially ([[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0015-two-reasoning-engines]], [[tg.md/adr/0016-one-language-one-stored-form]]).

The builtin `of` (what `p X` Calls) is defined as M1's `Typed` in the run's scope and view, not as a narrower case list of its own, so queries, rules and the typing checker give one answer to "x is of type T in M" ([[tg.md/adr/0007-one-declared-type]]). External refinements, which M1 defers and M6 runs, count as not holding in `of`, before and after M6: it fails closed for positive occurrences, and a `not` that reaches such an `of` is refused ([[tg.md/adr/0039-external-refinements-fail-closed]], [[tg.md/adr/0060-commit-mode-fails-closed]], [[tg.md/adr/0071-of-is-fail-closed-after-m6]]).

Reading lean-elpi 0.4.2 against the M4 plan found one gap: host predicates and resumable fuel slices exist, but not in the same run, and the Lean side of host predicates is outside `Elpi.Host`. This change proposes the lean-elpi addition instead of calling engine internals ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]).

## What Changes

- **ADRs 0050–0054** (`tg.md/adr/`, accepted in `13c06d4`, with amendment notes from round 3):
  - [[tg.md/adr/0050-derived-facts-are-not-stored]]: a derived fact is an answer of one solve, never an Element.
  - [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]: a predicate's clauses are those homed with it; a rule set reads the caller's scope, not its home.
  - [[tg.md/adr/0052-host-predicates-in-sliced-runs]]: lean-elpi gains `declareHost`, `HostFn` and `runSliceIO` on `Elpi.Host` (and optionally `loadAst`).
  - [[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]: the Lean runtime runs on a dedicated, registered thread pool, and a solve stays on one worker (resolves predesign open question 3).
  - [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]: fragment safety is judged in stored goal order, so the agreement law has no exception.
- **New ADRs 0074, 0079, 0088, 0091** (status `proposed`):
  - [[tg.md/adr/0074-budgets-across-engines]]: one Budget across engines, per-engine step units, the last slice clamped, nested work charged to its parent, inner exhaustion an error and never zero rows.
  - [[tg.md/adr/0079-lean-elpi-program-encoding]]: `toRunnable` threads the scope as an explicit first argument; `|-` replaces it; Matches, routed Calls and comparisons become host predicates.
  - [[tg.md/adr/0088-lean-pool-ownership-and-priority]]: `metastrudel-lean-sys` owns the pool, one worker is reserved for the commit path and codec calls, the deadline covers the wait, and commit checks have an aggregate cap.
  - [[tg.md/adr/0091-typing-in-scope-all-is-typing-in-root]]: in scope All, `of` judges in Root.
- **ADRs of other changes this change applies:** [[tg.md/adr/0071-of-is-fail-closed-after-m6]] (`external-under-negation`, explicit External judgment in `Typer`), [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] (`failed`, outcome composition), [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] (`=` binds, normal-form Values), [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]] (rule bases through the codec's `clausesOf`).
- **Lean** (`lean/Metastrudel/`):
  - `Datalog.lean` (spec module, total): the IR lowered from M2's decoded clauses, `InFragment` and `OrderedSafe` with Bool checks, the dependency graph and SCCs, `Stratified` with `stratify` and a `Decidable` instance, the scope-indexed immediate-consequence operator, demand-driven `naive` evaluation, the perfect model, `answers`, `route`, `ruleBase` over the codec's `clausesOf`, the `extUnderNeg` check, and `of` as M1's `Typed` (imported from `Typing.lean`, with its Bool check `typedB` and `typed_check_iff`) under the External judgment `holdsNone`.
  - `Elpi/Compile.lean` (spec module, total): `toRunnable`, the lean-elpi encoding of a rule base ([[tg.md/adr/0079-lean-elpi-program-encoding]]).
  - `Elpi/Builtins.lean` (executable shell): the host predicates `metastrudel.scan`, `metastrudel.get`, `metastrudel.member`, `metastrudel.call`, `metastrudel.lt` and `metastrudel.le`, implemented as `Elpi.Host.HostFn` over byte buffers; Lean host functions for `metastrudel.call` and `of` backed by `naive` and `ofB` for `metastrudel-ref`; `termOfValue`/`valueOfTerm` in normal form.
  - `Elpi/Solve.lean` (executable shell): a solve session (load the rule base through `Codec.lean` and `toRunnable`, plus extra units, build the goal, run clamped fuel slices, report steps used, and an LF solve returning a proof term with its leaves) behind a Lean-side handle table.
  - `Plan.lean` (M3's module): `plan_preserves_answers_calls` for the `query` delta.
  - `Export.lean`: `metastrudel_solve_start`, `metastrudel_solve_slice`, `metastrudel_solve_drop`.
  - `Ref.lean`: the `solve` request in `serve`, and reasoning vectors in `gen`.
  - `lakefile.lean`: lean-elpi as a Lake dependency, if M2 has not added it, pinned to the release that carries ADR 0052's change.
- **Rust** (`crates/`):
  - `metastrudel-core::reason`: `Reasoner`, the `Typer` trait (with an explicit External judgment) through which the Datalog engine evaluates `of` with M1's Rust `typed`, `CallHandler`, `Caps`, `RuleBase`, `Goal`, `Budget`, `BudgetMeter`, `CancelToken`, `Solutions` (with steps used), `Outcome`, `ReasonError`, `Route`, the fragment and safety checks, the stratifier, the router, the `extUnderNeg` check and rule-base collection (pure functions mirroring the Lean Bool functions).
  - `metastrudel-reason-datalog`: the semi-naive, stratified engine.
  - `metastrudel-reason-elpi`: the lean-elpi reasoner on workers of the pool that `metastrudel-lean-sys` owns, with an injected `CallHandler`.
  - `metastrudel-engine`: `RoutedReasoner`, which routes per SCC, answers `metastrudel.call` from the Datalog engine through the `CallHandler`, supplies `metastrudel-types`' `typed` as the `Typer`, and the executor's Call step for queries (the `query` delta).
  - `metastrudel-ref-bridge`: `solve` requests and the agreement-law proptests.
- **lean-elpi (upstream)**: an OpenSpec change in the lean-elpi repository for ADR 0052's additions. Metastrudel's lean-elpi tasks are gated on its release.
- **`testvectors/v1/reasoning/`**: generated by `metastrudel-ref`.
- Out of scope: the ElpiChecker, LF typing rules and certificates (M6; this change only offers the interface they need), user typing rules as clauses that extend `of` (M6), running External predicates inside `of` (M6; until then they fail closed), materialised or cached derived facts across solves ([[tg.md/adr/0050-derived-facts-are-not-stored]]), magic sets and other goal-directed Datalog optimisations, and a Lean proof that the Rust semi-naive engine is correct (it is tested differentially).

**Prerequisite:** M1 (`add-typing`) must land first: `of` is its `Typed`, and this change adds no typing case of its own. M2, M3 and M5 are prerequisites: the milestone order is M3 → M5 → M4, so M4 takes fallible reads and the `failed` outcome as given.

**Milestone and ADRs realised:** M4. [[tg.md/adr/0007-one-declared-type]] (`of` is derived typing in scope), [[tg.md/adr/0010-negation-is-scoped-absence]], [[tg.md/adr/0011-match-and-call]] (`p X` is `of M X p`), [[tg.md/adr/0013-rules-scoped-by-home]] (applied to rule-defined predicates by ADR 0051), [[tg.md/adr/0014-rely-on-lean-elpi]], [[tg.md/adr/0015-two-reasoning-engines]], [[tg.md/adr/0016-one-language-one-stored-form]], [[tg.md/adr/0028-global-view-is-a-scope]], [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]], ADRs 0050–0054, and the new ADRs 0074, 0079, 0088 and 0091.

**Departures from accepted ADRs:** none. ADR 0051 extends the principle of ADR 0013 (home is provenance) to rule-defined predicates; ADR 0013's Rules (`domain`, `range`, `card`) are unchanged. ADR 0052 keeps ADR 0014's "only `Elpi.Host`" by asking lean-elpi for the missing surface. ADR 0054 narrows the Datalog fragment of ADR 0015 by ordered safety, which ADR 0015 left unstated. `of` judging External predicates as not holding is the query-side reading of ADR 0039 (which fixes only the FastChecker, with `holdsAll` plus deferral) and of ADR 0060's fail-closed rule, made permanent by ADR 0071; it changes neither. ADR 0091 records that typing in scope All is typing in Root, which ADR 0028 left implicit.

**Lean theorems this change states**, all to be proved in this change. A tracked `sorry` is allowed only where marked, with the `sorry` baseline raised and reported in tasks:

| Theorem | Law |
|---|---|
| `inFragment_check_iff` | the fragment check agrees with `InFragment` |
| `orderedSafe_check_iff` | the safety check agrees with `OrderedSafe` |
| `stratify_sound`, `stratify_complete` | `stratify` returns valid strata exactly when the rule base is stratified; they give `Decidable (Stratified P)` |
| `tp_monotone` | within a stratum, with lower strata fixed, the immediate-consequence operator is monotone |
| `perfect_unique` | a stratified rule base has one perfect model (tracked `sorry` allowed) |
| `naive_isPerfect` | the naive evaluator computes the perfect model (tracked `sorry` allowed) |
| `naive_fuel_enough` | the naive evaluator's fuel bound is never reached before the fixpoint |
| `answers_nodup` | answers are duplicate-free |
| `answers_perm` | answers do not depend on clause order |
| `answers_adom` | every Term of an answer is in the active domain of the view and the rule base |
| `answers_view_congr` | answers depend only on the elements visible in the view |
| `answers_demand` | demand-driven evaluation equals the perfect model on every demanded (scope, predicate) pair |
| `answers_scope_local` | answers in scope `ctx m` depend only on `IsContext`, the members and `ofB` of the scopes in `scopesReached P m` |
| `answers_scoped` | the answers of `scoped m' body` in any scope equal those of `body` in scope `ctx m'` (ADR 0046) |
| `answers_noCall_eq_eval` | on goals without Calls, `answers` equals M3's query semantics `eval` |
| `ruleBase_home` | every clause in a rule base has its predicate's home |
| `ruleBase_noHyp` | no clause in a rule base is a `q:HypClause` (from the codec's `clausesOf_sound`) |
| `route_downward_closed` | a `datalog` SCC depends only on `datalog` SCCs |
| `sccwise_eq_perfect` | SCC-by-SCC evaluation equals the whole perfect model (tracked `sorry` allowed) |
| `of_iff` | `of` holds in scope S exactly for the active-domain Terms x with `Typed holdsNone (view g a) M x T` (M is S's Context, Root for All), and `ofB` agrees with it through M1's `typed_check_iff` |
| `of_ext_sound` | a positive `of` implies `Typed ext` for every External judgment `ext` (fail closed), from M1's `typed_ext_mono` |
| `extUnderNeg_check_iff` | the `external-under-negation` check agrees with its Prop (a `not` reaches an `of` whose type has an External refinement) |
| `decodeScan_encodeScan` | the scan-request encoding round-trips |
| `valueOfTerm_termOfValue` | Values survive the trip to lean-elpi terms and back, in normal form |
| `plan_preserves_answers_calls` | every valid plan has exactly the query's answers under every finite scope-indexed interpretation of Calls (`query` delta) |

## Capabilities

### New Capabilities

- `reasoning`: Calls of rule-defined predicates. It covers the `Reasoner` interface and answer sets, the lean-elpi program encoding, the reference host functions, steps used and the LF solve session offered to M6, the two engines and nothing else, rule bases and their homes, scope and as-of for derived facts, the Datalog fragment, ordered safety and stratification, negation as scoped absence, the least-fixpoint semantics in `Datalog.lean`, static per-SCC routing and its preservation law, the naive reference evaluator, the semi-naive Datalog engine, the agreement law, the in-process lean-elpi reasoner with its host predicates, budgets, cancellation, solve outcomes and errors, the Lean runtime threading model, the derived typing predicate `of` as M1's `Typed` (its scope and domain, typing clauses, External refinements failing closed, and where it is evaluated), the lean-elpi Host API change, reasoning over a post-delta view, and the reasoning test vectors.

### Modified Capabilities

- `query` (from `add-query-engine`, `specs/query`): MODIFIED "Calls need a reasoner" and "Plans preserve answers"; ADDED "Call steps" (a scope-indexed interpretation of Calls and one solve per (Call, scope)), "Run outcomes compose with solve outcomes", "Calls under negation" and "Call budgets" ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]], [[tg.md/adr/0074-budgets-across-engines]]).

## Impact

- **New code:** `lean/Metastrudel/Datalog.lean`, `Elpi/Compile.lean`, `Elpi/Builtins.lean`, `Elpi/Solve.lean`, additions to `Export.lean`, `Plan.lean` and `Ref.lean`; `crates/metastrudel-reason-datalog`, `crates/metastrudel-reason-elpi`, `crates/metastrudel-engine` (M3 did not create it), `metastrudel-core::reason`; `testvectors/v1/reasoning/`.
- **New dependencies:** lean-elpi at the release with ADR 0052's change (Lean); `crossbeam-channel` for the worker pool (Rust). No Mathlib.
- **Interface assumed from M1 (`add-typing`):** the Lean judgment `Typed (ext : ExtJudge) (S : List Element) (M k : Id) : Term → Id → Prop` (k: the carrier named in Obligations) in `Typing.lean`, its Bool check `typedB`, `typed_check_iff`, `typed_sub`, `typed_ext_mono` and `typed_carrier_irrel`, defined over any present set so that a view can be passed ([[openspec:typing#Derived typing]], [[openspec:typing#Value refinement semantics]]); `ExtJudge` (`Obligation → Bool`), `holdsAll`, `holdsNone` and `ExtMode`; and the Rust mirror `metastrudel-types::typed(ext, s: &Ps, m, k, t, ty)`, which reads a present set rather than a `ReadView`, so this change adds to `metastrudel-types` a `Typer` over a `ReadView`, taking an explicit External judgment (design D13). External predicates are deferred by M1 ([[openspec:typing#External refinements without an ElpiChecker]]); `of` passes `holdsNone` instead of the FastChecker's `holdsAll`.
- **Interface assumed from M2 (`add-query-codec`):**
  - the `q:` vocabulary with reserved ids; a rule-defined predicate is a `q:Pred` atom keyed by home, name and arity, and `of`, `=` and `!` are `q:Builtin` atoms ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]); `q:Clause` with a head Call, and `q:HypClause` for clauses assumed by `=>` ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]); encodings for `not`, comparisons, `M |- G`, `pi`, `=>` and cut; `q.here` left unresolved by encoding, so that in a clause it is the scope of the Call being evaluated;
  - the codec entry points `decodeClause` and `clausesOf` with `clausesOf_sound` and `clausesOf_complete` (Lean `Codec.lean`; Rust `Codec::clauses_of`), through which this change collects rule bases;
  - Lean: `Codec.lean` as the only decoder, producing the canonical AST of `Query.lean`, and its mapping to `Elpi.Host.Ast` ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]);
  - Rust: the canonical AST mirrored as plain types in `metastrudel-core` and received as bytes through the ABI, so reasoning crates need no codec crate; `metastrudel-lean-sys` with runtime initialisation, byte-buffer payloads and panic catching.
- **Interface assumed from M3 (`add-query-engine`):** the Lean query semantics `IsAnswerI`, `IsAnswer` and `cmp` in `Eval.lean` and `run`, `eval` and `plan_preserves_answers` in `Plan.lean`; answers as sets ([[tg.md/adr/0045-query-answers-are-sets]]); innermost scopes ([[tg.md/adr/0046-scopes-do-not-accumulate]]); one view per run ([[tg.md/adr/0047-query-time-is-a-run-parameter]]); run outcomes `complete`, `truncated`, `exhausted`, `cancelled` and `failed`, with their precedence ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]); `=` binding ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]); and an Executor whose single Call refusal (`metastrudel_query::safe::check`, Lean `Query.prepare`) this change replaces by the Call step of the `query` delta.
- **Interface assumed from M5 (`add-persistent-stores`, which lands before M4):** fallible reads ([[tg.md/adr/0058-store-reads-are-fallible]]), with `Scan` yielding `Result` items. M3's refusal of `pi`, `=>` and cut in a query body stays: such a goal is written as a clause and Called.
- **Interface offered to M6 (`add-certified-checking`):** `Reasoner::solve` over any `ReadView`, including `PostDeltaView`; rule bases built from clauses a checker loads; a `Budget` per obligation, sized by M6 from the External predicate's mode (no `elpi_commit_budget_steps`); the outcome names `complete`, `truncated`, `exhausted`, `cancelled` and `failed`; the steps a solve used ([[openspec:reasoning#Steps used are reported]]); the `Elpi/Solve.lean` session with extra units and an LF solve returning a proof term and its leaves ([[openspec:reasoning#LF solve session]]), on which M6 builds certificate export; the host predicates, with Lean host functions for `metastrudel.call` and `of` so that `metastrudel-ref` can judge predicates that use type atoms; the Lean pool with its reserved commit-path worker ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]); any clipped view, such as the judging view of [[tg.md/adr/0062-external-rules-read-a-judging-view]], is just another `ReadView`.
- **Docs and graph sections touched** (from `tg search`): `[[concept-model#Concept model#Scope and absence]]` and `[[concept-model#Concept model#Stored queries]]` are explained by the new spec and gain `openspec: [reasoning]`; `[[constraints#Constraints#lean-elpi platform]]` moves to the new lean-elpi version when it lands; `docs/predesign.md` §8.3 and open question 3 are marked as history.
- **Constraints binding the area:** `[[constraints#Constraints#lean-elpi platform]]` (toolchain pin, `Elpi.Host` only), `[[constraints#Constraints#lean-elpi literal set]]` (Values in the lean-elpi AST), `[[constraints#Constraints#lean-elpi trust boundary]]` (lean-elpi answers are trusted, not proved), and the crate dependency rule.
- **Requirements added:** every requirement of `[[openspec:reasoning]]` (see `specs/reasoning`), including [[openspec:reasoning#Derived typing predicate]], [[openspec:reasoning#Typing predicate scope and domain]], [[openspec:reasoning#Typing clauses do not extend the typing predicate]], [[openspec:reasoning#External refinements in the typing predicate fail closed]] and [[openspec:reasoning#Typing predicate evaluation]].

## Glossary additions

Already in `CONTEXT.md` (section "M4 Reasoning"); task 0.2 checks them, and the round-3 final pass rewrites **Budget** and **Answer set** to the wording below and adds **Interp**, **solve** and the scope-indexed **Call**:

- **Rule-defined predicate**: a predicate whose meaning is given by `q:Clause` elements homed with it, and reached only through a **Call**. _Avoid_: IDB predicate, view, derived relation.
- **Rule set**: the clauses stored in one `q:Program`. _Avoid_: rule (a **Rule** is a `domain`, `range` or `card` link), ruleset, theory.
- **Rule base**: the clauses of every rule-defined predicate a goal can reach, as visible in one view.
- **Derived fact**: an answer of a rule-defined predicate in a scope and a view. It is never stored and has no id, home or time. _Avoid_: inferred triple, materialised fact.
- **Answer set**: the set of **Answers** of one solve: each assigns a Term to every argument variable of the goal, with no order and no duplicates. _Avoid_: result rows, bindings stream, tuple.
- **Route**: the engine an SCC of a rule base runs on, `datalog` or `lean-elpi`, fixed at plan time. _Avoid_: backend choice, dispatch.
- **Stratum**: a group of SCCs evaluated together, after every SCC it reads under `not`.
- **Budget**: the step limit, deadline, answer limit and version limit of one run or solve, with steps counted per engine (a fuel unit on lean-elpi; a derived tuple, a version received or a `Typer` call on Datalog). Nested work draws on the enclosing Budget. A run or solve that hits it ends **exhausted** or **truncated**, never silently complete. _Avoid_: timeout (one part of it), gas.
- **Host predicate**: a predicate that lean-elpi answers by calling Metastrudel (`metastrudel.scan`, `metastrudel.get`, `metastrudel.member`, `metastrudel.call`, `metastrudel.lt`, `metastrudel.le`). _Avoid_: builtin, foreign predicate.
