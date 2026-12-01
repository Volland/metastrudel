# Metastrudel specification review, round 3 (M1–M7)

**Resolution (2026-12-01, later the same day).** Every finding below has been applied to the specs. Where the review offered a choice, the recommended option was taken, and every choice is listed in §10 so it can be reversed. Quotes in this document are from the text at `13c06d4`, as reviewed, so they no longer match the files.

The fixes are:
- the seven change folders under `openspec/changes/`;
- 21 new ADRs, 0070–0091, all `proposed`;
- amendment notes on the accepted ADRs 0035–0069 and back-notes on 0005–0046;
- `CONTEXT.md`, `openspec/config.yaml`, `docs/predesign.md`, `tg.md/kernel-invariants.md`, `tg.md/constraints.md` and `tg.md/adr/adr.md`.

Section 10 maps each finding to its fix. Section 11 lists the choices made while fixing that the review did not dictate.

Reviewed on 2026-12-01 against commit `13c06d4` ("Milestone decisions: accept ADRs 0035-0064, policy compaction, of = Typed, park M7"), with a clean working tree. Rounds 1 and 2 are kept in `docs/review/SPEC_REVIEW-r1.md` and `docs/review/SPEC_REVIEW-r2.md`. Both were fully resolved, and this round does not re-raise their findings.

**Scope.** The prompt left its scope placeholders unfilled, so this review takes everything written since round 2:
- the seven OpenSpec changes for milestones M1–M7: proposal, design, tasks and every spec delta;
- ADRs 0035–0069;
- how each of these fits with the archived baseline (`openspec/specs/kernel`, `openspec/specs/store`), `tg.md/kernel-invariants.md`, `CONTEXT.md`, `docs/predesign.md` and `openspec/config.yaml`.

Implementation code (`crates/`, `lean/`) is out of scope. It was read only to check a specific spec claim, for example `Kernel.lean` for `Timestamp.min` and `Graph.lean` for `memberB`.

**Method.** Seven reviewers worked in parallel, one per change, plus one cross-document reviewer. Every Critical finding and a sample of the High findings were then checked by hand against the quoted text. Duplicate findings were merged into the cross-cutting `X-` series.

**Citations.** `typing/`, `codec/`, `engine/`, `reasoning/`, `persist/`, `certified/` and `frontends/` stand for `openspec/changes/add-{typing,query-codec,query-engine,reasoning,persistent-stores,certified-checking,query-frontends}/`. Within a change:
- `P`, `D`, `T` mean `proposal.md`, `design.md` and `tasks.md`;
- `S` means the change's main spec delta;
- `S:store` and `S:kernel` mean its store or kernel delta.

So `engine/D D1` is decision D1 of the query-engine design, and `typing/S "Affected contexts"` is that requirement in the typing spec. `KI` = `tg.md/kernel-invariants.md`, `CTX` = `CONTEXT.md`, `PD` = `docs/predesign.md`, `ADR nnnn` = `tg.md/adr/nnnn-*.md`, and `base:store`/`base:kernel` = `openspec/specs/{store,kernel}/spec.md`.

**Labels.** FACT is what the text says, quoted or cited. INFERENCE is what follows from it. OPINION is taste. In the findings table, *Evidence* is FACT and *Problem* is INFERENCE unless marked otherwise.

---

## 1. Executive summary

**Maturity.** The specs are high in form but uneven in substance. Each change states its laws as Lean signatures with Bool checks and `_iff` lemmas, maps theorems to requirements, and plans differential, mutation and fault-injection tests. That rigour is what exposes the problems. About fifteen headline theorems are false or ill-typed as stated, and the joins between milestones (compaction, External predicates, budgets, store faults, shared deltas) were each designed on one side only.

**Top 5 risks.**
1. False theorems at the semantic core:
   - query evaluation: the negation Prop is unsound and `eval` is order-dependent (QE-01, QE-02);
   - typing: `affected_complete`, `parse_size` and `conforms_antitone` (TY-01, TY-02, TY-04);
   - the codec laws (QC-01, QC-02);
   - certificates (CC-01, CC-05).
2. Lifecycle joins between milestones:
   - compaction breaks Verdict currency and history scans (X-01, QE-06);
   - nobody owns `of` once External predicates are stored (X-02);
   - a store fault has no run outcome (X-08);
   - budgets do not compose across M3, M4 and M6 (X-07, RS-04, RS-08).
3. Durable-store safety: opening a view races with compaction (PS-01), a clock jump can trigger irreversible compaction (PS-03), there is no corruption detection or repair path (PS-04), and locks are keyed by path string (PS-05).
4. Scope of the guarantees:
   - typed well-formedness and the commit-mode guarantee hold per commit, not per store (TY-06, CC-03);
   - every element a stored query names can never be retracted (QC-04);
   - hypothetical clauses leak into the rule base (QC-05).
5. Delta hygiene: four MODIFIED requirements overwrite each other on archive, two changes each define vector format 2, and durable databases carry no prelude version (X-03, X-04, X-05). `tg check` and `tg trace` pass and cannot see any of this.

**Top 5 strengths.** Every check has three forms: Prop, Bool and `check_iff`. Plans are checked (`planOk`), not trusted. All 35 ADRs record rejected options and bad consequences. Trust boundaries are stated, including the axiom allow-list. Tests check their own strength: mutation switches, coverage floors, a no-op fault plan that must skip, and broken stubs that must fail.

---

## 2. Inventory and traceability map

### 2.1 Documents in scope

| Path | Title | Status | Purpose |
|---|---|---|---|
| `openspec/specs/kernel/spec.md`, `openspec/specs/store/spec.md` | Baseline kernel and store | archived (M0) | What every change modifies |
| `tg.md/kernel-invariants.md` | Kernel invariants | living | The kernel rules and kernel Violation ids |
| `CONTEXT.md` | Glossary | living, carries proposed M1–M7 terms | Canonical terms and _Avoid_ lists |
| `docs/predesign.md` | Design handover | history where a spec exists | Original M1–M7 plan |
| `typing/` (P, D, T, S, S:kernel, S:store) | M1 Typing | open change | FastChecker, derived typing, refinements, rule conflicts, pattern dialect |
| `codec/` (P, D, T, S, S:kernel) | M2 Query codec | open change | `q:` vocabulary (136 Elements), Codec.lean, canonical AST, C ABI |
| `engine/` (P, D, T, S, S:store) | M3 Query engine | open change | Answer semantics, `Safe`, planner and `planOk`, executor, streaming and history scans |
| `reasoning/` (P, D, T, S) | M4 Reasoning | open change | Scope-indexed perfect model, SCC routing, Datalog and lean-elpi engines, `of` |
| `persist/` (P, D, T, S, S:store) | M5 Persistent stores | open change | redb and SQLite stores, compaction horizon, retention policy, fallible reads, format header |
| `certified/` (P, D, T, S) | M6 Certified checking | open change | ElpiChecker, commit and offline modes, Ledger and Verdicts, Certificates |
| `frontends/` (P, D, T, S) | M7 Query front-ends | **parked** | SPARQL and Cypher subsets translated into the DSL |
| ADR 0035–0039 | Typing violations; rule intersection; value refinements; one pattern dialect; External fails closed | accepted | Drive M1 |
| ADR 0040–0044 | Constants are nodes; names via `q:Name`; predicate keys; one Lean decoder; Match type slot | accepted | Drive M2 |
| ADR 0045–0049 | Answers are sets; scopes do not accumulate; query time; advisory statistics; history index | accepted | Drive M3 |
| ADR 0050–0054 | Derived facts not stored; clauses homed with predicate; host predicates; Lean pool; ordered safety | accepted | Drive M4 |
| ADR 0055–0059 | Compaction horizon and retention policy; retained history; one process; fallible reads; on-disk format | accepted | Drive M5 |
| ADR 0060–0064 | Commit mode fails closed; verdicts are data; judging view; certificates; `external` Link | accepted | Drive M6 |
| ADR 0065–0069 | Front-ends translate; foreign concepts; answer sets; closed primitives; binding shapes | **proposed** | Drive M7 (parked) |

The proposals of M1, M2, M3, M4 and M6 still say their ADRs are "status `proposed`". All of those ADRs have been `accepted` since `13c06d4` (X-14).

### 2.2 Dependency map

```
M0 (archived) ─► M1 typing ─┐
             └► M2 codec ─► M3 engine ─► M4 reasoning ─► M6 certified
                               │             ▲   ▲            ▲
                               └── M5 persist ┘   │            │ (undeclared: compaction, header)
                                   (order with M3 open: "whichever lands second")
M7 frontends (parked) ─► M2, M3, M4
```

- **The graph is acyclic and follows PD §11.**
- **Undeclared or forward edges:**
  - M4 uses fallible reads from M5 (X-08).
  - M6 depends on M5's compaction and header but does not declare it (X-01, X-05).
  - M6 needs M4 additions but declares "Modified Capabilities: (none)" (X-06).
  - M2 cites ADR 0053, which belongs to M4.

### 2.3 ADR → requirement traceability

| ADR | Realised by | Gaps |
|---|---|---|
| 0035 | typing/S "Typing violations" | M6 files tx-guard ids as "typing rule ids" (X-11) |
| 0036 | typing/S "Rule applicability", "Rule conflicts" | its `conforms_antitone` consequence is false (TY-04) |
| 0037, 0038, 0039 | typing/S refinements, "Pattern syntax", "External refinements without an ElpiChecker" | — |
| 0040, 0041, 0042, 0044 | codec/S "Terms are nodes", "Name resolution", "Predicates…", "Match atoms" | 0040 is not cited by Match or Call atoms; the retraction cost is unrecorded (QC-04) |
| 0043 | codec/S "Alpha-normal form" | not cited by "Decoded query interface" or "Variable name hints" |
| 0045–0049 | engine/S sets, scopes, time, planner, history | 0048 is not amended for the closure exception (QE-11) |
| 0050–0054 | reasoning/S corresponding requirements | 0053's consequence "Datalog solves do not use the pool" is false (X-18) |
| 0055–0058 | persist/S compaction, retention, lock, faults | 0055 bundles two decisions (PS-15) |
| 0059 | persist/S "Canonical version bytes on disk" | not cited by header, refusal or rebuild |
| 0060–0064 | certified/S modes, Ledger, judging view, Certificate, `external` | 0051 is cited by no M6 requirement; 0061 and 0063 cover requirements that do not cite them |
| 0065–0069 | frontends/S | 0065 is not cited by "Front-ends are read-only", its core decision |
| 0053 | no codec requirement cites it | "Lean runtime lifecycle" realises it |

**Requirements with no ADR, recorded as design decisions.** OPINION: acceptable unless noted.
- Affected contexts (typing D5).
- Rule-table cache, and the new `Checker::committed` obligation. This changes the ADR 0033 interface with no amendment (TY-08).
- Ad-hoc goals and `q.answer` (QC-08).
- The wire format.
- Synchronous durability and the crash model (PS-06).
- Checker composition, offline judgment and replayability (certified D5, D7, D9).
- **RDF and property-graph projections, the normative meaning of M7, which deserve an ADR (FE-03).**

**Spec ↔ ADR contradictions found.** X-03(b) M6 vs M1 on id 34; TY-04 vs ADR 0036; QE-11 vs ADR 0048; FE-02 internal to ADR 0065; X-18 ADR 0053 vs QC-12 and RS-14.

### 2.4 What could not be read or is missing

- `tg.md/typing-rules.md`. ADR 0035 names it as the typing rule-id list. It does not exist yet, because M1 task 1.1 creates it.
- No `tg.md` section lists `openspec: [typing|query-codec|query|reasoning|persistence|certified-checking|frontends]`, so `tg trace` reports 0 documented for each new capability. That is expected before implementation.
- Tool results:
  - `tg check`: all checks passed.
  - `tg ontology check`: all typed edges agree.
  - `tg trace --gaps`: 315 requirements, 55 implemented, 47 verified, all in kernel and store.

  The tooling merges every delta into one view, so conflicting MODIFIED texts are invisible to it (X-03, X-04).

---

## 3. What works well

These are worth protecting, so later edits do not break them.

1. **Three forms for every check.** FACT: reasoning/D D1 says "The Rust … mirrors `lower` and `orderedSafe.check`, not the Props". The same pattern holds in typing/D D1 and D11 and in codec/D D3. This gives each differential test a precise oracle.
2. **Plans are checked, not trusted.** FACT: engine/D D5 has `planOk` and `plan_preserves_answers`, and engine/T 10.1 replans with random estimates. A planner bug becomes a decidable `planOk` failure instead of a rare wrong answer. The numeric scan bounds (66, 84, 284, 744, 2,066) are mutually consistent with 2k + 64.
3. **Complete ADRs.** FACT: every ADR from 0035 to 0069 has context, at least two rejected `<option>`s and a `kind="bad"` or risk consequence. Examples:
   - 0058 rejects `retry-after-sync-failure`, because pages dropped after a failed fsync make a later successful sync meaningless.
   - 0060 removes the configurable commit budget ("Store configuration never changes a commit-mode outcome").
   - 0069 rejects null Values.
4. **Refusals are deterministic and come before I/O.** FACT: engine/S "Safe queries" says "`unsafe-variable` names the first offending variable in goal order … An unsafe query never opens a view". frontends/D D3 has a closed construct table that tells `unsupported` apart from `syntax`.
5. **Answer exactly or refuse.** FACT: ADR 0055 says "A view is either answered exactly as before compaction or refused; there is no third outcome". The persist/D D1 boundary choice, where a version closed exactly at h stays, keeps M0's `commit` unchanged.
6. **Honest trust statements.** FACT:
   - codec/D D4: "every proved law stops at `Elpi.Host.Ast`", and `parse ∘ print` is tested, not proved.
   - ADR 0063: the Certificate claim "stops at the export", with an axiom allow-list rejecting `sorryAx` and `Lean.ofReduceBool`.
7. **Tests that test themselves.** FACT:
   - typing `check-small --disable-affected N`;
   - reasoning/T 3.3 must fail when `neg` reads the current stratum;
   - reasoning/T 7.2 fails below 50% coverage of lean-elpi completions;
   - persist/T 6.4: a no-op `FaultPlan` must skip with a message;
   - persist/T 6.5: a broken stub must fail the kill harness;
   - frontends/T 8.2: disabling the Kleene guards must fail.
8. **Accurate bookkeeping.** FACT: requirement and scenario counts in the tasks match the specs: engine 30/9/60, certified 39/56, codec 136 vocabulary Elements recounted. The engine history range bound, half-open and capped at last + 1 µs, is free of races.

---

## 4. Findings

Severity is judged by impact on correctness:
- **Critical**: the spec cannot be implemented or proved as written, or a stated guarantee is false.
- **High**: likely wrong behaviour, data loss, or an obligation that cannot be proved.

M7 is parked, so its findings block un-parking, not M1–M6.

### 4.1 Cross-cutting (merged from several reviewers)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| X-01 | High | R/P | certified/S "Verdict currency", certified/D D6 and D8; persist/S:store "Views are bounded by the compaction horizon"; ADR 0055 | Currency and Certificate re-checks read a view as of `judgedAt`, and M5 refuses that view below the horizon. A Rust currency check that clamps to the horizon misses versions removed by compaction. Example: judgedAt 10, retract at 20, horizon 30. A stale Verdict then reads as **current**, and Lean and Rust diverge. "Judgments are replayable" cannot hold after compaction. M6 never mentions the horizon. | "current when the judging view … as of its chk:judgedAt equals the judging view as of the last commit"; "has any Version in the obligation's judging view begun or ended after `judgedAt`?"; M5: "so SHALL any other read whose transaction-time range starts before the horizon … fail" | Store a canonical **frame digest** in each Verdict and Certificate, and define `Current` as digest(frame now) = stored digest. At minimum, `judgedAt < horizon` ⇒ stale, and `cert-check` below the horizon reports "unverifiable". Limit replayability to uncompacted stores. Declare M5 as an M6 interface. | M |
| X-02 | High | R/A | reasoning/S "External refinements in the typing predicate fail closed"; reasoning/D D13; certified (silent) | M4's correctness argument assumes "M1 to M5 store no External predicate". M6 starts storing them and never mentions `of`, `holdsNone` or `Typer`. After M6, three things go wrong. (a) The Rust `Typer` copies M1's `typed`, which uses `holdsAll`, so it fails open, while Lean `of` fails closed (`holdsNone`). The differential tests use no views with External predicates, so they miss this. (b) `Audited` never holds in queries, even with a `holds` Verdict. (c) Under `not`, fail-closed `of` fails **open** (RS-01). | reasoning/D: "Rust needs no `holdsNone`: no stored Element can carry an External predicate before M6"; M4 design Risks: "until a change passes the ElpiChecker's judgment to `of`" | Now: give `Typer::typed` an explicit External judgment and add a Rust test on a hand-built view with an External predicate. In M6: add a `reasoning` delta and an ADR "What `of` sees after M6" (choose `holdsNone`, commit-mode checks hold, or a current `holds`/`certified` Verdict). | M |
| X-03 | High | R/P | typing/S:kernel and codec/S:kernel "Prelude"; typing/S "No stored form in M1"; certified/P; persist/S "Opening a database" | Four kernel and prelude delta pairs collide. (a) M1 and M2 both MODIFY `kernel#Prelude` with full replacement texts, so archiving M2 after M1 drops M1's refinement-type rows and scenario. (b) M1 says "id 34 is not used", while M6 assigns id 34 to `external` and declares no kernel or typing delta. (c) M2 says `q:` is "the only one in v1", while M6 adds `chk:`. (d) M5's "New database holds the prelude" returns "every prelude Element and nothing else", which contradicts M2's shipped vocabularies. | as quoted | Rebase M2's Prelude delta on M1's text. Give M6 `kernel` and `typing` deltas that retire the id-34 scenario. Reword M2 to "shipped vocabularies (q: from M2, chk: from M6)". Change M5 to "the prelude and the shipped vocabularies". Add a CI check that rejects two open changes MODIFYing the same requirement without a merge note. | S |
| X-04 | High | R/P | typing/S:store and engine/S:store "Lean reference and test vectors"; persist/D (format 3) | Format 2 is defined twice. In M1 it means "checker name (`none` by default) … reproduce every vector whose checker is `none`". In M3 it means "history scans … named queries", and "Every store SHALL reproduce every vector exactly", which contradicts M1's scenario "Checker-named vectors are left to their checker". M5 takes format 3 "(add-query-engine takes 2)". M2, M4 and M6 add request kinds under format 1, and corpora are not regenerated when the base grows. | engine/D: "If add-persistent-stores lands first and takes format 2, this change takes the next unused number" and "add-persistent-stores (M5) uses format 3" | Keep one **format registry** (an ADR or a `tg.md` section) giving each format number its entries and owning change. Fix now: M1 and M3 share format 2 with one merged MODIFIED text, and M5 takes format 3. Every change that grows the base regenerates the corpora. | S |
| X-05 | High | A/C | persist/S "On-disk format header"; ADR 0059; codec/D D6 | The header records kind, format, encodings, hash and index set, but not the prelude or shipped-vocabulary version. Two cases break. A database created by M5-era code and opened by M6 code lacks id 34 and `chk:`, so `external` Links and Ledger commits fail, and the "fresh store" invariants do not hold. Adding a builtin to `q:` fails in the same way. | "a later change may ship a Signature with ids from the free part of the shipped range" | Add a **base version** (a hash of the prelude and vocabulary tables) to the header. On open, either seed the new reserved ids by an explicit upgrade or refuse. Ids are append-only and never reused. Amend ADR 0059. | M |
| X-06 | Medium | A/P | certified/D D2, certified/P "Interfaces assumed"; reasoning/P "Interface offered to M6" | M6 uses outcome names that M4 does not define: `interrupted(budget)` and `interrupted(answer-limit)`, where M4 has `complete`, `truncated`, `exhausted` and `cancelled`. M4 offers a "`Budget` sized by `elpi_commit_budget_steps`" that M6 rejects. M6 needs steps-used and an LF solve "proposed to M4 in task 0.2", but has no `reasoning` delta. `metastrudel-ref` has no Lean host for `metastrudel.call` or `of`, so the reference judge cannot judge predicates that use type atoms (RS-13). Whether "through the `Reasoner` interface" means `RoutedReasoner` is ambiguous. | as quoted | M6 uses M4's names and adds a `reasoning` delta for steps-used and the LF solve. M4 drops `elpi_commit_budget_steps`. Specify Lean host functions in `Elpi/Builtins.lean` backed by `naive` and `ofB`, and a `CallHandler` injected into the lean-elpi reasoner. | S |
| X-07 | High | B/C | reasoning/S "Budget steps"; certified/S "Commit-mode judgment", "Fuel is counted per obligation" | "Budget, deadline and token SHALL be checked between slices" lets the last slice overrun. With a limit of 10,000, a run that ends at step 11,000 is `complete` with slice 6,000 and `exhausted` with slice 1,000. So the outcome depends on slice size, which contradicts M6's "exactly N steps" and "never on … slice size". | reasoning/S: "the budget, deadline and token SHALL be checked between slices" | Run each slice as `min(slice, N − used)`, and state that "slice size SHALL change neither answers nor outcome". Add a scenario where the limit is not a multiple of the slice size. | S |
| X-08 | High | C/D | engine/S "Run outcomes", engine/D D7 and D8 Risks; persist/S:store "Reads report storage faults"; reasoning/P | A store fault has no outcome. Under ADR 0058, "otherwise complete" would label a faulted run **complete**. `Scan` yields `Element`, not `Result`. M5 requires "either the answer or a store error, never a partial answer", which a lazy stream cannot meet once it has yielded k results. M4 assumes fallible reads "from M3", but M3 does not offer them. | engine/D Risks: "a store error ends a run with an error outcome" (no such outcome in the spec) | In M3, add the outcome `failed(StoreError)`: answers already returned are Answers, and the run is not complete. Type `Scan` as `Iterator<Item = Result<Element, StoreError>>`. Amend M5: "a stream yields results, then at most one error, and ends; a stream that ends in error is not a complete scan". Give M4 Solve outcomes the same variant. | M |
| X-09 | Medium | B/T | engine/S "Run outcomes"; reasoning/S "Budget steps"; CTX "Budget" | "Exhausted" and "Budget" mean different things in each change. In M3, exhausted means the version limit. In M4 it means the step limit or deadline, where a step is a derived tuple or a fuel unit, and the Budget includes the cancellation token. In M6, Budget is per-obligation fuel. Nothing says how an M3 run's limits combine with an M4 solve inside a Call (RS-08). | as quoted | Define one Budget term in CTX with per-engine step units, and a composition rule in M4's executor interface: a Call draws from the run budget. | S |
| X-10 | Medium | B/D | engine/S "Comparisons", "Safe queries"; reasoning/S "Ordered safety" | `=` is a test that needs both sides bound in M3 queries, and a binder (unification) in M4 rules. M4's safety rule lists only `!=`, `<` and `=<`. So the same DSL body is accepted by one engine and refused by the other. How `=` and `!=` run on lean-elpi is unspecified, and equality agrees with `cmp` only if Values reach lean-elpi in normal form. | engine/S refuses `X = alice, el X _ _ _ _` with `unsafe-variable`; reasoning/S: "every variable of `!=`, `<` and `=<` … SHALL be bound" | Decide in one ADR: `=` binds when exactly one side is unbound, in both M3 and M4. Route `=` and `!=` through `cmp` on lean-elpi, or require normal form. Add `valueOfTerm_termOfValue` and a scenario `dec 1.0 = dec 1.00`. | S |
| X-11 | Medium | P/T | `openspec/config.yaml`; ADR 0035; certified/S "Checking rule ids" | config.yaml still says "kernel-invariants is the single list of kernel rules and Violation rule ids", but ADR 0035 moved typing ids to `tg.md/typing-rules.md`, which does not exist yet. M6 files the tx-guard ids (`ledger-write`, `ledger-scope`, `external-shape`, `external-unavailable`, source `checker("tx")`) as "typing rule ids". Non-Violation error codes have no registry at all. | as quoted | Update config.yaml. Rename the list "checker rule ids" with a `tx` category, and amend ADR 0035. Add an error-code registry section. | S |
| X-12 | Medium | B | reasoning/S "In scope All, M SHALL be Root"; ADR 0028; ADR 0007 | Typing in scope All silently becomes typing in Root, and refinements are evaluated only over Root's members. ADR 0028 says Root is only the top of the home tree. So the scenario "Parameter typed through the scope's Binding" gives no answer in All. This is an implicit decision with visible effects (OPINION that it conflicts with 0028). | `scopeCtx … .all => rootId` | Record in an ADR, or an amendment to 0028, what typing in All means. | S |
| X-13 | Medium | A | ADR 0053; codec/S "Lean runtime lifecycle"; reasoning/S "Lean runtime threading"; certified/D D2; ADR 0060 | Pool ownership and priority are inconsistent. ADR 0053 says `reason-elpi` owns the pool, while M2 says `metastrudel-lean-sys` owns one worker. ADR 0053 says "Datalog solves do not use the pool", yet rule-base decoding goes through the Lean ABI on the pool. Nothing reserves workers for commit-path checks, so offline solves of up to 10⁹ steps can block commits that hold the writer. "Or waits" has no bound and is not covered by the deadline. Per-commit work is unbounded: obligations × 10M. | ADR 0053: "Datalog solves do not use the pool"; ADR 0060: "so a schema cannot make every commit wait indefinitely" | Amend ADR 0053: `lean-sys` owns the pool, with a reserved commit-path or codec worker, and the deadline covers the wait for a worker. Add a deterministic aggregate cap per commit: if Σ N > K, then `external-budget`. Correct the ADR 0060 sentence. | S–M |
| X-14 | Low | P | P of M1, M2, M3, M4, M6; design Open Questions; tasks 0.1 and 0.2 | Proposals still say the ADRs are "status `proposed`", but they have been accepted since `13c06d4`. Task 0.1's grep check now passes vacuously. CTX already holds the M4 and M5 glossary terms, yet tasks 1.3 and 0.2 are open. | `grep status:` shows accepted | Update the text, and close or rewrite those tasks as consistency checks. | XS |
| X-15 | Medium | P | PD §6.2, §6.3, §7.4, §8.2–8.4, §10.2, §11, §12, §13 | The predesign still contradicts the specs where a reader may follow it. It says `metastrudel-tx` arrives "from M1", where M1 D7 moves it to M6. It has "physical GC is a separate compaction job", `elpi_commit_budget_steps`, `External(rule_id, mode)`, membership acyclicity (silently dropped, TY-14), front-ends that "compile to `QueryGraph`", and open questions 3 and 8 still unresolved, though ADRs 0053 and 0041 settle them. | as quoted | Mark §6.2, §8.2–8.4, §10.2 and §12 as history now, each pointing to the governing ADR, rather than waiting for implementation tasks. | S |
| X-16 | Medium | P/A | persist/P; engine/D "Migration Plan"; persist/D D4, D5, D11 | The M3/M5 order is left as "whichever lands second", and only M3 plans for M5 landing first. If M3 lands first, which is likely, then: the redb and SQLite stores must implement streaming, history and `Stats` with no task; D5 has no `by_tx` index; D4's `scan -> Result<Vec<Element>>` contradicts `Scan<'_>`; and D11 puts retention state on the planner `Stats` trait, which "SHALL read no version". M5 says "`metastrudel-engine` does not exist yet", but M4 creates it. | as quoted | Fix the order M3 → M5. Add an M5 task group for the M3 store requirements, and put retention reporting on `Counters` or `Store::retention_status()`. | M |
| X-17 | Medium | T | CTX vs the changes (see §4.9) | There are about 16 glossary conflicts, including Answer/tuple/row, Budget/exhausted, Rule (five meanings), predicate, current vs Live, Refinement predicate vs External predicate, Key mark "any instance" vs "retained instance", QueryGraph, Binding vs "binding shape", and Safe ordered vs order-free. Heavily used terms are undefined: Violation (179 uses), view or as-of (385), Term (112), Checker, Clause, solve, step. | §4.9 | Resolve these in CTX before each change's glossary task moves terms into the main sections. | S |
| X-18 | Low | P | ADR hygiene: 0011, 0013, 0016, 0018, 0020, 0023, 0025, 0026, 0031, 0033, 0034, 0037; ADR 0005 vs 0064 | Accepted ADRs amended by 0035–0069 carry no back-notes, although earlier rounds added them, for example on 0011 and 0020. The `amends::` edges exist. ADR 0018 still promises `amend-valid` "for M3", but M3 and M6 both drop it, so it has no owner. ADR 0064 puts undecidable predicates on `refines`, which ADR 0005 limits to decidable ones, and it cites 0005 only as `motivated_by`. | as quoted | Add back-notes, record an owner for `amend-valid` or record that it is dropped, and add `amends:: 0005` on ADR 0064. | S |

### 4.2 M1 typing (`typing/`, ADRs 0035–0039)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| TY-01 | Critical | P | typing/D D5 clause 5; typing/S "Affected contexts" | `affected_complete` is false for refinement chains. Clause 5 reaches only types **at or above** the touched one, but a predicate on r changes the Value set of every refined type **below** r. Counterexample: Age refines Int with `min_value` 0, and Adult refines Age with `min_value` 18. Team has `age range Adult` and an `age` Link to Int 20. A delta asserts Age `max_value` 10. Then Δ = {Age}, Adult ∉ U, and the commit is accepted although the graph is not typed-WF. | "`U` every type at or above a member of `Δ`" | Close Δ downward along `refines`, and along `sub_of` into refined types, before taking the up-closure. Add a `check-small` witness for it (see TY-12). | M |
| TY-02 | Critical | P | typing/D D6 size rule, expansion and `parse_size`; typing/S "Pattern syntax" | The size measure undercounts positions after expansion. `(a{200})+` has size 200 but 400 positions, so `parse_size : … positions r ≤ 256` is false. `pderiv_bound` and the "at most 257 terms" cost claim fail with it. The spec mixes "size" and "positions". | "`*`, `+`, `?` keep it … `{n,}` by max(n, 1)"; "expanding `r+ = r r*` … `r{n,} = rⁿ r*`" | Define size as the positions of the expanded core: `+` doubles, `{n,}` multiplies by n + 1. Alternatively, add a core `plus` constructor. Use "positions" everywhere. | S |
| TY-03 | High | T | typing/D D6 `lit` and `esc`; typing/S "Pattern syntax", scenario "Anchors are rejected" | The grammar accepts `^` and `$` as literals: `lit` excludes only `\ . \| * + ? ( ) [ ] { }`. The spec says they "SHALL NOT parse", and the scenario expects `^[a-z]+$` to fail. A parser written from the grammar fails the scenario. `esc` has `\^` but no `\$`. | "lit := any scalar value except \ . \| * + ? ( ) [ ] { }"; "Anything else, such as `^`, `$` … SHALL NOT parse" | Exclude `^` and `$` from `lit`, and add `$` to `esc` and `c`. | S |
| TY-04 | High | P | typing/D D4 `card`; typing/S "Signature extension"; ADR 0036; CTX "Extends" | `conforms_antitone` is false. Adding a `domain` rule shrinks the subjects a `card` rule checks. Counterexample: `owner domain owns` and `owner card 1..1` fail on owns#9. Adding `owner domain Audited`, with Lease sub_of both, removes owns#9 from the checked set, and the violation disappears with no replacement. CTX's "extending can only tighten" is false in this case. | D4: "if L has an applicable `domain`, every Member typed by all of them"; ADR 0036: "can only add violations" | This is the authors' decision (Q1). Either restate the law to exclude `domain` additions and fix ADR 0036 and CTX, or change the checked set. | M |
| TY-05 | High | P | typing/D D4 `rule-conflict`; typing/S "Rule conflicts" | `card` intervals are intersected across link subtypes, but the two rules count different things. A rule on `owner` counts everything at or below `owner`; a rule on `co_owner` counts only `co_owner` and below. `owner card 2..2` with `co_owner card 0..1` is reported as a conflict, yet two plain `owner` Links satisfy both rules. This contradicts the definition "rules that no type can meet together". | "the applicable `card` intervals intersect" | Intersect `card` only among rules whose subject is exactly L. `domain` and `range` can stay as they are. Record this in ADR 0036. | S |
| TY-06 | High | C | typing/S "Reachable graphs are typed-well-formed"; base:store "Commit order is fixed by the kernel"; typing/D Migration Plan | The guarantee is per commit: the caller picks the checker on each commit, for example the no-op checker in the cache scenario. After a commit that bypasses typing, the FastChecker judges only affected Contexts, so it misses old violations and blames deltas for violations they did not cause. The migration plan says "M5 owns that", but M5 never mentions TypedWF (grep). | "a commit at t2 made with the no-op Checker changes Team's rules"; `fastcheck_preserves_typedwf` assumes `TypedWF c.G` | Decide in an ADR. Either one Checker serves a store for its lifetime, or the first FastChecker commit after a foreign-checker commit runs a full `TypedWF` check. Add a scenario and an M5 task. | M |
| TY-07 | High | P | typing/D D1 `Typed`; typing/S "Derived typing", "Value refinement semantics"; D4 `refinement` | Refined types do not ensure that their predicates hold. (a) `sub_of` bypasses predicates: Teen refines Int with `max_value` 19, Teen sub_of Age with `min_value` 18, and Int 10 gets Age through `sub`. The spec's "when" can be read as "if" or as "iff", so it is ambiguous. (b) An Atom can have a refined type such as Age as its declared type. It then passes `range Age` without being a Value, while an Atom typed Int is rejected. | "has a refined type R when it has every type R refines and meets R's predicates" | Either forbid `sub_of` into a refined type unless the subject refines it, or prove `refined_sound`. Forbid declared types that have a base primitive. Record both in an ADR, which M6 later amends for atom refinements. | M |
| TY-08 | Medium | C | typing/D D9; typing/S "Rule table cache"; typing/S:store "Checker sees the commits it builds on" | Cache invalidation is underspecified. (a) `committed(&CommitResult)` carries no affected set, so what it evicts is undefined. (b) The tag is not updated when the cache is cleared. (c) The tag is a transaction time only, so a FastChecker reused across fresh stores that replay the same transaction times passes a stale cache. This also changes the ADR 0033 `Checker` interface with no amendment. | "evicts the entries of the commit's affected set" | Evict the affected set recorded for the check that matches the result, else clear. On clear, set `t := last_commit()`. Tag with (store identity, tx). Amend ADR 0033. | S–M |
| TY-09 | Medium | A | typing/D D8 `deferred`; certified/S "External obligations"; ADR 0039 | The deferred-obligation contract does not match M6. M1 has `List (Id × String × ExtMode)`, where "used" is ambiguous. M6 needs (predicate, mode, Context, carrier, subject, refined type). M1's `ExtJudge := String → ExtMode → Value → Bool` has no Context and no Element subjects (CC-02). M1's "a deferred commit-mode predicate SHALL reject" has no implementing component in M1. | as quoted | Define `deferred` in M1 using M6's tuple, and make `ExtJudge` take an `Obligation`. Reword the SHALL as "M6 SHALL". State `typed_ext_mono` in M1. | M |
| TY-10 | Medium | A | typing/S citing "(design D4)"; ADR 0027 | The normative rule conditions live in design.md, which ADR 0027's precedence order does not rank, and the spec restates them inconsistently. "Rebinding" rejects retracting a Binding even when the Parameter or the `conforms_to` Link is retracted in the same delta, which D4 does not do. The spec says "one violation per failing rule Link", while D4 says "per row instance", and `allowed-type` and `binding` have no rule Link at all. | as quoted | Amend ADR 0027 to rank `typing-rules.md` next to KI. Reword the two requirements. | S |
| TY-11 | Medium | T | typing/S "Closed contexts are the only typed contexts" | "An open Context SHALL never be judged" contradicts the judging of Signatures, which are usually open, for `rule-conflict` and `foreign-parameter`. The theorem's disjunct already allows this. | `fastcheck_open_silent` has `isSignatureB c.P m` | "…that is not a Signature; a Signature is judged only for `SigConsistent`." | S |
| TY-12 | Medium | T | typing/D D10; typing/T 7.3 | `check-small` with ≤ 6 client Elements cannot witness clause 4 (about 9 needed) or TY-01, so `--disable-affected 4` cannot fail. | "every graph reachable with ≤ 6 client Elements" | Set the bound per clause, or add targeted generators for extension chains and refinement chains of depth ≥ 2. Name a witness vector for each clause. | M |
| TY-13 | Medium | T | typing/S scenarios, e.g. "Same data in a closed context is judged", "Binding to a parameter is rejected" | The GIVENs leave out Team's Members, so `allowed-type` violations may also fire, and THENs do not say whether the violation set is exact. | — | Write one shared fixture section and use "the violation set is exactly …" in every THEN. | M |
| TY-14 | Low | A | typing/P departures table; D4 `allowed-type`; PD §6.2 | Membership acyclicity (PD §6.2) is dropped without a note. `allowed-type` exempts every prelude-typed Member, so Atoms typed Node, Edge or Context can enter any closed Context. | "whose declared type t is … a prelude Element" | List both in the departures table, or narrow the exemption to Meta link types and Bindings. | S |
| TY-15 | Low | T | typing/D D6; typing/S "Pattern matching", "Domain rule" | Whether `.` matches line feed is not stated. "Within 2 s" names no reference hardware. "The subject MAY be outside M" uses MAY descriptively, not as a permission. | — | Define `.`, state the cost as a step count, and drop the RFC keyword. | S |

### 4.3 M2 query codec (`codec/`, ADRs 0040–0044)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QC-01 | Critical | P/T | codec/D D3 `Normal`, `normalize_present`, `decode_encode`, `encode_commits`; codec/S "Canonical printing", "Match atoms" | `Normal` constrains only variable numbering, so the AST admits values the codec rejects: a head pred that is a type or a builtin, a Value in a non-object slot, or an Int outside 64 bits. That makes `normalize_present` false. For example, `call person [X]` prints as `person X`, which normalizes back to `of q.here X person`. `encode_commits` is false for Ints outside 64 bits (`malformed`). | "`Normal : Program → Prop` says that … gives exactly `0, 1, …, n-1`, and that `withSubtypes` implies `ty.isSome`"; "a Call's name when its predicate has one" | Add `Encodable` with a Bool check and an `_iff` lemma: Values only in object slots, kernel bounds, head pred a `q:Pred` or `of`, size limits. State every law under `Normal ∧ Encodable`. Print a Call by name only when `normalize` reads it back as the same Call. | M |
| QC-02 | High | P/A | codec/D D3 signatures; codec/S "Query content ids" | `normalize` and `present` take no hash `H`, yet must produce `q:Pred` ids. `encode` takes `ls : List Local`, which contradicts "a pure function of the home h and the canonical program q". Nothing ties pred ids to `ls`, so `encode` can omit needed `q:Pred`s (`dangling-ref`), and `encode_commits` fails. `decode` returns no locals. | "`encode (H) (h) (q) (ls : List Local)`"; "`encode h q` SHALL be a pure function of the home h and the canonical program q" | Either make the AST carry symbolic local references so that `encode` derives `q:Pred`s, or add `H` to `normalize`/`present` and a `LocalsOk` hypothesis to every law, plus `decodeLocals`. | M |
| QC-03 | High | T/A | codec/S "Variable name hints"; codec/D D7; ABI | Hints are said to come from `encode`, but `encode` works on the canonical AST, which has no names, and returns only `List NewElement`. No Lean function can produce hints, and M7 depends on them. | "Encoding SHALL return, per program clause, its variable names" | Have `normalize` return `(Program × List Local × Hints)` and the ABI `parse` return hints. Add `hints_length`. | S |
| QC-04 | High | C/A | ADR 0040 consequences; codec/D Risks; base:kernel "Key stability"; codec/S scenario "Dangling constant" | `q:target`, `q:pred` and `q:fun` are key links, and `key-stable` rejects retracting a key link's object. Shared nodes are "never collected". So **any element named by any stored query (bob, team42, `owns`) can never be retracted.** ADR 0040 does not record this, and no requirement says how to retract a stored query. The scenario also names the wrong primary element: KI says the asserted key Link, not the `q:Const`. | "Retracting the object of a key link is rejected … `key-stable`"; "Shared `q:Var`, `q:Const` and `q:Pred` nodes are never collected" | Write an ADR "Query references and retraction" that decides between a key reference, where retraction is blocked and recorded as a bad consequence, and a non-key or Value reference. Add a "Retracting a stored query" requirement with a scenario, and fix the scenario's primary element. | M |
| QC-05 | High | A/P | codec/S "Goal blocks" (`q:Hyp`); reasoning/S rule-base collection; reasoning/D D3 | A hypothetical clause is an ordinary `q:Clause` in home h with a `q:Pred` head, and M4 collects every visible `q:Clause` whose head calls p in p's home. So the clause assumed in `(q X :- r X) => s X` becomes a **global rule** of q, and answers are wrong. M2 decodes only from a `q:Program` root, while M4 needs to decode single clauses, and M4's Rust "scan the elements homed in its home" contradicts "never by reading `q:` Elements". | "`q:Hyp` (with `q:assume` to `q:Clause` atoms)"; "whose head Calls p … and whose home is p's home" | Either give hypothetical clauses their own type, or define clauses as `q:clause` members of a live `q:Program`. Add a codec entry point `clausesOf` with a law, and record the choice in ADR 0042 or 0051. | M |
| QC-06 | High | P | codec/D D3 `encode_decode` | Decode reads only id, home, type and link, so its conclusion `toElement e ∈ g` is false when `tx` differs. The law also needs decode to re-hash nodes, reject foreign homes and handle running out of fuel. None of these has an error code. Injectivity holds only under a collision-free H. | "`∀ e ∈ encode H h q [], toElement e ∈ g`" | Restate the conclusion field by field (id, home, type, link). Specify the hash and home checks and map them to `malformed-node`. State injectivity results under `Function.Injective H`. | S |
| QC-07 | High | T | codec/S "Value syntax"; codec/D D5 | The payload formats for bool, dec, bytes, time, duration and iri are undefined, and the two documents refer to each other. `bad-value`, golden and round-trip vectors cannot be written. | "applied to one payload (design D5)"; D5: "with the tags and payloads of the Value syntax requirement" | Add a table to the requirement: the grammar and canonical printed form of each payload, plus negative Ints. | S |
| QC-08 | Medium | T/P | codec/S "Match and typing sugar", "Predicates", "Ad-hoc goals"; reasoning/S "A stored clause whose head Calls `of` SHALL NOT extend `of`" | The head rules conflict. Sugar rewrites `p X` everywhere, yet `person X :- …` must fail. The ad-hoc head `q.answer` is neither a `q:Pred` nor `of`, which breaks the surface round trip. M2 accepts `of` heads that M4 silently ignores. | "A clause head SHALL be a Call of a predicate or of `of`" | Apply sugar only in body positions. Give `q.answer` an explicit printed form (`?- G.`). Reject `of` heads, or have M4 emit a note. | S |
| QC-09 | Medium | T/C | codec/S "Name resolution"; codec/D D6 | Predicate-position names are ambiguous. If they must exist, normalize cannot check that; if not, a typo silently creates a predicate, which is the very risk D6 rejected for constants. Variable-headed terms and `q.match` with both T and I set have no error code. | "a typo of `team42` would silently become a new symbol" | Choose auto-create and say so, with a warning or M4 `unknown-predicate`. Map the two missing cases to `unsupported-construct` and `bad-slot`. | S |
| QC-10 | Medium | C/T | codec/S "Lean runtime lifecycle", "ABI payloads and statuses"; codec/D D8, D9 | D9 says the runtime initialises "on first use", while the spec has `metastrudel_init`. Status 3 conflicts with `init` after `finalize`. There are no input size or depth limits, so a deeply nested term can overflow Lean's stack and abort the process, contradicting "the process continues". Unknown format bytes and an `abi_version` mismatch are undefined. | "After `metastrudel_finalize`, every call SHALL return status 3" | Write the lifecycle as a state machine with no re-init, and give every (state, call) pair a status. Add limits that return status 2, and check `abi_version` at load. | S |
| QC-11 | Medium | P | codec/D D8; `decodeWire_encodeWire` | No wire encoding is given for `Nat` or `Bool`, and a fixed-width field cannot round-trip an unbounded `Nat`. | "`u32` counts and lengths, ids as 16 bytes" | Use `Nat` as u32 or u64, bounded in `Encodable`. Bool is one byte, 0 or 1. | S |
| QC-12 | Medium | A | certified/P ("`Codec.lean` round-trips lean-elpi LF declarations"); codec/S "Unsupported constructs"; engine/T 5.1 | M2 rejects `kind`/`type` declarations, but M6 assumes they round-trip. M2 says core::query has "no logic", while M3 puts conversion logic there. | as quoted | Extend codec/T 0.3 to check the M6 and M3 assumptions. Mark LF declarations as out of scope and point forward to M6. | S |

### 4.4 M3 query engine (`engine/`, ADRs 0045–0049)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QE-01 | Critical | P | engine/D D1 `SatGoal`, `IsAnswer` (line 71–72) | The negation Prop is unsound. σ is existential over all variables, so it can pre-bind a variable local to `not` to a junk Term, and `σ' ⊇ σ` then keeps that binding, so `not` holds vacuously. In "Absence in All", `IsAnswer` admits alice while `eval` returns only bob, so `mem_eval_iff` and `plan_preserves_answers` are false. The spec text ("no extension … to the variables that occur only inside G") is right; the design Prop does not match it. | "`not body` holds iff `¬ ∃ σ' ⊇ σ, SatAll I V s σ' body`" | Quantify over local variables only: `¬ ∃ σ', (∀ v ∉ localVars body, σ' v = σ v) ∧ SatAll σ' body`. Add `not_local`. Fix the missing `s` in `mem_eval_iff`. | S |
| QE-02 | Critical | P | engine/D D1 `eval` vs D3 `Safe` | `eval` walks the body left to right and is false when a variable is unbound, while `Safe` is judged "up to reordering". So for the safe query `not (manager X Y), el X _ Person _ _`, `eval` returns nothing while `IsAnswer` has answers, and `mem_eval_iff : Safe q → …` is false. | "`eval g a s q` walks the body left to right"; "`Safe` is judged up to reordering" | Define `eval := run (canonicalPlan q)` with constant costs, or evaluate Matches first, level by level. Prove the result through `SatAll_perm`. | M |
| QE-03 | High | P/A | engine/S "Bound variables", "Safe queries", "Scope terms", "Planner order"; reasoning/S line 129 | `Safe` accepts a scope variable bound only inside its own scope (`M \|- (el M _ Context _ _)`). "Scope terms" forbids that, and the greedy planner then has no eligible Match. No theorem says that a safe query has a plan. M4 requires an earlier binder, which is out of step with M3. | "occurs in a Match of C, or in a Match of a scoped conjunction inside C" vs "A scope slot SHALL hold an id or a variable bound by goals outside the scoped conjunction" | Require scope variables to be bound in C excluding G. Add `safe_has_plan` and a planner-totality proptest. | S |
| QE-04 | High | T | engine/S:store "Streaming scans"; engine/S "Index nested-loop bound"; MODIFIED "Logical indexes" | The 2k + 64 bound cannot be met for patterns with several constraints. Take `{type Person, home team7}`, where neither key alone is selective: one index reads about 10⁵ versions to find k = 1. The bound also cannot be met for versions hidden by valid time, which are not retracted but are invisible. The scenarios pass only because they are single-key. | "taking the first k results of a pattern with an indexed constraint SHALL read at most 2k + 64 versions" | Measure the bound against the most selective single indexed constraint, the wording "Estimates bound scans" already uses. Count versions invisible in valid time as "not visible". | S |
| QE-05 | Medium | C | engine/D D9 `Store::history`; engine/S "History scan limits" | `history` returns a materialised `Vec<Event>` with no limit or cursor, so memory is unbounded. It is not in the M5 view registry, so compaction can pass `lo` in the middle of a scan. Lean `history` has no horizon, and "History scan limits" leaves out `compacted-view`. | "`Store::history(&self, lo, hi, &HistoryPattern) -> Result<Vec<Event>, StoreError>`" | Stream the results or add limit and cursor (ADR 0049 already promises "resume a change feed"). Register `lo` in the view registry. Add `history_compact`. | M |
| QE-06 | Medium | T/P | engine/S "Query arguments"; engine/D D4 vs D7 | Arguments have two semantics. D4 substitutes them before planning; D7 passes them to an already-built plan. Neither says what happens with an unknown or non-answer variable, or a Value in an id slot. `eval_instantiate` covers only D4. | as quoted | Substitute, then plan. Add an `unknown-argument` error with a scenario. | S |
| QE-07 | Medium | P | engine/S "Match field equality" (closure); engine/D D1 `SatMatch` | The closure flag on a type slot that is a variable or `_` is undefined. Either it is refused, or it gives one answer per supertype, and `TyFilter.withSubtypes` needs a constant. That the closure ignores the Match's scope is an undocumented decision. | — | Require the type slot to be bound before a closure Match, and state that the closure is judged in the view. | S |
| QE-08 | Medium | C/A | engine/S "Run outcomes", "Run budgets", "Cancellation"; ADR 0045 | The spec's `truncated` ("even if no further Answer exists") and ADR 0045's "stopped early" differ when n = k. There is no precedence when several limits hit together. The version limit counts versions received, not read: 64-entry batches overshoot it, and lookups and negation probes are unstated. No limit applies by default, so dedup memory is unbounded. | as quoted | Align the ADR wording. Set precedence: cancelled > exhausted > truncated > complete. Define "received". Add default limits or a deadline, shared with M4 (X-09). | S |
| QE-09 | Medium | T/A | engine/S:store "Planner statistics"; engine/S "Planning cost is bounded"; ADR 0048 | The closure exception, under which estimates read versions, is the common path, because ADR 0044 makes every link-type sugar a `q:isa` closure. It has no bound, and the "reads nothing" scenarios test only patterns without closure. ADR 0048 is not amended. | ADR 0048: estimates are "read from index counts and not from versions" | Bound the closure walk, cache it per plan, add a scenario using sugar, and amend ADR 0048. | S |
| QE-10 | Low | P | engine/S "Scope terms"; engine/D D11 | "An id that is not a Context SHALL have no members" holds only through WF, because `memberB` does not check (`Graph.lean:204`). `mem_eval_iff` cannot prove it, and the WF of a historical `view g a` is not stated. | — | Add `memberB_nonctx` and a view-WF lemma. | S |
| QE-11 | Low | T | engine/S "Planner order", "Planner cost and access paths" vs D6 | "Place every negation as soon as its variables are bound" never places it, because a negation's local variables are never bound outside. The spec omits D6's `max(1, e / distinct)` and the rule for constants. | — | Say "the variables it shares", and copy D6's formula into the spec. | S |
| QE-12 | Low | C | engine/D D6, D8; engine/S "Answers as of the past are stable" | Soundness arguments assume nothing is ever removed ("Counts only grow", "index entries are only ever added"), which M5 compaction breaks. The conclusions still hold under view clamping (INFERENCE); the arguments do not. | as quoted | Restate the arguments over t ≥ horizon, and add compaction to the loom test in engine/T 6.2. | S |

### 4.5 M4 reasoning (`reasoning/`, ADRs 0050–0054)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| RS-01 | High | P/C | reasoning/S "External refinements in the typing predicate fail closed"; reasoning/D D13 `of_ext_sound` | Fail-closed holds only for positive occurrences. Under `not`, a `holdsNone` `of` makes `not (email X)` over-report, so `suspicious X :- str X, not (email X)` flags every valid email once M6 stores External predicates. | "so it never claims a type that the predicate could refuse"; `of_ext_sound` is positive-only | State the guarantee for positive occurrences only. Either refuse `not` reaching an External-refined `of` (`external-under-negation`), or prove `answers_ext_mono_pos`. Record the choice in the ADR from X-02. | M |
| RS-02 | High | P/A | reasoning/S "Derived typing predicate"; codec/D line 205 | `q.here` inside a clause is ambiguous. M2 says "the query engine substitutes the run's scope for `q.here`". "Rule sets read the caller's scope" makes the Matches in the same clause read the Call's scope. So in `team42 \|- reach X Y` run in scope All, typing atoms use Root while Matches use team42. D2's `tp` implies the opposite reading. | "M the scope (the run's scope for `q.here`)" | Define `q.here` in a clause as the scope of the Call being evaluated. Amend M2 and add a scenario. | S |
| RS-03 | High | P | reasoning/D D2 `answers_scope_local`; D11 row | The theorem is false. A clause may contain `team7 \|- G`, so answers in scope m also depend on team7's members and on `IsContext`. D11 nonetheless says it verifies "Scoped goals in clauses". | "if two graphs have the same members of m and the same `ofB` in m, the answers in scope `ctx m` are equal" | Quantify over `scopesReached P m`, or assume no `scoped` literal. Add a separate theorem for the `scoped` case of `tp` (ADR 0046). | M |
| RS-04 | High | C/P | reasoning/S "Datalog predicates are callable from lean-elpi", "Solve outcomes"; reasoning/D D5, D7 | The work done by `metastrudel.call`, and every `of` from lean-elpi, has no budget and no failure behaviour. If it is unbudgeted, one fuel step does unbounded work and ADR 0060's 10M cap fails. If it is budgeted like a solve, running out returns zero rows, `not (reach X Y)` then succeeds, and the result is unsound. | "An exhausted or cancelled Datalog solve SHALL return no answers" | Make nested work draw from the enclosing budget in a declared unit. On inner exhaustion the host predicate returns an error, not zero rows, and the run stops with that outcome. Add a scenario. | M |
| RS-05 | High | C | reasoning/S "Budget steps", "Cancellation"; reasoning/D D10 | On Datalog a step is a derived tuple. Scans, empty joins, negation probes and `Typer` calls (\|contexts\|×\|adom\|×\|types\|) are free, so neither the step limit nor "cancelled within 4,096 steps" bounds work. "Duplicates included" makes the count depend on the implementation, so the reference cannot check it. | "On Datalog a step SHALL be one derived tuple, duplicates included" | Also count versions received and `Typer` calls, or add a version limit consistent with M3. Check cancellation every 1,024 versions. Define the count semantically, or declare it not replayable. | M |
| RS-06 | High | A/P | reasoning/P "Modified Capabilities: (none)"; engine/D line 65 `Interp`; engine/S "Run outcomes" | How Calls combine with the query run is unspecified. M3's `Interp` has no scope, and M4 reuses the name for a different type. The generalised `plan_preserves_answers` promised by M3 is missing. Nothing maps a solve outcome to a run outcome. Partial lean-elpi answers under a query-level `not` produce non-answers. Per-binding solves have no budget-sharing rule. | M3/P: "M4 … adds a `Plan` step … and generalises `plan_preserves_answers`" | Add a MODIFIED `query` delta: a scope-indexed Call step, the run outcome is the worst solve outcome, a Call under `not` needs `complete`, and Call budgets come from the run. Add `plan_preserves_answers_calls` and a task for it. | L |
| RS-07 | High | T | reasoning/S scenario "Value typed by a refinement" (line 408) | The expected answer is wrong. The Age refinement stores Int 0 and Int 150 as Link objects, so they are in the active domain, and 18 ≤ 150 makes Int 150 an `adult_age` too. The GIVEN contradicts itself. | "exactly Int 18 (a constant of the rule base) and Int 30" | Expect {18, 30, 150}, or reword the GIVEN. Pin the case with a `#guard` (reasoning/T 2.7). | S |
| RS-08 | High | A/P | reasoning/D D7 (`Elpi/Solve.lean` start); ADR 0046 risk | The translation from the canonical AST to a runnable lean-elpi program is unspecified. It must thread scope through every predicate, turn `\|-` into scope replacement rather than `=>`, map Matches and Calls to host predicates, and map `<`/`=<`. This is exactly where ADR 0046 says agreement can break. | "`start` decodes … to `Elpi.Host.Ast`, loads them"; ADR 0046: "must not use plain `=>` accumulation" | Add a requirement and `Elpi/Compile.lean` `toRunnable`, with `#guard`s for nested `\|-` and the `of` path. Record the encoding in an ADR. | M |
| RS-09 | Medium | C | reasoning/S "FFI boundary safety" | A compiled Lean `panic!` prints and returns `default`. Stack overflow or running out of memory aborts the process. So "a Lean error or panic SHALL return `runtime`" cannot be implemented as written (INFERENCE; lean-elpi to confirm). | — | Narrow the promise to `IO`/`Except` errors. Forbid `panic!`, `get!` and `[i]!` in `Elpi/*.lean`. Document which failures abort, and set a large worker stack. | S |
| RS-10 | Medium | P | reasoning/D D2 `naive` fuel, D13; reasoning/S "Semi-naive Datalog engine" | Fuel is "\|adom\|^arity per predicate", but with a scope-indexed interpretation the bound must be a sum over (scope, predicate). The cache unit differs: (predicate, scope) vs (scope, bound arguments). Evaluating every scope vs on demand is an unstated choice. | "fuel = \|adom\|^arity per predicate" | Use Σ over (scope, pred), state demand-driven evaluation and its correctness relative to the demanded scopes, and pick one cache unit. | S |
| RS-11 | Low | T | reasoning/S "Typing clauses do not extend the typing predicate", "Ordered safety"; reasoning/D D1 | Stored `of` heads are silently dropped. The list of fragment reasons is not closed (`unsafe-head` appears only in a scenario), and there is no precedence among reasons, yet task 4.2 compares reasons differentially. Several error kinds have no test task, and neither does the `cargo tree` CI check. | — | Add a `typing-clause-ignored` note, close the reason list with a precedence order, and add the missing tasks. | S |

### 4.6 M5 persistent stores (`persist/`, ADRs 0055–0059)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| PS-01 | High | P/C | persist/D D2; persist/S:store "Compaction is clamped by open views" | Opening a view races with compaction. Opening a view takes no writer lock, and "check horizon, then register" is not atomic with "read registry, then publish h'". Interleaving: a view checks t ≥ h0; compaction reads the registry without it, removes versions and publishes h' > t; the view registers and reads with versions missing. That is the third outcome ADR 0055 forbids. | "Because the registry is read under the writer lock and a view opens only at times at or after the horizon, no view can open below h' after the read." | Register, then re-check: register t, re-read the horizon, and refuse if t < horizon. Alternatively, guard the horizon and the registry with one mutex. Add a requirement and a loom or stateright model. | S |
| PS-02 | High | C/T | persist/S "Incompatible databases are refused"; persist/D D5 | The magic and the kind sit in a table specific to each library, so SQLite cannot read redb's table and the reverse. "Other store kind is refused … naming the kind found" therefore cannot be met as designed. A SQLite read-write open checkpoints the WAL into the main file, so a refused file is not "byte for byte unchanged". | as quoted | Sniff the file signature before opening, open SQLite read-only for the check, and say "database files (main, -wal, -shm)". | S |
| PS-03 | High | C | persist/S "Retention target"; persist/D D11; ADR 0055 | The duration rule uses the store clock. One forward jump (NTP, VM restore) makes the target `lastTx`, and all closed history is removed **irreversibly**. The spec has no sanity bound. | "`byTime := now - d`" | Measure from `min(now, lastTx)`; or skip with `ClockAhead` beyond a configured skew; or require `keep_commits` as a floor. Add a clock-jump scenario. | S |
| PS-04 | High | C | ADR 0058; persist/S:store "Reads report storage faults"; persist/D D3 and Risks | The only corruption check is that bytes decode, so a bit flip that still decodes is returned as truth, and an index that disagrees with the primary is never noticed. `snapshot()` decodes every retained version on every commit, so one bad record makes the database permanently write-dead, with no verify, repair or salvage path. Whether `Corrupt` poisons is ambiguous. ADR 0058 cites page checksums, which neither store has (SQLite has none by default). | "`Corrupt` = bytes that do not decode"; ADR 0058: "a page that fails its checksum" | Add a per-record checksum (CRC32C or xxh3) and, optionally, re-hash content ids. Specify `verify()`, index rebuild on demand, and export of retained versions. State whether `Corrupt` poisons. Write an ADR. | M |
| PS-05 | High | C | persist/D D7; persist/S "One process per database"; ADR 0057 | The lock is keyed by `<path>.lock`, so a symlink, a hard link or a different relative spelling gets a different lock. SQLite lets two processes write, giving two independent `last` values, horizons and registries: transaction time can go backwards, and one process can compact under the other's views. NFS is "not supported" but never detected. | "Open creates or opens `<path>.lock`" | Lock the main database file, or (dev, inode). Add a symlink scenario, and detect or warn on network file systems. Amend ADR 0057. | S |
| PS-06 | Medium | P/C | persist/S "Durable commit", "Opening a database", "Fault-injection testing"; persist/D D8 | No crash model is written down: device flush and FUA, torn writes, which subset of unsynced writes persists, directory fsync, and a crash during create. A file left half-created is refused forever. `drop_unsynced` drops everything, which is a kind adversary. | "SHALL survive … after the machine loses power" | Add a "Crash model" paragraph. Extend `FaultPlan` with subset persistence and torn writes. Make create atomic (temp file, rename, directory fsync), or report `IncompleteCreate`. | M |
| PS-07 | Medium | C | persist/D D4; persist/S:store "Storage faults stop writes"; ADR 0058 | "Views keep reading, because the storage libraries roll their own transaction back" trusts the libraries after a failed sync, exactly what ADR 0058 distrusts. A failed compaction whose deletes are already exposed is not gated by `last`. `CommitError::Storage` does not tell the caller whether anything was applied. | as quoted | Add a scenario: after a fault, every view returns its results from before the call. Split the error into `Storage { applied: No \| Unknown }`. | S–M |
| PS-08 | Medium | C | ADR 0058; persist/D D6 | Disk-full is not addressed. Compaction itself needs free space, so ENOSPC poisons the store and leaves no way to reclaim space. A transient ENOSPC before any sync, which the library rolled back cleanly, poisons writes until reopen. | — | Make errors before the first sync non-poisoning (`applied: No`). Add ENOSPC fault scenarios for commit and compaction. Reserve headroom. | M |
| PS-09 | Medium | T | persist/S "Open cost does not grow with the database" | The bound counts decoded versions, not I/O. redb's repair pass and SQLite's WAL replay after a crash are invisible to it, so the test passes while the property in the title fails. | — | Limit the requirement to clean shutdowns, add `OpenReport.recovered`, and add a scenario that opens after a kill. | S |
| PS-10 | Medium | P | persist/D D1, D10 | The Lean laws are about `Graph`, but the requirements are about `Db`. Missing: horizon monotonicity on `Db`, `Db.view` preservation, the invariant `horizon ≤ lastTx`, and a model of the clamp. The initial horizon is `0` in D1 but "the minimum timestamp" in the spec (`Timestamp.min = -(2^63)`), so Lean and Rust diverge on negative times. The proof sketch "never on its absence" is false for `unknown-id` and `dangling-ref`. | D1: "`horizon : Timestamp -- starts at 0`" | Add `Db.compact_horizon_mono`, `Db.view_compact`, `Db.inv_preserved` and a clamp theorem. Set the initial horizon to `Timestamp.min`. Fix the sketch to say "live version". | S–M |
| PS-11 | Medium | T | persist/S:store "Compaction is atomic"; persist/S "Policy compaction runs in the background" | Several readings are open. Does an explicit compaction make `write()` wait or fail with `WriteBusy`? Is the check interval wall-clock time or store-clock time? Does a read fault inside `snapshot()` poison? How long can a writer wait on one policy run? | — | Add one sentence per question, and bound each run by batching to rising horizons (`compact_compose`). | S |
| PS-12 | Medium | C | persist/D D6 (SQLite reader pool); persist/S "Reclaimed space is reused" | Pool exhaustion is unspecified. Long-lived views starve WAL checkpoints, so the WAL grows without bound. The space requirement measures only the main file. | — | Specify an exhaustion error, measure the main file plus the WAL, and add a checkpoint policy and a long-view scenario. | S–M |
| PS-13 | Low | A | ADRs 0055, 0057, 0059; persist/P Impact; `kernel::retention_target` | ADR 0055 bundles horizon and retention policy, and its revision changes ADR 0026's writer semantics (wait instead of `WriteBusy`). ADR 0059 compares index sets with "differs", so an older binary silently drops a newer index set (a downgrade on open). The "explicit upgrade" it names is never specified. Impact lists `Graph.lean` as changed, while persist/T 2.1 requires its diff to be empty. Retention policy lives in the kernel module (OPINION). | — | Split out a retention ADR that amends 0026. Refuse a newer index set. Define the upgrade operation, or say there is none in v1. Fix Impact. Move the function to `store::compaction`. | S |

### 4.7 M6 certified checking (`certified/`, ADRs 0060–0064)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| CC-01 | High | P/A | certified/D D5 `txCheck_sound`; typing/D `fastcheck_sound` | The proof plan is invalid. `ConformsWith` is defined nowhere, and M1's `Conforms` has no External parameter. Monotonicity also runs the wrong way: M1 proves conformance under `holdsAll`, the most permissive judgment, and that implies nothing about the smaller `extOf J`. The proof needs a deferral-coverage lemma. Whether the ElpiChecker is complete with respect to the semantics is never stated. | "`txCheck_sound` is proved from M1's `fastcheck_sound` … by monotonicity of `ConformsWith`" | Make `Typed`, `Conforms` and `Judged` take `ext` in M1. Prove `deferred_cover`. State `txCheck_complete`, or declare the checker incomplete. | M |
| CC-02 | High | P/A | certified/S "Element refinements", "Obligation identity"; typing/D `ExtJudge`, `Typed.refined` | M1 cannot express M6's obligations. `ExtJudge` takes a String, a mode and a Value, with no Context and no Element subject. `Typed.refined` applies only to `.val`, so an Element declared `Audited` is typed by `declared` with no predicate, and when an Element obligation arises is undefined. | "`abbrev ExtJudge := String → ExtMode → Value → Bool`" | Add a `Typed` case for Element subjects, an `ExtJudge` over `Obligation`, and `deferred` returning `Obligation`s. Add a scenario. Linked with TY-09. | M |
| CC-03 | High | P/C | ADR 0060 good consequence; certified/S "Composition stays in the Checker step", "Checking predicates load" | The commit-mode guarantee is not a store invariant. Obligations come only from affected Contexts, so editing a checking predicate's clauses, or Schema it reads, changes the judging view of unaffected Contexts and nothing re-judges them. `txCheck_sound` covers only `affected c`. | ADR 0060: "A commit-mode refinement is a guarantee: data that commits satisfied it." | Either re-judge every live commit-mode obligation whose frame the delta changes, and prove the invariant over all reachable graphs, or weaken the claim to "satisfied at the commit that last changed its subject" and record that as a bad consequence. | M |
| CC-04 | High | P/C | certified/D D6 `ledger_commit_keeps_frames`; certified/S "The Ledger is written only by the offline checker" | The theorem is false. `ledger-write` forbids only client elements *homed* in `chk:Ledger`. A client can home, in team42, a Link to or from a Verdict. A later Ledger retract of that Verdict then cascades into team42 and changes its frame. Or, if `ledger-scope` counts the cascade, the Ledger commit is rejected forever, a livelock in the drain loop. | "rejected with `ledger-write` if it asserts an Element homed in chk:Ledger…" | Extend `ledger-write` to reject any client Link whose subject or object is homed in `chk:Ledger`. Add the matching hypothesis or lemma to `LedgerDelta`, and a scenario. | S |
| CC-05 | High | P | ADR 0063 Decision Outcome (trust list); certified/D D8 steps 1–5 | The trust base is understated. A generator that is neither listed nor verified builds the per-Certificate statement `Holds_p Edb M s` and the inductive `Edb` from `(ob, facts)`, including the encoding of Ids and Values. `Codec.lean` decode, the IO shell and the axiom collector are also trusted but not listed. Step 1 compares `decls` byte for byte with a re-export that cannot contain constructors that depend on the facts. It is ambiguous whether the predicate is decoded as of `judgedAt` or as of now. | ADR 0063: "the Lean kernel …; lean-elpi's export …; and the compiled `factsIn`"; D8: "The statement is generated per Certificate" | Define `mkEdb` and `mkStatement` as total functions in `Cert/Base.lean`, with golden vectors. Say whether `Edb` is part of `decls`. Pin decoding to `judgedAt`. List everything trusted in ADR 0063 and `constraints#lean-elpi trust boundary`. | S–M |
| CC-06 | Medium | C | certified/S "Judgment outcomes"; certified/D D2 table, D7 | `error` mixes deterministic errors (`unknown-predicate`, `arity`) with infrastructure faults (`store`, `host`, `runtime`, missing object file). At commit, this produces violations that cannot be replayed. Offline, an `error` Verdict stays current forever. | "a missing file is an `error` Verdict with a note" | Map only deterministic errors to `error`. Infrastructure faults abort the commit with a non-violation error and record no Verdict. | S |
| CC-07 | Medium | C | certified/D D7 `offline_limit`; ADR 0062 | Offline outcomes depend on configuration (`offline_limit`) and on the engine version, but currency ignores both. A `budget` Verdict therefore stays current after the limit is raised, so ADR 0062's "same outcome" claim is false offline. | ADR 0062: "a current Verdict's outcome is the outcome a new judgment would give" | Either put the budget into the mode (`offline N`), or make non-`holds` Verdicts stale when `stepLimit` or `engine` changes. | S |
| CC-08 | Medium | T | certified/S "Judgments are replayable", scenario "Replay gives equal Ledgers" | The scenario cannot pass. Certificate bytes include `judgedAt`, and transaction times and the interleaving of drains differ between runs. | "every Verdict's … Certificate bytes equal those of the first run" | Compare only live Verdicts after a final drain, ignoring ids and `judgedAt`, or replace `judgedAt` with the frame digest (X-01). Use a deterministic clock. | S |
| CC-09 | Medium | T/A | certified/S "Verdict records" vs scenario "Retracting a judged element" | "Exactly one `chk:carrier`" per Verdict contradicts the cascade scenario, in which the Verdict Atom stays live without one until the next drain. | as quoted | State the invariant as "for every Verdict whose obligation is live, after drain". | S |
| CC-10 | Medium | T/A | certified/S "Checking predicates load", "Checker composition"; ADR 0064 bad consequence | `external-predicate` is not in the tx guard list. It runs inside the Elpi module, which is skipped whenever the FastChecker reports, and cannot run at all with no reasoner. ADR 0064's "deferred as commit mode with budget 0" appears in no requirement, and `parseMode` returns `Option`. | ADR 0064: "Such a predicate is deferred as commit mode with budget 0" | Move the check into the guard. Fail closed with no reasoner (`external-unavailable`). Specify the malformed-mode behaviour or drop it from the ADR. | S |
| CC-11 | Medium | C | certified/D D7 cancellation | A judgment is dropped when a newer commit makes it stale, so a Context under steady writes never records an offline Verdict, and nothing shows the last attempt. Steps used by obligations that pass are not reported, so being close to the budget cannot be monitored. | "a newer commit that makes the obligation stale … drops the result" | Record stale-on-arrival Verdicts, or cancel only after K restarts. Expose pending age and steps used. | S |
| CC-12 | Low | T/P | certified/D D3, D10, D2 table | `judge_frame_congr` is true by definition but listed as verifying currency, while the real obligation, `FrameView ≡ frame`, is tested only by integration. The D2 table is not total. The "commit N" grammar and `Frame` are undefined. ADR 0062 cites `frame_congr`. | — | Add a differential test of FrameView against `frame`. Make the table total. Specify the mode grammar and define `Frame`. | S |

### 4.8 M7 query front-ends (`frontends/`, ADRs 0065–0069; parked)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| FE-01 | Critical | P/A | frontends/S "Translations are safe Datalog"; frontends/D D5, D8; codec/S "Predicates…"; reasoning/S rule-base collection | Auxiliary predicates (`left_i`, `opt_i`, `ex_i`, …) are homed in the library and keyed by (home, name, arity). M4 merges every visible clause of a predicate. So two queries compiled into one library share `left_1/2`, and each returns the union of both optional parts: rows are silently wrong. The design names fresh variables but not fresh predicates. | "Every auxiliary predicate SHALL be homed with the entry predicate"; D5 `left_i(S) :- P.` | Name each auxiliary predicate by a content hash of its own clauses. Add the property "compiling Q2 into L leaves Q1's rows unchanged". | M |
| FE-02 | Critical | A/C | ADR 0065; frontends/D D6; frontends/S "Front-ends are read-only", "Requests carry scope and time" | Nothing says how a multi-clause translated program runs. (A) If it is committed first, that is a write ("no write path"), and the program is not visible as of an earlier time, which breaks the spec's own time-travel scenario. (B) If it runs as an in-memory rule base, that contradicts "every front-end query is a stored query", and M4's rule-base laws do not cover it. Union branches also put a constant in the head, which M3 refuses. ADR 0065 contradicts itself. | ADR 0065: "add no stored form, no semantics and no write path" vs "Every front-end query is a stored query like any other" | Write an ADR: a run takes an explicit rule base that is not stored, and storing is a separate request. Add interfaces for it to M4 and M3. Test that compile plus run leaves the commit count unchanged. | M |
| FE-03 | Critical | P | frontends/S "RDF projection", "Property-graph projection", "Patterns map to Links"; frontends/D D7 | `sparql_translate_sound` is false. The projection adds a triple for every supertype predicate named in the query, and `rdf:type` triples, but the translation makes `?p` bind only the declared type and never a typing. Counterexample: `friend sub_of knows` and `SELECT ?p WHERE { :alice :knows ?o . :alice ?p ?o }` give {friend, knows} under the reference and {friend} under the translation. The Cypher projection never says what type a relationship carries. | "for its declared type p and each constant predicate of the query that p is a subtype of"; "A variable predicate SHALL … never match a typing" | One triple per Link, with its declared type. The reference reads a constant predicate as "p or a subtype", recorded as a deviation in ADR 0066. Exclude typing triples from variable predicates. Generate link subtypes in tests. Put the reference semantics in its own ADR. | M |
| FE-04 | High | P/C | frontends/S "Class and label patterns are derived typing", "GRAPH is a scope"; reasoning/S "Typing predicate scope and domain" | `?x a C` translates to a typing atom alone. M4's `of` does not require membership and ranges over the active domain, including rule-base constants. So non-members are returned, and `?n a ms:Age FILTER(?n >= 18)` returns Int 18 even if 18 is not stored. `GRAPH ?g` ranges over every visible Context, including Root and libraries. | reasoning/S: "`of` SHALL NOT require X to be a member of the scope" | Translate as `el X _ _, C X`, and reject value classes (`value-class`). Translate `GRAPH ?g` through membership of the scope. | S |
| FE-05 | High | P/C | frontends/S "GRAPH is a scope"; ADR 0046 | `GRAPH c {P}` becomes `c \|- P`, and scopes do not accumulate, so in request scope team7, `GRAPH team42` reads team42. The projection holds no such graph, so the law is false, and the request scope no longer bounds what is read. | "`GRAPH c { P }` SHALL translate to `c \|- P`"; "a named graph per Context in the scope" | Translate as `member(S, c), c \|- P`, or redefine the projection and record the scope escape in ADR 0066. | S |
| FE-06 | High | P/T | frontends/S "Optional patterns are well-designed"; ADR 0069; frontends/D D5 | Well-designedness is ambiguous about filter, EXISTS and MINUS occurrences. Read one way, it rejects `OPTIONAL{…} FILTER(!BOUND(?z))`, a W3C test listed as `pass`, and the spec's own Cypher scenarios. Read the other way, `NOT EXISTS` joins on the filler `false`, which can collide with a stored Bool. A filter inside OPTIONAL that uses an outer variable is unbound in `opt_i`. | ADR 0069: "a variable of an optional part that also occurs outside it must occur in the part it is optional to" | Give a formal definition, following Pérez et al. with safe filters. Allow filter occurrences, refuse optional variables in absence patterns, let S include filter variables, and guard against fillers reaching joins. | M |
| FE-07 | High | P | frontends/S "Existence patterns"; frontends/D D5 | "Optional parts inside EXISTS … SHALL be dropped, since they never change whether a match exists" is false when a filter inside uses `!BOUND`. | as quoted | Drop optional parts only when no filter or projection inside the EXISTS mentions their variables. | S |
| FE-08 | High | C | whole spec; engine/S "Run outcomes"; reasoning/S "Solve outcomes" | Results never carry the run outcome. An exhausted Datalog solve returns no answers, so it is serialised as an empty complete result, and `ASK` returns false: silently wrong. | reasoning/S: "An exhausted or cancelled Datalog solve SHALL return no answers" | Make every result carry the outcome, with any outcome other than complete an error. Expose budgets on the request. | S |
| FE-09 | High | C | frontends/D D6; ADR 0067 | Passing `LIMIT k` as the answer limit while OFFSET o is applied afterwards returns max(0, k−o) rows, so paging stops early. | "a `LIMIT` k may pass k as the run's answer limit" | Pass `o + k`, or no limit when OFFSET > 0. Add a property test. | S |
| FE-10 | High | P | frontends/P theorem table; frontends/D D7, D9 | Some theorems are false or ill-typed. `sparql_lift_translate` ignores shape and modifiers, and binds `Option` into `Except`. `Ref.eval` takes no name table. `rows = dedup(...)` equates a set with a list. About 12 requirements cite proofs that may land as `sorry`. | D9 and D7 signatures as quoted | State lift on programs, pass `nt` to `Ref.eval`, compare as Finsets, and label evidence as differential while a `sorry` stands. | S |
| FE-11 | Medium | T/P | frontends/S "Result order", scenario "Deterministic LIMIT with ties" | ORDER BY on a key that is not projected (`RETURN p ORDER BY p.age`) is undefined once rows are projected and deduplicated, for example when p has two ages. | as quoted | Require projected sort keys, or define hidden key columns with min or max. | S |
| FE-12 | Medium | T | frontends/S conformance corpora; frontends/D D10 | Comparing results as sets cannot test the W3C `sort` and `solution-seq` groups. TCK deviation tests will pass under set comparison and so fail CI. The manifest is fixed by "the first full run", which makes it circular. | "results compared as sets, and no `deviation` … SHALL pass" | Compare as sequences when ORDER BY is present. Tie deviations to the closed list and their ADRs. Pin the group counts. | S |
| FE-13 | Medium | T | frontends/S grammars; frontends/D D3 | Lexical rules and operator precedence are undefined. Named paths, `EXPLAIN`, `PROFILE`, `DETACH` and unary minus are missing from the construct list. `xsd:` is used but not predeclared. Cypher has no syntax for four of the eight Primitives. | "with `ms:` predeclared" | Add lexical productions and a precedence table, extend D3, predeclare `xsd:` and `rdf:`, and give a Cypher literal table. | S |
| FE-14 | Medium | T | frontends/S "First fault is reported"; frontends/D D3 `firstError_min` | The requirement asks for the earliest span across all faults, but the theorem covers only one checker pass. Name errors are found later, and the parser stops at the first syntax error. | — | Define an order of phases, or require an error-recovering parse. | S |
| FE-15 | Medium | A | frontends/S "Requests carry scope and time"; ADR 0041, 0066 | Names resolve in the request scope here, but in the encoding (home) scope per ADR 0041. ADR 0066 omits two costs: every IRI needs a `q:Name` atom, and results return `urn:metastrudel:id:` IRIs. | — | Resolve names in the home library in the request's view, and add both costs to ADR 0066. | S |
| FE-16 | Medium | C | frontends/S; frontends/D D2, D6 | There are no limits on input size, depth, number of optional parts or rows sorted. `assemble` materialises everything across the FFI, which loses M3's streaming. | — | Add a limits requirement, and assemble rows in streaming fashion in Rust, checked differentially. | M |
| FE-17 | Medium | P/C | ADR 0066 risk; frontends/S "Cypher semantic preservation" | Multi-valued properties silently produce one row per value, and the preservation law excludes exactly that case. | "The translation then gives one row per value" | Emit a run-time note or a strict-mode error, and add a differential test. | M |
| FE-18 | Low | T | frontends/D D4; frontends/T 10.30; frontends/S "Filters use three-valued logic" | `q.match _ _ P S O link` has 6 arguments where 7 are needed. Task 10.30 cites a scenario name that does not exist. `!=` is two-valued, unlike SPARQL, and the deviation is not recorded. | — | Fix the arity and the name, and add the deviation to ADR 0068. | S |

### 4.9 Glossary conflicts

| Term | Meaning A | Meaning B |
|---|---|---|
| Answer / tuple / row | CTX *Answer*: "_Avoid_: … tuple, row, solution" | CTX M4 *Answer set*: "tuples of Terms"; frontends/S `Row` throughout |
| Budget / exhausted | engine/S: version limit and answer limit | CTX M4: steps, deadline and cancel token; ADR 0060: per-obligation fuel |
| Rule | CTX *Rule*: a `domain`, `range` or `card` Link | KI kernel rule; ADR 0035 "typing rule id"; CTX *Certificate* "user typing rule"; ADR 0062 title "external rules" |
| Safe | CTX: "bound by a Match … before it is used" (ordered) | engine/D D3: "judged up to reordering"; reasoning/S: "by an earlier positive goal", which includes Calls |
| Refinement predicate | CTX M1: exactly the five Link forms | CTX M6: "External predicate: a refinement predicate that…" |
| Refines | CTX: "narrows a type with a decidable predicate" | ADR 0064: undecidable External predicates; refinement of atom types |
| Key mark | CTX: frozen once the type has "any instance, live or retracted" | ADR 0056: "frozen while the type has a retained instance" |
| current / Live | CTX *Live*: avoid "current" | CTX M6: a Verdict is "current" |
| Shipped vocabulary | CTX M2: "`q:` … the only one in v1" | ADR 0061: `chk:` |
| QueryGraph | CTX *Stored query*: "_Avoid_ … QueryGraph (the in-memory form)" | CTX M2: "the set of stored elements"; PD §13 |
| Binding | CTX: fills a Parameter | CTX M7: "Binding shape" |
| Interp | engine/D: `Id → List Term → Prop` | reasoning/D: `List (Scope × Id × List Term)` |
| module | CTX *Library*: avoid "module" | ADR 0042: "A library is a module" |
| constant | codec/S: a `q:Const` node | ADR 0044 and codec/D D5: "the shipped constant `q.atom`" (a `q:Builtin`) |
| exhausts | reasoning/S "exhausts its search" means finishes | outcome `exhausted` means the budget was hit |
| Database | CTX line 3: the product | persist: the files at one path |
| Durable store | CTX: avoid "persistent store" | change name `add-persistent-stores` |
| EDB | CTX: only when describing engines | certified/S (normative): "leaves are EDB judgments" |

---

## 5. Proposed new or changed ADRs

| # | Title | One-line decision | Why |
|---|---|---|---|
| A1 | Verdict currency by frame digest | Verdicts and Certificates carry a canonical frame digest, `current` means the digests are equal, and a Verdict below the horizon is stale | X-01, CC-08; amends 0061, 0062, 0063 |
| A2 | What `of` sees after M6 | `Typer` takes an explicit External judgment, and positive and negated uses are treated differently | X-02, RS-01; amends 0039 and 0060 |
| A3 | Base version on disk | The header records a hash of the prelude and vocabulary, with explicit seeding upgrade or refusal; ids are append-only | X-05, QC-13; amends 0059 |
| A4 | Test-vector format registry | One table of format numbers, entries and owners; the second change to land merges the MODIFIED texts | X-04 |
| A5 | Budgets across engines | One Budget concept, per-engine step units, last slice clamped, nested `metastrudel.call` charged to its parent, inner exhaustion is an error and not zero rows | X-07, X-09, RS-04, RS-05 |
| A6 | Outcomes compose; store faults end runs `failed` | Run outcome = worst solve outcome; a Call under `not` needs `complete`; streams can end in error | X-08, RS-06; amends 0045 and 0058 |
| A7 | Query safety is order-free; `=` binds | `=` binds when exactly one side is unbound, in both M3 and M4; scope variables must be bound outside | X-10, QE-03 |
| A8 | Query references and retraction | Choose key vs non-key `q:target`, and specify how a stored query is retracted | QC-04; amends 0040 |
| A9 | Hypothetical clauses are not rules | A separate type, or rule membership through a `q:Program` | QC-05; amends 0042 and 0051 |
| A10 | lean-elpi program encoding | Scope parameter threading, `\|-` replaces the scope, host-predicate mapping | RS-08; amends 0046 |
| A11 | Checker lifetime per store | Either one checker per store, or a full TypedWF check after a commit made with another checker | TY-06; amends 0026, 0033 |
| A12 | Refined value types | Values only, no `sub_of` into a refined type, no Atom instances (M6 amends for atom refinements) | TY-07 |
| A13 | `card` across link subtypes and domain narrowing | Intersect `card` only on the exact subject; restate `conforms_antitone` | TY-04, TY-05; amends 0036 |
| A14 | Scope of the commit-mode guarantee | Re-judge every obligation whose frame changed, or weaken the claim | CC-03; amends 0060 |
| A15 | Errors at check time: deterministic vs infrastructure | Infrastructure faults never become violations or Verdicts | CC-06 |
| A16 | Crash model and synchronous durability | Device assumptions, torn writes, atomic create, directory fsync | PS-06 |
| A17 | Corruption detection and recovery | Per-record checksums, `verify`, rebuild, export; whether `Corrupt` poisons | PS-04; amends 0058, 0059 |
| A18 | Retention policy (split from 0055) | Clock-robust target, and the writer waits during a policy run | PS-03, PS-13; amends 0026 |
| A19 | Lean pool ownership and priority | `lean-sys` owns the pool, with a reserved commit-path worker and an aggregate commit cap | X-13; amends 0053, 0060 |
| A20 | How front-end queries run | A transient rule base, private auxiliary predicates, storing as an explicit request | FE-01, FE-02; amends 0065 |
| A21 | Front-end reference semantics by projection | Subtype interpretation, typing triples only for members, named-graph scope | FE-03, FE-04, FE-05; amends 0066 |
| Amend | 0027 (rank `typing-rules.md`), 0035 (checker rule-id categories), 0048 (closure bound), 0049 (streamed history), 0057 (lock the file), 0063 (full trust list), 0064 (budget-0 mode, `amends:: 0005`), 0067, 0068, 0069 (FE-06, FE-09, FE-11, FE-18) | — | as cited |

---

## 6. Test and verification strategy

Priority: P0 means before the change's first Lean task, P1 before archive, P2 before 1.0.

| Property | Tool | Priority | Finding |
|---|---|---|---|
| Corrected negation Prop and `not_local`; `mem_eval_iff` through `SatAll_perm`; `safe_has_plan` | Lean | P0 | QE-01–03 |
| `affected_complete` with the downward refinement closure; witness vectors per clause | `check-small` with targeted generators first, then Lean | P0 | TY-01, TY-12 |
| `parse_size` and `pderiv_bound` over positions; Rust/Lean parser agreement | Lean, proptest | P0 | TY-02, TY-03 |
| `Encodable` and the codec laws restated; `LocalsOk`; field-wise `encode_decode` | Lean | P0 | QC-01, QC-02, QC-06 |
| `decodeWire` total on arbitrary bytes; ABI never aborts | Lean, then cargo-fuzz through `metastrudel_echo` | P0 | QC-10, QC-11 |
| View-open ∥ compaction never yields missing versions | loom on mem, stateright or TLA+ of the registry protocol | P0 | PS-01 |
| `deferred_cover`; `txCheck_sound`; `ledger_commit_keeps_frames` with the strengthened `ledger-write` | Lean, plus a proptest generating client Links to Verdicts | P0 | CC-01, CC-04 |
| Slice-size independence of answers **and** outcome, for any N | Lean model of the slice loop, plus a differential proptest | P0 | X-07 |
| Currency is sound under compaction (never current when the frame changed) | Lean lemma, plus a Rust differential with compaction in the generator | P0 | X-01 |
| Running out of budget in an inner Datalog call never turns into a negated success | integration test, plus a Quint model of the outcome lattice | P1 | RS-04 |
| Corrected `answers_scope_local`; `toRunnable` keeps the innermost scope | Lean, `#guard`s, agreement proptest with nested scopes | P1 | RS-03, RS-08 |
| `refined_sound`; soundness of `rule-conflict`; restated `conforms_antitone` | Lean, counterexample search in `check-small` first | P1 | TY-04, TY-05, TY-07 |
| Cache transparency under reordered, dropped or foreign-checker commits | Rust proptest state machine, loom for the mutex | P1 | TY-06, TY-08 |
| `Db` invariants: horizon monotone, `horizon ≤ lastTx`, view preserved or refused | Lean | P1 | PS-10 |
| Crash refinement: recovered state ∈ durable prefixes, with subset persistence and torn writes | LazyFS-style fault layer, optional TLA+ | P1 | PS-06 |
| Views after a fault return their results from before the call; ENOSPC paths | fault injection | P1 | PS-07, PS-08 |
| Retention target robust to clock jumps | Lean lemma, plus an integration test | P1 | PS-03 |
| Hypothetical clauses never in `clausesOf`; retracting a stored query | Lean in M4, plus a differential test | P1 | QC-04, QC-05 |
| Store faults end runs `failed`; no fault reported as complete | fault injection over M3/M4 runs | P1 | X-08 |
| `history_compact`, `eval_compact`; estimate ≥ scan after compaction | Lean, conformance proptest | P1 | QE-05, QE-12 |
| Drain liveness: the Ledger quiesces with no livelock | TLA+ or Quint model of writer, offline loop, cascade and compaction | P1 | CC-04 |
| Error classification: infrastructure faults never become violations | fault injection | P1 | CC-06 |
| Front-end: programs do not interfere; read-only run; translation = reference with link subtypes, value classes, non-members, GRAPH outside scope | differential via `metastrudel-ref` | P0 for un-parking M7 | FE-01–05 |
| Well-designedness edge cases (`!BOUND`, NOT EXISTS, MINUS, filler collisions); paging property | differential, proptest | P1 for M7 | FE-06, FE-09 |
| Base-version refusal or upgrade; vector corpora regenerated when the base grows | integration, CI check | P1 | X-04, X-05 |
| A CI check that no two open changes MODIFY the same requirement without a merge note | script over `openspec/changes/*/specs` | P1 | X-03, X-04 |

None of this needs heavy formal tooling beyond Lean. TLA+, Quint or stateright earns its place only for three concurrent protocols: the view registry against compaction, the writer slot with the policy run, and the offline drain loop.

---

## 7. Open questions for the authors

1. **Order.** Does M3 land before M5? Format numbers, fallible reads and M5's task list all depend on the answer (X-04, X-08, X-16).
2. **Typing semantics.**
   - May adding a `domain` rule relax a `card` lower bound (TY-04)?
   - Should `card` intervals intersect across link subtypes (TY-05)?
   - May `sub_of` point into a refined type, and may Atoms have refined declared types (TY-07)?
3. **Checker lifetime.** Is the checker chosen per commit or per store? What does the first FastChecker commit after a no-op-checker commit judge (TY-06)?
4. **Retraction.** Is it intended that any element named by a stored query can never be retracted? How is a shared stored program retracted (QC-04)?
5. **Hypothetical clauses.** Are they visible to `clausesOf`, and does M2 owe M4 a decoder for single clauses (QC-05)?
6. **Codec identity.** Is a library predicate in the canonical AST an `Id`, and computed with which `H`, or a symbolic local (QC-02)?
7. **`=` and safety.** Should `X = c` bind in M3 query bodies, as it does in M4 rules (X-10)?
8. **`q.here`.** Inside a clause, is it the scope of the Call or the scope of the run (RS-02)?
9. **`of` after M6.** Should `audited X` hold when a current `holds` Verdict exists, or after a commit-mode check passed (X-02)?
10. **Commit-mode guarantee.** After a clause change to a commit-mode checking predicate, must existing data be re-judged (CC-03)?
11. **Compaction and Verdicts.** When retention passes an old `judgedAt`, is the Verdict stale, an error, or a reason to clamp compaction (X-01)?
12. **Corruption.** Does `Corrupt` poison the store, and what recovery path should an operator have (PS-04)?
13. **Clock.** When the clock is far ahead of `lastTx`, should retention run, skip, or measure from `lastTx` (PS-03)?
14. **lean-elpi.** How do versions 0.4.x and 0.5 surface panics and deep recursion? Do exported LF declarations import lean-elpi modules (RS-09, CC-05)?
15. **M7 execution.** Must a SPARQL or Cypher query be committed before it runs? Do the parked M7 glossary terms and ADRs 0065–0069 still bind (FE-02, X-17)?
16. **Typing in scope All.** Is "typing in All = typing in Root" intended (X-12)?
17. **`amend-valid`.** Who owns it now that M3 and M6 both drop it (X-18)?

---

## 8. Roadmap

### Do now (before any M1–M6 Lean task starts)

1. Fix the false theorems by restating definitions. Each fix is S–M and is wording or definitions only:
   - QE-01, QE-02 and QE-03;
   - TY-01, TY-02 and TY-03;
   - QC-01, QC-02 and QC-06;
   - RS-03 and RS-07;
   - CC-01 and CC-04.
2. Answer open questions 1–8. Several are semantics decisions that only the authors can make, and they block finishing TY-04, TY-05, TY-06, TY-07, QC-04 and QC-05.
3. Clean up the deltas:
   - rebase M2's Prelude delta on M1's (X-03a);
   - set the format numbers to M1 + M3 → 2 and M5 → 3, and merge the two MODIFIED texts (X-04);
   - update config.yaml for the rule-id lists (X-11);
   - fix the stale "proposed" text and tasks (X-14).
4. Close the M5 safety items, all S: the PS-01 register-then-recheck step, PS-03 clock robustness, PS-05 locking the file, and PS-02 signature sniffing.
5. Mark PD §6.2, §8.2–8.4, §10.2 and §12 as history (X-15).

### Next (before each change archives)

6. Write ADRs A1–A7 for the joins between milestones: currency, `of`, base version, vector registry, budgets, outcomes and `=`. Add the M3, M4 and M6 deltas they require (X-06, X-08, RS-06).
7. Write ADRs A8–A14 for each change's semantics, and amend ADRs 0027, 0035, 0048, 0049, 0053, 0057, 0059, 0063 and 0064.
8. M5 reliability: crash model, checksums and `verify`, ENOSPC, fault outcomes (PS-04, PS-06, PS-07, PS-08), and the M3 store requirements in redb and SQLite (X-16).
9. M6 trust and liveness: complete the trust list (CC-05), split error classes (CC-06), include configuration in currency (CC-07), report steps and pending age (CC-11), and cap the aggregate commit budget (X-13).
10. Glossary: resolve §4.9 in CTX, and define Violation, view, Term, Checker, Clause and solve (X-17).
11. Add the P0 and P1 items of §6, plus the CI check for MODIFIED collisions.

### Later

12. Before un-parking M7: resolve FE-01, FE-02 and FE-03 through ADRs A20 and A21, then FE-04 to FE-10, then the testability items FE-11 to FE-18.
13. Model checking for the three concurrent protocols: the registry against compaction, the writer slot and policy run, and the offline drain.
14. Back-notes on amended ADRs, and an owner for `amend-valid` (X-18). Remaining Low findings.

---

## 9. Self-check

- **Every finding has a citation.** Each row names a file and a requirement or heading. Where the problem is a contradiction, both sides are quoted. Rows with an empty *Evidence* cell rest on their *Location* and are omissions; the problem states what is missing.
- **ADR ↔ spec consistency was checked**, not only documents one at a time. See §2.3 and the X-series, for example X-03(b), TY-04 against ADR 0036, QE-09 against ADR 0048, FE-02 within ADR 0065, and X-13 against ADR 0053.
- **Critical and High items block.**
  - Each Critical is a stated theorem shown false by a concrete counterexample: QE-01, QE-02, TY-01, TY-02, QC-01, FE-03. The other two Criticals, FE-01 and FE-02, are a guarantee that silently fails, or a run path the spec does not define.
  - The Critical findings for the parked M7 block un-parking only.
  - Each High is a likely wrong answer, a case of data loss or unsafe behaviour (PS-01, PS-03, PS-05), or an overwrite of a requirement or format on archive.
  - Wording-only items are Low.
- **What works was listed**: §3, with evidence, so it is not lost in the fixes.
- **Spot verification.** The quoted evidence for QE-01, QE-02, TY-01, TY-02, TY-03, QC-01, FE-01, FE-02, FE-03, PS-01, CC-04 (`ledger-write`), QE-04 and RS-07 was checked by hand against the files at `13c06d4`.

---

## 10. Resolution map

`a` = applied. Paths are relative to the change folder named in the heading. New ADRs are `proposed`.

### Cross-cutting

| Finding | Fix |
|---|---|
| X-01 | ADR 0070 (frame digest `chk:frameDigest`, id 40975). certified/S "Verdict currency", "Frame digest" and "Certificate frame" (`unverifiable`), plus `current_sound` and `current_compact`. Replay is limited to stores never compacted. M5 is listed as an assumed interface. |
| X-02 | ADR 0071 (`of` stays `holdsNone`). reasoning/S "External refinements under negation are refused" (`external-under-negation`) and "Typer takes an explicit External judgment". certified/S "Typing in queries ignores Verdicts". |
| X-03 | (a) codec/S:kernel "Prelude" rebased on M1's text. (b) New certified/specs/kernel (id 34 `external`) and certified/specs/typing (retires "No stored form in M1"). (c) "shipped vocabularies (q: from M2, chk: from M6)". (d) persist/S "New database holds the prelude and the shipped vocabularies". |
| X-04 | ADR 0073 (format registry). The "Lean reference and test vectors" texts are merged: M1 + M3 → format 2, M5 and M6 → format 3. Corpora are regenerated whenever the base grows. |
| X-05 | ADR 0072 (base version in the header, `IncompatibleBase`, `upgrade_base`). codec/S "Shipped ids are append-only". |
| X-06 | M4 owns "Steps used are reported" and "LF solve session". M6 uses M4's outcome and Budget names. `elpi_commit_budget_steps` dropped. Lean host functions and an injected `CallHandler` (reasoning/S "Reference host functions"). |
| X-07 | ADR 0074. reasoning/S "Slice size changes nothing" (last slice clamped). certified/S scenario "Limit not a multiple of the slice". |
| X-08 | ADR 0075 (`failed(StoreError)`, precedence, streams end in at most one error). engine/S:store "Reads are fallible", engine/S "Store faults end runs", persist/S:store "Scans end at the first fault". Order changed to M3 → M5 → M4. |
| X-09 | ADRs 0074 and 0075: one Budget concept in CTX, with per-engine step units and default run limits. |
| X-10 | ADR 0076 (`=` binds in M3 and M4; normal-form Values; `valueOfTerm_termOfValue`). engine/S "Equality binds", reasoning/S "Equality binds in clauses". |
| X-11 | ADR 0035 renamed the list to "checker rule ids" (categories `fast`, `tx`). config.yaml updated. M6 tx-guard ids are in category `tx`. |
| X-12 | ADR 0091. reasoning/S "Typing in scope All is typing in Root". |
| X-13 | ADR 0088: `metastrudel-lean-sys` owns the pool, one worker is reserved for the commit path and the codec, and the aggregate commit cap is 50,000,000 steps. ADR 0053's consequence corrected. certified/S "Aggregate commit budget". |
| X-14 | Stale "status proposed" text removed in all proposals and designs. Tasks 0.1/0.2 ticked or rewritten as consistency checks. |
| X-15 | PD sections marked as history, with pointers to the governing ADRs. |
| X-16 | Order fixed at M3 → M5. persist task group 11 implements M3's store requirements. Retention status moved to `Counters`/`retention_status()`. Conditional text removed. |
| X-17 | CTX: about 30 entries added or reworded (Safe, Run, Budget, Exhausted, Failed, Solve, Interp, Refined type, Checker rule id, Carrier, Presence mask, Result row, View registry, Base version, Counters, Fact judgment, Violation, Read view, Term, Checker, and more). |
| X-18 | Back-notes on the amended ADRs. `amend-valid` recorded on ADR 0018 as unowned. ADR 0064 `amends::` 0005 and 0081. |

### M1 typing

| Finding | Fix |
|---|---|
| TY-01 | D5 clause 5: downward closure Δ↓ before the up-closure. S "Affected contexts" with scenario "Refinement change reaches refined subtypes". Witness vector `affected-clause-5-refines-down`. |
| TY-02 | D6: size is defined as positions of the expanded core. `parse_size` and `pderiv_bound` are stated over positions. Scenario: `(a{200})+` is rejected. ADR 0038 amended. |
| TY-03 | D6 grammar: `^` and `$` excluded from `lit`; `\$` added. Scenario "Escaped anchors are literals". |
| TY-04 | ADR 0082. `conforms_antitone` now assumes "adds no `domain` rule". New requirement "Adding rules only adds violations", with scenario "A domain rule narrows the card check". ADR 0036 consequence fixed. |
| TY-05 | ADR 0082: `card` intervals are intersected only on the exact subject. Scenario "Cardinalities on different link types do not conflict". |
| TY-06 | ADR 0080 (each commit records its checker; full `TypedWF` check after a foreign checker). S "Full check after another checker's commit". S:store "Commits record their checker". M5 persists the last checker. |
| TY-07 | ADR 0081: rule `refined-instance`; `refinement` rejects `sub_of` into a refined type. `refined_sound`. S "Refined types classify values". |
| TY-08 | D9: cache tagged with (store, t); evicts only on a matching notice. S:store `CommitNotice`, store identity. |
| TY-09 | D1: `Obligation`, `ExtJudge := Obligation → Bool`, a carrier argument on `Typed`, `typed_ext_mono`, `deferred_sound`. The "SHALL reject" sentence now reads "M6 SHALL". |
| TY-10 | S "Rebinding a parameter" and "Typing violations" reworded. ADR 0027 ranks `typing-rules.md`. |
| TY-11 | S "Closed contexts…": an open Signature is judged only for `SigConsistent`. |
| TY-12 | D10: sources per clause, targeted generators (`ext-chains`, `ref-chains` ≤ 10), named witness vectors. |
| TY-13 | Shared scenario fixture. Every THEN states the exact violation set. |
| TY-14 | Departures table lists the dropped membership acyclicity and the prelude exemption. |
| TY-15 | `.` matches line feed. Cost given as a step count. "MAY" removed. |

### M2 query codec

| Finding | Fix |
|---|---|
| QC-01 | `Encodable` and `Good := Normal ∧ Encodable ∧ LocalsOk`; every law is stated under `Good`. S "Encodable programs", "Encoding checks its input". A Call is printed by name only when it reads back as itself. |
| QC-02 | `H` added to `normalize`/`present`. `LocalsOk`, `decodeLocals`. S "Program locals". |
| QC-03 | `normalize` returns hints; `hints_length`; the ABI `parse` returns hints. |
| QC-04 | ADR 0077. S "Query references pin their targets" and "Retracting a stored query" (`retractProgram`, `retractProgram_commits`). Scenario primary element fixed. |
| QC-05 | ADR 0078: `q:HypClause` (id 32788; vocabulary is now 141 Elements). S "Clauses of a predicate" and "Decoding one clause". M4 reads rule bases through `clausesOf`. |
| QC-06 | `encode_decode` stated field by field. Decode re-hashes nodes and checks home and depth. `rootId_injective` stated under an injective H. |
| QC-07 | Payload grammars and canonical forms in five requirements (Int, Bool, Dec, Bytes/Iri, Time/Duration in microseconds). |
| QC-08 | Sugar applies in the body only. S "Clause heads". `q.answer` is printed as `?- G.`. |
| QC-09 | S "Predicates are created on use". Variable-headed terms → `unsupported-construct`. T and I set together → `bad-slot`. |
| QC-10 | Lifecycle state machine. S "ABI request limits" (64 MiB, depth 4,096). ABI version checked at load. Fuzz task. |
| QC-11 | Wire `Nat` is u32, bounded by `Encodable`. Bool is one byte. `decodeWire_total`. |
| QC-12 | LF declarations point forward to M6. The "no logic" rule is scoped to the mirror types. Task 0.3 checks M3, M5 and M6. |

### M3 query engine

| Finding | Fix |
|---|---|
| QE-01 | D1: `Goal.not locals body`; the Prop quantifies over local variables only; `not_local`. |
| QE-02 | `eval := run (canonicalPlan q)`. `run_iff_isAnswer` through `SatAll_perm`. Tracked-`sorry` allowance removed. |
| QE-03 | Scope and closure variables are bound outside. S "Safe queries have plans" (`safe_has_plan`). Planner-totality proptest. |
| QE-04 | S:store "Drained scans are bounded" (most selective single constraint; versions outside valid time count as not visible). Scenarios with two non-selective constraints. |
| QE-05 | S:store "History scans are streamed" (limit, cursor), "History scans hold their range" (registry), "History scans below the horizon". `history_resume`, `history_compact`. |
| QE-06 | Arguments are substituted, then checked, then planned. S "Unknown arguments are refused". |
| QE-07 | S "Subtype closure in a Match": the type slot must be bound, and the closure is judged in the view. |
| QE-08 | S "Outcome precedence", "Versions received", "Default run limits". ADR 0045 note. |
| QE-09 | S:store "Closure estimates are bounded" (2c + 64). Sugar scenario. ADR 0048 amended. |
| QE-10 | `memberB_nonctx`, `view_wf`. Scenario "Non-Context id as a scope". |
| QE-11 | Planner places a negation once its shared variables are bound. D6 formula moved into S. |
| QE-12 | D6/D8 arguments restated for t ≥ horizon. Compaction added to the loom model (M5). |

### M4 reasoning

| Finding | Fix |
|---|---|
| RS-01 | Guarantee covers positive occurrences only. `external-under-negation` (S and reasoning/specs/query). |
| RS-02 | S "q.here in a clause is the scope of the Call". Codec D5 aligned. |
| RS-03 | `answers_scope_local` stated over `scopesReached`. New `answers_scoped`. |
| RS-04 | S "Nested calls draw on the enclosing budget": inner exhaustion raises an error and never returns zero rows. |
| RS-05 | S "Budget steps": versions received and `Typer` calls count as steps; counts are not replayable. Cancellation checked every 1,024 versions. |
| RS-06 | New reasoning/specs/query delta: scope-indexed Calls, outcome composition, Calls under `not`, Call budgets, `plan_preserves_answers_calls`. |
| RS-07 | Scenario now expects {18, 30, 150}, pinned by `#guard`. |
| RS-08 | ADR 0079. S "lean-elpi program encoding" and "Host predicates in the lean-elpi encoding" (`toRunnable`). |
| RS-09 | FFI promise narrowed to IO/Except errors. S "Lean shells have no partial accessors"; 64 MiB stack. |
| RS-10 | Fuel is a sum over demanded (scope, pred). S "Demand-driven evaluation". One cache unit. |
| RS-11 | S "Fragment reasons" (closed list, with precedence) and "Router notes" (`typing-clause-ignored`). `cargo tree` CI task. |

### M5 persistent stores

| Finding | Fix |
|---|---|
| PS-01 | S:store "Opening a view does not race with compaction" (register, then re-check; pending horizon). Loom and stateright models with a mutant. |
| PS-02 | S "Refusal leaves the files unchanged" (signature sniff, read-only SQLite, "database files"). A newer index set is refused. |
| PS-03 | ADR 0087. Target = `min(now, lastTx) − d`. S "Clock far ahead skips the run" (`ClockAhead`). |
| PS-04 | ADR 0086 (CRC32C per record, content-id re-hash). S "Corruption is detected", "Offline verification", "Offline recovery". `Corrupt` does not poison. |
| PS-05 | Lock on the main database file. Symlink and network-filesystem scenarios. ADR 0057 amended. |
| PS-06 | ADR 0085 (crash model). S "Creating a database is atomic" (`IncompleteCreate`). `FaultPlan` gains subset persistence and torn writes. |
| PS-07 | `Storage { applied: No \| Unknown }`. Scenario "Views after a fault answer as before". |
| PS-08 | S:store "Faults before the sync do not poison", with disk-full scenarios. |
| PS-09 | Open-cost bound limited to clean shutdown. `OpenReport.recovered`. |
| PS-10 | `Db.Inv`, `Db.compact_horizon_mono`, `Db.view_compact`, `Db.inv_preserved`, clamp theorems. Initial horizon `Timestamp.min`. |
| PS-11 | Explicit compaction makes `write()` fail with `WriteBusy`. Interval is wall-clock time. S "Policy runs are batched" (10,000 versions). |
| PS-12 | Main file plus WAL. S "Long-lived views defer reuse" (checkpoint at 64 MiB of WAL) and "Open views are bounded" (`ReadersExhausted`). |
| PS-13 | Retention split out of ADR 0055 into 0087. Newer index set refused. `upgrade_base` is the only upgrade. Impact fixed. `retention_target` moved to `store::compaction`. |

### M6 certified checking

| Finding | Fix |
|---|---|
| CC-01 | `deferred_cover`. `txCheck_sound` rebuilt on it. Checker declared sound, not complete (`txCheck_complete` is conditional). |
| CC-02 | Uses M1's `Obligation`. New `Typed` case `refinedEl`. S "Element obligations". |
| CC-03 | ADR 0083. S "Commit-mode guarantee is a store invariant" (`txCheck_invariant`). |
| CC-04 | `ledger-write` also rejects client Links to Ledger elements. `ledger_isolated`. Drain-loop model task. |
| CC-05 | `mkEdb`/`mkStatement` are total functions in `Cert/Base.lean`; `Edb` is not part of `decls`; decode from the Certificate's own Frame. Full trust list in ADR 0063 and constraints.md. |
| CC-06 | ADR 0084. S "Infrastructure faults are not outcomes". D2 table is total. |
| CC-07 | Mode `offline N`; `offline_limit` removed. M1's `ExtMode.offline` carries the budget. |
| CC-08 | ADR 0070: replay compares live Verdicts after drain, ignoring ids and `judgedAt`, with a deterministic clock. |
| CC-09 | Invariant restated for every live Verdict after each drain (`VerdictComplete`). |
| CC-10 | `external-predicate` moved into the tx guard. `external-unavailable` with no reasoner. Budget-0 mode specified (`external-budget`). |
| CC-11 | S "Stale results are recorded" and "Check monitoring" (pending age, steps used). |
| CC-12 | `Frame` defined. Mode grammar given. D2 table is total. FrameView ≡ frame differential task. ADR 0062 citation fixed. |

### M7 query front-ends (still parked)

| Finding | Fix |
|---|---|
| FE-01 | ADR 0089. S "Auxiliary predicates are private to their query" (names hashed from clauses). |
| FE-02 | ADR 0089. S "Front-end queries run unstored". Interfaces A9 (M4) and A10 (M3) are required before M7 is un-parked. |
| FE-03 | ADR 0090: one triple per Link; deviation `subtype-predicate` (a constant predicate matches its subtypes). |
| FE-04 | `?x a C` translates to `el X _ _, C X`. `value-class` rejected. Typing triples only for members. |
| FE-05 | GRAPH is limited to member Contexts of the request scope. |
| FE-06 | Formal well-designedness (Pérez et al.). `optional-var-in-absence`. Filter variables included in S. `B = true` guards. |
| FE-07 | Optional parts inside EXISTS are dropped only when no filter mentions their variables. |
| FE-08 | S "Results carry the run outcome". |
| FE-09 | `o + k` passed as the answer limit. Paging property test. |
| FE-10 | `Ref.eval` takes `nt`. Comparisons are over Finsets. `lift` stated on Compiled queries. |
| FE-11 | `order-by-unprojected`. |
| FE-12 | Multiset or sequence comparison. Closed deviation lists. Classification fixed before the first run. |
| FE-13 | Lexical rules, precedence, new constructs, `xsd:`/`rdf:` predeclared, Cypher literal table. |
| FE-14 | Five error phases (syntax > constructs > literals > names > structure). |
| FE-15 | Names resolve in the home library. ADR 0066 lists both costs. |
| FE-16 | S "Front-end limits" (error `limit`). Results assembled as a stream. |
| FE-17 | `multi-valued-property` note plus a differential test. |
| FE-18 | 7-argument `q.match`. Scenario name fixed. `ne-two-valued` deviation recorded in ADR 0068. |

---

## 11. Choices made while fixing (reversible)

These were not dictated by the review. Each is recorded in the named file.

1. **Milestone order is M0 → M1 → M2 → M3 → M5 → M4 → M6.** M4 now lands after M5, because it assumes fallible reads.
2. **`of` stays fail-closed (`holdsNone`) after M6** (ADR 0071). A query never sees an External-refined type; to use Verdicts, query `chk:Ledger`.
3. **A stored query pins the elements it names** (ADR 0077). Retraction goes through `retractProgram`; the review left key vs non-key open, and key was kept.
4. **The `conforms_antitone` law is narrowed** to "adds no `domain` rule" (TY-04, ADR 0082). The decisions file had a broader statement, but an `extends` can bring in a `domain` rule.
5. **`Typed` takes a carrier argument** (M1 D1), so that an Obligation can name its carrier. `typed_carrier_irrel` shows the choice does not matter for typing.
6. **`ExtMode.offline` carries a budget** (`offline N`, CC-07), which changes M1's Lean type.
7. **M3's tracked-`sorry` allowance is gone**, because `eval` is now `run (canonicalPlan q)`. This raises the risk to the Lean schedule.
8. **Numeric limits chosen by the editors:**
   - M3: 10,000,000 versions per run by default; 10,000 events per history scan.
   - M4: 1,000,000 steps by default; 64 MiB worker stack.
   - M6: aggregate commit cap of 50,000,000 steps.
   - M2: requests up to 64 MiB, depth 4,096.
   - M5: clock skew 1 h; 10,000 versions per policy batch; WAL checkpoint at 64 MiB.
   - M7: source 64 KiB, depth 64, 64 optional parts, 1,000,000 sorted rows.
9. **New ids:** `q:HypClause` 32788 (and its `sub_of`, marks and `card`); `chk:frameDigest` 40975.
10. **New error codes:** codec 15 `too-large` and 16 `not-a-clause`; M3 `unknown-argument`; M4 `external-under-negation`; M5 `IncompatibleBase`, `IncompleteCreate`, `NetworkFileSystem`, `ReadersExhausted`, `ClockAhead`; M7 `value-class`, `optional-var-in-absence`, `order-by-unprojected`, `limit`.
11. **Requirements were split to pass `openspec validate --strict`,** which flags any requirement over 500 characters. As a result:
    - typing 32 requirements, codec 51, query 38, reasoning 62, persistence 40, certified 48;
    - M7 still has 24 length warnings, left because the change is parked.
12. **Views below a running compaction's target wait for it, then are refused** (PS-01). This is preferred to refusing them immediately.
13. **M5 does not reserve disk headroom in v1.** A completely full disk may need space freed outside the store before compaction can run.
14. **Unverified:** that `flock` on the SQLite main file does not interfere with SQLite's own locks on macOS and the BSDs. persist/T 8.1 tests it, with a fallback lock keyed by (dev, inode).
15. **Deferred until archive:** the `constrains::` edges from `tg.md/constraints.md` to `openspec:certified-checking#…`. tg cannot resolve a capability before it is archived, so they are add-certified-checking task 10.2.
16. **Format 3 is recorded in ADR 0073 and persist D9, not in a store-delta requirement.** add-persistent-stores does not MODIFY "Lean reference and test vectors".
17. **The CI check for MODIFIED collisions is a task, not code.** add-typing task 7.4 holds it (`scripts/check-modified-requirements.py`). The script is not yet written.
18. **M1 owns `ExtMode := commit (budget : Nat) | offline (budget : Nat)`.** M6 no longer extends it.
19. **M5 gained the requirement "Checker errors abort the commit"** (`CheckError`, ADR 0084).
