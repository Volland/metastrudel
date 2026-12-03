# Proposal

## Why

Milestone **M6 Certified checking** (`docs/predesign.md` §11): the ElpiChecker for user typing rules at commit and offline, with LF rules and Lean-kernel certificates in offline mode. M1 keeps write-time checking in the decidable fragment and defers every refinement predicate it cannot decide, `External(rule_id, mode)`, as an External obligation ([[tg.md/adr/0039-external-refinements-fail-closed]]). Until this change, nothing can store such a predicate, judge it, or record what was judged after commit, so a Signature cannot ask for a check beyond `domain`, `range`, `card` and the five value refinements.

lean-elpi already ships what this needs: fuel slices for budgets, and an LF layer whose proof terms export to Lean ([[tg.md/adr/0014-rely-on-lean-elpi]], `tg.md/constraints.md`). M4 runs lean-elpi in-process behind the `Reasoner` interface. This change fixes what is judged, with which budget, what an exhausted budget means, where offline results live and when they stop describing the data, and what a Certificate proves and what trust it adds.

## What Changes

- **ADRs 0060–0064** (`tg.md/adr/`, status `accepted` since commit 13c06d4), amended in round 3 by the new ADRs 0070, 0071, 0083 and 0084 (status `proposed`):
  - [[tg.md/adr/0060-commit-mode-fails-closed]]: an exhausted commit budget rejects the commit; fuel is counted per obligation and never by wall clock.
  - [[tg.md/adr/0061-offline-verdicts-are-data]]: offline results are Verdicts, ordinary Data in the shipped Context `chk:Ledger`; a failing Verdict never undoes or blocks a commit.
  - [[tg.md/adr/0062-external-rules-read-a-judging-view]]: a checking predicate reads only the judging view of its obligation, which defines when a Verdict is current.
  - [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]: what a Certificate states as a Lean Prop, how it is checked, and that it adds no axiom.
  - [[tg.md/adr/0064-external-predicates-are-prelude-links]]: the External predicate is the prelude link type `external` (id 34) with a `chk:mode` Link, and it may refine an atom type.
  - [[tg.md/adr/0070-verdict-currency-by-frame-digest]]: Verdicts and Certificates record a frame digest; currency compares digests and never reads a past view; replay is limited to uncompacted stores.
  - [[tg.md/adr/0071-of-is-fail-closed-after-m6]]: the typing predicate `of` keeps judging External predicates as not holding after M6; queries read the Ledger.
  - [[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]]: a commit re-judges every live commit-mode obligation whose judging view it changes, so every reachable graph satisfies them.
  - [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]: only deterministic reasoning errors become `error`; infrastructure faults abort the commit or leave the obligation pending.
  - Used from other changes: [[tg.md/adr/0074-budgets-across-engines]] (exact budgets), [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] (outcome `failed`), [[tg.md/adr/0088-lean-pool-ownership-and-priority]] (reserved commit-path worker, aggregate cap of 50,000,000 steps per commit), [[tg.md/adr/0072-base-version-on-disk]] (seeding id 34 and `chk:` into older databases).
- **Prelude**: `external` (id 34, declared type LinkType), with a `meta-shape` row (subject an atom type, object an Element). The prelude grows by one Element on top of M1's.
- **Shipped vocabulary `chk:`** (ids `[40960, 41024)`, used 40960–40975): `chk:Ledger`, `chk:Verdict`, the Verdict link types, `chk:mode` and `chk:frameDigest`.
- **Lean** (`lean/Metastrudel/`):
  - `Check/External.lean`: `parseMode`, `modeOf`, `Outcome`, `externalShape`, `elpiViolations`, `txGuard`, `txCheck`, `commitObligations` (`ExtMode`, with a budget on both modes, `Obligation` and `ExtJudge` are M1's).
  - `Check/Frame.lean`: `Frame`, `frame` (the judging view), `encodeFrame`, `frameDigest` and `judgeOn`.
  - `Typing.lean` (M1's): the `Typed` case for Elements of a refined atom type, and the relaxed `refinement` rule.
  - `Check/Ledger.lean`: the `chk:` table, the Verdict encoding, `current`, `pending`, `ledgerDelta` and the `drain` model.
  - `Cert/Base.lean`: `Fact`, `FactsIn`, `factsIn`, the total `mkEdb` and `mkStatement`, and the Certificate encoding (imported by Certificate environments; nothing else).
  - `Cert/Check.lean` (executable shell): Certificate checking through Lean's kernel.
  - `Elpi/LF.lean`: the shipped LF prelude of EDB judgments, and Certificate building through lean-elpi's LF export (predesign §9).
  - `Ref.lean`: `serve` requests and vectors for all of the above, and `metastrudel-ref cert-check`.
  - `Export.lean`: `metastrudel_elpi_judge`, `metastrudel_cert_build`, `metastrudel_cert_check`.
- **Rust**:
  - `metastrudel-core::check`: `Obligation`, `Mode`, `Outcome`, `CheckReport`, `CheckError`, `FrameView` (a `ReadView` clipped to a judging view, with its digest), the `chk:` id table.
  - `metastrudel-reason-elpi::ElpiChecker`.
  - `metastrudel-tx`: `TxChecker` (tx guard, then FastChecker, then ElpiChecker), `OfflineChecker` (drain loop and Ledger commits) and Verdict queries.
- **Test vectors**: `testvectors/v1/certified-checking/`, `testvectors/v1/chk-vocabulary.json`, and a Certificate corpus with tampered variants.
- **Out of scope**: an `amend-valid` operation; letting the typing predicate `of` use Verdicts ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]); replay of compacted stores; a host predicate that exposes Verdict currency to the DSL (Verdicts are queryable as Data; currency only through `metastrudel-tx`); Certificates for commit mode; a deep embedding of LF in Metastrudel's Lean ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]], option `own-lf-embedding`).

**Milestone and ADRs realised:** M6. Round 3 adds ADRs 0070, 0071, 0083 and 0084. [[tg.md/adr/0014-rely-on-lean-elpi]] (LF layer and certificates), [[tg.md/adr/0005-parameterised-signatures]] (anything stronger than the decidable fragment is opt-in), [[tg.md/adr/0033-violation-model-and-post-delta-view]] (sourced violations over the post-delta view), [[tg.md/adr/0035-typing-violations-and-rule-ids]] (closed rule-id lists), [[tg.md/adr/0039-external-refinements-fail-closed]] (deferral), and the new ADRs 0060–0064.

**Departures from earlier ADRs**, each with its amending ADR in this change:

| ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0037-value-refinement-link-types]] | id 34 becomes `external`; a refined type whose chain ends at a non-Primitive atom type may carry External predicates | [[tg.md/adr/0064-external-predicates-are-prelude-links]] |
| [[tg.md/adr/0039-external-refinements-fail-closed]] | `of` stays fail-closed with External predicates stored; negated use is refused | [[tg.md/adr/0071-of-is-fail-closed-after-m6]] |
| [[tg.md/adr/0060-commit-mode-fails-closed]] | the guarantee covers obligations whose judging view changed; infrastructure faults are not `error` | [[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]], [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]] |
| [[tg.md/adr/0061-offline-verdicts-are-data]], [[tg.md/adr/0062-external-rules-read-a-judging-view]], [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]] | currency by frame digest; Certificates below the horizon are `unverifiable` | [[tg.md/adr/0070-verdict-currency-by-frame-digest]] |

No accepted ADR is contradicted. The predesign's `[check] elpi_commit_budget_steps` setting is not adopted, nor an offline step-limit setting: the budget is part of each External predicate's mode (`commit N`, `offline N`), so configuration never changes an outcome ([[tg.md/adr/0060-commit-mode-fails-closed]]).

**Lean theorems this change states.** All are to be proved in this change; `drain_quiescent` and `ledger_commit_keeps_frames` may land as tracked `sorry`s (see tasks):

| Theorem | Law |
|---|---|
| `metaShape_check_iff`, `prelude_wf` (re-proved) | the kernel checks the `external` row, and the grown prelude is well-formed |
| `externalShape_check_iff` | the Bool check of an External predicate's mode agrees with the Prop |
| `elpiViolations_perm` | the ElpiChecker's result depends only on the set of obligations |
| `elpiViolations_sorted_nodup` | the result is the normalised violation set |
| `elpiViolations_nil_iff` | the ElpiChecker accepts exactly when the aggregate cap holds and every commit-mode obligation holds; offline obligations never count |
| `elpiViolations_cap` | above the aggregate cap, every commit-mode obligation is `external-budget`, independent of order |
| `txCheck_first_nonempty`, `txCheck_nil_iff` | the composition returns the first non-empty part, and accepts exactly when all parts accept |
| `deferred_cover` | `Judged holdsAll` plus the deferred obligations of a Context holding under `ext` gives `Judged ext` |
| `txCheck_sound` | an accepted commit conforms, in M1's semantics with `ext` a parameter, with every commit-mode External predicate interpreted by the judge (from `fastcheck_sound` and `deferred_cover`) |
| `txCheck_complete` | the composition accepts when the guard and FastChecker accept and every commit-mode obligation holds (the checker is not complete with respect to the semantics) |
| `txCheck_invariant` | every graph reachable through the composed Checker satisfies every live commit-mode obligation |
| `judge_frame_congr`, `encodeFrame_injective` | equal Frames give equal outcomes (by definition), and the Frame encoding is injective |
| `current_check_iff`, `current_sound`, `current_compact` | the Bool currency check agrees with the Prop; currency is sound up to hash collisions; compaction never changes it |
| `ledger_isolated` | no live client Link touches a Ledger-homed Element |
| `ledger_commit_keeps_frames` | a Ledger commit changes no judging view |
| `drain_quiescent` | after `drain`, every live offline obligation has exactly one current Verdict with all its Links, and no Verdict is orphaned |
| `decode_encode_cert`, `encode_decode_cert` | the Certificate encoding round-trips and is canonical |
| `factsIn_iff`, `mkEdb_ctors` | the fact check agrees with `FactsIn`; the generated fact inductive has exactly the listed facts as constructors |

## Capabilities

### New Capabilities

- `certified-checking`: the External predicate and its obligations, the judging view, the ElpiChecker at commit with per-obligation fuel and fail-closed budgets, the checker composition in `metastrudel-tx`, the offline checker, the `chk:` vocabulary, Verdicts, currency and the Ledger, LF checking predicates, Certificates and their kernel check, replayability, and the Lean reference for all of it.

### Modified Capabilities

- `kernel`: "Prelude" (MODIFIED) adds id 34 `external` and the `chk:` vocabulary beside `q:`, retiring M1's "id 34 is not used". "Meta link shapes" cites `tg.md/kernel-invariants.md` for its table, so the new `external` row lands there without changing requirement text. Merge note: add-typing (M1) and add-query-codec (M2) also MODIFY `kernel` "Prelude"; this change's text is the union of both (M1's refinement rows, M2's shipped vocabularies), with M1's "id 34 reserved until M6" replaced by `external`, per [[tg.md/adr/0073-test-vector-format-registry]].
- `typing`: "External refinements without an ElpiChecker" (MODIFIED) retires the scenario "No stored form in M1" and adds the Element case; "Refinement well-formedness" (MODIFIED) allows refined atom types that carry only External predicates; "Refined types classify values" (MODIFIED) limits `refined-instance` to refined types with a Primitive base; "Refined values meet their predicates" (MODIFIED) speaks of Values only, since an Element may have a refined atom type. "Subtyping into a value type" is not modified.
- The store's commit order is used, not changed.

## Impact

- **New code:** the Lean modules and Rust crates listed above. `metastrudel-reason-elpi` and `metastrudel-tx` depend only on `metastrudel-core` (and `metastrudel-lean-sys` for lean-elpi), per the crate dependency rule.
- **New dependencies:** none in Rust. Lean: none beyond lean-elpi; the deployed engine ships the compiled `Init` and `Metastrudel.Cert.Base` objects that Certificate checking imports.
- **Docs and graph sections touched** (from `tg search`):
  - `[[constraints#Constraints#lean-elpi trust boundary]]` gains what a Certificate adds and where its claim stops.
  - `[[concept-model#Concept model#Declared and derived types]]` (derived types via refinements), `tg.md/kernel-invariants.md` (`prelude-table` and `meta-shape` rows for `external`), `tg.md/typing-rules.md` (the eight new checker rule ids, category `tx`), `tg.md/decisions.md` (design D2, D5, D7, D9), `tg.md/adr/adr.md` (index entries for 0060–0064).
  - `CONTEXT.md` gains the terms below.
- **Constraints binding the area:** `[[constraints#Constraints#lean-elpi platform]]` (`Elpi.Host` only, fuel slices, LF layer), `[[constraints#Constraints#lean-elpi trust boundary]]` (what counts as proved), the empty `Axioms.lean` ([[tg.md/adr/0020-identifier-space]]), the proof-first policy ([[tg.md/adr/0027-proof-first-and-source-precedence]]), and the Bytes bound of 1,048,576 bytes (`[[kernel-invariants#^malformed]]`).
- **Requirements added:** every requirement of `[[openspec:certified-checking]]`, for example [[openspec:certified-checking#External obligations]], [[openspec:certified-checking#Budget exhaustion rejects the commit]], [[openspec:certified-checking#Verdict currency]] and [[openspec:certified-checking#Certificates are checked by the Lean kernel]].

**Interfaces assumed from other milestones** (each checked in task 0.2; a mismatch is fixed in this change's design before any code):

- **M1 `typing`**: the FastChecker (`checker("fast")`) defers External predicates per [[tg.md/adr/0039-external-refinements-fail-closed]] and returns, beside its violations, `deferred c : List Obligation`, M1's record (checking predicate, mode, Context, carrier, subject Term, refined type), computed over its affected Contexts. `Typed`, `Conforms` and `Judged` take `ext : ExtJudge` with `ExtJudge := Obligation → Bool` (`Typed` also takes a carrier), and `fastcheck_sound` holds for `Judged holdsAll`; M1 defines `ExtMode := commit (budget : Nat) | offline (budget : Nat)`. This change adds the `Typed` case for Element subjects of refined atom types (M1 defines the Obligation type; M6 adds the Element case). Checker rule ids are one closed list in `tg.md/typing-rules.md` with categories `fast` and `tx` ([[tg.md/adr/0035-typing-violations-and-rule-ids]]). M1's typing rule `refinement` is relaxed by [[tg.md/adr/0064-external-predicates-are-prelude-links]]. The checker lifetime rule of [[tg.md/adr/0080-checker-lifetime-per-store]] applies to `metastrudel-tx`'s composed Checker, named `tx`.
- **M2 `add-query-codec`**: stored queries and rule-defined predicates are `q:` Elements with fixed vocabulary ids below 40960; M2 rejects LF declarations (`kind`, `type`, Π) with `unsupported-construct`, so this change extends `q:` (append-only, free ids, a new base version) and `Codec.lean` to store them; shipped vocabularies are installed at store creation and protected like the prelude.
- **M3**: nothing beyond M0's views: currency compares frame digests at the last commit ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]) and no longer needs the transaction-time index.
- **M5 `add-persistent-stores`**: the compaction horizon and the refusal of views below it ([[tg.md/adr/0055-compaction-horizon]]), which currency never needs and Certificate checking reports as `unverifiable`; fallible reads ([[tg.md/adr/0058-store-reads-are-fallible]]), with the Checker able to return an error that fails the commit without a violation set (used for infrastructure faults); the base version and `upgrade_base` ([[tg.md/adr/0072-base-version-on-disk]]) for databases created before id 34 and `chk:`.
- **M4 `reasoning`**: the lean-elpi `Reasoner` (not the router) with `solve(rules, goal, scope, view, budget, cancel)` over any `ReadView + Sync`, including `PostDeltaView` and a `FrameView`; `RuleBase` collection per [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]] through the codec's `clausesOf`; one `Budget` (step limit, deadline, answer limit, version limit; the cancel token separate) counted exactly per [[tg.md/adr/0074-budgets-across-engines]], with nested `metastrudel.call` and `of` drawing from it; `Solutions` with outcome `complete`, `truncated`, `exhausted`, `cancelled` or `failed(StoreError)` ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]); the closed list of reasoning errors; the Lean host functions for `metastrudel.call` and `of` in `Elpi/Builtins.lean`, so `refJudge` can judge predicates that use type atoms; `of` judging External predicates with `holdsNone` and the router error `external-under-negation` ([[tg.md/adr/0071-of-is-fail-closed-after-m6]]); the Lean pool owned by `metastrudel-lean-sys` with a reserved commit-path worker ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]). M4 no longer offers `elpi_commit_budget_steps`. Two requirements of M4's own spec are interfaces here: [[openspec:reasoning#Steps used are reported]] and [[openspec:reasoning#LF solve session]]. `Budget` is `{ steps, deadline, max_answers, max_versions }`, with `CancelToken` separate and slice size outside it; a store fault is the solve outcome `failed`, not a reasoning error.

## Glossary additions

Terms for `CONTEXT.md` (task 0.3; the first seven are already there, so the final pass rewords Judging view, Verdict and Pending and adds Fact judgment):

- **External predicate**: a refinement predicate that the FastChecker cannot decide, stored as an `external` Link from a refined type to a checking predicate, with a mode: commit with a fuel budget, or offline. _Avoid_: external rule, custom constraint, validator.
- **Checking predicate**: the rule-defined predicate an External predicate names, called with a Context and a subject. _Avoid_: rule (a Rule is a `domain`, `range` or `card` Link), check function.
- **External obligation**: one need, found by the FastChecker, for a subject to have a refined type with an External predicate, in one Context. _Avoid_: task, job, deferred check.
- **Judging view**: what a checking predicate may read for one obligation: the Meta and Schema Layers, the Context's Members, the Links on the Context, and the homes of the predicates it reaches. Its live Elements, sorted by id, are its Frame, and their hash is its frame digest. _Avoid_: sandbox, frame (in prose, except as the Lean name `Frame`).
- **Verdict**: the recorded outcome of judging one External obligation offline, kept as Data in the Ledger. It is **current** while the frame digest of its judging view equals the one it records, and **stale** after. _Avoid_: result row, check status.
- **Fact judgment**: a judgment of the shipped LF prelude (`el`, `link`, `member`, Value comparisons) that an LF checking predicate reads the graph through, and that a Certificate lists. _Avoid_: EDB judgment (EDB is for describing engines).
- **Ledger**: the shipped Context `chk:Ledger` that holds Verdicts, written only by the offline checker. _Avoid_: audit log, verdict table.
- **Pending**: an offline External obligation that is live and has no current Verdict; its pending age runs from its latest Verdict's judgment time. _Avoid_: queued, dirty.
- **Certificate** (refined): add "It states that the checking predicate's judgment is derivable from the facts it lists, and those facts are checked against the judging view."
