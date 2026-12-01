# Proposal

## Why

Milestone **M6 Certified checking** (`docs/predesign.md` §11): the ElpiChecker for user typing rules at commit and offline, with LF rules and Lean-kernel certificates in offline mode. M1 keeps write-time checking in the decidable fragment and defers every refinement predicate it cannot decide, `External(rule_id, mode)`, as an External obligation ([[tg.md/adr/0039-external-refinements-fail-closed]]). Until this change, nothing can store such a predicate, judge it, or record what was judged after commit, so a Signature cannot ask for a check beyond `domain`, `range`, `card` and the five value refinements.

lean-elpi already ships what this needs: fuel slices for budgets, and an LF layer whose proof terms export to Lean ([[tg.md/adr/0014-rely-on-lean-elpi]], `tg.md/constraints.md`). M4 runs lean-elpi in-process behind the `Reasoner` interface. This change fixes what is judged, with which budget, what an exhausted budget means, where offline results live and when they stop describing the data, and what a Certificate proves and what trust it adds.

## What Changes

- **ADRs 0060–0064** (`tg.md/adr/`, status `proposed`):
  - [[tg.md/adr/0060-commit-mode-fails-closed]]: an exhausted commit budget rejects the commit; fuel is counted per obligation and never by wall clock.
  - [[tg.md/adr/0061-offline-verdicts-are-data]]: offline results are Verdicts, ordinary Data in the shipped Context `chk:Ledger`; a failing Verdict never undoes or blocks a commit.
  - [[tg.md/adr/0062-external-rules-read-a-judging-view]]: a checking predicate reads only the judging view of its obligation, which defines when a Verdict is current.
  - [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]: what a Certificate states as a Lean Prop, how it is checked, and that it adds no axiom.
  - [[tg.md/adr/0064-external-predicates-are-prelude-links]]: the External predicate is the prelude link type `external` (id 34) with a `chk:mode` Link, and it may refine an atom type.
- **Prelude**: `external` (id 34, declared type LinkType), with a `meta-shape` row (subject an atom type, object an Element). The prelude grows by one Element on top of M1's.
- **Shipped vocabulary `chk:`** (ids `[40960, 41024)`): `chk:Ledger`, `chk:Verdict`, the Verdict link types and `chk:mode`.
- **Lean** (`lean/Metastrudel/`):
  - `Check/External.lean`: `Mode`, `Obligation`, `Outcome`, `externalShape`, `elpiViolations`, `txCheck`.
  - `Check/Frame.lean`: `frame` (the judging view) and `judgeOn`.
  - `Check/Ledger.lean`: the `chk:` table, the Verdict encoding, `current`, `pending`, `ledgerDelta` and the `drain` model.
  - `Cert/Base.lean`: `Fact`, `FactsIn`, `factsIn` and the Certificate encoding (imported by Certificate environments; nothing else).
  - `Cert/Check.lean` (executable shell): Certificate checking through Lean's kernel.
  - `Elpi/LF.lean`: the shipped LF prelude of EDB judgments, and Certificate building through lean-elpi's LF export (predesign §9).
  - `Ref.lean`: `serve` requests and vectors for all of the above, and `metastrudel-ref cert-check`.
  - `Export.lean`: `metastrudel_elpi_judge`, `metastrudel_cert_build`, `metastrudel_cert_check`.
- **Rust**:
  - `metastrudel-core::check`: `Obligation`, `Mode`, `Outcome`, `FrameView` (a `ReadView` clipped to a judging view), the `chk:` id table.
  - `metastrudel-reason-elpi::ElpiChecker`.
  - `metastrudel-tx`: `TxChecker` (tx guard, then FastChecker, then ElpiChecker), `OfflineChecker` (drain loop and Ledger commits) and Verdict queries.
- **Test vectors**: `testvectors/v1/certified-checking/`, `testvectors/v1/chk-vocabulary.json`, and a Certificate corpus with tampered variants.
- **Out of scope**: an `amend-valid` operation; a host predicate that exposes Verdict currency to the DSL (Verdicts are queryable as Data; currency only through `metastrudel-tx`); Certificates for commit mode; a deep embedding of LF in Metastrudel's Lean ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]], option `own-lf-embedding`).

**Milestone and ADRs realised:** M6. [[tg.md/adr/0014-rely-on-lean-elpi]] (LF layer and certificates), [[tg.md/adr/0005-parameterised-signatures]] (anything stronger than the decidable fragment is opt-in), [[tg.md/adr/0033-violation-model-and-post-delta-view]] (sourced violations over the post-delta view), [[tg.md/adr/0035-typing-violations-and-rule-ids]] (closed rule-id lists), [[tg.md/adr/0039-external-refinements-fail-closed]] (deferral), and the new ADRs 0060–0064.

**Departures from earlier ADRs**, each with its amending ADR in this change:

| ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0037-value-refinement-link-types]] | id 34 becomes `external`; a refined type whose chain ends at a non-Primitive atom type may carry External predicates | [[tg.md/adr/0064-external-predicates-are-prelude-links]] |

No accepted ADR is contradicted. The predesign's `[check] elpi_commit_budget_steps` setting is not adopted: the budget is part of each External predicate, so configuration never changes an outcome ([[tg.md/adr/0060-commit-mode-fails-closed]]).

**Lean theorems this change states.** All are to be proved in this change; `drain_quiescent` and `ledger_commit_keeps_frames` may land as tracked `sorry`s (see tasks):

| Theorem | Law |
|---|---|
| `metaShape_check_iff`, `prelude_wf` (re-proved) | the kernel checks the `external` row, and the grown prelude is well-formed |
| `externalShape_check_iff` | the Bool check of an External predicate's mode agrees with the Prop |
| `elpiViolations_perm` | the ElpiChecker's result depends only on the set of obligations |
| `elpiViolations_sorted_nodup` | the result is the normalised violation set |
| `elpiViolations_nil_iff` | the ElpiChecker accepts exactly when every commit-mode obligation holds; offline obligations never count |
| `txCheck_first_nonempty`, `txCheck_nil_iff` | the composition returns the first non-empty part, and accepts exactly when all parts accept |
| `txCheck_sound` | an accepted commit conforms, in M1's semantics, with every commit-mode External predicate interpreted by the judge (from M1's `fastcheck_sound`) |
| `judge_frame_congr` | equal judging views give equal outcomes |
| `current_check_iff` | the Bool currency check agrees with the Prop |
| `ledger_commit_keeps_frames` | a Ledger commit changes no judging view |
| `drain_quiescent` | after `drain`, every live offline obligation has exactly one current Verdict and no Verdict is orphaned |
| `decode_encode_cert`, `encode_decode_cert` | the Certificate encoding round-trips and is canonical |
| `factsIn_iff` | the fact check agrees with `FactsIn` |

## Capabilities

### New Capabilities

- `certified-checking`: the External predicate and its obligations, the judging view, the ElpiChecker at commit with per-obligation fuel and fail-closed budgets, the checker composition in `metastrudel-tx`, the offline checker, the `chk:` vocabulary, Verdicts, currency and the Ledger, LF checking predicates, Certificates and their kernel check, replayability, and the Lean reference for all of it.

### Modified Capabilities

(none: the kernel requirements "Prelude" and "Meta link shapes" cite `tg.md/kernel-invariants.md` for their tables, so the new `external` row lands there without changing requirement text; the store's commit order is used, not changed)

## Impact

- **New code:** the Lean modules and Rust crates listed above. `metastrudel-reason-elpi` and `metastrudel-tx` depend only on `metastrudel-core` (and `metastrudel-lean-sys` for lean-elpi), per the crate dependency rule.
- **New dependencies:** none in Rust. Lean: none beyond lean-elpi; the deployed engine ships the compiled `Init` and `Metastrudel.Cert.Base` objects that Certificate checking imports.
- **Docs and graph sections touched** (from `tg search`):
  - `[[constraints#Constraints#lean-elpi trust boundary]]` gains what a Certificate adds and where its claim stops.
  - `[[concept-model#Concept model#Declared and derived types]]` (derived types via refinements), `tg.md/kernel-invariants.md` (`prelude-table` and `meta-shape` rows for `external`), `tg.md/typing-rules.md` (the eight new typing rule ids), `tg.md/decisions.md` (design D2, D5, D7, D9), `tg.md/adr/adr.md` (index entries for 0060–0064).
  - `CONTEXT.md` gains the terms below.
- **Constraints binding the area:** `[[constraints#Constraints#lean-elpi platform]]` (`Elpi.Host` only, fuel slices, LF layer), `[[constraints#Constraints#lean-elpi trust boundary]]` (what counts as proved), the empty `Axioms.lean` ([[tg.md/adr/0020-identifier-space]]), the proof-first policy ([[tg.md/adr/0027-proof-first-and-source-precedence]]), and the Bytes bound of 1,048,576 bytes (`[[kernel-invariants#^malformed]]`).
- **Requirements added:** every requirement of `[[openspec:certified-checking]]`, for example [[openspec:certified-checking#External obligations]], [[openspec:certified-checking#Budget exhaustion rejects the commit]], [[openspec:certified-checking#Verdict currency]] and [[openspec:certified-checking#Certificates are checked by the Lean kernel]].

**Interfaces assumed from other milestones** (each checked in task 0.2; a mismatch is fixed in this change's design before any code):

- **M1 `typing`**: the FastChecker (`checker("fast")`) defers External predicates per [[tg.md/adr/0039-external-refinements-fail-closed]] and returns, beside its violations, the deferred obligations as a set of (checking predicate, mode, Context, carrier, subject, refined type), computed over its affected Contexts. The Lean semantics `Conforms` takes the External judgment as a parameter, and `fastcheck_sound` holds with External predicates counted as holding. Typing rule ids are one closed list in `tg.md/typing-rules.md`. M1's typing rule `refinement` is relaxed by [[tg.md/adr/0064-external-predicates-are-prelude-links]].
- **M2 `add-query-codec`**: stored queries and rule-defined predicates are `q:` Elements with fixed vocabulary ids below 40960; `Codec.lean` round-trips lean-elpi LF declarations (`kind`, `type`, Π) as stored-query Elements, or M2 adds them; shipped vocabularies are installed at store creation and protected like the prelude.
- **M3**: the transaction-time index, so currency is computed from Versions that began or ended after a Verdict's time.
- **M4 `reasoning`**: `Reasoner::solve(rules, goal, scope, view, budget)` over any `ReadView + Sync`, including `PostDeltaView` and a `FrameView`; `RuleBase` collection per [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]; `Budget { steps, slice, deadline, max_answers, cancel }`; `Solutions` with status `complete` or `interrupted(budget | deadline | cancelled | answer-limit)`; slice-size independence (`runSliceIO`). This change needs two additions, proposed to M4 in task 0.2: the steps a solve used, and an LF solve on `Elpi/Solve.lean` that returns the proof term and its leaves.

## Glossary additions

Terms for `CONTEXT.md` (task 0.3):

- **External predicate**: a refinement predicate that the FastChecker cannot decide, stored as an `external` Link from a refined type to a checking predicate, with a mode: commit with a fuel budget, or offline. _Avoid_: external rule, custom constraint, validator.
- **Checking predicate**: the rule-defined predicate an External predicate names, called with a Context and a subject. _Avoid_: rule (a Rule is a `domain`, `range` or `card` Link), check function.
- **External obligation**: one need, found by the FastChecker, for a subject to have a refined type with an External predicate, in one Context. _Avoid_: task, job, deferred check.
- **Judging view**: what a checking predicate may read for one obligation: the Meta and Schema Layers, the Context's Members, the Links on the Context, and the homes of the predicates it reaches. _Avoid_: sandbox, frame (in prose).
- **Verdict**: the recorded outcome of judging one External obligation offline, kept as Data in the Ledger. It is **current** while its judging view is unchanged, and **stale** after. _Avoid_: result row, check status.
- **Ledger**: the shipped Context `chk:Ledger` that holds Verdicts, written only by the offline checker. _Avoid_: audit log, verdict table.
- **Pending**: an offline External obligation that is live and has no current Verdict. _Avoid_: queued, dirty.
- **Certificate** (refined): add "It states that the checking predicate's judgment is derivable from the facts it lists, and those facts are checked against the judging view."
