# Design

## Context

M0 gave `kernel::commit` one Checker slot over a read-only post-delta view ([[tg.md/adr/0033-violation-model-and-post-delta-view]]). M1 fills it with the FastChecker and defers every External predicate as an obligation ([[tg.md/adr/0039-external-refinements-fail-closed]]). M4 runs lean-elpi in-process behind `Reasoner::solve`, with budgets in fuel steps and slice-size independence. This change adds what judges the deferred obligations, at commit and offline, and what turns an LF checking predicate's answer into a kernel-checked Certificate.

Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]. Vocabulary is `CONTEXT.md`, plus the terms in proposal "Glossary additions". Motivation: proposal (Why). Requirements: `specs/certified-checking`.

## Goals / Non-Goals

**Goals:**

- Every commit-mode outcome is a function of the data, the checking predicate and its budget, so it is replayable and tested differentially against `metastrudel-ref`.
- Offline results are durable, queryable, historical, and say whether they still describe the data, with no storage path beside the graph.
- A Certificate's claim is precise: what Lean Prop the kernel checked, which facts it rests on, and which trust remains.
- No axiom, no `native_decide` in proofs, and the `sorry` count does not grow beyond the two tracked statements.

**Non-Goals:**

- Certificates in commit mode: building and kernel-checking a proof term is unbounded work, so commit mode trusts lean-elpi's answer (trust boundary, below).
- A verified LF export: the statement's meaning stops at lean-elpi's export ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]).
- Exposing Verdict currency inside the Metastrudel DSL. Verdicts are Data; currency is a `metastrudel-tx` API.
- Change notifications for Verdicts. Clients poll the Ledger.

## Constraints

External rules this design must respect, each a `Constraint` section with `constrains` edges (task 10.2):

- **lean-elpi platform** (`[[constraints#Constraints#lean-elpi platform]]`): only `Elpi.Host`, fuel slices for budgets, the LF layer for certified typing rules; Lean 4.35.0 and no Mathlib. Binds D2, D4, D8.
- **lean-elpi trust boundary** (`[[constraints#Constraints#lean-elpi trust boundary]]`): the solver and the export are not verified, so commit-mode answers are trusted and a Certificate's claim stops at the export. Binds D8 and [[openspec:certified-checking#Certificate statement]].
- **Empty `Axioms.lean`** ([[tg.md/adr/0020-identifier-space]]): Certificates may not add an axiom. Binds [[openspec:certified-checking#Certificates add no axioms]].
- **Decidable write time** (`openspec/config.yaml`): anything stronger than the FastChecker is opt-in, with a budget at commit or offline. Binds D1, D4.
- **Crate dependency rule** (`docs/predesign.md` §4): reasoning crates depend only on `metastrudel-core`. Binds D2: `Obligation` and `FrameView` live in the core.
- **Bytes bound** (`[[kernel-invariants#^malformed]]`, 1,048,576 bytes). Binds [[openspec:certified-checking#Certificate content]].
- **One writer** ([[tg.md/adr/0026-store-isolation]]). Binds D7: judging never holds the write transaction.

## Decisions

### D1. External predicates are prelude Links with a mode ([[tg.md/adr/0064-external-predicates-are-prelude-links]])

`R ─external→ p`, prelude id 34, with one `(R external p) ─chk:mode→ Str "commit N" | "offline"`. The kernel checks the `external` row of `meta-shape`; `metastrudel-tx` checks the mode, because `chk:` is a shipped vocabulary the kernel does not interpret.

Lean (`Check/External.lean`):

```lean
inductive Mode | commit (fuel : Nat) | offline  deriving DecidableEq, Repr, BEq, Hashable
def maxCommitFuel : Nat := 10000000
def parseMode : String → Option Mode            -- "offline" | "commit N", 1 ≤ N ≤ maxCommitFuel
def ExternalShape (c : Cand) : Prop :=          -- every live `external` Link touched by the delta
  ∀ l ∈ externalsTouched c, ∃ m, modeLinks c l = [m] ∧ (parseMode m).isSome
def externalShape.check (c : Cand) : Bool
theorem externalShape_check_iff : externalShape.check c = true ↔ ExternalShape c
```

"Touched" means the `external` Link or one of its `chk:mode` Links is in the delta. Rust mirrors `externalShape.check` in `metastrudel-tx::guard`.

- *Alternatives:* a second prelude Link type for the mode; the mode inside a Str object. Rejected in the ADR.

### D2. Obligations and the ElpiChecker

The FastChecker hands over a set of obligations (M1, [[tg.md/adr/0039-external-refinements-fail-closed]]). The ElpiChecker judges the commit-mode ones; offline ones pass through.

Lean (`Check/External.lean`), with the judge as a parameter, so the law does not depend on lean-elpi:

```lean
structure Obligation where
  pred : Id; mode : Mode; ctx : Id; carrier : Id; subject : Term; refined : Id
  deriving DecidableEq, Repr, BEq, Hashable
inductive Outcome | holds | fails | budget | error  deriving DecidableEq, Repr
abbrev Judge := Frame → Obligation → Outcome       -- a function of the judging view only (D3)

def elpiViolations (J : Judge) (g : Graph) (os : List Obligation) : List Violation :=
  normalise <| os.filterMap fun o => match o.mode with
    | .offline   => none
    | .commit _  => match J (frame g o) o with
      | .holds  => none
      | .fails  => some (obViolation "external-fails" o)
      | .budget => some (obViolation "external-budget" o)
      | .error  => some (obViolation "external-error" o)

theorem elpiViolations_perm : os.Perm os' → elpiViolations J g os = elpiViolations J g os'
theorem elpiViolations_sorted_nodup : (elpiViolations J g os).Sorted (· < ·)
theorem elpiViolations_nil_iff :
  elpiViolations J g os = [] ↔ ∀ o ∈ os, o.mode ≠ .offline → J (frame g o) o = .holds
```

`obViolation r o := ⟨.checker "elpi", r, o.carrier :: sort [o.refined, o.pred], some o.ctx⟩`. `external-predicate` (the checking predicate does not load) comes from the same module, over the `external` Links the delta touches and the predicates whose home it changes.

The reference judge `refJudge : Judge` runs lean-elpi in Lean (`Elpi/Solve.lean` from M4) over `frame g o`. It is executable code, not part of the spec: the spec theorems hold for every `J`.

Rust: `metastrudel-reason-elpi::ElpiChecker::judge(&self, view: &PostDeltaView, obs: &[Obligation]) -> Vec<Violation>`. Per commit-mode obligation it builds a `FrameView` (D3) over the post-delta view and calls `Reasoner::solve(rule_base(p), Goal::call(p, [M, subject]), Scope::Ctx(M), &frame_view, &Budget { steps: N, slice: 10_000, deadline: None, max_answers: Some(1), cancel: None })`, then maps the result:

| `solve` result | Outcome |
|---|---|
| `Ok`, one answer (status `complete` or `interrupted(answer-limit)`) | `holds` |
| `Ok`, no answer, status `complete` | `fails` |
| `Ok`, no answer, status `interrupted(budget)` | `budget` |
| `Err(ReasonError)` | `error` |

Obligations are judged in parallel on M4's Lean pool; the result is normalised, so order and parallelism cannot show.

- *Alternative:* the ElpiChecker finds obligations itself. Rejected: two notions of "deferred" would split the oracle, which ADR 0039 names as a risk.

### D3. The judging view ([[tg.md/adr/0062-external-rules-read-a-judging-view]])

Lean (`Check/Frame.lean`):

```lean
def frame (g : Graph) (o : Obligation) : List Element :=   -- sorted by (id, tx start)
  (g.filter fun e => layerOf g e ∈ [.meta, .schema]
                   ∨ memberB g o.ctx e.id
                   ∨ linkOnB g o.ctx e
                   ∨ (ruleHomes g o.pred).any (memberB g · e.id)).mergeSort
def judgeOn (J : Judge) (g : Graph) (o : Obligation) : Outcome := J (frame g o) o
theorem judge_frame_congr : frame g o = frame g' o → judgeOn J g o = judgeOn J g' o
```

`linkOnB g M e` holds when e is a Link whose subject is M or, transitively, such a Link. `ruleHomes g p` is the set of homes of the predicates reachable from p (M4's rule-base collection). `judge_frame_congr` is immediate from the definition; its value is that `Judge` takes a `Frame`, so no judge can read more.

Rust: `metastrudel-core::check::FrameView<'a> { inner: &'a dyn ReadView, ctx: Id, homes: Vec<Id> }` implements `ReadView`. `get` and `scan` filter the inner results by the same three tests; a scan with scope All becomes a union of scoped scans plus the Schema and Meta Layers. The ElpiChecker never hands the reasoner anything but a `FrameView`, so host predicates (which read only the view, per M4) cannot see past it.

### D4. Budgets fail closed ([[tg.md/adr/0060-commit-mode-fails-closed]])

Each obligation gets `N` steps from its mode. `budget` and `error` reject. Nothing in configuration reaches a commit-mode outcome: the slice size is fixed at 10,000 and proved irrelevant by M4's slice-size independence, and `deadline` is always `None`. The predesign's `[check] elpi_commit_budget_steps` is dropped; the DSL may offer a default N when a user writes `commit` without one, but the stored form always has N.

### D5. Checker composition in metastrudel-tx

Lean (`Check/External.lean`):

```lean
def txCheck (guard fast : List Violation) (elpi : Unit → List Violation) : List Violation :=
  if !guard.isEmpty then guard else if !fast.isEmpty then fast else elpi ()
theorem txCheck_first_nonempty : guard ≠ [] → txCheck guard fast elpi = guard   -- and the fast case
theorem txCheck_nil_iff : txCheck guard fast elpi = [] ↔ guard = [] ∧ fast = [] ∧ elpi () = []
theorem txCheck_sound (hg : WF g) (hc : commit g d t = .ok (g', _))
    (h : txCheck (guardViolations c) (fastViolations c) (fun _ => elpiViolations J g' (obligations c)) = []) :
    ∀ M ∈ affected c, ConformsWith (extOf J g') g' M      -- M1's semantics, External judged by J
```

`extOf J g' o := o.mode = .offline ∨ judgeOn J g' o = .holds`, so offline predicates count as holding at commit, as ADR 0039 fixes. `txCheck_sound` is proved from M1's `fastcheck_sound` (External counted as holding) and `elpiViolations_nil_iff`, by monotonicity of `ConformsWith` in the External judgment, which M1's positive use of refined types gives.

Without the lean-elpi reasoner, `elpi` is `unavailable`: one `external-unavailable` violation, source `checker("tx")`, per commit-mode obligation, with the same element order as D2.

Rust: `metastrudel-tx::TxChecker { writer: Writer::Client | Writer::Ledger, fast: FastChecker, elpi: Option<ElpiChecker> }` implements `Checker`, with `name() = "tx"`. The guard covers `ledger-write` (client), `ledger-scope` (Ledger writer) and `external-shape` (both). The composition is part of the differential oracle.

- *Alternative:* run all three and return the union. Rejected: checking predicates would run on data that breaks `domain`, `range` or `card`, so each would defend against ill-typed input, and a cheap rejection would wait for expensive ones. The kernel already skips the Checker after a kernel violation; this repeats that rule one level down.
- *Alternative:* the ElpiChecker first. Rejected: it needs the FastChecker's obligations.

### D6. Verdicts in the Ledger ([[tg.md/adr/0061-offline-verdicts-are-data]])

Lean (`Check/Ledger.lean`): the `chk:` table (ids 40960–40974, one `#guard` that they are distinct and inside `[40960, 41024)`), and

```lean
structure Verdict where
  id : Id; ob : Obligation; judgedAt : Timestamp; outcome : VOutcome
  steps limit : Nat; engine : String; cert : Option ByteArray; note : Option String
def verdictOps (g : Graph) (v : Verdict) : List Op        -- the Atom and its Links, valid intervals per spec
def Current (g : Graph) (v : Verdict) : Prop := frame (asOfTx g v.judgedAt) v.ob = frame g v.ob
def current.check : Graph → Verdict → Bool
theorem current_check_iff : current.check g v = true ↔ Current g v
def pending (g : Graph) : List Obligation                -- live offline obligations with no current Verdict
def LedgerDelta (g : Graph) (d : Delta) : Prop           -- asserts homed in chk:Ledger, retracts of Ledger-homed elements
theorem ledger_commit_keeps_frames (hd : LedgerDelta g d) (hc : commit g d t = .ok (g', _)) :
    ∀ o, frame g' o = frame g o
def drain (J : Judge) (g : Graph) (t : Timestamp) : Delta
theorem drain_quiescent (hwf : WF g) (hc : commit g (drain J g t) t = .ok (g', _)) :
    pending g' = [] ∧ (∀ v ∈ liveVerdicts g', v.ob ∈ liveObligations g') ∧
    ∀ o ∈ liveObligations g', o.mode = .offline → ∃! v ∈ liveVerdicts g', v.ob = o
```

`ledger_commit_keeps_frames` holds because Ledger-homed Elements are Data-layer (their declared types are Schema), are Members only of chk:Ledger, are not Links on any Context (their subjects are Verdicts), and no reachable predicate is homed in chk:Ledger. A `#guard` pins that no `chk:` link type descends from Membership; the kernel's `prelude` rule keeps it so, since no client Link may have a reserved id as subject.

Valid intervals: the Verdict and its Value-object Links are valid from the minimum Timestamp, open; a Link to an Element copies that Element's live valid interval, so `containment` holds for every Element, including one valid only in the past.

Rust: `metastrudel-tx::ledger` encodes and decodes Verdicts, mirroring `verdictOps`; currency is computed with M3's transaction-time index (has any Version in the obligation's judging view begun or ended after `judgedAt`?) and must equal `current.check`, which the differential test enforces.

- *Alternative:* store-level verdict log; memory-only results; quarantine on failure. Rejected in the ADR.

### D7. The offline checker at run time

`OfflineChecker` runs on its own thread with one loop: recompute `pending` as of the last commit (on open, and after each commit notification); judge each pending obligation on a `FrameView` over a view as of that commit, with `Budget { steps: offline_limit, deadline: None, max_answers: Some(1), cancel: Some(token) }`; batch results; then open a write transaction with `Writer::Ledger`, drop results whose Elements are no longer live, retract each previous Verdict of the same obligation and every orphaned Verdict, assert the new Verdicts, and commit. A Ledger commit that the kernel rejects (a race with a retract) is rebuilt from the new last commit. Judging runs outside the write transaction, so client writers wait at most for one Ledger commit.

`offline_limit` defaults to 1,000,000,000 steps and is recorded in each Verdict (`chk:stepLimit`), so a replay can use the same value. Cancellation (shutdown, or a newer commit that makes the obligation stale) drops the result; the obligation stays pending. There is no durable queue: `pending` is a function of the graph.

- *Alternative:* a durable queue written in the client's commit. Rejected: the Checker cannot write, and a second write path inside `kernel::commit` would change the kernel-owned commit order.

### D8. LF checking predicates and Certificates ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]])

An LF checking predicate is declared in an LF signature whose EDB judgments come from the shipped LF prelude in `Elpi/LF.lean` (`el`, `link`, `member` and the Value comparisons, mirroring M4's host predicates). The LF fragment excludes `not`, cut and CHR, so a derivation stays valid in any larger fact set. Offline, the checker runs an LF solve (M4's `Elpi/Solve.lean` session with LF units) and receives the proof term and its leaves.

Lean (`Cert/Base.lean`, total, imported by every Certificate environment):

```lean
inductive Fact | el (id home ty : Id) | link (id home ty subj : Id) (obj : Term)
               | member (ctx el : Id) | cmp (op : CmpOp) (a b : Value)
  deriving DecidableEq, Repr
structure Certificate where
  ob : Obligation; judgedAt : Timestamp; facts : List Fact
  decls : ByteArray     -- lean-elpi's export of the predicate's LF signature, as Lean declarations
  proof : ByteArray     -- the exported proof term
def encodeCert : Certificate → ByteArray;  def decodeCert : ByteArray → Option Certificate
theorem decode_encode_cert : decodeCert (encodeCert c) = some c
theorem encode_decode_cert : decodeCert b = some c → encodeCert c = b
def FactsIn (g : Graph) (c : Certificate) : Prop := ∀ f ∈ c.facts, Holds (frame (asOfTx g c.judgedAt) c.ob) f
def factsIn (g : Graph) (c : Certificate) : Bool
theorem factsIn_iff : factsIn g c = true ↔ FactsIn g c
```

The statement is generated per Certificate: the exported declarations take the EDB judgments as an inductive `Edb : Fact → Prop` whose constructors are exactly `c.facts`, and the statement is `Holds_p Edb M s` for the exported judgment `Holds_p` of p. `Cert/Check.lean` (an executable shell, `IO` allowed) checks in this order and stops at the first failure, which names the step:

1. **re-export**: decode the stored checking predicate with `Codec.lean`, export it with lean-elpi, and compare with `c.decls` byte for byte;
2. **declarations**: `addDecl` each in a fresh environment importing only `Init` and `Metastrudel.Cert.Base`;
3. **proof**: `addDecl` the theorem `cert : statement := proof`;
4. **axioms**: collect the axioms `cert` depends on and require a subset of `propext`, `Quot.sound`, `Classical.choice`;
5. **facts**: `factsIn g c`.

`metastrudel-ref cert-check <file> --graph <vector>` runs the same function, so a third party can re-check a stored Certificate without lean-elpi's solver. Rust only stores bytes and calls `metastrudel_cert_build` / `metastrudel_cert_check` through `metastrudel-lean-sys`.

**Trust.** Commit mode and plain offline Verdicts trust lean-elpi's solver. A `certified` Verdict trusts the Lean kernel, lean-elpi's LF export (it defines what `Holds_p` means) and the compiled `factsIn` (whose source is proved). It no longer trusts the solver. No axiom is added.

- *Alternative:* put the graph into the statement; a deep LF embedding in Metastrudel's Lean; no Certificates. Rejected or deferred in the ADR.

### D9. Determinism and the reference bridge

`metastrudel-ref serve` gains request kinds: `obligations` (from M1), `judge` (`refJudge` per obligation, with steps used), `commit-tx` (a commit through `txCheck`), `drain` (the Ledger delta) and `cert` (build and check). Vectors land in `testvectors/v1/certified-checking/<requirement>/<scenario>.json`, plus `chk-vocabulary.json` and a Certificate corpus with tampered variants.

Rust and Lean call the same lean-elpi engine, so the differential tests exercise everything around it: obligation sets, the `FrameView` (Rust host-predicate callbacks against Lean's in-memory frame), outcome mapping, violation sets, composition, Verdict encoding, currency and `drain`. Generators extend M0's with signatures that carry External predicates over a small library of checking predicates (always true, always false, a loop, a depth-bounded search with a known step count, a predicate calling an undefined one, an LF predicate). Each case runs with slice sizes 1, 64 and N, and with 1 and 4 Lean workers.

- *Alternative:* test the ElpiChecker only against hand-written expectations. Rejected: the outcome mapping and frame clipping are exactly where Rust and Lean could drift.

### D10. Verification mapping

| Theorem | Verifies |
|---|---|
| `metaShape_check_iff` (re-proved) | External predicate |
| `externalShape_check_iff` | External predicate mode |
| `elpiViolations_perm` | External obligations, Fuel is counted per obligation |
| `elpiViolations_sorted_nodup` | Checking violation granularity |
| `elpiViolations_nil_iff` | Commit-mode judgment, Offline obligations do not block commit |
| `txCheck_first_nonempty`, `txCheck_nil_iff` | Checker composition, Missing ElpiChecker fails closed |
| `txCheck_sound` | Composition stays in the Checker step |
| `judge_frame_congr` | Judging view, Verdict currency |
| `current_check_iff` | Verdict currency |
| `ledger_commit_keeps_frames` | Ledger commits keep Verdicts current |
| `drain_quiescent` | Offline checker drains to quiescence |
| `decode_encode_cert`, `encode_decode_cert` | Certificate content |
| `factsIn_iff` | Certificate statement |

Below proof level, with reasons: Certificates are checked by the Lean kernel, Certified outcome and Certificates add no axioms are about Lean's kernel API and the FFI boundary (integration). Checking predicates read only the judging view is about the view handed across the FFI to the reasoner (integration). Pending obligations are recomputed, Offline failure never undoes a commit and Verdict queries are about process restarts and the Rust API (integration). Certificate size bound is a unit test of one branch. Judgments are replayable and Lean reference for certified checking are differential by nature. Every other requirement is also differential, as its spec says.

## Risks / Trade-offs

- **[lean-elpi's LF export does not support an EDB parameter, or lacks a step count or proof leaves in `Elpi.Host`]** → Propose the addition to lean-elpi, as M4 did for `runSliceIO` ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]); gate the Certificate tasks (4.3, 4.4, 7.4 and 8.3) on the release. Commit mode and offline Verdicts do not depend on it.
- **[Fuel counts change with a lean-elpi upgrade]** → An accepted history may fail on replay. Verdicts record the engine; a lean-elpi bump is its own task, re-running the full differential suite and the replay test.
- **[Any Schema change makes every Verdict stale]** → A schema-heavy workload re-judges everything. Accepted, as the FastChecker's rule tables have the same invalidation unit; a finer judging view would need its own ADR.
- **[Verdicts cost about twelve Elements each, and Ledger commits take the writer]** → Ledger commits batch results; their size is bounded by a setting (default 1,000 Verdicts per commit).
- **[`drain_quiescent` and `ledger_commit_keeps_frames` take longer than planned]** → They may land as tracked `sorry`s, as M0's fixpoint lemmas did, with the baseline raised in task 3.4 and the differential `drain` test covering them meanwhile.
- **[The `chk:` id block collides with M2's `q:` ids]** → Task 0.2 checks M2's table; on a collision, `chk:` moves and the golden ids are regenerated before any store exists.
- **[A Certificate environment needs compiled Lean objects at run time]** → The engine package ships `Init` and `Metastrudel.Cert.Base` objects; a missing file is an `error` Verdict with a note, not a crash.

## Migration Plan

Additive. Stores created before this change gain the `external` prelude Element and the `chk:` vocabulary when they open with this version, through the same mechanism M2 uses for `q:`. No existing Element changes. Rollback means reverting the change; Verdicts written meanwhile are ordinary Data and stay readable.

## Open Questions

- Whether a host predicate should expose Verdict currency to the DSL (`chk.current V`), so that queries can filter on it. Deferred: it needs two times in one solve.
- The default offline step limit (1,000,000,000) and the Ledger batch size (1,000) are first guesses, to be revisited with a benchmark in task 7.3.
- ADRs 0060–0064 are `proposed` until task 0.1.
