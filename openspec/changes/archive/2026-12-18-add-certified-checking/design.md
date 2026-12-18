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

`R ─external→ p`, prelude id 34, with one `(R external p) ─chk:mode→ Str "commit N" | "offline N"`. The kernel checks the `external` row of `meta-shape`; `metastrudel-tx` checks the mode, because `chk:` is a shipped vocabulary the kernel does not interpret.

The mode grammar, exactly (no other spelling parses):

```text
mode    := kind " " N            -- one ASCII space, no leading or trailing whitespace
kind    := "commit" | "offline"  -- case-sensitive
N       := [1-9][0-9]*           -- decimal, no sign, no leading zero
bounds  := commit: 1 ≤ N ≤ 10,000,000;  offline: 1 ≤ N ≤ 1,000,000,000
```

The offline budget is part of the mode (CC-07), so raising it changes the obligation, which orphans the old Verdict and makes the new obligation pending. No store setting reaches an offline outcome either.

Lean (`Check/External.lean`). M1 defines `ExtMode := commit (budget : Nat) | offline (budget : Nat)`, so `offline` carries its budget rather than keeping N only in the mode text, because the budget must be part of the obligation's identity:

```lean
-- in M1's Typing.lean (add-typing design D1):
inductive ExtMode | commit (budget : Nat) | offline (budget : Nat)  deriving DecidableEq, Repr, BEq, Hashable
def maxCommitFuel : Nat := 10000000
def maxOfflineFuel : Nat := 1000000000
def parseMode : String → Option ExtMode            -- the grammar above
def modeOf (s : Option String) : ExtMode :=        -- what the FastChecker records in an Obligation
  (s.bind parseMode).getD (.commit 0)           -- unparsable or missing: commit with budget 0
def ExternalShape (c : Cand) : Prop :=          -- every live `external` Link touched by the delta
  ∀ l ∈ externalsTouched c, ∃ m, modeLinks c l = [m] ∧ (parseMode m).isSome
def externalShape.check (c : Cand) : Bool
theorem externalShape_check_iff : externalShape.check c = true ↔ ExternalShape c
```

"Touched" means the `external` Link or one of its `chk:mode` Links is in the delta. Rust mirrors `externalShape.check` in `metastrudel-tx::guard`. `modeOf` covers a store written without `metastrudel-tx` (ADR 0064): its obligations get `commit 0`, which the ElpiChecker reports as `external-budget` without solving; `#guard`s pin `modeOf none`, `modeOf (some "fast")` and `modeOf (some "commit 0")`.

- *Alternatives:* a second prelude Link type for the mode; the mode inside a Str object. Rejected in the ADR.

### D2. Obligations and the ElpiChecker

The FastChecker hands over a set of obligations (M1, [[tg.md/adr/0039-external-refinements-fail-closed]]); the commit adds every live commit-mode obligation whose Frame the delta changes (D5, ADR 0083). The ElpiChecker judges the commit-mode ones; offline ones pass through.

`Obligation` and `ExtJudge := Obligation → Bool` are M1's (`Typing.lean`, TY-09): M1 defines the record and `deferred c : List Obligation`, and this change uses them unchanged. Lean (`Check/External.lean`), with the judge as a parameter, so the law does not depend on lean-elpi:

```lean
-- from M1: structure Obligation where
--   pred : Id; mode : ExtMode; ctx : Id; carrier : Id; subject : Term; refined : Id
inductive Outcome | holds | fails | budget | error  deriving DecidableEq, Repr
abbrev Judge := Frame → Obligation → Outcome       -- a function of the judging view only (D3)
def maxCommitSteps : Nat := 50000000               -- aggregate cap per commit (ADR 0088)

def elpiViolations (J : Judge) (g : Graph) (os : List Obligation) : List Violation :=
  let cs := os.filter (·.mode matches .commit _)
  normalise <| if (cs.map budgetOf).sum > maxCommitSteps then cs.map (obViolation "external-budget")
  else cs.filterMap fun o => match J (frame g o) o with
      | .holds  => none
      | .fails  => some (obViolation "external-fails" o)
      | .budget => some (obViolation "external-budget" o)
      | .error  => some (obViolation "external-error" o)

theorem elpiViolations_perm : os.Perm os' → elpiViolations J g os = elpiViolations J g os'
theorem elpiViolations_sorted_nodup : (elpiViolations J g os).Sorted (· < ·)
theorem elpiViolations_nil_iff :
  elpiViolations J g os = [] ↔ (commitSum os ≤ maxCommitSteps ∧
    ∀ o ∈ os, o.mode matches .commit _ → J (frame g o) o = .holds)
theorem elpiViolations_cap : commitSum os > maxCommitSteps →
  elpiViolations J g os = normalise ((os.filter (·.mode matches .commit _)).map (obViolation "external-budget"))
```

`os` is a list only for computation; `elpiViolations_perm` and `normalise` make it a set, and `commitSum` sums over the duplicate-free set. A `Judge` is required to answer `budget` for `.commit 0` without reading the Frame (a `#guard` on `refJudge`).

`obViolation r o := ⟨.checker "elpi", r, o.carrier :: sort [o.refined, o.pred], some o.ctx⟩`. `external-predicate` (the checking predicate does not load) is part of the tx guard (D5), not of this module, so it runs even when the FastChecker reports (CC-10).

The reference judge `refJudge : Judge` runs lean-elpi in Lean (`Elpi/Solve.lean` from M4, with the Lean host functions for `metastrudel.call` and `of` that M4 adds in `Elpi/Builtins.lean`) over `frame g o`. It is executable code, not part of the spec: the spec theorems hold for every `J`.

Rust: `metastrudel-reason-elpi::ElpiChecker::judge(&self, view: &PostDeltaView, obs: &[Obligation]) -> Result<CheckReport, CheckError>`. It first sums the budgets and applies the cap. Per commit-mode obligation it builds a `FrameView` (D3) over the post-delta view and calls the lean-elpi reasoner (M4's `Reasoner` implementation for lean-elpi, not the `RoutedReasoner`): `solve(rule_base(p), Goal::call(p, [M, subject]), Scope::Ctx(M), &frame_view, &BudgetMeter::new(Budget { steps: N, deadline: None, max_answers: Some(1), max_versions: u64::MAX }), &CancelToken::never())`. Steps are counted per [[tg.md/adr/0074-budgets-across-engines]]: the last slice runs `min(slice, N − used)`, so the slice size changes neither answers nor outcome, and nested `metastrudel.call` and `of` work draws from N (an inner exhaustion ends the solve `exhausted`). The result is mapped by this table, which is total over M4's `Solutions` (outcomes `complete`, `truncated`, `exhausted`, `cancelled`, and `failed(StoreError)` per [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]) and M4's reasoning errors:

| `solve` result | Outcome |
|---|---|
| `Ok`, at least one answer, any outcome | `holds` (lean-elpi answers are sound, and an answer returned before a fault is an Answer) |
| `Ok`, no answer, `complete` | `fails` |
| `Ok`, no answer, `exhausted` | `budget` (there is no deadline, so only the step limit) |
| `Ok`, no answer, `truncated` | infrastructure fault (cannot happen with answer limit 1; reported as `CheckError::Internal`) |
| `Ok`, no answer, `cancelled` | infrastructure fault (commit mode passes no token; offline, only shutdown cancels) |
| `Ok`, no answer, `failed(e)` | infrastructure fault `CheckError::Store(e)` |
| `Err` `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound`, `engine` | `error` |
| `Err` `host`, `runtime` | infrastructure fault (a store fault is the outcome `failed`, above) |
| compiled Lean object missing, or no worker | infrastructure fault |

Infrastructure faults follow [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]: in commit mode the composed Checker returns `Err(CheckError)` and `kernel::commit` fails with it, writing nothing and reporting no violation set (the same path as a `StoreError` from the Checker's reads under [[tg.md/adr/0058-store-reads-are-fallible]]); offline, no Verdict is written and the obligation stays pending. Only deterministic errors become `error`, so every violation and Verdict is replayable.

`CheckReport` carries the violations and, for every commit-mode obligation judged, its outcome and steps used (`Solutions::steps_used`, [[openspec:reasoning#Steps used are reported]]), which `CommitResult` exposes (CC-11). Obligations are judged in parallel on the Lean pool, on the worker reserved for commit-path checks ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]), so an offline solve never holds the worker a commit waits for; the result is normalised, so order and parallelism cannot show.

- *Alternative:* the ElpiChecker finds obligations itself. Rejected: two notions of "deferred" would split the oracle, which ADR 0039 names as a risk.

### D3. The judging view ([[tg.md/adr/0062-external-rules-read-a-judging-view]])

Lean (`Check/Frame.lean`):

```lean
/-- A Frame: the live Elements of one judging view, sorted by id, duplicate-free. -/
abbrev Frame := List Element
def frame (g : Graph) (o : Obligation) : Frame :=   -- over the live set of g at its last commit
  ((live g).filter fun e => layerOf g e ∈ [.meta, .schema]
                   ∨ memberB g o.ctx e.id
                   ∨ linkOnB g o.ctx e
                   ∨ (ruleHomes g o.pred).any (memberB g · e.id)).mergeSort (·.id < ·.id)
def judgeOn (J : Judge) (g : Graph) (o : Obligation) : Outcome := J (frame g o) o
theorem judge_frame_congr : frame g o = frame g' o → judgeOn J g o = judgeOn J g' o

def encodeFrame : Frame → ByteArray          -- canonical: M0's element encoding, concatenated in id order
def frameDigest (f : Frame) : Digest := idHash (encodeFrame f)   -- the identity hash
theorem encodeFrame_injective : encodeFrame f = encodeFrame f' → f = f'
```

`linkOnB g M e` holds when e is a Link whose subject is M or, transitively, such a Link. `ruleHomes g p` is the set of homes of the predicates reachable from p (M4's rule-base collection, through the codec's `clausesOf`). A Frame holds Elements with their valid intervals, not transaction intervals, so it is the same whether it is read from a live store or from a view as of an earlier time, and compaction cannot change it. `judge_frame_congr` is true by definition: it says only that a `Judge` takes a `Frame`, so no judge can read more. It does not show that the Rust `FrameView` lists the Frame; that is the obligation `FrameView ≡ frame`, verified differentially (task 8.1): on every generated graph and obligation, the Elements `FrameView` returns from a full scan in every scope, and its digest, equal Lean's `frame` and `frameDigest`.

Rust: `metastrudel-core::check::FrameView<'a> { inner: &'a dyn ReadView, ctx: Id, homes: Vec<Id> }` implements `ReadView`. `get` and `scan` filter the inner results by the same tests; a scan with scope All becomes a union of scoped scans plus the Schema and Meta Layers. `FrameView::digest()` streams the Frame in id order through the identity hash. The ElpiChecker never hands the reasoner anything but a `FrameView`, so host predicates (which read only the view, per M4) cannot see past it.

### D4. Budgets fail closed ([[tg.md/adr/0060-commit-mode-fails-closed]])

Each obligation gets `N` steps from its mode, counted exactly ([[tg.md/adr/0074-budgets-across-engines]]). `budget` and `error` reject. Nothing in configuration reaches a commit-mode outcome: the slice size is irrelevant because the last slice is clamped to `N − used`, and `deadline` is always `None`. The predesign's `[check] elpi_commit_budget_steps` is dropped, and M4 no longer offers it; the DSL may offer a default N when a user writes `commit` or `offline` without one, but the stored form always has N.

A commit's work is bounded twice: by N ≤ 10,000,000 per obligation, and by the aggregate cap Σ N ≤ 50,000,000 over its commit-mode obligations ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]). Above the cap every commit-mode obligation is reported `external-budget` without judging any, which does not depend on order. The ElpiChecker runs on the Lean worker reserved for commit-path checks, so offline solves cannot delay a commit's checks; the wait for that worker is bounded by the commit-path work of the commits ahead of it, since there is one writer.

### D5. Checker composition in metastrudel-tx

Lean (`Check/External.lean`):

**Assumed from M1** (TY-09, CC-01; checked in task 0.2): `Typed`, `Conforms` and `Judged` take `ext : ExtJudge` with `ExtJudge := Obligation → Bool`, and `Typed ext V M k X T` takes the carrier k; `holdsAll` and `holdsNone`; `typed_ext_mono` and `typed_carrier_irrel`; `deferred c : List Obligation`, with `deferred_sound`, lists, for each affected closed Context, one Obligation per use of an External predicate in typing it; `fastcheck_sound` and `fastcheck_exact` are stated for `Judged holdsAll`. **Added by this change** to M1's judgment (`Typing.lean`, task 1.5): the Element case of a refined atom type, and M1's `declared` case no longer gives a refined atom type itself, only its bases:

```lean
  | refinedEl : PS.find S x = some e → refinedAtom S e.type →
      (∀ o ∈ elementObligations S M x e.type, ext o = true) → Typed ext S M k (.ref x) e.type
  -- the obligations' carrier is x itself, whatever k is (so `typed_carrier_irrel` keeps holding)
  -- elementObligations S M x R: one ⟨p, mode, M, x, .ref x, R⟩ per live `external` Link R → p
```

Lean (`Check/External.lean`):

```lean
def txGuard (loads : Option (Id → Bool)) (w : Writer) (c : Cand) : List Violation
  -- ledgerWrite c (client) ++ ledgerScope c (Ledger writer) ++ externalShape c ++
  -- externalPredicate loads c: `external-predicate` per touched `external` Link whose predicate
  -- does not load, or `external-unavailable` per such Link when loads = none (no reasoner)
def txCheck (guard fast : List Violation) (elpi : Unit → List Violation) : List Violation :=
  if !guard.isEmpty then guard else if !fast.isEmpty then fast else elpi ()
def commitObligations (c : Cand) : List Obligation :=   -- ADR 0083
  deferred c ∪ ((liveObligations c.P).filter fun o => o.mode matches .commit _ ∧ frame c.G o ≠ frame c.P o)
def extOf (J : Judge) (g : Graph) : ExtJudge := fun o => match o.mode with
  | .offline _ => true | .commit _ => judgeOn J g o = .holds

theorem txCheck_first_nonempty : guard ≠ [] → txCheck guard fast elpi = guard   -- and the fast case
theorem txCheck_nil_iff : txCheck guard fast elpi = [] ↔ guard = [] ∧ fast = [] ∧ elpi () = []
theorem deferred_cover (hk : Rules.all c = []) (hm : m ∈ affected c) (h : Judged holdsAll c.P m)
    (hd : ∀ o ∈ deferred c, o.ctx = m → ext o = true) : Judged ext c.P m
theorem txCheck_sound (hg : WF g) (hc : commit g d t = .ok (g', _))
    (h : txCheck (txGuard L w c) (fastCheck c) (fun _ => elpiViolations J g' (commitObligations c)) = []) :
    ∀ m ∈ affected c, Judged (extOf J g') g' m
theorem txCheck_complete (hg : txGuard L w c = []) (hf : fastCheck c = [])
    (hcap : commitSum (commitObligations c) ≤ maxCommitSteps)
    (hj : ∀ o ∈ commitObligations c, o.mode matches .commit _ → judgeOn J c.P o = .holds) :
    txCheck (txGuard L w c) (fastCheck c) (fun _ => elpiViolations J c.P (commitObligations c)) = []
theorem txCheck_invariant (hr : ReachableTx J g) :
    ∀ o ∈ liveObligations g, o.mode matches .commit _ → judgeOn J g o = .holds
```

`extOf J g` counts offline predicates as holding at commit, as ADR 0039 fixes. `deferred_cover` is the deferral-coverage lemma: every External judgment that a derivation of `Judged` in an affected Context m uses is an obligation in `deferred c` with Context m, so `Judged holdsAll` plus those obligations holding gives `Judged ext` for any `ext`. It is proved by induction on `Typed`, against the definition of `deferred` and M1's `deferred_sound`; `typed_ext_mono` is not enough on its own, since it runs from the smaller judgment to the larger. `txCheck_sound` follows from `txCheck_nil_iff`, M1's `fastcheck_sound`, `elpiViolations_nil_iff` and `deferred_cover`. `txCheck_invariant` (ADR 0083) is proved by induction over `ReachableTx J g` (graphs reached from the empty store by commits that `txCheck` with judge J accepts): an obligation live after a commit is either new, and then in `deferred c` (lemma `obligations_affected`, from M1's `affected_complete`), or was live before; if its Frame changed it is in `commitObligations c`, and otherwise `judge_frame_congr` keeps its outcome.

The composed Checker is sound but **not complete** with respect to `Judged (extOf J)`: `txCheck_complete` holds only under `hj`, which asks every deferred commit-mode obligation to hold, while `Judged (extOf J)` may hold although one fails (the subject gets the type through another derivation, or the obligation's use did not decide conformance). Rejecting in that case is the fail-closed choice of ADR 0039, so no completeness theorem against the semantics is claimed.

Without the lean-elpi reasoner, `elpi` is `unavailable`: one `external-unavailable` violation, source `checker("tx")`, per commit-mode obligation, with the same element order as D2; the guard's `externalPredicate none` reports the touched `external` Links the same way (CC-10).

The changed-Frame part of `commitObligations` is computed in Rust as follows. If the delta touches the Meta or Schema Layer, every live commit-mode obligation in every closed Context is included, which needs a store-wide deferral scan. If it touches a Member of the home of a checking predicate's rule base, the obligations whose `ruleHomes` contain that home are included. Context-local changes are already in `affected c`. A differential test checks the result against Lean's `commitObligations`.

Rust: `metastrudel-tx::TxChecker { writer: Writer::Client | Writer::Ledger, fast: FastChecker, elpi: Option<ElpiChecker> }` implements `Checker`, with `name() = "tx"`. The guard covers `ledger-write` (client), `ledger-scope` (Ledger writer), `external-shape` (both) and `external-predicate` or `external-unavailable` (both). The composition is part of the differential oracle.

- *Alternative:* run all three and return the union. Rejected: checking predicates would run on data that breaks `domain`, `range` or `card`, so each would defend against ill-typed input, and a cheap rejection would wait for expensive ones. The kernel already skips the Checker after a kernel violation; this repeats that rule one level down.
- *Alternative:* the ElpiChecker first. Rejected: it needs the FastChecker's obligations.

### D6. Verdicts in the Ledger ([[tg.md/adr/0061-offline-verdicts-are-data]])

Lean (`Check/Ledger.lean`): the `chk:` table (ids 40960–40976, one `#guard` that they are distinct and inside `[40960, 41024)`), and

```lean
structure Verdict where
  id : Id; ob : Obligation; judgedAt : Timestamp; frameDigest : Digest; outcome : VOutcome
  steps limit : Nat; engine : String; cert : Option ByteArray; note : Option String
def verdictOps (g : Graph) (v : Verdict) : List Op        -- the Atom and its Links, valid intervals per spec
def Current (g : Graph) (v : Verdict) : Prop := frameDigest (frame g v.ob) = v.frameDigest   -- ADR 0070
def current.check : Graph → Verdict → Bool
theorem current_check_iff : current.check g v = true ↔ Current g v
theorem current_sound (hv : v.frameDigest = frameDigest f₀) (hc : Current g v)
    (hnc : NoCollision f₀ (frame g v.ob)) : frame g v.ob = f₀
theorem current_compact : Current (compact g h) v ↔ Current g v   -- currency reads only the live set
def pending (g : Graph) : List Obligation                -- live offline obligations with no current Verdict
def LedgerIsolated (g : Graph) : Prop                    -- no live Link outside chk:Ledger has a Ledger-homed subject or object
theorem ledger_isolated (hr : ReachableTx J g) : LedgerIsolated g
def LedgerDelta (g : Graph) (d : Delta) : Prop           -- asserts homed in chk:Ledger, retracts of Ledger-homed elements
theorem ledger_commit_keeps_frames (hi : LedgerIsolated g) (hd : LedgerDelta g d)
    (hc : commit g d t = .ok (g', _)) : ∀ o, frame g' o = frame g o
def drain (J : Judge) (g : Graph) (t : Timestamp) : Delta
theorem drain_quiescent (hwf : WF g) (hi : LedgerIsolated g) (hc : commit g (drain J g t) t = .ok (g', _)) :
    pending g' = [] ∧ (∀ v ∈ liveVerdicts g', v.ob ∈ liveObligations g' ∧ VerdictComplete g' v) ∧
    ∀ o ∈ liveObligations g', o.mode matches .offline _ → ∃! v ∈ liveVerdicts g', v.ob = o
```

`NoCollision f f' := idHash (encodeFrame f) = idHash (encodeFrame f') → encodeFrame f = encodeFrame f'`: currency is sound up to collisions of the identity hash, which is in the trust list (ADR 0063) and which ids already rely on. `current_compact` holds because a Frame is built from the live set at the last commit and holds valid intervals only, so compaction to any horizon at or below the last commit leaves it unchanged. That is what makes the example of X-01 (judged at 10, retracted at 20, horizon 30) report stale rather than current. `VerdictComplete g v` is the Link set of "Verdict records" (one Link of each kind), so the invariant is stated after drain (CC-09); between a client cascade and the next drain an incomplete Verdict is orphaned (its `ob` no longer decodes) and the drain retracts it.

`ledger_isolated` holds because `ledger-write` rejects every client Link with a Ledger-homed subject or object (CC-04), and Ledger commits assert only Ledger-homed Elements. `ledger_commit_keeps_frames` then holds because Ledger-homed Elements are Data-layer (their declared types are Schema), are Members only of chk:Ledger, are not Links on any Context (their subjects are Verdicts), no reachable predicate is homed in chk:Ledger, and by `LedgerIsolated` a Ledger retract cascades to no Element outside chk:Ledger. So a Ledger commit can never be rejected by a cascade into a client Context, and the drain loop cannot livelock on one. A `#guard` pins that no `chk:` link type descends from Membership; the kernel's `prelude` rule keeps it so, since no client Link may have a reserved id as subject.

Valid intervals: the Verdict and its Value-object Links are valid from the minimum Timestamp, open; a Link to an Element copies that Element's live valid interval, so `containment` holds for every Element, including one valid only in the past.

Rust: `metastrudel-tx::ledger` encodes and decodes Verdicts, mirroring `verdictOps`; currency compares `FrameView::digest()` over the view at the last commit with the stored chk:frameDigest, and must equal `current.check`, which the differential test enforces with compaction in the generator. It never reads a view before the last commit, so M5's refusal of views below the horizon cannot reach it. A cache of digests per (Context, rule homes), invalidated by the commits that touch them, is allowed, since the differential test pins its result.

- *Alternative:* store-level verdict log; memory-only results; quarantine on failure. Rejected in the ADR.

### D7. The offline checker at run time

`OfflineChecker` runs on its own thread with one loop: recompute `pending` as of the last commit (on open, and after each commit notification); judge each pending obligation of mode `offline N` on a `FrameView` over a view as of that commit, computing its frame digest, with `Budget { steps: N, deadline: None, max_answers: Some(1), max_versions: u64::MAX }` and a `CancelToken`; batch results; then open a write transaction with `Writer::Ledger`, drop results whose obligations are no longer live, retract each previous Verdict of the same obligation and every orphaned Verdict, assert the new Verdicts, and commit. A Ledger commit that the kernel rejects is rebuilt from the new last commit; by `ledger_isolated` no client commit can make a Ledger retract cascade outside chk:Ledger, so a rebuilt commit only drops results whose obligations died. Judging runs outside the write transaction, so client writers wait at most for one Ledger commit. The default batch is 16 Verdicts per Ledger commit: a pass over 42 pending obligations of the vector corpus took 4.3 s at batch 1, 3.1 s at 4, 2.8 s at 16 and 2.7 s at 64, almost all of it judging once frame digests are shared per (Context, predicate), so 16 is within 5% of the best and loses at most one batch to a crash. A batch is judged against one snapshot, then recorded by a commit computed on that snapshot if no commit came between, else on the newest snapshot; after three misses it is computed inside the write transaction.

The step limit is the N of the mode (CC-07) and is recorded as `chk:stepLimit`; there is no `offline_limit` setting. A result whose obligation became stale while it was judged is still recorded, with the digest of the view it was judged in, so it is stale on arrival and the obligation stays pending (CC-11). A Context under steady writes therefore still gets Verdicts that show the last attempt and its outcome. The token is cancelled only at shutdown or when the obligation is no longer live; a cancelled judgment, and one ended by an infrastructure fault (D2), records nothing and leaves the obligation pending. There is no durable queue: `pending` is a function of the graph.

Monitoring (CC-11): the Verdict API reports each Verdict's steps used and limit, and each pending obligation's pending age, which is the last commit's transaction time minus the chk:judgedAt of its latest Verdict, or minus its carrier's transaction start when it has none. `CommitResult` carries the ElpiChecker's `CheckReport`, so steps used by commit-mode obligations that hold are visible, and so is how close they come to N.

- *Alternative:* a durable queue written in the client's commit. Rejected: the Checker cannot write, and a second write path inside `kernel::commit` would change the kernel-owned commit order.

### D8. LF checking predicates and Certificates ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]])

An LF checking predicate is declared in an LF signature whose fact judgments come from the shipped LF prelude in `Elpi/LF.lean` (`el`, `link`, `member` and the Value comparisons, mirroring M4's host predicates). The LF fragment excludes `not`, cut and CHR, so a derivation stays valid in any larger fact set. Offline, the checker runs an LF solve (`solveLF` of M4's `Elpi/Solve.lean`, [[openspec:reasoning#LF solve session]]) and receives the proof term and its leaves.

Lean (`Cert/Base.lean`, total, imported by every Certificate environment):

```lean
inductive Fact | el (id home ty : Id) | link (id home ty subj : Id) (obj : Term)
               | member (ctx el : Id) | cmp (op : CmpOp) (a b : Value)
  deriving DecidableEq, Repr
structure Certificate where
  ob : Obligation; judgedAt : Timestamp; frameDigest : Digest; facts : List Fact
  decls : ByteArray     -- lean-elpi's export of the predicate's LF signature, as Lean declarations;
                        -- independent of the facts: it refers to the fact judgments as the constant `Edb`
  proof : ByteArray     -- the exported proof term
def encodeCert : Certificate → ByteArray;  def decodeCert : ByteArray → Option Certificate
theorem decode_encode_cert : decodeCert (encodeCert c) = some c
theorem encode_decode_cert : decodeCert b = some c → encodeCert c = b
def mkEdb (fs : List Fact) : Lean.Declaration      -- total: `inductive Edb : Fact → Prop` with one constructor per fact
def mkStatement (c : Certificate) : Lean.Expr      -- total: `Holds_p Edb M s` for c.ob, names fixed by the export
theorem mkEdb_ctors : ctorsOf (mkEdb fs) = fs.map factCtor   -- the constructors are exactly the facts
def FactsIn (f : Frame) (c : Certificate) : Prop := ∀ x ∈ c.facts, Holds f x
def factsIn (f : Frame) (c : Certificate) : Bool
theorem factsIn_iff : factsIn f c = true ↔ FactsIn f c
```

`Edb` is not part of `decls` (CC-05): step 1 compares fact-independent bytes, and `mkEdb`, a total function of the listed facts in `Cert/Base.lean`, builds the inductive at check time. `mkEdb` and `mkStatement` are pinned by golden vectors (`testvectors/v1/certified-checking/cert-base/`), and `mkEdb_ctors` states their one semantic property. The statement is `mkStatement c`, `Holds_p Edb M s` for the exported judgment `Holds_p` of p.

**Which Frame.** The checker first fixes the Frame F that the Certificate is about (ADR 0070): the judging view of `c.ob` at the last commit if its digest equals `c.frameDigest` (the Verdict is current); otherwise the judging view as of `c.judgedAt`, if `c.judgedAt` is at or above the store's compaction horizon, and its digest must equal `c.frameDigest`; otherwise the check ends `unverifiable`, never passing or failing. The checking predicate is decoded from F (its clauses are Members of its rule homes, which are in F), so decoding is pinned to the time judged, not to now.

`Cert/Check.lean` (an executable shell, `IO` allowed) checks in this order and stops at the first failure, which names the step:

1. **frame**: fix F as above, or report `unverifiable`;
2. **re-export**: read the checking predicate's LF source from its Atom in F (the object of its `chk:lfSource` Link, id 40976, after the shipped prelude), export it with lean-elpi, and compare with `c.decls` byte for byte;
3. **declarations**: `addDecl` `mkEdb c.facts`, then each of `c.decls`, in a fresh environment importing only `Init` and `Metastrudel.Cert.Base`;
4. **proof**: `addDecl` the theorem `cert : mkStatement c := proof`;
5. **axioms**: collect the axioms `cert` depends on and require a subset of `propext`, `Quot.sound`, `Classical.choice`;
6. **facts**: `factsIn F c`.

`metastrudel-ref cert-check <file> --graph <vector>` runs the same function, so a third party can re-check a stored Certificate without lean-elpi's solver. Rust only stores bytes and calls `metastrudel_cert_build` / `metastrudel_cert_check` through `metastrudel-lean-sys`.

**Trust.** Commit mode and plain offline Verdicts trust lean-elpi's solver. A `certified` Verdict no longer trusts the solver, and trusts exactly this list (ADR 0063, and `constraints#lean-elpi trust boundary`):

- the Lean kernel (`addDecl`), which every proof trusts;
- lean-elpi's LF export, which defines what `Holds_p` means (the re-export of step 2 uses the same export);
- the Lean compiler and runtime that run the compiled code below;
- `mkEdb` and `mkStatement`, compiled; total, pinned by golden vectors and `mkEdb_ctors`, but not otherwise proved to state what the requirement says;
- `factsIn`, compiled; its source is proved (`factsIn_iff`);
- `Codec.lean`'s decoding, compiled; its round trip is proved by M2;
- the `Cert/Check.lean` IO shell that sequences the steps, and Lean's axiom collector (`collectAxioms`), neither verified;
- the identity hash, for collision resistance of frame digests (as for content ids).

No axiom is added.

- *Alternative:* put the graph into the statement; a deep LF embedding in Metastrudel's Lean; no Certificates. Rejected or deferred in the ADR.

### D9. Determinism and the reference bridge

`metastrudel-ref serve` gains request kinds: `obligations` (from M1), `judge` (`refJudge` per obligation, with steps used), `commit-tx` (a commit through `txCheck`), `drain` (the Ledger delta), `history` (a sequence of client commits, drains and listings over one graph, for currency and replacement) and `cert` (build and check). Vectors land in `testvectors/v1/certified-checking/<requirement>/<scenario>.json`, plus `chk-vocabulary.json` and a Certificate corpus with tampered variants.

Rust and Lean call the same lean-elpi engine, so the differential tests exercise everything around it: obligation sets (including `commitObligations` after Schema and clause edits), the `FrameView` (its full scans and digest against Lean's `frame` and `frameDigest`), outcome mapping, violation sets, composition, Verdict encoding, currency (with compaction in the generator) and `drain`. Generators extend M0's with signatures that carry External predicates over a small library of checking predicates (always true, always false, a loop, a depth-bounded search with a known step count, a predicate calling an undefined one, an LF predicate), on Value and on Element subjects, and with client Links aimed at Verdicts. Each case runs with slice sizes 1, 64 and N, with N not a multiple of the slice, and with 1 and 4 Lean workers.

**Replay** (CC-08) holds only for stores that were never compacted. It replays the client commits on a fresh store under a deterministic clock, drains both stores to quiescence, and compares the live Verdicts with Verdict ids and chk:judgedAt removed, and Certificates compared after decoding with `judgedAt` removed. Drain interleavings may differ between runs, so transaction times are not compared.

- *Alternative:* test the ElpiChecker only against hand-written expectations. Rejected: the outcome mapping and frame clipping are exactly where Rust and Lean could drift.

### D10. Verification mapping

| Theorem | Verifies |
|---|---|
| `metaShape_check_iff` (re-proved) | External predicate |
| `externalShape_check_iff` | External predicate mode |
| `elpiViolations_perm` | External obligations, Fuel is counted per obligation |
| `elpiViolations_sorted_nodup` | Checking violation granularity |
| `elpiViolations_nil_iff` | Commit-mode judgment, Offline obligations do not block commit |
| `elpiViolations_cap` | Aggregate commit budget |
| `txCheck_first_nonempty`, `txCheck_nil_iff` | Checker composition, Missing ElpiChecker fails closed |
| `deferred_cover`, `txCheck_sound`, `txCheck_complete` | Composition stays in the Checker step |
| `txCheck_invariant` | Commit-mode guarantee is a store invariant |
| `judge_frame_congr` | Judging view (definitional; the `FrameView ≡ frame` obligation is differential) |
| `encodeFrame_injective` | Frame digest |
| `current_check_iff`, `current_sound`, `current_compact` | Verdict currency |
| `ledger_isolated` | The Ledger is written only by the offline checker |
| `ledger_commit_keeps_frames` | Ledger commits keep Verdicts current |
| `drain_quiescent` | Offline checker drains to quiescence |
| `decode_encode_cert`, `encode_decode_cert` | Certificate content |
| `factsIn_iff`, `mkEdb_ctors` | Certificate statement |

`judge_frame_congr` no longer verifies Verdict currency (CC-12): it is true by definition, and currency now rests on the digest (`current_sound`, `current_compact`) and on the differential test that `FrameView` lists `frame`.

Below proof level, with reasons: Certificates are checked by the Lean kernel, Certified outcome and Certificates add no axioms are about Lean's kernel API and the FFI boundary (integration). Checking predicates read only the judging view is about the view handed across the FFI to the reasoner (integration). Pending obligations are recomputed, Offline failure never undoes a commit and Verdict queries are about process restarts and the Rust API (integration). Infrastructure faults are not outcomes, Stale results are recorded, Check monitoring and Certificate frame are fault injection, timing, Rust API and Lean kernel API properties (integration). Element obligations is differential. Certificate size bound is a unit test of one branch. Typing in queries ignores Verdicts is a property of M4's `of`, checked differentially. Judgments are replayable and Lean reference for certified checking are differential by nature. Every other requirement is also differential, as its spec says.

### D11. What `of` sees after this change ([[tg.md/adr/0071-of-is-fail-closed-after-m6]])

From this change External predicates are stored, so M4's argument "no stored Element carries an External predicate" no longer holds. `of` keeps judging every External predicate as not holding (`holdsNone`), whatever Verdicts exist, and the fail-closed guarantee is stated for positive occurrences only. The reasoning router refuses an SCC in which `not` reaches an `of` whose type has an External refinement, with reasoning error `external-under-negation`. The Rust `Typer::typed` takes the External judgment explicitly: `of` passes `holdsNone`, and the FastChecker passes `holdsAll` and defers. A query that needs judgments reads the Ledger. M4 owns these edits in its own spec; this change adds a differential test on stored External predicates (task 8.5).

- *Alternative:* let `of` accept a current `holds` or `certified` Verdict. Rejected in the ADR: a query would then depend on the offline checker's progress, and currency needs two times in one solve.

## Interface check (task 0.2, 2026-12-04)

Each interface from proposal "Interfaces assumed from other milestones", checked against the current code and specs:

- **M1, confirmed with one change.** `Obligation` (pred, mode, ctx, carrier, subject, refined), `ExtJudge := Obligation → Bool`, `ExtMode := commit budget | offline budget`, `holdsAll`, `holdsNone`, `Typed ext S M k` and `Conforms ext S M` are in `Typing.lean`, and `deferred (c : Cand) : List Obligation` is in `FastCheck.lean`. Changed: `Judged S m` takes no `ext`. It is defined through `judged`, which calls `contextViolations holdsAll`, so "`fastcheck_sound` for `Judged holdsAll`" reads as `fastcheck_sound` itself. Task 1.5 adds the `ext` parameter where it needs one. `tg.md/typing-rules.md` has the categories `fast` and `tx`, and `tx` is filled here.
- **M2, confirmed.** The highest shipped `q:` id is 33170, so no id lies in `[40960, 41024)`. `clausesOf` is in `Codec.lean`. "Unsupported constructs are rejected" refuses `kind` and `type` declarations with `unsupported-construct`, as assumed, so this change adds the LF `q:` forms. That gates tasks 4.3, 8.3 and the re-export step.
- **M4, confirmed in the specs; the lean-elpi half does not exist yet.**
  - In `add-reasoning`:
    - Rust `Budget { steps, deadline, max_answers, max_versions }`, with `CancelToken` separate.
    - The outcomes complete, truncated, exhausted, cancelled and `failed(StoreError)`.
    - The closed reasoning-error list.
    - `of` with `holdsNone` and `external-under-negation` (ADR 0071).
    - The requirements "Steps used are reported", "LF solve session" and "Commit path has a reserved worker".
  - Pending in `add-reasoning` section 6, which is gated on the lean-elpi release: the lean-elpi `Reasoner`, `Elpi/Builtins.lean` (host functions for `metastrudel.call` and `of`), `Elpi/Solve.lean` with `solveLF`, and the reserved commit-path worker.
- **M5, confirmed.** In the archived `store` spec: "Compaction horizon", "Views are bounded by the compaction horizon", "Reads are fallible" and "Checker errors abort the commit". In the archived `persistence` spec: "Base version is checked on open" and `upgrade_base`.
- **lean-elpi LF export, changed.** In the pinned lean-elpi (b8f861a), `Elpi/LF/Export.lean` emits every judgment family as its own inductive. It cannot take the fact judgments as a caller's inductive (`Edb`), and certificates cannot take leaf proofs from the caller. The upstream change `add-given-judgment-families` is drafted in `docs/upstream/lean-elpi/add-given-judgment-families/`, in the form of ADR 0052; it adds `#given <family> = <LeanFn>.`, leaf proofs through `leaf : Atom → Option Lean.Expr`, and listed leaves. Tasks 4.3, 4.4, 7.4 and 8.3 are gated until it is released.

## Risks / Trade-offs

- **[lean-elpi's LF export does not support an EDB parameter, or lacks a step count or proof leaves in `Elpi.Host`]** → Propose the addition to lean-elpi, as M4 did for `runSliceIO` ([[tg.md/adr/0052-host-predicates-in-sliced-runs]]); gate the Certificate tasks (4.3, 4.4, 7.4 and 8.3) on the release. Commit mode and offline Verdicts do not depend on it.
- **[Fuel counts change with a lean-elpi upgrade]** → An accepted history may fail on replay. Verdicts record the engine; a lean-elpi bump is its own task, re-running the full differential suite and the replay test.
- **[Any Schema change makes every Verdict stale, and re-judges every commit-mode obligation]** → A schema-heavy workload re-judges everything offline, and a Schema edit or a clause edit to a checking predicate re-judges commit-mode obligations store-wide inside the commit ([[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]]). The aggregate cap of 50,000,000 steps per commit ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]) bounds that commit, and rejects it with `external-budget` when the store holds too many commit-mode obligations; such a Schema change must then be split, or the refinement moved to `offline N`. Accepted, as the FastChecker's rule tables have the same invalidation unit; a finer judging view would need its own ADR.
- **[Frame digests cost a full scan of the judging view]** → Currency and commit-time Frame comparison hash the whole Frame, including the Schema Layer. A digest cache per (Context, rule homes), invalidated by the commits that touch them, keeps this incremental; the differential test pins its result.
- **[Verdicts cost about twelve Elements each, and Ledger commits take the writer]** → Ledger commits batch results; their size is bounded by a setting (default 1,000 Verdicts per commit).
- **[`drain_quiescent` and `ledger_commit_keeps_frames` take longer than planned]** → They may land as tracked `sorry`s, as M0's fixpoint lemmas did, with the baseline raised in task 3.4 and the differential `drain` test covering them meanwhile.
- **[The `chk:` id block collides with M2's `q:` ids]** → Task 0.2 checks M2's table; on a collision, `chk:` moves and the golden ids are regenerated before any store exists.
- **[A Certificate environment needs compiled Lean objects at run time]** → The engine package ships `Init` and `Metastrudel.Cert.Base` objects; a missing file is an infrastructure fault ([[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]): no Verdict is written and the obligation stays pending, rather than an `error` Verdict that would stay current forever.
- **[Certificates of stale Verdicts below the horizon cannot be re-checked]** → They report `unverifiable` ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]). A current Verdict's Certificate stays checkable after any compaction, since its Frame is the live one.

## Migration Plan

Additive. Stores created before this change lack the `external` prelude Element and the `chk:` vocabulary; their base version differs, so open refuses them with `IncompatibleBase` until the caller runs `upgrade_base`, which seeds the missing reserved Elements in one commit ([[tg.md/adr/0072-base-version-on-disk]]). No existing Element changes. Rollback means reverting the change; Verdicts written meanwhile are ordinary Data and stay readable.

## Open Questions

- Whether a host predicate should expose Verdict currency to the DSL (`chk.current V`), so that queries can filter on it. Deferred: it needs two times in one solve.
- The Ledger batch size (1,000) is a first guess, to be revisited with a benchmark in task 7.3. The DSL's default N for a bare `offline` is a front-end choice; the stored form always carries N.
