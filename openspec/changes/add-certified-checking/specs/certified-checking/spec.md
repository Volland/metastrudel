# Spec Delta

## Purpose

Defines how Metastrudel checks typing outside the decidable fragment: the External predicate on a refined type, the ElpiChecker, which judges External obligations on lean-elpi at commit with a fuel budget, the offline checker, which judges them after commit and records Verdicts as ordinary data in the Ledger, and Certificates, which turn the answer of a checking predicate written in LF into a proof that the Lean kernel has checked. The FastChecker stays decidable; everything here is opt-in through a refinement.

## ADDED Requirements

### Requirement: External predicate
An External predicate SHALL be stored as a Link of the prelude link type `external` (id 34) from a refined type to a checking predicate. The kernel SHALL check its shape (subject an atom type, object an Element) under rule `meta-shape`, per [[tg.md/adr/0064-external-predicates-are-prelude-links]].
Verification: proof (`metaShape_check_iff`); differential (one vector per shape row).

#### Scenario: Well-formed commit-mode predicate
- **WHEN** a commit asserts `Email refines Str`, an `external` Link from Email to the checking predicate validEmail, and a `chk:mode` Link on it with object Str "commit 1000"
- **THEN** the commit succeeds

#### Scenario: External predicate on a Value
- **WHEN** a commit asserts an `external` Link from Email to the Str "validEmail"
- **THEN** the commit is rejected with a `meta-shape` violation naming the Link

### Requirement: External predicate mode
Each live `external` Link SHALL carry exactly one `chk:mode` Link whose object is the Str `offline` or the Str `commit N`, where N is a decimal natural from 1 to 10,000,000 (the fuel budget). A commit that leaves an `external` Link it touches otherwise SHALL be rejected with an `external-shape` violation.
Verification: proof (`externalShape_check_iff`); differential (one vector per malformed form).

#### Scenario: Missing mode
- **WHEN** a commit asserts an `external` Link from Email to validEmail with no `chk:mode` Link
- **THEN** the commit is rejected with one `external-shape` violation naming the `external` Link

#### Scenario: Budget above the maximum
- **WHEN** a commit asserts an `external` Link whose `chk:mode` object is Str "commit 10000001"
- **THEN** the commit is rejected with an `external-shape` violation

### Requirement: Element refinements
A refined type whose `refines` chain ends at an atom type other than a Primitive SHALL carry only External predicates. A decidable refinement form on such a type SHALL be rejected by the FastChecker's `refinement` rule, as before this change.
Verification: differential.

#### Scenario: External predicate on an atom type
- **WHEN** a commit asserts `Audited refines Report`, where Report is an atom type, with an `external` Link from Audited to fullAudit and mode Str "offline"
- **THEN** the commit succeeds

#### Scenario: Decidable form on an atom type
- **WHEN** a commit asserts a `min_value` Link on Audited
- **THEN** the commit is rejected with a `refinement` violation

### Requirement: External obligations
The ElpiChecker SHALL judge exactly the External obligations that the FastChecker defers for a delta, per [[tg.md/adr/0039-external-refinements-fail-closed]], and nothing else. Obligations SHALL form a set: two derivations of the same obligation are one.
Verification: proof (`elpiViolations_perm`); differential (the Rust obligation set equals metastrudel-ref's).

#### Scenario: Open context raises no obligation
- **WHEN** an `email` Link with a Value of refined type Email is asserted in a Context that conforms to no Signature
- **THEN** no obligation is deferred, and the ElpiChecker judges nothing

### Requirement: Obligation identity
An External obligation SHALL be identified by its checking predicate, mode, Context, carrier, subject (an Element or a Value) and refined type. The carrier is the Element whose typing raised it: the subject itself, or the Link whose object the subject is.
Verification: differential.

#### Scenario: Refined range raises an obligation
- **GIVEN** a Signature Team whose `email` Attribute has range Email, Email with the External predicate validEmail in mode `commit 1000`, and team42 conforming to Team
- **WHEN** a commit asserts alice's `email` Link with object Str "a@b.c", homed in team42
- **THEN** the FastChecker defers the obligation (validEmail, commit 1000, team42, the `email` Link, Str "a@b.c", Email)

### Requirement: Checking predicates load
A commit that asserts an `external` Link, or changes the clauses of a checking predicate one names, SHALL be rejected with `external-predicate` unless the predicate takes two arguments (Context, subject) and its rule base loads into lean-elpi. A predicate declared in an LF signature SHALL also pass lean-elpi's LF checks.
Verification: differential.

#### Scenario: Wrong arity
- **WHEN** a commit asserts an `external` Link to a checking predicate of three arguments
- **THEN** the commit is rejected with one `external-predicate` violation naming the `external` Link and the predicate

#### Scenario: LF predicate with negation
- **WHEN** a commit asserts an `external` Link to a checking predicate declared in an LF signature whose clauses use `not`
- **THEN** the commit is rejected with an `external-predicate` violation

### Requirement: Judging view
The judging view of an obligation in Context M SHALL hold the Meta and Schema Layers, the Members of M, the Links whose subject is M or, transitively, such a Link, and the Members of the home of every predicate the checking predicate's rule base reaches, per [[tg.md/adr/0062-external-rules-read-a-judging-view]].
Verification: proof (`judge_frame_congr`).

#### Scenario: Bindings are visible
- **GIVEN** team42 conforms to Team with the Binding Agent → Person
- **WHEN** a checking predicate judged in team42 looks up the Bindings of team42's `conforms_to` Link
- **THEN** it finds Agent → Person

### Requirement: Checking predicates read only the judging view
Every host predicate called while judging an obligation, in every Scope including All, SHALL answer from that obligation's judging view only: taken from the post-delta view at commit, and from the view as of the judged transaction time offline.
Verification: integration (the clipping is in the view handed to the reasoner).

#### Scenario: Scope All is clipped
- **GIVEN** alice is a Member of team42, and bob is a Member only of team7
- **WHEN** a checking predicate judged for an obligation in team42 scans for Atoms of type Person in the scope All
- **THEN** it finds alice and not bob

### Requirement: Commit-mode judgment
For each obligation of mode `commit N`, the ElpiChecker SHALL solve the goal `p M subject` (p the checking predicate) on lean-elpi through the `Reasoner` interface over the judging view, with exactly N steps, an answer limit of one and no deadline. Only the outcome `holds` SHALL accept the obligation.
Verification: proof (`elpiViolations_nil_iff`); differential.

#### Scenario: Checking predicate holds
- **WHEN** a commit raises the obligation for Str "a@b.c", and validEmail succeeds within 1,000 steps
- **THEN** the ElpiChecker reports no violation for it

#### Scenario: Checking predicate fails
- **WHEN** a commit raises the obligation for Str "nope", and validEmail fails finitely
- **THEN** the commit is rejected with one `external-fails` violation

### Requirement: Judgment outcomes
A judgment SHALL have outcome `holds` when the goal has an answer, `fails` when the solve completes with none, `budget` when the step limit stops it first, and `error` when the solve returns a reasoning error. A commit-mode judgment SHALL build no Certificate.
Verification: differential.

#### Scenario: LF predicate in commit mode
- **WHEN** a checking predicate declared in an LF signature holds for an obligation of mode `commit 1000`
- **THEN** the outcome is `holds`, and no Certificate is built

### Requirement: Fuel is counted per obligation
Each commit-mode obligation SHALL get its own budget, independent of the other obligations and of the order or parallelism of judging. Its outcome SHALL depend only on the checking predicate, the judging view, the subject and the budget: never on wall-clock time, load or slice size.
Verification: proof (`elpiViolations_perm`); differential (slice sizes 1, 64 and N).

#### Scenario: Slice size does not matter
- **WHEN** the same obligation is judged with slices of 1 step and of 1,000 steps
- **THEN** both give the same outcome and the same steps used

#### Scenario: Two obligations, two budgets
- **GIVEN** a commit that raises two obligations of mode `commit 1000`, the first needing 900 steps and the second 800
- **WHEN** the commit is checked
- **THEN** both hold, although together they use more than 1,000 steps

### Requirement: Budget exhaustion rejects the commit
A commit-mode outcome `budget` SHALL reject the commit with `external-budget`, and `error` with `external-error`. The commit SHALL NOT be accepted and flagged; a checking predicate that may need more steps uses mode `offline`, per [[tg.md/adr/0060-commit-mode-fails-closed]].
Verification: differential; integration.

#### Scenario: Looping checking predicate
- **WHEN** a commit raises an obligation whose checking predicate loops, with mode `commit 1000`
- **THEN** the commit is rejected with one `external-budget` violation, and nothing is written

#### Scenario: Reasoning error
- **WHEN** a commit raises an obligation whose checking predicate Calls a predicate that has no definition
- **THEN** the commit is rejected with one `external-error` violation

### Requirement: Checking rule ids
Every violation of this capability SHALL use one of the typing rule ids `external-shape`, `external-predicate`, `external-fails`, `external-budget`, `external-error`, `external-unavailable`, `ledger-write` and `ledger-scope`, listed with the FastChecker's ids per [[tg.md/adr/0035-typing-violations-and-rule-ids]].
Verification: differential.

#### Scenario: Source and rule of a failed obligation
- **WHEN** a commit fails one obligation of mode `commit 1000` finitely
- **THEN** its violation has source `checker("elpi")` and rule `external-fails`

### Requirement: Checking violation granularity
An obligation's violation SHALL name its carrier, then its refined type and checking predicate sorted by id, with its Context. An `external` Link's violation SHALL name the Link, then the checking predicate, with no Context. There SHALL be one per obligation or Link and rule, as a normalised set ([[tg.md/adr/0033-violation-model-and-post-delta-view]]).
Verification: proof (`elpiViolations_sorted_nodup`); differential.

#### Scenario: One violation per obligation
- **GIVEN** alice and bob each have an `email` Link with object Str "nope" in team42
- **WHEN** a commit asserts both Links
- **THEN** the violation set is exactly two `external-fails` violations, one with carrier alice's Link and one with carrier bob's Link, each naming Email and validEmail with the Context team42

### Requirement: Checker composition
`metastrudel-tx` SHALL compose the tx guard (rules `ledger-write`, `ledger-scope`, `external-shape`; source `checker("tx")`), the FastChecker and the ElpiChecker into the one Checker given to `kernel::commit`, in that order, returning the first non-empty result without running later parts. Violations SHALL keep their part's source.
Verification: proof (`txCheck_first_nonempty`, `txCheck_nil_iff`); integration.

#### Scenario: FastChecker violation short-circuits
- **WHEN** a commit breaks a `card` rule and also raises an obligation whose checking predicate would fail
- **THEN** the violation set holds only the FastChecker's `card` violation, and the ElpiChecker is not called

#### Scenario: Sources are kept
- **WHEN** a commit passes the FastChecker and fails one External obligation
- **THEN** the violation's source is `checker("elpi")`, not the name of the composed Checker

### Requirement: Composition stays in the Checker step
The composed Checker SHALL run only in the Checker step of [[openspec:store#Commit order is fixed by the kernel]], and SHALL NOT run, repeat or reorder the kernel checks. A commit it accepts SHALL conform in every affected Context, with commit-mode External predicates judged by the ElpiChecker.
Verification: proof (`txCheck_sound`); integration.

#### Scenario: Kernel violation skips the composition
- **WHEN** a commit breaks a kernel rule and also raises an obligation whose checking predicate would fail
- **THEN** the violation set holds only the kernel violation, and no part of the composed Checker is called

### Requirement: Missing ElpiChecker fails closed
When a store is opened without the lean-elpi reasoner, the composed Checker SHALL report each commit-mode obligation as an `external-unavailable` violation from `checker("tx")`, and offline obligations SHALL stay pending. A commit that raises no commit-mode obligation SHALL be unaffected.
Verification: proof (`txCheck_nil_iff`); integration.

#### Scenario: No reasoner
- **GIVEN** a store opened without the lean-elpi reasoner
- **WHEN** a commit raises one obligation of mode `commit 1000`
- **THEN** the commit is rejected with one `external-unavailable` violation

### Requirement: Offline obligations do not block commit
An obligation of mode `offline` SHALL NOT be judged at commit and SHALL NOT cause a violation. After the commit it SHALL be judged by the offline checker, which records a Verdict in the Ledger.
Verification: proof (`elpiViolations_nil_iff`); integration.

#### Scenario: Offline predicate is deferred
- **GIVEN** Audited with the External predicate fullAudit in mode `offline`, where fullAudit fails for report9
- **WHEN** a commit raises the obligation for report9
- **THEN** the commit succeeds, and after the offline checker drains, the Ledger holds a Verdict for it with outcome `fails`

### Requirement: Checking vocabulary
The `chk:` vocabulary SHALL be a shipped vocabulary homed in Root and present from store creation, with the ids `[40960, 41024)` reserved for it and the fixed ids of its scenario, per [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] and [[tg.md/adr/0061-offline-verdicts-are-data]].
Verification: differential (golden ids written by metastrudel-ref); unit.

#### Scenario: Fresh store has the vocabulary
- **WHEN** a fresh store is opened
- **THEN** id 40960 is chk:Ledger, an Atom of declared type Context with home Root
- **AND** id 40961 is chk:Verdict, of declared type Type
- **AND** ids 40962 to 40966 are chk:carrier, chk:subject, chk:context, chk:refined and chk:predicate, of declared type LinkType
- **AND** ids 40967 to 40974 are chk:judgedAt (Time), chk:outcome (Str), chk:steps (Int), chk:stepLimit (Int), chk:engine (Str), chk:certificate (Bytes), chk:note (Str) and chk:mode (Str), of declared type Attribute

### Requirement: Verdict records
A Verdict SHALL be an Atom of type chk:Verdict homed in chk:Ledger, valid from the minimum Timestamp, with exactly one Link each of chk:carrier, chk:subject, chk:context, chk:refined, chk:predicate, chk:judgedAt, chk:outcome, chk:steps, chk:stepLimit and chk:engine, at most one chk:certificate and chk:note, all homed in chk:Ledger.
Verification: differential.

#### Scenario: Verdict on a Value
- **WHEN** the offline checker records a Verdict for an obligation whose subject is Str "nope", carried by alice's `email` Link
- **THEN** the Verdict's chk:carrier Link points to alice's `email` Link, and its chk:subject Link has the object Str "nope"

### Requirement: Verdict values
A Verdict's chk:judgedAt SHALL be the transaction time of the view it was judged in, its chk:outcome one of `holds`, `certified`, `fails`, `budget`, `error` and `cert-rejected`, its chk:steps the steps used, its chk:stepLimit the limit, and its chk:engine the lean-elpi and Lean versions.
Verification: differential.

#### Scenario: Outcome and time of a failure
- **WHEN** fullAudit fails for report9 offline, judged in the view as of transaction time t
- **THEN** the Verdict's chk:outcome is `fails` and its chk:judgedAt is t

### Requirement: Verdict valid intervals
A Verdict Link whose object is an Element SHALL have the valid interval of that Element's Version live at the Ledger commit, and every other Verdict Link the Verdict's, so that every Ledger commit passes the kernel's `containment` rule.
Verification: differential; integration.

#### Scenario: Verdict on an element valid in the past
- **GIVEN** report9 with valid interval [2020, 2021)
- **WHEN** the offline checker records a Verdict for an obligation about report9
- **THEN** the chk:carrier Link has valid interval [2020, 2021), and the Ledger commit passes every kernel rule

### Requirement: Verdict currency
A Verdict SHALL be current when the judging view of its obligation as of its chk:judgedAt equals the judging view as of the last commit, compared as sets of Versions, and stale otherwise. An obligation SHALL be pending when it is live, of mode `offline`, and has no current Verdict.
Verification: proof (`current_check_iff`, `judge_frame_congr`); differential.

#### Scenario: Unrelated commit keeps a Verdict current
- **GIVEN** a current Verdict for an obligation in team42
- **WHEN** a commit asserts and retracts only Data-layer Elements that are Members of team7 and not of team42
- **THEN** the Verdict is still current

#### Scenario: Member change makes a Verdict stale
- **GIVEN** a current Verdict for an obligation in team42
- **WHEN** a commit asserts a new Member of team42
- **THEN** the Verdict is stale, and the obligation is pending

#### Scenario: Schema change makes every Verdict stale
- **GIVEN** current Verdicts in team42 and team7
- **WHEN** a commit asserts a `sub_of` Link between two types
- **THEN** both Verdicts are stale

#### Scenario: New clause makes a Verdict stale
- **GIVEN** a current Verdict whose checking predicate is fullAudit
- **WHEN** a commit asserts a clause of fullAudit in fullAudit's home
- **THEN** the Verdict is stale

### Requirement: Ledger commits keep Verdicts current
The offline checker SHALL write the Ledger only in Ledger commits, whose asserts are all homed in chk:Ledger and whose retracts are all of Elements homed there. A Ledger commit SHALL leave every judging view unchanged. A Ledger commit with any other operation SHALL be rejected with `ledger-scope`.
Verification: proof (`ledger_commit_keeps_frames`).

#### Scenario: Recording a Verdict does not re-trigger it
- **WHEN** the offline checker records a Verdict for an obligation in team42
- **THEN** that Verdict is current, and no obligation becomes pending

### Requirement: The Ledger is written only by the offline checker
A client commit SHALL be rejected with `ledger-write` if it asserts an Element homed in chk:Ledger, retracts an Atom homed there, or retracts a Link homed there whose subject and object the delta does not retract. A cascade from retracting the Element a Verdict Link points to SHALL be allowed.
Verification: differential; integration.

#### Scenario: Forged Verdict
- **WHEN** a client commit asserts an Atom of type chk:Verdict homed in chk:Ledger
- **THEN** the commit is rejected with one `ledger-write` violation naming that Atom

#### Scenario: Retracting a judged element
- **GIVEN** a Verdict whose chk:carrier Link points to report9
- **WHEN** a client commit retracts report9
- **THEN** the commit succeeds, and the cascade retracts the chk:carrier Link

### Requirement: Offline judgment
The offline checker SHALL judge each pending obligation as of the last commit, with the configured offline step limit (by default 1,000,000,000 steps) and no deadline, outside the store's write transaction, and SHALL record the result in a Ledger commit that retracts the obligation's previous live Verdict.
Verification: differential; integration (writers are not blocked while a judgment runs).

#### Scenario: Stale Verdict is replaced
- **GIVEN** a stale Verdict with outcome `fails` for report9's obligation, and report9 has since been fixed
- **WHEN** the offline checker drains
- **THEN** the old Verdict is retracted, and a new current Verdict with outcome `holds` is live

### Requirement: Offline checker drains to quiescence
The offline checker SHALL retract every live Verdict whose obligation is no longer live. With no client commit, the Ledger SHALL reach a state in which every live offline obligation has exactly one live Verdict, that Verdict is current, and no live Verdict lacks a live obligation.
Verification: proof (`drain_quiescent`); differential.

#### Scenario: Orphan Verdict is retracted
- **GIVEN** a live Verdict for an obligation in team42, after which team42's `conforms_to` Link is retracted
- **WHEN** the offline checker drains
- **THEN** that Verdict is retracted

### Requirement: Pending obligations are recomputed
The offline checker SHALL keep no state that outlives its process. On store open the pending set SHALL be recomputed from the graph, so a restart loses no obligation and does not judge again one with a current Verdict. A cancelled judgment SHALL leave its obligation pending.
Verification: integration (stop mid-drain on a durable store, reopen, drain, compare).

#### Scenario: Restart mid-drain
- **GIVEN** five pending obligations, two of which were recorded before the process stopped
- **WHEN** the store is reopened and the offline checker drains
- **THEN** exactly the other three are judged, and the Ledger equals that of an uninterrupted run

### Requirement: Offline failure never undoes a commit
A Verdict whose outcome is neither `holds` nor `certified` SHALL NOT retract, block or change any committed Element, and SHALL NOT make a later commit fail. The client fixes the data with ordinary asserts and retracts, after which the obligation is pending again.
Verification: integration.

#### Scenario: Failing Verdict leaves the data
- **GIVEN** a current Verdict with outcome `fails` for report9 in team42
- **WHEN** a client commit asserts another Member of team42
- **THEN** the commit succeeds, and report9 is unchanged

### Requirement: Verdict queries
`metastrudel-tx` SHALL list, over any read view, the Verdicts filtered by Context, carrier, checking predicate or outcome, each marked current or stale, and the pending obligations. Verdicts SHALL also be visible to ordinary queries as Data in the scope chk:Ledger.
Verification: integration.

#### Scenario: List failing Verdicts
- **GIVEN** current Verdicts in team42 with outcomes `holds`, `fails` and `budget`
- **WHEN** a client lists the Verdicts of team42 whose outcome is neither `holds` nor `certified`
- **THEN** it gets the `fails` and the `budget` Verdicts, each marked current

#### Scenario: Verdicts by ordinary query
- **WHEN** a stored query matches Atoms of type chk:Verdict in the scope chk:Ledger
- **THEN** it returns every visible Verdict

### Requirement: LF checking predicates
A checking predicate declared in an LF signature SHALL use only the LF fragment (no `not`, cut, CHR or side effect), SHALL read the graph only through the EDB judgments and Value comparisons of the shipped LF prelude, and SHALL be stored, declarations and clauses, as stored-query Elements in its home.
Verification: differential (codec round trip of LF declarations); unit.

#### Scenario: LF predicate proves a judgment
- **GIVEN** an LF checking predicate `audited` whose constructors say "has an approver who is a Member"
- **WHEN** it is judged offline for report9, which has such an approver
- **THEN** it succeeds with a proof term whose leaves are EDB judgments

### Requirement: Certificate content
When an LF checking predicate holds offline, the offline checker SHALL build a Certificate holding the obligation, the transaction time judged at, the sorted, duplicate-free facts the proof uses, the Lean declarations lean-elpi exports for the LF signature, and the exported proof term, in a canonical byte encoding.
Verification: proof (`decode_encode_cert`); differential.

#### Scenario: Certificate is deterministic
- **WHEN** the same obligation is judged twice offline against the same view
- **THEN** both Certificates have equal bytes

### Requirement: Certificate size bound
A Certificate whose encoding exceeds 1,048,576 bytes SHALL NOT be stored. Its Verdict SHALL have outcome `holds`, no chk:certificate Link, and the chk:note `certificate-too-large`.
Verification: unit.

#### Scenario: Oversized Certificate
- **WHEN** a Certificate encodes to more than 1,048,576 bytes
- **THEN** the Verdict has outcome `holds`, no chk:certificate Link, and the chk:note `certificate-too-large`

### Requirement: Certificate statement
A Certificate SHALL state as a Lean Prop that the checking predicate's judgment for the subject in Context M is derivable in the families lean-elpi exports from its LF signature, with EDB judgments read as exactly the listed facts; the facts SHALL hold in the judging view (`factsIn`), per [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]].
Verification: proof (`factsIn_iff`); differential.

#### Scenario: Fact outside the judging view
- **WHEN** a Certificate lists a fact about an Element that is not in the judging view as of its transaction time
- **THEN** `factsIn` returns false, and the Certificate is rejected

### Requirement: Certificates are checked by the Lean kernel
A Certificate SHALL count as checked only when, in a fresh Lean environment importing only `Init` and `Metastrudel.Cert.Base`, its declarations equal those re-exported from the stored checking predicate, the Lean kernel accepts them and the proof term as a proof of the statement, and `factsIn` returns true.
Verification: integration (Lean kernel API and FFI boundary).

#### Scenario: Certificate round trip
- **WHEN** an LF checking predicate holds offline for report9, and its stored Certificate bytes are read back and checked with `metastrudel-ref cert-check`
- **THEN** the check passes

#### Scenario: Tampered proof term
- **WHEN** one constructor in a stored Certificate's proof term is replaced and the Certificate is checked
- **THEN** the Lean kernel rejects it, and the check names the proof step

#### Scenario: Swapped signature
- **WHEN** a Certificate's declarations are replaced by those of another checking predicate
- **THEN** the check fails at the re-export step

### Requirement: Certified outcome
The offline checker SHALL record outcome `certified` with the Certificate when its check passes, and outcome `cert-rejected` with a chk:note naming the first failing step otherwise.
Verification: integration.

#### Scenario: Passing check is recorded
- **WHEN** the Certificate for report9's obligation passes its check
- **THEN** the Verdict's outcome is `certified`, and its chk:certificate Link holds the Certificate bytes

#### Scenario: Failing check is recorded
- **WHEN** a Certificate fails its check at the proof step
- **THEN** the Verdict's outcome is `cert-rejected`, and its chk:note names the proof step

### Requirement: Certificates add no axioms
Certificate checking SHALL reject a Certificate whose proof or declarations depend on any axiom other than `propext`, `Quot.sound` and `Classical.choice`. This capability SHALL add nothing to `Metastrudel/Axioms.lean`, per [[tg.md/adr/0020-identifier-space]].
Verification: integration; the axiom guard of `scripts/sorry-count.sh`.

#### Scenario: Certificate using sorry
- **WHEN** a Certificate whose proof term uses `sorryAx` is checked
- **THEN** it is rejected at the axiom step

#### Scenario: Certificate using native_decide
- **WHEN** a Certificate whose proof term depends on `Lean.ofReduceBool` is checked
- **THEN** it is rejected at the axiom step

### Requirement: Judgments are replayable
Replaying a store's history on a fresh store with the same lean-elpi and Lean versions and offline step limit SHALL give the same commit outcomes and violation sets, and after draining the same Verdict outcomes, steps and Certificate bytes. Verdicts SHALL record the engine versions.
Verification: differential.

#### Scenario: Replay gives equal Ledgers
- **WHEN** a recorded sequence of commits is replayed on a fresh store and the offline checker drains
- **THEN** every Verdict's outcome, steps used and Certificate bytes equal those of the first run

### Requirement: Lean reference for certified checking
metastrudel-ref SHALL implement obligation judging on lean-elpi, the checking violations, the composition, currency, `drain` and Certificate building, in `serve` mode and as vectors. The Rust ElpiChecker, `metastrudel-tx` and the offline checker SHALL agree with it on every vector and on generated sequences.
Verification: differential (proptest).

#### Scenario: Divergence is captured
- **WHEN** a generated sequence gives different checking violations in Rust and in metastrudel-ref
- **THEN** the test fails and prints the shrunk sequence as a vector that replays the divergence
