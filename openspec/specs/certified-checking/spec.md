# certified-checking Specification

## Purpose

Defines how Metastrudel checks typing outside the decidable fragment: the External predicate on a refined type, the ElpiChecker, which judges External obligations on lean-elpi at commit with a fuel budget, the offline checker, which judges them after commit and records Verdicts as ordinary data in the Ledger, and Certificates, which turn the answer of a checking predicate written in LF into a proof that the Lean kernel has checked. The FastChecker stays decidable; everything here is opt-in through a refinement.

## Requirements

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
Each live `external` Link SHALL carry exactly one `chk:mode` Link whose object is the Str `commit N` (N from 1 to 10,000,000) or `offline N` (N from 1 to 1,000,000,000), where N, the fuel budget, is decimal with no sign or leading zero, after exactly one space and a case-sensitive keyword (design D1). A commit that leaves an `external` Link it touches otherwise SHALL be rejected with `external-shape`.
Verification: proof (`externalShape_check_iff`); differential.

#### Scenario: Missing mode
- **WHEN** a commit asserts an `external` Link from Email to validEmail with no `chk:mode` Link
- **THEN** the commit is rejected with one `external-shape` violation naming the `external` Link

#### Scenario: Budget above the maximum
- **WHEN** a commit asserts an `external` Link whose `chk:mode` object is Str "commit 10000001"
- **THEN** the commit is rejected with an `external-shape` violation

#### Scenario: Offline mode carries its limit
- **WHEN** a commit asserts an `external` Link whose `chk:mode` object is Str "offline"
- **THEN** the commit is rejected with an `external-shape` violation, and Str "offline 1000000" is accepted

#### Scenario: Malformed mode text
- **WHEN** a commit asserts an `external` Link whose `chk:mode` object is Str "commit 01000", Str "Commit 1000" or Str "commit  1000"
- **THEN** each is rejected with an `external-shape` violation

### Requirement: Element refinements
A refined type whose `refines` chain ends at an atom type other than a Primitive (a refined atom type) SHALL carry only External predicates; a decidable refinement form on it SHALL be rejected by the `refinement` rule. A `sub_of` Link into a refined atom type SHALL be rejected with `refinement` unless its subject refines that type ([[tg.md/adr/0081-refined-value-types]]).
Verification: differential.

#### Scenario: External predicate on an atom type
- **WHEN** a commit asserts `Audited refines Report`, where Report is an atom type, with an `external` Link from Audited to fullAudit and mode Str "offline 1000000"
- **THEN** the commit succeeds

#### Scenario: Decidable form on an atom type
- **WHEN** a commit asserts a `min_value` Link on Audited
- **THEN** the commit is rejected with a `refinement` violation

### Requirement: Element obligations
An Element whose declared type is a refined atom type R SHALL have R's bases unconditionally, and R only when R's External predicates hold (the `Typed` case this change adds to M1). It SHALL raise one obligation per External predicate of R in each closed Context it is a Member of, with itself as carrier and subject, when it is asserted and whenever that obligation's judging view changes.
Verification: differential.

#### Scenario: Element of a refined atom type raises an obligation
- **GIVEN** Audited refines Report with the External predicate fullAudit in mode `offline 1000000`, and team42 is a closed Context
- **WHEN** a commit asserts report9, of declared type Audited, as a Member of team42
- **THEN** the FastChecker defers the obligation (fullAudit, offline 1000000, team42, report9, report9, Audited), and report9 has type Report in team42 whatever fullAudit answers

### Requirement: External obligations
The ElpiChecker SHALL judge exactly the commit-mode obligations of a delta, as defined in "Commit-mode guarantee is a store invariant", and nothing else. Obligations SHALL form a set: two derivations of the same obligation are one.
Verification: proof (`elpiViolations_perm`); differential (the Rust obligation set equals metastrudel-ref's).

#### Scenario: Open context raises no obligation
- **WHEN** an `email` Link with a Value of refined type Email is asserted in a Context that conforms to no Signature
- **THEN** no obligation is deferred, and the ElpiChecker judges nothing

### Requirement: Commit-mode guarantee is a store invariant
The commit-mode obligations of a delta SHALL be those the FastChecker defers for its affected Contexts and every live commit-mode obligation whose judging view the delta changes, including through the checking predicate's clauses or the Schema. Every graph reachable through the composed Checker SHALL satisfy every live commit-mode obligation ([[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]]).
Verification: proof (`txCheck_invariant`); differential.

#### Scenario: Clause change re-judges unaffected Contexts
- **GIVEN** team42 and team7 each hold an `email` Link whose object has refined type Email, with validEmail in mode `commit 1000`
- **WHEN** a commit asserts a clause of validEmail in its home, and touches no Member of team42 or team7
- **THEN** the ElpiChecker judges the obligations of both Contexts, and the commit is rejected with `external-fails` if the new clause makes either fail

### Requirement: Obligation identity
An External obligation SHALL be identified by its checking predicate, mode (with its budget N), Context, carrier, subject (an Element or a Value) and refined type, as M1's `Obligation` record. The carrier is the Element whose typing raised it: the subject itself, or the Link whose object the subject is.
Verification: differential.

#### Scenario: Refined range raises an obligation
- **GIVEN** a Signature Team whose `email` Attribute has range Email, Email with the External predicate validEmail in mode `commit 1000`, and team42 conforming to Team
- **WHEN** a commit asserts alice's `email` Link with object Str "a@b.c", homed in team42
- **THEN** the FastChecker defers the obligation (validEmail, commit 1000, team42, the `email` Link, Str "a@b.c", Email)

### Requirement: Checking predicates load
A commit that asserts an `external` Link, or changes the clauses of a checking predicate one names, SHALL be rejected with `external-predicate` unless the predicate takes two arguments (Context, subject), its rule base loads into lean-elpi, and, if declared in an LF signature, it passes lean-elpi's LF checks. The check is part of the tx guard; with no reasoner, each such Link SHALL be reported as `external-unavailable`.
Verification: differential.

#### Scenario: Wrong arity
- **WHEN** a commit asserts an `external` Link to a checking predicate of three arguments
- **THEN** the commit is rejected with one `external-predicate` violation naming the `external` Link and the predicate

#### Scenario: LF predicate with negation
- **WHEN** a commit asserts an `external` Link to a checking predicate declared in an LF signature whose clauses use `not`
- **THEN** the commit is rejected with an `external-predicate` violation

#### Scenario: Loading is checked alongside a FastChecker violation
- **WHEN** a commit asserts an `external` Link to a checking predicate of three arguments and also breaks a `card` rule
- **THEN** the violation set holds the `external-predicate` violation from the tx guard, and not the FastChecker's `card` violation

### Requirement: Judging view
The judging view of an obligation in Context M SHALL hold the Meta and Schema Layers, the Members of M, the Links whose subject is M or, transitively, such a Link, and the Members of the home of every predicate the checking predicate's rule base reaches, per [[tg.md/adr/0062-external-rules-read-a-judging-view]].
Verification: proof (`judge_frame_congr`); differential (the Rust `FrameView` lists exactly Lean's `frame`).

#### Scenario: Bindings are visible
- **GIVEN** team42 conforms to Team with the Binding Agent → Person
- **WHEN** a checking predicate judged in team42 looks up the Bindings of team42's `conforms_to` Link
- **THEN** it finds Agent → Person

### Requirement: Frame digest
The Frame of an obligation SHALL be the live Elements of its judging view, sorted by id, with their valid intervals, and its frame digest the identity hash of the Frame's canonical encoding, per [[tg.md/adr/0070-verdict-currency-by-frame-digest]].
Verification: proof (`encodeFrame_injective`); differential (Rust and Lean digests are equal).

#### Scenario: Digest ignores transaction times
- **GIVEN** an uncompacted store in which the judging view of an obligation has the same live Elements at transaction times 10 and 20
- **WHEN** its frame digest is computed as of 10 and as of 20
- **THEN** the two digests are equal

### Requirement: Checking predicates read only the judging view
Every host predicate called while judging an obligation, in every Scope including All, SHALL answer from that obligation's judging view only: taken from the post-delta view at commit, and from the view as of the judged transaction time offline.
Verification: integration (the clipping is in the view handed to the reasoner).

#### Scenario: Scope All is clipped
- **GIVEN** alice is a Member of team42, and bob is a Member only of team7
- **WHEN** a checking predicate judged for an obligation in team42 scans for Atoms of type Person in the scope All
- **THEN** it finds alice and not bob

### Requirement: Commit-mode judgment
For each obligation of mode `commit N`, the ElpiChecker SHALL solve the goal `p M subject` (p the checking predicate) through M4's lean-elpi `Reasoner` over the judging view, with a step limit of exactly N steps, an answer limit of one, and no deadline, version limit or cancellation token, on the reserved commit-path worker ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]). Only the outcome `holds` SHALL accept the obligation.
Verification: proof (`elpiViolations_nil_iff`); differential.

#### Scenario: Checking predicate holds
- **WHEN** a commit raises the obligation for Str "a@b.c", and validEmail succeeds within 1,000 steps
- **THEN** the ElpiChecker reports no violation for it

#### Scenario: Checking predicate fails
- **WHEN** a commit raises the obligation for Str "nope", and validEmail fails finitely
- **THEN** the commit is rejected with one `external-fails` violation

### Requirement: Judgment outcomes
A judgment SHALL have outcome `holds` when the solve returns an answer, whatever its solve outcome; `fails` when it returns none with solve outcome `complete`; `budget` when it returns none with `exhausted`; and `error` when it fails with `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound` or `engine`. Every other case is an infrastructure fault. A commit-mode judgment SHALL build no Certificate.
Verification: differential.

#### Scenario: LF predicate in commit mode
- **WHEN** a checking predicate declared in an LF signature holds for an obligation of mode `commit 1000`
- **THEN** the outcome is `holds`, and no Certificate is built

### Requirement: Infrastructure faults are not outcomes
An infrastructure fault (the reasoning errors `host` and `runtime`; a solve with no answer whose outcome is `failed` (a store fault), `cancelled` or `truncated`; a missing compiled Lean object) SHALL make a commit fail with a non-violation error, writing nothing, and SHALL leave an offline obligation pending with no Verdict, per [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]].
Verification: integration (fault injection).

#### Scenario: Store fault during a commit-mode judgment
- **GIVEN** a post-delta view whose `scan` returns a storage fault
- **WHEN** a commit raises an obligation of mode `commit 1000` whose checking predicate scans
- **THEN** the commit fails with the storage fault and no violation set, and nothing is written

#### Scenario: Store fault during an offline judgment
- **GIVEN** a view whose `scan` returns a storage fault
- **WHEN** the offline checker judges an obligation whose checking predicate scans
- **THEN** no Verdict is recorded, and the obligation stays pending

### Requirement: Fuel is counted per obligation
Each commit-mode obligation SHALL get its own budget, independent of the other obligations and of the order or parallelism of judging. Steps SHALL be counted exactly per [[tg.md/adr/0074-budgets-across-engines]], nested `metastrudel.call` and `of` work included. The outcome SHALL depend only on the checking predicate, the judging view, the subject and N: never on wall-clock time, load or slice size.
Verification: proof (`elpiViolations_perm`); differential.

#### Scenario: Slice size does not matter
- **WHEN** the same obligation is judged with slices of 1 step and of 1,000 steps
- **THEN** both give the same outcome and the same steps used

#### Scenario: Limit not a multiple of the slice
- **GIVEN** an obligation of mode `commit 1500` whose checking predicate needs 1,800 steps
- **WHEN** it is judged with slices of 1,000 steps and of 7 steps
- **THEN** both give outcome `budget` after exactly 1,500 steps

#### Scenario: Two obligations, two budgets
- **GIVEN** a commit that raises two obligations of mode `commit 1000`, the first needing 900 steps and the second 800
- **WHEN** the commit is checked
- **THEN** both hold, although together they use more than 1,000 steps

### Requirement: Budget exhaustion rejects the commit
A commit-mode outcome `budget` SHALL reject the commit with `external-budget`, and `error` with `external-error`. The commit SHALL NOT be accepted and flagged; a checking predicate that may need more steps uses mode `offline N`, per [[tg.md/adr/0060-commit-mode-fails-closed]].
Verification: differential; integration.

#### Scenario: Looping checking predicate
- **WHEN** a commit raises an obligation whose checking predicate loops, with mode `commit 1000`
- **THEN** the commit is rejected with one `external-budget` violation, and nothing is written

#### Scenario: Reasoning error
- **WHEN** a commit raises an obligation whose checking predicate Calls a predicate that has no definition
- **THEN** the commit is rejected with one `external-error` violation

#### Scenario: Mode written without metastrudel-tx
- **GIVEN** a store written without `metastrudel-tx` holds an `external` Link whose `chk:mode` object is Str "fast"
- **WHEN** a commit through `metastrudel-tx` raises an obligation on that External predicate
- **THEN** the obligation has mode `commit 0`, the checking predicate is not run, and the commit is rejected with one `external-budget` violation

### Requirement: Aggregate commit budget
The budgets of a commit's commit-mode obligations SHALL sum to at most 50,000,000 steps, per [[tg.md/adr/0088-lean-pool-ownership-and-priority]]. When the sum exceeds it, the ElpiChecker SHALL judge none of them and SHALL report `external-budget` for each, so the result does not depend on the order of the obligations.
Verification: proof (`elpiViolations_cap`); differential.

#### Scenario: Too many obligations in one commit
- **GIVEN** validEmail in mode `commit 1000`
- **WHEN** a commit raises 50,001 obligations on it
- **THEN** no checking predicate is run, and the commit is rejected with 50,001 `external-budget` violations

### Requirement: Checking rule ids
Every violation of this capability SHALL use one of the checker rule ids `external-shape`, `external-predicate`, `external-fails`, `external-budget`, `external-error`, `external-unavailable`, `ledger-write` and `ledger-scope`, listed in category `tx` of the checker rule ids beside the FastChecker's category `fast`, per [[tg.md/adr/0035-typing-violations-and-rule-ids]].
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
`metastrudel-tx` SHALL compose the tx guard (rules `ledger-write`, `ledger-scope`, `external-shape`, `external-predicate`, `external-unavailable`; source `checker("tx")`), the FastChecker and the ElpiChecker into the one Checker given to `kernel::commit`, in that order, returning the first non-empty result without running later parts. Violations SHALL keep their part's source.
Verification: proof (`txCheck_nil_iff`); integration.

#### Scenario: FastChecker violation short-circuits
- **WHEN** a commit breaks a `card` rule and also raises an obligation whose checking predicate would fail
- **THEN** the violation set holds only the FastChecker's `card` violation, and the ElpiChecker is not called

#### Scenario: Sources are kept
- **WHEN** a commit passes the FastChecker and fails one External obligation
- **THEN** the violation's source is `checker("elpi")`, not the name of the composed Checker

### Requirement: Composition stays in the Checker step
The composed Checker SHALL run only in the Checker step of [[openspec:store#Commit order is fixed by the kernel]], and SHALL NOT run, repeat or reorder the kernel checks. A commit it accepts SHALL conform in every affected Context, with commit-mode External predicates judged by the ElpiChecker. It SHALL be sound and not complete: it rejects when any deferred commit-mode obligation fails.
Verification: proof (`deferred_cover`, `txCheck_sound`, `txCheck_complete`); integration.

#### Scenario: Kernel violation skips the composition
- **WHEN** a commit breaks a kernel rule and also raises an obligation whose checking predicate would fail
- **THEN** the violation set holds only the kernel violation, and no part of the composed Checker is called

### Requirement: Missing ElpiChecker fails closed
When a store is opened without the lean-elpi reasoner, the composed Checker SHALL report each commit-mode obligation, and each `external` Link whose `external-predicate` check the commit needs, as an `external-unavailable` violation from `checker("tx")`, and offline obligations SHALL stay pending. A commit that raises no commit-mode obligation and needs no `external-predicate` check SHALL be unaffected.
Verification: proof (`txCheck_nil_iff`); integration.

#### Scenario: No reasoner
- **GIVEN** a store opened without the lean-elpi reasoner
- **WHEN** a commit raises one obligation of mode `commit 1000`
- **THEN** the commit is rejected with one `external-unavailable` violation

#### Scenario: No reasoner to load a checking predicate
- **GIVEN** a store opened without the lean-elpi reasoner
- **WHEN** a commit asserts an `external` Link in mode `offline 1000000`
- **THEN** the commit is rejected with one `external-unavailable` violation naming the `external` Link and the checking predicate

### Requirement: Offline obligations do not block commit
An obligation of mode `offline N` SHALL NOT be judged at commit and SHALL NOT cause a violation. After the commit it SHALL be judged by the offline checker, which records a Verdict in the Ledger.
Verification: proof (`elpiViolations_nil_iff`); integration.

#### Scenario: Offline predicate is deferred
- **GIVEN** Audited with the External predicate fullAudit in mode `offline 1000000`, where fullAudit fails for report9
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
- **AND** ids 40967 to 40975 are chk:judgedAt (Time), chk:outcome (Str), chk:steps (Int), chk:stepLimit (Int), chk:engine (Str), chk:certificate (Bytes), chk:note (Str), chk:mode (Str) and chk:frameDigest (Bytes), of declared type Attribute

### Requirement: Verdict records
A Verdict SHALL be an Atom of type chk:Verdict homed in chk:Ledger, valid from the minimum Timestamp, with exactly one Link each of chk:carrier, chk:subject, chk:context, chk:refined, chk:predicate, chk:judgedAt, chk:outcome, chk:steps, chk:stepLimit, chk:engine and chk:frameDigest, at most one chk:certificate and chk:note, all homed in chk:Ledger. This SHALL hold for every live Verdict after each drain; in between, a cascade may orphan one.
Verification: differential.

#### Scenario: Verdict on a Value
- **WHEN** the offline checker records a Verdict for an obligation whose subject is Str "nope", carried by alice's `email` Link
- **THEN** the Verdict's chk:carrier Link points to alice's `email` Link, and its chk:subject Link has the object Str "nope"

### Requirement: Verdict values
A Verdict's chk:judgedAt SHALL be the transaction time of the view it was judged in, its chk:frameDigest the frame digest of the obligation's judging view in that view, its chk:outcome one of `holds`, `certified`, `fails`, `budget`, `error` and `cert-rejected`, its chk:steps the steps used, its chk:stepLimit the budget N of the obligation's mode `offline N`, and its chk:engine the lean-elpi and Lean versions.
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
A Verdict SHALL be current when the frame digest of its obligation's judging view at the last commit equals its chk:frameDigest, and stale otherwise ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]). Currency SHALL read no earlier view, so compaction cannot change it. An obligation SHALL be pending when it is live, of mode `offline N`, and has no current Verdict with a complete Link set.
Verification: proof (`current_check_iff`, `current_sound`, `drain_quiescent`); unit; differential.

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

#### Scenario: Compaction does not make a stale Verdict current
- **GIVEN** a Verdict judged at transaction time 10 for an obligation in team42, and a commit at time 20 that retracts a Member of team42
- **WHEN** the store is compacted to horizon 30
- **THEN** the Verdict is stale, and the obligation is pending

#### Scenario: A current but incomplete Verdict settles nothing
- **GIVEN** a current Verdict for an obligation in team42
- **WHEN** a Ledger commit asserts a second `chk:steps` Link on that Verdict, so its Link set is not complete (each required Link type once, `chk:certificate` and `chk:note` at most once)
- **THEN** the obligation is pending, and one drain replaces the Verdict and leaves nothing pending

### Requirement: Ledger commits keep Verdicts current
The offline checker SHALL write the Ledger only in Ledger commits. A Ledger commit SHALL assert only Atoms of type `chk:Verdict` homed in chk:Ledger, and Links of a Verdict homed there whose subject is homed there; it SHALL retract only Elements homed there. A Ledger commit with any other operation SHALL be rejected with `ledger-scope`. A Ledger commit SHALL leave every judging view of another Context unchanged.
Verification: proof (`ledger_commit_keeps_frames`); unit; differential.

#### Scenario: Recording a Verdict does not re-trigger it
- **WHEN** the offline checker records a Verdict for an obligation in team42
- **THEN** that Verdict is current, and no obligation becomes pending

#### Scenario: A Ledger commit cannot reach into another Context
- **WHEN** a Ledger commit asserts a Membership, homed in chk:Ledger, of an Atom in team42
- **THEN** the commit is rejected with one `ledger-scope` violation naming that Membership

### Requirement: The Ledger is written only by the offline checker
A client commit SHALL be rejected with `ledger-write` if it asserts an Element homed in chk:Ledger, asserts a Link whose subject or object is homed in chk:Ledger, retracts an Atom homed there, or retracts a Link homed there whose subject and object the delta does not retract. A cascade from retracting the Element a Verdict Link points to SHALL be allowed.
Verification: proof (`ledger_isolated`); differential; integration.

#### Scenario: Forged Verdict
- **WHEN** a client commit asserts an Atom of type chk:Verdict homed in chk:Ledger
- **THEN** the commit is rejected with one `ledger-write` violation naming that Atom

#### Scenario: Client Link to a Verdict
- **GIVEN** a live Verdict for an obligation in team42
- **WHEN** a client commit asserts, homed in team42, a Link whose object is that Verdict, or a Membership Link from team42 to it
- **THEN** the commit is rejected with one `ledger-write` violation naming that Link

#### Scenario: Retracting a judged element
- **GIVEN** a Verdict whose chk:carrier Link points to report9
- **WHEN** a client commit retracts report9
- **THEN** the commit succeeds, and the cascade retracts the chk:carrier Link

### Requirement: Offline judgment
The offline checker SHALL judge each pending obligation as of the last commit, with the step limit N of its mode `offline N` and no deadline, outside the store's write transaction, and SHALL record the result in a Ledger commit that retracts the obligation's previous live Verdict.
Verification: differential; integration (writers are not blocked while a judgment runs).

#### Scenario: Stale Verdict is replaced
- **GIVEN** a stale Verdict with outcome `fails` for report9's obligation, and report9 has since been fixed
- **WHEN** the offline checker drains
- **THEN** the old Verdict is retracted, and a new current Verdict with outcome `holds` is live

#### Scenario: Raising the offline limit re-judges
- **GIVEN** a current Verdict with outcome `budget` for fullAudit in mode `offline 1000000`
- **WHEN** a commit replaces the mode by Str "offline 2000000"
- **THEN** the obligation in mode `offline 2000000` is pending, and the old Verdict is retracted as orphaned at the next drain

### Requirement: Stale results are recorded
A result whose obligation became stale while it was judged SHALL still be recorded, with the frame digest of the view it was judged in, so it is stale on arrival and the obligation stays pending. A judgment SHALL be cancelled only at shutdown or when its obligation is no longer live.
Verification: integration.

#### Scenario: Stale on arrival is recorded
- **GIVEN** a judgment of report9's obligation in team42 is running as of transaction time t
- **WHEN** a client commit adds a Member to team42 before the judgment ends
- **THEN** the Verdict is recorded with chk:judgedAt t and is stale, and the obligation is judged again

### Requirement: Offline checker drains to quiescence
The offline checker SHALL retract every live Verdict whose obligation is no longer live. With no client commit, the Ledger SHALL reach a state in which every live offline obligation has exactly one live Verdict, that Verdict is current, and no live Verdict lacks a live obligation.
Verification: proof (`drain_quiescent`); differential.

#### Scenario: Orphan Verdict is retracted
- **GIVEN** a live Verdict for an obligation in team42, after which team42's `conforms_to` Link is retracted
- **WHEN** the offline checker drains
- **THEN** that Verdict is retracted

### Requirement: Pending obligations are recomputed
The offline checker SHALL keep no state that outlives its process. On store open the pending set SHALL be recomputed from the graph, so a restart loses no obligation and does not judge again one with a current Verdict. A cancelled judgment, and a judgment ended by an infrastructure fault, SHALL leave its obligation pending.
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
`metastrudel-tx` SHALL list, over any read view, the Verdicts filtered by Context, carrier, checking predicate or outcome, each marked current or stale with its steps used and step limit, and the pending obligations. Verdicts SHALL also be visible to ordinary queries as Data in the scope chk:Ledger.
Verification: integration.

#### Scenario: List failing Verdicts
- **GIVEN** current Verdicts in team42 with outcomes `holds`, `fails` and `budget`
- **WHEN** a client lists the Verdicts of team42 whose outcome is neither `holds` nor `certified`
- **THEN** it gets the `fails` and the `budget` Verdicts, each marked current

#### Scenario: Verdicts by ordinary query
- **WHEN** a stored query matches Atoms of type chk:Verdict in the scope chk:Ledger
- **THEN** it returns every visible Verdict

### Requirement: Check monitoring
Each pending obligation SHALL be listed with its pending age: the last commit's transaction time minus the chk:judgedAt of its latest Verdict, or minus its carrier's transaction start when it has none. Each commit's result SHALL report, for every commit-mode obligation judged, its outcome and steps used, including those that hold.
Verification: integration.

#### Scenario: Steps of a passing commit-mode obligation
- **WHEN** a commit raises an obligation of mode `commit 1000` that holds after 900 steps
- **THEN** the commit succeeds, and its result reports that obligation with outcome `holds` and 900 steps used

#### Scenario: Pending age
- **GIVEN** report9's obligation has a Verdict judged at transaction time 10 that became stale
- **WHEN** a client lists pending obligations after a commit at time 25
- **THEN** report9's obligation is listed with pending age 15

### Requirement: Typing in queries ignores Verdicts
After this change the typing predicate `of` SHALL keep judging every External predicate as not holding, for every mode and whatever Verdicts exist, so a query never sees a type that needs an External predicate; a query that needs judgments reads the Ledger, per [[tg.md/adr/0071-of-is-fail-closed-after-m6]].
Verification: differential (the Rust `Typer` against Lean `of` on stored External predicates).

#### Scenario: A holding Verdict does not type a query answer
- **GIVEN** report9 of declared type Audited, Member of team42, with a current Verdict of outcome `holds`
- **WHEN** a query in scope team42 asks `of report9 Audited`
- **THEN** it has no answer, and `of report9 Report` has one

### Requirement: LF checking predicates
A checking predicate declared in an LF signature SHALL use only the LF fragment (no `not`, cut, CHR or side effect), SHALL read the graph only through the fact judgments (`el`, `link`, `member`) and Value comparisons of the shipped LF prelude, and SHALL be stored, declarations and clauses, as stored-query Elements in its home.
Verification: differential (codec round trip of LF declarations); unit.

#### Scenario: LF predicate proves a judgment
- **GIVEN** an LF checking predicate `audited` whose constructors say "has an approver who is a Member"
- **WHEN** it is judged offline for report9, which has such an approver
- **THEN** it succeeds with a proof term whose leaves are fact judgments

### Requirement: Certificate content
When an LF checking predicate holds offline, the offline checker SHALL build a Certificate holding the obligation, the transaction time judged at, the frame digest, the sorted, duplicate-free facts the proof uses, the Lean declarations lean-elpi exports for the LF signature (which do not depend on the facts), and the exported proof term, in a canonical byte encoding.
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
A Certificate SHALL state as a Lean Prop that the checking predicate's judgment for the subject in Context M is derivable in the families lean-elpi exports, with fact judgments read as exactly the listed facts, built by the total functions `mkEdb` and `mkStatement` of `Cert/Base.lean`. The facts SHALL hold (`factsIn`) in the Certificate's Frame, per [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]].
Verification: proof (`factsIn_iff`, `mkEdb_ctors`); differential.

#### Scenario: Fact outside the judging view
- **WHEN** a Certificate lists a fact about an Element that is not in the judging view as of its transaction time
- **THEN** `factsIn` returns false, and the Certificate is rejected

### Requirement: Certificates are checked by the Lean kernel
A Certificate SHALL count as checked only when, in a fresh Lean environment importing only `Init` and `Metastrudel.Cert.Base`, its declarations equal those re-exported from the checking predicate as decoded from its Frame, the Lean kernel accepts `mkEdb` of its facts, the declarations and the proof term as a proof of `mkStatement`, and `factsIn` holds on its Frame.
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

### Requirement: Certificate frame
A Certificate's Frame SHALL be its judging view at the last commit when that digest equals the Certificate's, and otherwise its judging view as of its transaction time, whose digest must equal the Certificate's. When that time is below the compaction horizon and the current digest differs, the check SHALL report `unverifiable`, never pass or fail ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]).
Verification: integration.

#### Scenario: Certificate below the horizon
- **GIVEN** a stale `certified` Verdict judged at transaction time 10, and a store compacted to horizon 30
- **WHEN** its Certificate is checked
- **THEN** the check reports `unverifiable`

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
Replaying the history of a never-compacted store on a fresh store with the same lean-elpi and Lean versions and a deterministic clock SHALL give the same commit outcomes and violation sets, and after a final drain the same live Verdicts up to Verdict ids and chk:judgedAt (Certificates compared without their transaction time). Verdicts SHALL record the engine versions.
Verification: differential.

#### Scenario: Replay gives equal Ledgers
- **WHEN** a recorded sequence of client commits from an uncompacted store is replayed on a fresh store, with different slice sizes and drain interleavings, and both offline checkers drain to quiescence
- **THEN** the live Verdicts of the two stores, with ids and chk:judgedAt removed, are equal

### Requirement: Lean reference for certified checking
metastrudel-ref SHALL implement obligation judging on lean-elpi, the checking violations, the composition, currency, `drain` and Certificate building, in `serve` mode and as vectors. The Rust ElpiChecker, `metastrudel-tx` and the offline checker SHALL agree with it on every vector and on generated sequences.
Verification: differential (proptest).

#### Scenario: Divergence is captured
- **WHEN** a generated sequence gives different checking violations in Rust and in metastrudel-ref
- **THEN** the test fails and prints the shrunk sequence as a vector that replays the divergence

### Requirement: The mode Link alone states the mode
The mode of an External predicate SHALL be the object of the one live `chk:mode` Link on its `external` Link, and `commit 0` when there is none, more than one, or it does not parse. No other Link, and no order of the live Links, SHALL affect it.
Verification: proof (`obligations_affected`); unit.

#### Scenario: A note that reads like a mode
- **GIVEN** an `external` Link with a `chk:mode` Link "offline 100" and a `chk:note` Link "commit 1000"
- **WHEN** a commit retracts the `chk:mode` Link and asserts it again unchanged
- **THEN** the obligations on that predicate still have mode `offline 100`
