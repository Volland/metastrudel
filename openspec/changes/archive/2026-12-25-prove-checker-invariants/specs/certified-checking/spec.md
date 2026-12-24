## MODIFIED Requirements

### Requirement: Ledger commits keep Verdicts current
The offline checker SHALL write the Ledger only in Ledger commits. A Ledger commit SHALL assert only Atoms of type `chk:Verdict` homed in chk:Ledger, and Links of a Verdict homed there whose subject is homed there; it SHALL retract only Elements homed there. A Ledger commit with any other operation SHALL be rejected with `ledger-scope`. A Ledger commit SHALL leave every judging view of another Context unchanged.
Verification: proof (`ledger_commit_keeps_frames`); unit; differential.

#### Scenario: Recording a Verdict does not re-trigger it
- **WHEN** the offline checker records a Verdict for an obligation in team42
- **THEN** that Verdict is current, and no obligation becomes pending

#### Scenario: A Ledger commit cannot reach into another Context
- **WHEN** a Ledger commit asserts a Membership, homed in chk:Ledger, of an Atom in team42
- **THEN** the commit is rejected with one `ledger-scope` violation naming that Membership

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

## ADDED Requirements

### Requirement: The mode Link alone states the mode
The mode of an External predicate SHALL be the object of the one live `chk:mode` Link on its `external` Link, and `commit 0` when there is none, more than one, or it does not parse. No other Link, and no order of the live Links, SHALL affect it.
Verification: proof (`obligations_affected`); unit.

#### Scenario: A note that reads like a mode
- **GIVEN** an `external` Link with a `chk:mode` Link "offline 100" and a `chk:note` Link "commit 1000"
- **WHEN** a commit retracts the `chk:mode` Link and asserts it again unchanged
- **THEN** the obligations on that predicate still have mode `offline 100`
