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
