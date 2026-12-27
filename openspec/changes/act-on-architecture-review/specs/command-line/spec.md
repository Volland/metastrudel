# command-line

## MODIFIED Requirements

### Requirement: Import is one checked commit
An import SHALL assert everything in one commit judged by the TxChecker as a client's, or change nothing. A failure SHALL name the line for a fault in the file (the first line that cannot be read, or else the first with a wrong name), and every Violation, with names where they are known, for a rejected commit.
Verification: e2e.

#### Scenario: A faulty last line changes nothing
- **WHEN** the last line of a file is not valid
- **THEN** the import fails and the store has no new commit

#### Scenario: A violation changes nothing
- **WHEN** the TxChecker rejects what a file asserts
- **THEN** the import fails, prints the Violations, and the store has no new commit

#### Scenario: An import cannot write Verdicts
- **GIVEN** a library that has a name for the Ledger
- **WHEN** a file puts an atom in that context
- **THEN** the import fails with `ledger-write`, and the store has no new commit
