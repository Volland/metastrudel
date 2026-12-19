## ADDED Requirements

### Requirement: Open proofs are tracked
A Lean statement of the reasoning semantics that is not proved SHALL be a `sorry` counted in `lean/.sorry-baseline`, and the build SHALL fail when the count grows or an `axiom` is declared under `lean/Metastrudel` ([[tg.md/adr/0020-identifier-space]]). Each open statement SHALL be listed with the lemma it misses, and tests SHALL cover its behaviour.
Verification: unit (`scripts/sorry-count.sh`).

#### Scenario: The sorry count cannot grow unnoticed
- **GIVEN** a baseline of 5 and a new `sorry` in `lean/Metastrudel`
- **WHEN** `scripts/sorry-count.sh` runs
- **THEN** it fails and names the count and the baseline

#### Scenario: An axiom is refused
- **WHEN** a file under `lean/Metastrudel` declares an `axiom`
- **THEN** `scripts/sorry-count.sh` fails and prints the declaration
