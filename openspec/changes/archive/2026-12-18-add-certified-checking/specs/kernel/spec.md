# Spec Delta

## MODIFIED Requirements

### Requirement: Prelude
The store SHALL contain, from creation, every Element of the Meta prelude in [[kernel-invariants#^prelude-table]], with the fixed fields given there (from M1 the refinement predicate Link types, from M6 `external` at id 34, [[tg.md/adr/0064-external-predicates-are-prelude-links]]), then every Element of the shipped vocabularies (`q:` from M2, `chk:` from M6); their Layer follows [[kernel-invariants#^layer-fn]] from its second case.
Verification: proof (`prelude_wf`, `base_wf`); unit.

#### Scenario: Fresh store has the prelude
- **WHEN** a new store is opened
- **THEN** every prelude Element is readable by its fixed id with the declared type and home in the table

#### Scenario: Root is its own home
- **WHEN** Root is read
- **THEN** its home is Root

#### Scenario: Refinement predicate link types are in the prelude
- **WHEN** a new store is opened
- **THEN** ids 29 to 33 are the Atoms `min_value`, `max_value`, `one_of`, `length` and `pattern`, of declared type LinkType and home Root

#### Scenario: External predicate link type is in the prelude
- **WHEN** a new store is opened
- **THEN** id 34 is the Atom `external`, of declared type LinkType and home Root

#### Scenario: Fresh store has the shipped vocabularies
- **WHEN** a new store is opened
- **THEN** `q:Program` is readable by id 32769 with declared type Type and home Root, and its Layer is Schema
- **AND** `chk:Ledger` is readable by id 40960, an Atom of declared type Context with home Root
