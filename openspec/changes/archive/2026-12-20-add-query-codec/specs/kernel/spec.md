## MODIFIED Requirements

### Requirement: Prelude
The store SHALL contain, from creation, every Element of the Meta prelude in [[kernel-invariants#^prelude-table]], with the fixed id, shape, type, home and intervals given there (from M1 including the refinement predicate Link types, [[tg.md/adr/0037-value-refinement-link-types]]), then every Element of the shipped vocabularies (`q:` from M2, `chk:` from M6); their Layer follows [[kernel-invariants#^layer-fn]] from its second case.
Verification: proof (`prelude_wf`, `base_wf`); unit.

#### Scenario: Fresh store has the prelude
- **WHEN** a new store is opened
- **THEN** every prelude Element is readable by its fixed id with the declared type and home in the table

#### Scenario: Root is its own home
- **WHEN** Root is read
- **THEN** its home is Root

#### Scenario: Refinement predicate link types are in the prelude
- **WHEN** a new store is opened
- **THEN** ids 29 to 33 are the Atoms `min_value`, `max_value`, `one_of`, `length` and `pattern`, of declared type LinkType and home Root, and id 34 is reserved until M6 (no Element has it before then)

#### Scenario: External predicate link type is in the prelude
- **WHEN** a new store is opened
- **THEN** id 34 is the Atom `external`, of declared type LinkType and home Root

#### Scenario: Fresh store has the shipped vocabularies
- **WHEN** a new store is opened
- **THEN** `q:Program` is readable by id 32769 with declared type Type and home Root, and its Layer is Schema

### Requirement: Closed Meta
Clients SHALL NOT retract an Element of the reserved range `[0, 65,536)` (a prelude Element or a shipped vocabulary Element), assert an Element with an id in the reserved range, or assert a Link whose subject is in the reserved range. Each SHALL be rejected with rule `prelude`. See [[kernel-invariants#^prelude]].
Verification: proof (`prelude_check_iff`); differential.

#### Scenario: Prelude cannot be retracted
- **WHEN** a transaction retracts the prelude type Context
- **THEN** the commit fails with a `prelude` violation

#### Scenario: Shipped vocabulary cannot be retracted
- **WHEN** a transaction retracts `q:Call`
- **THEN** the commit fails with a `prelude` violation naming `q:Call`

#### Scenario: Meta cannot be extended
- **WHEN** a client asserts a `sub_of` Link from Node to Edge
- **THEN** the commit fails with a `prelude` violation naming the Link

#### Scenario: Shipped vocabulary cannot be extended
- **WHEN** a client asserts a `domain` Link whose subject is `q:arg`
- **THEN** the commit fails with a `prelude` violation naming the Link

#### Scenario: Reserved id
- **WHEN** a client asserts an Atom with id 500
- **THEN** the commit fails with a `prelude` violation
