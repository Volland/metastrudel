# Spec Delta

## MODIFIED Requirements

### Requirement: Prelude
The store SHALL contain, from creation, every Element of the Meta prelude in [[kernel-invariants#^prelude-table]], with the fixed id, shape, declared type, home and intervals given there. From M1 the table includes the refinement predicate Link types ([[tg.md/adr/0037-value-refinement-link-types]]).
Verification: proof (`prelude_wf`, by decision); unit (the Rust table is generated from the prelude vector file that metastrudel-ref writes from the Lean table).

#### Scenario: Fresh store has the prelude
- **WHEN** a new store is opened
- **THEN** every prelude Element is readable by its fixed id with the declared type and home in the table

#### Scenario: Root is its own home
- **WHEN** Root is read
- **THEN** its home is Root

#### Scenario: Refinement predicate link types are in the prelude
- **WHEN** a new store is opened
- **THEN** ids 29 to 33 are the Atoms `min_value`, `max_value`, `one_of`, `length` and `pattern`, of declared type LinkType and home Root, and id 34 is reserved until M6 (no Element has it before then)

### Requirement: Meta link shapes
A client Link whose declared type is a prelude link type, a descendant of Membership or a Parameter SHALL have the subject and object kinds listed in [[kernel-invariants#^meta-shape]], which from M1 has rows for the refinement predicate Link types. Otherwise the commit SHALL be rejected with rule `meta-shape`.
Verification: proof (`metaShape_check_iff`); differential (one vector per row of the table).

#### Scenario: Key mark to a value
- **WHEN** a `key` Link from Money to the Str "amount" is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Membership from a non-context
- **WHEN** a Membership Link from alice, of type Person, to bob is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Subtyping a classifier type
- **WHEN** a client asserts `MyType sub_of Type`
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Malformed cardinality
- **WHEN** a `card` Link from owner to the Str "2..1" is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Unparsable pattern
- **WHEN** a `pattern` Link from Code to the Str "[a-" is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Predicate on a link type
- **WHEN** a `min_value` Link from the link type name to Int 0 is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Element as a bound
- **WHEN** a `max_value` Link from Age to the Atom alice is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link
