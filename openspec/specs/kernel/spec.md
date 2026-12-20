# kernel Specification

## Purpose

Defines Metastrudel's kernel data model: Elements in two shapes, Values, identity, Layers and the prelude, home and membership, and the invariants every store and checker must uphold. The Lean specification is normative, and Rust must agree with it. The kernel rules are listed once, in `tg.md/kernel-invariants.md`; requirements here cite a rule by its id and add the scenarios that test it.

## Requirements

### Requirement: Element shapes
Every stored Element SHALL be exactly one of two shapes. An Atom has neither subject nor object. A Link has both a subject (an Element id) and an object (an Element id or a Value). Every Element SHALL carry an id, a home Context, a declared type, a valid interval and a transaction interval. The Rust type SHALL make a subject without an object unrepresentable, as the Lean type does.
Verification: proof (the shape is enforced by the Lean type `Option (Id × Term)`); differential for the Rust codec.

#### Scenario: Bytes with a subject and no object are rejected
- **WHEN** a byte string that encodes a subject but no object is decoded
- **THEN** decoding fails, and no Element is produced

#### Scenario: Atom round-trips with its fields
- **GIVEN** an Atom with id, home, declared type, valid and transaction intervals
- **WHEN** it is written and read back
- **THEN** every field is identical and it has no subject or object

### Requirement: Primitive values
A Value SHALL be of exactly one of eight Primitives, ranked Bool, Int, Dec, Str, Bytes, Time, Duration, Iri. Values of different Primitives SHALL never be equal, and SHALL be totally ordered by that rank and then by value. A Value outside the bounds listed in [[kernel-invariants#^malformed]] SHALL be rejected with rule `malformed`.
Verification: proof (`Value` DecidableEq and order lemmas); differential for the Rust order and bounds.

#### Scenario: No cross-primitive equality
- **WHEN** Int 1 is compared with Dec 1.0
- **THEN** they are not equal, and a value lookup for one never returns the other

#### Scenario: Ordering by primitive first
- **WHEN** a list of mixed-primitive Values is sorted
- **THEN** every Bool comes before every Int, every Int before every Dec, and so on in the stated rank

#### Scenario: Dec has one form
- **WHEN** Dec 1.50 and Dec 1.5 are constructed, and Dec 0.00 and Dec 0
- **THEN** each pair is the same Value with the same bytes

#### Scenario: Out-of-bounds value is rejected
- **WHEN** a Link whose object is a Str of 1,048,577 bytes, or a Dec with scale 29, is asserted
- **THEN** the commit fails with a `malformed` violation naming the Link

### Requirement: Canonical byte encoding
Every Element SHALL have exactly one canonical byte encoding. Decoding an encoding SHALL return the original Element, and any byte string that is not a canonical encoding SHALL be rejected, including invalid UTF-8, a non-normalised Dec and trailing bytes.
Verification: proof (`decode_encode_bytes`, and canonicity: `encode (decode b) = b` whenever decode succeeds); differential (Rust bytes equal Lean bytes on vectors); fuzz on the Rust decoder.

#### Scenario: Round trip
- **WHEN** any Element is encoded and the bytes are decoded
- **THEN** the result equals the original Element

#### Scenario: Non-canonical bytes rejected
- **WHEN** a byte string with a trailing byte, a Dec mantissa with a trailing zero, or invalid UTF-8 in a Str is decoded
- **THEN** decoding fails

### Requirement: Identity encoding is versioned apart from storage
Content ids SHALL be computed over the identity encoding `metastrudel/v1`, which fixes the bytes of ids and Values used in hashing. A change of the storage encoding version SHALL NOT change any content id.
Verification: unit (golden content ids pinned in the vector corpus); differential.

#### Scenario: Golden ids are stable
- **WHEN** the content ids of the pinned golden Elements are recomputed
- **THEN** they equal the ids recorded in the corpus

### Requirement: Versions and liveness
An id SHALL have zero or more versions, whose transaction intervals are pairwise disjoint. An Element is live when it has a version whose transaction interval is open. Valid time SHALL play no part in liveness. Kernel checks SHALL judge the live Elements of the state after the delta.
Verification: proof (`WF` includes version disjointness, preserved by `commit_preserves_wf`); differential.

#### Scenario: Future-valid element is live
- **WHEN** an Atom is asserted with a valid interval that starts next year
- **THEN** it is live, and it counts for type-in-use and home-in-use

#### Scenario: Retracted element is not live
- **WHEN** alice is retracted
- **THEN** alice is not live, and her version remains with a closed transaction interval

### Requirement: Id uniqueness
At most one version of an id SHALL be live. Asserting an id that is live before the delta and not retracted by it, or asserting one id twice with different fields in one delta, SHALL be rejected with rule `duplicate-id`. Asserting a live content-addressed Element with identical home, declared type, subject, object and key content SHALL be a no-op. See [[kernel-invariants#^duplicate-id]].
Verification: proof (`duplicateId_check_iff`, and uniqueness as part of `WF`); differential.

#### Scenario: Reusing a live fresh id is rejected
- **WHEN** an Atom is asserted with the id of a live Atom
- **THEN** the commit fails with a `duplicate-id` violation naming that id

#### Scenario: Same content asserted later is a no-op
- **GIVEN** €5 live in home shop, asserted at t1 without a valid interval
- **WHEN** €5 is asserted in shop again at t2, without a valid interval
- **THEN** the commit succeeds, the assert is reported as a no-op, and the store holds one live version of €5

#### Scenario: Two different elements with one id in one delta
- **WHEN** a delta asserts two Atoms with the same id and different declared types
- **THEN** the commit fails with a `duplicate-id` violation

### Requirement: Re-assertion creates a version
An id whose versions are all retracted, or whose live version the same delta retracts, MAY be asserted again. The new version SHALL have the same home, declared type, subject and object as every earlier version; otherwise the commit SHALL be rejected with rule `no-update`. See [[kernel-invariants#^no-update]].
Verification: proof (`noUpdate_check_iff`, `apply_preserves_fields`); differential.

#### Scenario: Retracted content can be asserted again
- **GIVEN** €5 asserted in home shop and later retracted
- **WHEN** €5 is asserted in shop again
- **THEN** the commit succeeds, the id is the same, and the id has two versions with disjoint transaction intervals

#### Scenario: Valid-time correction keeps identity
- **WHEN** one delta retracts alice and asserts alice with the same id, home and declared type and a different valid interval
- **THEN** the commit succeeds, and alice has the new valid interval in views after the commit and the old one in views before it

#### Scenario: A version may not change fields
- **GIVEN** alice of type Person, retracted
- **WHEN** alice's id is asserted with declared type Robot
- **THEN** the commit fails with a `no-update` violation naming alice

### Requirement: Id kinds
An Atom of a key-marked type and every key Link SHALL have an id with bit 127 set. Every other client Element SHALL have an id outside the reserved range with bit 127 clear. Otherwise the commit SHALL be rejected with rule `id-kind`. The kernel SHALL NOT trust uniqueness: it enforces it through `duplicate-id`. See [[kernel-invariants#^id-kind]].
Verification: proof (`idKind_check_iff`); differential.

#### Scenario: Squatting a content id is rejected
- **GIVEN** the content id c that €5 would have in home shop
- **WHEN** an Atom of the fresh-id type Person is asserted with id c
- **THEN** the commit fails with an `id-kind` violation naming the Atom

#### Scenario: Content id with the top bit clear is rejected
- **WHEN** an Atom of type Money is asserted with an id whose bit 127 is clear
- **THEN** the commit fails with an `id-kind` violation naming the Atom

### Requirement: Fresh identity
An id generator SHALL return ids above the reserved range, with bit 127 clear, that strictly increase within that generator.
Verification: unit and property tests (monotonicity, range and top bit over generated batches, including many ids in one millisecond).

#### Scenario: Two asserts get different ids
- **WHEN** two Atoms with identical fields are built with ids from one generator
- **THEN** the second id is greater than the first, and both have bit 127 clear

### Requirement: Key marks
A type T SHALL be content-addressed exactly when a live `key` Link (a mark, which MAY carry a `card` Link) has T as its subject. Marks SHALL NOT be inherited through `sub_of`. Rule `key-mark` SHALL reject changing a mark on T, or its `card`, while T has an instance in any version, and asserting a mark T → L while L types a live non-key Link. See [[kernel-invariants#^key-mark]].
Verification: proof (`keyMark_check_iff`); differential.

#### Scenario: Marking a type with instances is rejected
- **GIVEN** a live Atom of type Money
- **WHEN** a key mark from Money to a Link type is asserted or retracted
- **THEN** the commit fails with a `key-mark` violation naming the mark and Money

#### Scenario: Marking a link type in use elsewhere is rejected
- **GIVEN** a live Link of type L whose subject is not of type T, and T with no instances
- **WHEN** a key mark from T to L is asserted
- **THEN** the commit fails with a `key-mark` violation naming the mark and T

#### Scenario: Marks stay fixed after instances are retracted
- **GIVEN** €5 of type Money, retracted, and no live Money
- **WHEN** Money's key mark to currency is retracted
- **THEN** the commit fails with a `key-mark` violation

#### Scenario: Subtype does not inherit marks
- **GIVEN** Money key-marked with amount, and Price `sub_of` Money with no marks
- **WHEN** an Atom of type Price is asserted with a fresh id
- **THEN** the commit succeeds

### Requirement: Content-addressed identity
An Atom of a content-addressed type and every key Link SHALL carry the id that [[kernel-invariants#^key-hash]] computes, which covers key Links on key Links recursively. Such an Atom and its key Links SHALL have the valid interval `[min Timestamp, ∞)`, which is also their default, and a key Link SHALL have its subject's home. Anything else SHALL be rejected with rule `key-hash`.
Verification: proof (`contentId_perm`, `keyHash_check_iff`); differential for the Rust hash.

#### Scenario: Equal content in one home is one element
- **GIVEN** a content-addressed type Money with key Links amount and currency
- **WHEN** €5 is asserted twice in the same home, in two commits
- **THEN** both asserts carry the same id, the second is a no-op, and the store holds one live Element

#### Scenario: A value is timeless
- **WHEN** €5 is asserted without a valid interval
- **THEN** its valid interval and those of its key Links are `[min Timestamp, ∞)`, and a Link valid from 2020 may have €5 as its object

#### Scenario: A bounded value is rejected
- **WHEN** €5 is asserted with a valid interval from March
- **THEN** the commit fails with a `key-hash` violation naming €5

#### Scenario: Same content in another home is another element
- **WHEN** €5 is asserted in two different home Contexts
- **THEN** the two ids differ

#### Scenario: Key-link order does not matter
- **WHEN** the same key Links are supplied in different orders
- **THEN** the computed id is the same

#### Scenario: A key link on a key link changes the id
- **GIVEN** a type Call key-marked with arg, and arg key-marked with pos
- **WHEN** one Call has arg Links to x with pos 1 and to y with pos 2, and another has arg Links to x with pos 2 and to y with pos 1
- **THEN** the two Calls have different ids, and so do their arg Links

#### Scenario: Wrong id is rejected
- **WHEN** an Atom of type Money is asserted with an id that is not the computed id
- **THEN** the commit fails with a `key-hash` violation naming the Atom

#### Scenario: Key link in another home is rejected
- **WHEN** a key Link is asserted with a home different from its subject's home
- **THEN** the commit fails with a `key-hash` violation naming the Link

### Requirement: Key-link counts
An instance of a content-addressed type SHALL have, for each key mark on its type, a number of key Links within the mark's `card`, or exactly one when the mark has none. A Link whose type is key-marked SHALL be a key Link of its subject. Otherwise the commit SHALL be rejected with rule `key-hash`. See [[kernel-invariants#^key-hash]].
Verification: proof (`keyHash_check_iff`); differential.

#### Scenario: A missing key link is rejected
- **GIVEN** Money key-marked with amount and currency, neither mark carrying a `card`
- **WHEN** a Money Atom is asserted with an amount Link and no currency Link
- **THEN** the commit fails with a `key-hash` violation naming the Atom

#### Scenario: A counted mark allows many key links
- **GIVEN** Call key-marked with arg, the mark carrying `card` `0..*`
- **WHEN** a Call with three arg Links is asserted
- **THEN** the commit succeeds

#### Scenario: A marked link outside its key position is rejected
- **GIVEN** arg key-marked on Call only
- **WHEN** an arg Link is asserted on an Atom of type Person
- **THEN** the commit fails with a `key-hash` violation naming the Link

### Requirement: Content id collisions are detected
Asserting a content id that already has a version with different key content SHALL be rejected with rule `id-collision`. No theorem SHALL assume that the hash is injective; laws about content ids are stated for graphs with no collision. See [[kernel-invariants#^id-collision]].
Verification: proof (`NoCollision` is part of `WF`; `idCollision_check_iff`); unit (a Rust test with an 8-bit hash injected to force collisions).

#### Scenario: Colliding content is rejected
- **GIVEN** a hash under which two different Money contents get the same id, and the first content live
- **WHEN** the second content is asserted
- **THEN** the commit fails with an `id-collision` violation naming the id

### Requirement: Key stability
A key Link SHALL be asserted only in the transaction that asserts its subject, and retracted only in a transaction that retracts its subject. A retract whose cascade would reach a key Link without its subject SHALL be rejected with rule `key-stable`. See [[kernel-invariants#^key-stable]].
Verification: proof (`keyStable_check_iff`); differential.

#### Scenario: Retracting a key link alone is rejected
- **WHEN** a transaction retracts the currency Link of a Money atom but not the atom
- **THEN** the commit fails with a `key-stable` violation naming both ids

#### Scenario: Retracting the object of a key link is rejected
- **GIVEN** a live Money atom whose currency key Link points at the Atom EUR
- **WHEN** a transaction retracts EUR and not the Money atom
- **THEN** the commit fails with a `key-stable` violation naming the key Link and the Money atom

#### Scenario: Adding a key link later is rejected
- **WHEN** a key Link is asserted on a Money atom that was asserted in an earlier transaction
- **THEN** the commit fails with a `key-stable` violation

### Requirement: Reference integrity
The declared type, the home, the subject and an Element object of an asserted Element SHALL each be live in the state after the delta, and the subject chain of a Link SHALL end at an Atom. Otherwise the commit SHALL be rejected with rule `dangling-ref`. See [[kernel-invariants#^dangling-ref]].
Verification: proof (`danglingRef_check_iff`); differential.

#### Scenario: Unknown subject
- **WHEN** a Link is asserted whose subject id has no live version and is not asserted in the same delta
- **THEN** the commit fails with a `dangling-ref` violation naming the Link

#### Scenario: Subject in the same delta
- **WHEN** one delta asserts an Atom and a Link on it, listed in either order
- **THEN** the commit succeeds

#### Scenario: Links that are each other's subject
- **WHEN** one delta asserts two Links, each with the other as its subject
- **THEN** the violation set is exactly one `dangling-ref` violation per Link, each naming the Link and its subject, and no `layer` violation

### Requirement: Layers
Every Element SHALL belong to exactly one Layer, derived and never stored, by the first case that applies among the ordered cases of [[kernel-invariants#^layer-fn]]. An Element that no case covers has no Layer.
Verification: proof (`layer` is a total function to `Option Layer`, and `layer_some_of_wf`: it is defined on every Element of a well-formed graph).

#### Scenario: Schema and Data atoms
- **GIVEN** Person is declared with type Type
- **WHEN** alice is declared with type Person
- **THEN** Person is Schema and alice is Data

#### Scenario: Atom of a Meta base type is Data
- **WHEN** team42 is declared with type Context
- **THEN** team42 is Data

#### Scenario: Link takes subject's layer
- **WHEN** a Membership Link has subject team42 (Data), and another has subject Team (a Signature)
- **THEN** the first Link is Data and the second is Schema

### Requirement: Layer rule
An Atom's declared type SHALL be an atom type and a Link's SHALL be a link type. For every Element outside Meta, the Layer of its declared type SHALL be strictly above its own. An Element with no Layer, or one that breaks this rule, SHALL be rejected with rule `layer`. See [[kernel-invariants#^layer]].
Verification: proof (`universe_strict`, `layer_check_iff`).

#### Scenario: Schema link type on a Schema subject is rejected
- **GIVEN** name declared with type Attribute, and Person declared with type Type
- **WHEN** a name Link with subject Person is asserted
- **THEN** the commit fails with a `layer` violation naming the Link

#### Scenario: Data element as a type is rejected
- **WHEN** an Atom is asserted whose declared type is alice
- **THEN** the commit fails with a `layer` violation

#### Scenario: Link type as an atom's type is rejected
- **WHEN** an Atom is asserted whose declared type is the Link type name
- **THEN** the commit fails with a `layer` violation

#### Scenario: Meta classifies both lower layers
- **WHEN** a Membership Link is asserted from a Data Context and from a Signature
- **THEN** both are accepted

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

### Requirement: Subtype acyclicity
The live `sub_of` Links SHALL form no cycle. A delta that would create one SHALL be rejected with rule `sub-cycle`. See [[kernel-invariants#^sub-cycle]].
Verification: proof (`subCycle_check_iff`; the subtype closure terminates on well-formed graphs); differential.

#### Scenario: Cycle is rejected
- **GIVEN** A `sub_of` B
- **WHEN** B `sub_of` A is asserted
- **THEN** the commit fails with a `sub-cycle` violation naming both Links

### Requirement: Home
Every Element SHALL have exactly one home, fixed at assert. The home SHALL be a live context (an Element whose declared type is Context or a subtype of Context), and following homes from any Element SHALL reach Root. Otherwise the commit SHALL be rejected with rule `home`. See [[kernel-invariants#^home]].
Verification: proof (`home_check_iff`; `home_reaches_root` on well-formed graphs); differential.

#### Scenario: Home that is not a context
- **WHEN** an Atom is asserted whose home is alice, of type Person
- **THEN** the commit fails with a `home` violation naming the Atom

#### Scenario: First user context
- **WHEN** team42 of type Context is asserted with home Root
- **THEN** the commit succeeds

#### Scenario: Contexts that are each other's home
- **WHEN** one delta asserts two Contexts, each with the other as its home
- **THEN** the commit fails with a `home` violation naming both

### Requirement: Home in use
Retracting a Context SHALL be rejected with rule `home-in-use` while it is the home of a live Element, unless the delta, including its cascade, retracts that Element. See [[kernel-invariants#^home-in-use]].
Verification: proof (`homeInUse_check_iff`); differential.

#### Scenario: Context with elements
- **WHEN** team42 is retracted while alice, whose home is team42, is live
- **THEN** the commit fails with a `home-in-use` violation naming team42 and alice

#### Scenario: Context and its elements together
- **WHEN** team42 and every Element whose home is team42 are retracted in one transaction
- **THEN** the commit succeeds

### Requirement: Membership
The members of a Context M in a view SHALL be the Elements visible in that view whose home is M, together with the Element objects of visible Membership Links whose subject is M; kernel checks use the live state after the delta. A Membership Link is a Link whose declared type is Membership or a subtype of it. A Membership Link whose object is a Value SHALL be rejected with rule `malformed`.
Verification: proof (`member_of_home`, `member_check_iff`); differential for member scans.

#### Scenario: Home implies member
- **WHEN** alice is asserted with home team42
- **THEN** alice is a member of team42 without any Membership Link

#### Scenario: Membership adds a second context
- **WHEN** a Membership Link from team7 to alice is asserted
- **THEN** alice is a member of both team42 and team7, and her home is still team42

#### Scenario: Subtype of Membership confers membership
- **GIVEN** a Link type part_of with `sub_of` Membership
- **WHEN** a part_of Link from team7 to bob is asserted
- **THEN** bob is a member of team7

### Requirement: Global view
Membership SHALL NOT be transitive. The global view SHALL be the scope All, every Element visible in the view, and not a Context ([[tg.md/adr/0028-global-view-is-a-scope]]).
Verification: differential (member and All scans).

#### Scenario: Root holds only what is homed in it
- **GIVEN** team42 with home Root, and alice with home team42
- **WHEN** the members of Root are scanned
- **THEN** team42 is returned and alice is not, while a scan over All returns both

### Requirement: Membership types are frozen while in use
A `sub_of` Link that would change whether a Link type descends from Membership SHALL be rejected, on assert and on retract, with rule `member-type` while that Link type or one of its subtypes has a live Link. See [[kernel-invariants#^member-type]].
Verification: proof (`memberType_check_iff`); differential.

#### Scenario: Turning a used link type into a membership
- **GIVEN** a Link type knows with live Links
- **WHEN** knows `sub_of` Membership is asserted
- **THEN** the commit fails with a `member-type` violation naming knows

### Requirement: Context types are frozen while in use
A `sub_of` Link that would change whether a type descends from Context SHALL be rejected, on assert and on retract (cascaded or not), with rule `context-type` while that type or one of its subtypes has a live instance. See [[kernel-invariants#^context-type]].
Verification: proof (`contextType_check_iff`); differential.

#### Scenario: Detaching a used context type from Context
- **GIVEN** Team `sub_of` Org, Org `sub_of` Context, no Atom of type Org, and team42 of type Team, the home of alice
- **WHEN** Org is retracted, which cascades both `sub_of` Links
- **THEN** the commit fails with one `context-type` violation per cascaded `sub_of` Link, each naming that Link and Team

### Requirement: Lifetime containment
A Link's valid and transaction intervals SHALL lie within those of its subject, and within those of its object when the object is an Element, where subject and object stand for their versions live at the Link's transaction start. A key Link's valid interval is checked against its subject only. Otherwise the commit SHALL be rejected with rule `containment`. See [[kernel-invariants#^containment]].
Verification: proof (`containment_check_iff`); differential.

#### Scenario: Link outliving its subject is rejected
- **WHEN** a Link is asserted with a valid interval that starts before its subject's valid interval
- **THEN** the commit fails with a `containment` violation

### Requirement: Cascading retract
Retracting an Element SHALL also retract every live Link whose subject or object is that Element, transitively, except a `domain` or `range` Link whose object is that Element, which blocks the retract instead. The cascade SHALL be part of the delta before any check runs. See [[kernel-invariants#^cascade]].
Verification: proof (`cascade_preserves_containment`, `cascade_closed`, and termination by a measure on the finite graph); differential.

#### Scenario: Retracting an atom retracts its links
- **GIVEN** alice with a name Link, an owner Link from owns#7 to alice, and a confidence Link on that owner Link
- **WHEN** alice is retracted
- **THEN** all three Links are retracted in the same transaction

#### Scenario: Retracting an unused link type retracts its rules
- **GIVEN** a Link type owner with no live owner Links, and live `domain`, `range` and `card` Links whose subject is owner
- **WHEN** owner is retracted
- **THEN** the commit succeeds, and the three rule Links are retracted with it

#### Scenario: Cascade is visible to checks
- **WHEN** a cascade retracts the only owner Link of an Edge
- **THEN** the checker supplied to commit receives a delta that contains the cascaded retract

### Requirement: Type in use
Retracting a type SHALL be rejected with rule `type-in-use` while it is the declared type of a live Element, or the object of a live `domain` or `range` Link, unless the delta, including its cascade, retracts that Element or that Link. See [[kernel-invariants#^type-in-use]].
Verification: proof (`typeInUse_check_iff`); differential.

#### Scenario: Type with live instances
- **WHEN** Person is retracted while alice of type Person is live
- **THEN** the commit fails with a `type-in-use` violation naming Person and alice

#### Scenario: Type and instances together
- **WHEN** Person and every Person instance are retracted in one transaction
- **THEN** the commit succeeds

#### Scenario: Instances removed by the cascade
- **GIVEN** alice with a name Link, and no other name Link
- **WHEN** alice and the Link type name are retracted in one transaction
- **THEN** the commit succeeds, because the cascade retracts alice's name Link

#### Scenario: Type named by a rule
- **GIVEN** a live `range` Link from owner to Person, and no Person instances
- **WHEN** Person is retracted and the `range` Link is not
- **THEN** the commit fails with a `type-in-use` violation naming Person and the `range` Link

### Requirement: Immutability
Assert and retract SHALL be the only writes. A version's id, home, declared type, subject, object and valid interval SHALL never change. A retract SHALL only close the transaction interval of the live version.
Verification: proof (`apply_preserves_fields`).

#### Scenario: Retract keeps the element readable
- **WHEN** alice is retracted at time t
- **THEN** a read as of a time before t returns alice with identical fields

### Requirement: Commits preserve the past
Reads as of a transaction time before a commit SHALL return the same results before and after that commit, whatever the commit asserts or retracts.
Verification: proof (`commit_monotone_time`); differential over sequences of commits.

#### Scenario: Past as-of read is stable
- **GIVEN** a scan as of transaction time t0 that returns a result set R
- **WHEN** any commit succeeds at t1 > t0
- **THEN** the same scan as of t0 still returns R

### Requirement: Delta semantics
A delta SHALL be judged as a set against the state left by the previous commit: operation order has no meaning, identical operations collapse, and every check sees the whole delta with its cascade. A delta that changes no version (an empty delta, or one whose asserts are all no-ops) SHALL commit nothing and take no transaction time. See [[kernel-invariants#^delta-set]].
Verification: proof (`commit_perm`: permuting a delta does not change the outcome); differential.

#### Scenario: Order does not matter
- **WHEN** the same operations are committed in two different orders on equal graphs
- **THEN** the outcomes are equal

#### Scenario: Empty delta
- **WHEN** an empty transaction commits
- **THEN** it succeeds, no Element changes, and the next commit's transaction time is unaffected

#### Scenario: Delta of no-ops
- **GIVEN** €5 live in home shop
- **WHEN** a transaction only asserts €5 in shop again
- **THEN** it succeeds, returns the last commit's transaction time, and takes no new transaction time

### Requirement: Retract needs a live element
Retracting an id that is not live before the delta SHALL be rejected with rule `unknown-id`. See [[kernel-invariants#^unknown-id]].
Verification: proof (`unknownId_check_iff`); differential.

#### Scenario: Retract of an unknown id
- **WHEN** a transaction retracts an id that was never asserted, or one that is already retracted
- **THEN** the commit fails with an `unknown-id` violation naming the id

#### Scenario: Retract of an element asserted in the same delta
- **WHEN** one delta asserts a new Atom and retracts it
- **THEN** the commit fails with an `unknown-id` violation

### Requirement: Well-formed graphs
The prelude SHALL be well-formed, and every successful commit on a well-formed graph SHALL yield a well-formed graph, where well-formed means that every rule in the kernel invariants holds together.
Verification: proof (`prelude_wf`, `commit_preserves_wf`); differential (every `check` runs after every commit in generated sequences).

#### Scenario: Reachable graphs stay well-formed
- **WHEN** any sequence of commits is applied from a fresh store
- **THEN** every kernel check holds on the graph after each successful commit
