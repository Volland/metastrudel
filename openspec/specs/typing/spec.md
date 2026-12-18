# typing Specification

## Purpose

Defines how Metastrudel judges typing inside a Context (`M ⊢ x : T`): the signature view of a Signature, extension and Parameters, derived typing, the `domain`, `range`, `card` and member cardinality rules, value refinements with one pattern dialect, the conformance of closed Contexts, the affected Contexts of a delta, and the FastChecker that enforces all of it at commit, in Lean and in Rust. Typing rule ids (the checker rule ids of category `fast`) are listed once, in `tg.md/typing-rules.md`, which ranks next to `tg.md/kernel-invariants.md`; kernel rules stay there.

### Scenario fixture

Every scenario starts from this graph, committed with the FastChecker, unless its GIVEN says otherwise. A GIVEN adds to it; a type, link type or Signature that a GIVEN names and the fixture does not is a live Element homed in lib, with no Member, rule or Parameter.

- **lib**: an open Context, the home of every type and Signature below.
- **Types**: Person, Robot and owns, with Employee `sub_of` Person. **Link types**: owner, co_owner, name, email and age, with co_owner `sub_of` owner.
- **Signatures**: Team, whose Members (through Membership Links from Team) are Person, owns, owner, name, email and age; and Org, Fleet, Audit and Squad, with no Member. No Signature has a rule, a Parameter or an `extends` Link.
- **Contexts**: hr, team7 and team42, open and homed in lib; none has a `conforms_to` Link.
- **Data**: alice of type Person, bob of type Employee, r2d2 of type Robot and owns#7 of type owns, all homed in hr.

A THEN of the form "the violation set is exactly …" lists every violation of the commit, each as rule, primary Element, related Elements and Context; "the commit succeeds" means the violation set is empty. A THEN about an affected set ("the affected set is exactly …") lists every Element of `affected`.

## Requirements

### Requirement: Closed contexts are the only typed contexts
A Context SHALL be closed when a live `conforms_to` Link has it as subject, and open otherwise. A Signature's rules SHALL bind only Contexts that conform to it, directly or by extension ([[tg.md/adr/0013-rules-scoped-by-home]]). An open Context SHALL be judged only if it is a Signature, and then only for `SigConsistent`. Typing SHALL judge the live Elements after the delta and its cascade; valid time plays no part.
Verification: proof (`fastcheck_open_silent`); differential.

#### Scenario: Open context accepts anything
- **GIVEN** Team with the rule `owner card 1..1`, and team7 open
- **WHEN** owns#9 of type owns, with owner Links to alice and to bob, is asserted with home team7
- **THEN** the commit succeeds

#### Scenario: Same data in a closed context is judged
- **GIVEN** Team with the rule `owner card 1..1`, and team42 `conforms_to` Team
- **WHEN** owns#9 of type owns, with owner Links to alice and to bob, is asserted with home team42
- **THEN** the violation set is exactly one `card` violation naming owns#9, then the `card` rule Link, with Context team42

#### Scenario: Future-valid links count
- **GIVEN** team42 `conforms_to` Team, with the rules `name domain Person` and `name card 1..1`
- **WHEN** carol of type Person is asserted with home team42, with a name Link to Str "Carol" valid from now and a name Link to Str "C." valid from next year, both homed in team42
- **THEN** the violation set is exactly one `card` violation naming carol, then the `card` rule Link, with Context team42

#### Scenario: A Signature is judged while open
- **GIVEN** Fleet with the Parameter Pilot, and Team open
- **WHEN** the rule `owner range Pilot` is asserted with home Team
- **THEN** the violation set is exactly one `foreign-parameter` violation naming the `range` rule Link, then Pilot, with Context Team

### Requirement: Signature view
`decodeSig` SHALL turn a Signature S into its signature view: S's member types and Parameters, the `domain`, `range` and `card` Links homed in S on a link type, and S's member cardinalities (a `card` Link homed in S on a Membership Link from S). A rule Link homed outside a Signature binds nothing; a `card` on a `key` Link is not a rule.
Verification: proof (`decodeSig_sound`); differential.

#### Scenario: Rules are found by home
- **GIVEN** owner with a `card 1..1` Link homed in Team and a `card 0..3` Link homed in Lease
- **WHEN** the signature views of Team and Lease are decoded
- **THEN** Team's view has only the `1..1` rule for owner, and Lease's has only the `0..3` rule

#### Scenario: Member cardinality is decoded from the membership link
- **GIVEN** a Membership Link from Team to Person, carrying a `card 1..*` Link homed in Team
- **WHEN** Team's signature view is decoded
- **THEN** it holds the member cardinality `1..*` for Person

#### Scenario: A key mark card is not a rule
- **GIVEN** Money key-marked with amount, the mark carrying a `card 1..2` Link homed in Team
- **WHEN** Team's signature view is decoded
- **THEN** it holds no `card` rule for amount

### Requirement: Signature extension
The extension closure of a Signature S SHALL be S and every Signature reachable from S by live `extends` Links, whatever their home; cycles are allowed. A Context that conforms to S SHALL be bound by the rules, member types, Parameters and member cardinalities of every Signature in that closure.
Verification: proof (`closure_mono`); differential.

#### Scenario: Extended rules apply
- **GIVEN** Org with the rule `owner range Person`, Team `extends` Org, and team42 `conforms_to` Team
- **WHEN** an owner Link from owns#7 to the Robot r2d2 is asserted in team42
- **THEN** the violation set is exactly one `range` violation naming the owner Link, then Org's `range` rule Link, with Context team42

#### Scenario: Cyclic extension is one closure
- **GIVEN** A `extends` B and B `extends` A
- **WHEN** a Context conforms to A
- **THEN** it is bound by the rules of both A and B, and the computation terminates

### Requirement: Adding rules only adds violations
Adding a `range` or `card` rule Link, a member cardinality, or an `extends` or `conforms_to` Link that brings no new `domain` rule into a Context's rule table SHALL only add violations. An added `domain` rule can remove a `card` violation, because it narrows the subjects the `card` rule checks ([[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]]).
Verification: proof (`conforms_antitone`); differential.

#### Scenario: Extending adds the extended rules' violations
- **GIVEN** Org with the rule `owner card 1..1`, team42 `conforms_to` Team, and two owner Links from owns#7, to alice and to bob, homed in team42
- **WHEN** Team `extends` Org is asserted
- **THEN** the violation set is exactly one `card` violation naming owns#7, then Org's `card` rule Link, with Context team42

#### Scenario: A domain rule narrows the card check
- **GIVEN** Team with the rules `owner domain owns`, `owner domain Audited` and `owner card 1..1`, Lease `sub_of` owns and Lease `sub_of` Audited, and team42 `conforms_to` Team
- **WHEN** owns#9 of type owns, with no owner Link, is asserted with home team42
- **THEN** the commit succeeds, because owns#9 is not typed by Audited and so is outside the checked set of the `card` rule

### Requirement: Parameters and bindings
The Parameters of S SHALL be the Parameter Members of S's extension closure. Each `conforms_to` Link c to S SHALL carry exactly one Binding per Parameter of S, and only those; rules naming a Parameter read its Binding on c. Breaches are typing rule [[typing-rules#^binding]], and a rule whose Parameter has no single Binding on c is not evaluated for c ([[tg.md/adr/0005-parameterised-signatures]]).
Verification: proof (`binding_check_iff`); differential.

#### Scenario: Bound parameter resolves a rule
- **GIVEN** Team with the Parameter Agent and the rule `owner range Agent`, and team42 `conforms_to` Team with the Binding Agent → Person
- **WHEN** an owner Link from owns#7 to alice, of type Person, is asserted in team42
- **THEN** the commit succeeds

#### Scenario: Closing without binding is rejected
- **GIVEN** Team with the Parameter Agent and the rule `owner range Agent`, and an owner Link from owns#7 to r2d2 with home team42
- **WHEN** team42 `conforms_to` Team is asserted with no Binding of Agent
- **THEN** the violation set is exactly one `binding` violation naming the `conforms_to` Link, then Agent, with Context team42; the rule naming Agent is not evaluated

#### Scenario: Two bindings of one parameter are rejected
- **GIVEN** Team with the Parameter Agent
- **WHEN** team42 `conforms_to` Team is asserted with the Bindings Agent → Person and Agent → Robot
- **THEN** the violation set is exactly one `binding` violation naming the `conforms_to` Link, then Agent and both Bindings sorted by id, with Context team42

#### Scenario: Binding to a parameter is rejected
- **GIVEN** Team with the Parameters Agent and Lead
- **WHEN** team42 `conforms_to` Team is asserted with the Bindings Agent → Lead and Lead → Person
- **THEN** the violation set is exactly one `binding` violation naming the Binding Agent → Lead, then Lead, with Context team42

#### Scenario: Binding added after closing is rejected
- **GIVEN** team42 `conforms_to` Team, committed while Team had no Parameter, and Fleet with the Parameter Pilot
- **WHEN** a Binding Pilot → Person is asserted on that `conforms_to` Link
- **THEN** the violation set is exactly one `binding` violation naming the Binding, then Person, with Context team42

#### Scenario: Parameters are inherited through extension
- **GIVEN** Org with the Parameter Agent and the rule `owner range Agent`, and Team `extends` Org
- **WHEN** team42 `conforms_to` Team is asserted with the Binding Agent → Person on that Link, together with an owner Link from owns#7 to alice with home team42
- **THEN** the commit succeeds, and Org's rule `owner range Agent` reads Person in team42

#### Scenario: Disagreeing bindings across conformances are rejected
- **GIVEN** Team `extends` Org, Org with the Parameter Agent
- **WHEN** team42 conforms to Org with Agent → Person and to Team with Agent → Robot, in one delta
- **THEN** the violation set is exactly one `binding` violation naming Agent, then both Bindings sorted by id, with Context team42

### Requirement: Derived typing
`Typed ext S M k t T` SHALL be the inductive judgment with exactly these cases: an Element in S has its declared type; typing is closed under `sub_of`; a Term with type A has each Parameter that M binds to A; a Value has its Primitive; a Value has a refined type R if and only if it has every type R refines and meets R's predicates. `typedB` SHALL decide it ([[tg.md/adr/0007-one-declared-type]]; ext and carrier k: design D1).
Verification: proof (`typed_check_iff`, `typed_ext_mono`).

#### Scenario: Subtype has the supertype
- **GIVEN** the fixture (bob of type Employee, Employee `sub_of` Person)
- **WHEN** bob is typed in team42 against Person
- **THEN** he has type Person, in every Context

#### Scenario: Parameter typing goes through the binding
- **GIVEN** Team with the Parameter Agent, team42 `conforms_to` Team with the Binding Agent → Person, and team7 `conforms_to` Team with the Binding Agent → Robot
- **WHEN** alice is typed in team42 and in team7 against Agent
- **THEN** she has type Agent in team42 and not in team7

#### Scenario: Value has its primitive only
- **WHEN** Int 1 is typed against Int and against Dec
- **THEN** it has type Int and not Dec

### Requirement: Rule applicability
A rule on a link type L SHALL apply to every Link whose declared type is L or descends from L by `sub_of`. Every applicable rule Link SHALL hold on its own, inside one Signature and across Signatures ([[tg.md/adr/0036-rule-intersection-and-conflicts]]). A Context's rule table SHALL be the union, over its `conforms_to` Links, of each closure's rules with Parameters read through that Link's Bindings.
Verification: proof (`ruleTable_union`); differential.

#### Scenario: Two domains of one signature intersect
- **GIVEN** Team with the rules `owner domain owns` and `owner domain Audited`, Lease `sub_of` owns and Lease `sub_of` Audited (so the rules do not conflict), and owns#7 of type owns
- **WHEN** an owner Link from owns#7 is asserted in team42, which conforms to Team
- **THEN** the violation set is exactly one `domain` violation naming the owner Link, then the `domain` rule Link to Audited, with Context team42

#### Scenario: Rules apply to sub-link-types
- **GIVEN** the rule `owner card 1..1` in Team, co_owner `sub_of` owner, and team42 `conforms_to` Team
- **WHEN** an owner Link and a co_owner Link from owns#7 to alice are asserted with home team42
- **THEN** the violation set is exactly one `card` violation naming owns#7, then the `card` rule Link, with Context team42

### Requirement: Rule conflicts
Types SHALL be ordered by the closure of `sub_of` and `refines`. A [[typing-rules#^rule-conflict]] SHALL be applicable `domain` (or `range`) types with no common lower type, or an empty intersection of the `card` intervals on exactly one link type or of the member cardinalities of one type, judged on every affected Signature (Parameter-free rule sets) and closed Context ([[tg.md/adr/0036-rule-intersection-and-conflicts]]).
Verification: proof (`ruleConflict_check_iff`); differential.

#### Scenario: Extending with an incompatible cardinality
- **GIVEN** Org with the rule `owner card 2..3`, and Team with the rule `owner card 1..1`
- **WHEN** Team `extends` Org is asserted
- **THEN** the violation set is exactly one `rule-conflict` violation naming owner, then both `card` rule Links sorted by id, with Context Team

#### Scenario: Conforming to incompatible signatures
- **GIVEN** Team with the rule `owner range Person`, Fleet with the rule `owner range Robot`, no type below both Person and Robot, and team42 `conforms_to` Team
- **WHEN** team42 `conforms_to` Fleet is asserted
- **THEN** the violation set is exactly two `rule-conflict` violations, one naming owner and one naming co_owner (both rules apply to it through `sub_of`), each then both `range` rule Links sorted by id, with Context team42

#### Scenario: A common subtype resolves the conflict
- **GIVEN** the two `range` rules of the previous scenario, Cyborg `sub_of` Person and Cyborg `sub_of` Robot, and team42 `conforms_to` Team
- **WHEN** team42 `conforms_to` Fleet is asserted
- **THEN** the commit succeeds

#### Scenario: Retracting the common subtype raises the conflict
- **GIVEN** the previous scenario committed, and no Cyborg instance
- **WHEN** Cyborg `sub_of` Robot is retracted
- **THEN** the violation set is exactly two `rule-conflict` violations, one naming owner and one naming co_owner, each then both `range` rule Links sorted by id, with Context team42

#### Scenario: Cardinalities on different link types do not conflict
- **GIVEN** Team with the rules `owner card 2..2` and `co_owner card 0..1`, co_owner `sub_of` owner, and team42 `conforms_to` Team
- **WHEN** two owner Links from owns#7, to alice and to bob, are asserted with home team42
- **THEN** the commit succeeds: the two rules are not intersected, and both hold

### Requirement: Foreign parameters
A `domain` or `range` rule Link, or a member cardinality, whose home is a Signature S SHALL name only Parameters of S. A rule that names another Parameter SHALL be reported as typing rule [[typing-rules#^foreign-parameter]], naming the rule Link, then the Parameter, with Context S.
Verification: proof (`foreignParameter_check_iff`); differential.

#### Scenario: Parameter of another signature
- **GIVEN** Fleet with the Parameter Pilot, and Team, which does not extend Fleet
- **WHEN** the rule `owner range Pilot` is asserted with home Team
- **THEN** the violation set is exactly one `foreign-parameter` violation naming the `range` rule Link, then Pilot, with Context Team

### Requirement: Allowed member types
In a closed Context M, for each `conforms_to` Link c of M, every Member of M SHALL have a declared type below a type that is a Member of c's Signature closure, or below a Binding object on c, else typing rule [[typing-rules#^allowed-type]]. Members whose declared type is a prelude Element (so Atoms of declared type Node, Edge, Context or Type, and every Meta Link) or a Parameter (Bindings) are exempt.
Verification: proof (`allowedType_check_iff`); differential.

#### Scenario: Member of an unknown type
- **GIVEN** team42 `conforms_to` Team
- **WHEN** r2d3 of type Robot is asserted with home team42
- **THEN** the violation set is exactly one `allowed-type` violation naming r2d3, then Robot, with Context team42

#### Scenario: Subtype of a member type is allowed
- **GIVEN** team42 `conforms_to` Team
- **WHEN** dave of type Employee is asserted with home team42
- **THEN** the commit succeeds

#### Scenario: Element linked in from outside is judged
- **GIVEN** team42 `conforms_to` Team (r2d2 of type Robot has home hr)
- **WHEN** a Membership Link from team42 to r2d2 is asserted with home team42
- **THEN** the violation set is exactly one `allowed-type` violation naming r2d2, then Robot, with Context team42

#### Scenario: Every conformance must allow the member
- **GIVEN** team42 conforms to Team (members include Person) and to Audit (no members)
- **WHEN** carol of type Person is asserted with home team42
- **THEN** the violation set is exactly one `allowed-type` violation naming carol, then Person, with Context team42

### Requirement: Domain rule
In a closed Context M, for every Link l that is a Member of M and every `domain` rule Link d of M's rule table applicable to l, the subject of l SHALL be typed in M by d's type. Otherwise the FastChecker SHALL report typing rule [[typing-rules#^domain]], naming l, then d, with Context M. The subject can be outside M; it is typed by its declared type, `sub_of` and Bindings.
Verification: proof (`domain_check_iff`); differential.

#### Scenario: Wrong subject type
- **GIVEN** the rule `owner domain owns` in Team, and team42 `conforms_to` Team
- **WHEN** an owner Link from alice to bob is asserted with home team42
- **THEN** the violation set is exactly one `domain` violation naming the owner Link, then the `domain` rule Link, with Context team42

#### Scenario: Subject outside the context
- **GIVEN** team42 `conforms_to` Team with `owner domain owns` (owns#7 has home hr)
- **WHEN** an owner Link from owns#7 to alice is asserted with home team42
- **THEN** the commit succeeds

### Requirement: Range rule
In a closed Context M, for every Link l that is a Member of M and every `range` rule Link r of M's rule table applicable to l, the object of l (an Element or a Value) SHALL be typed in M by r's type. Otherwise the FastChecker SHALL report typing rule [[typing-rules#^range]], naming l, then r, with Context M.
Verification: proof (`range_check_iff`); differential.

#### Scenario: Value of the wrong primitive
- **GIVEN** the rule `name range Str` in Team, and team42 `conforms_to` Team
- **WHEN** a name Link from alice to Int 5 is asserted with home team42
- **THEN** the violation set is exactly one `range` violation naming the name Link, then the `range` rule Link, with Context team42

#### Scenario: Refined range checks the value
- **GIVEN** Email `refines` Str with a `pattern` Link to `[a-z]+@[a-z]+\.[a-z]+`, the rule `email range Email` in Team, and team42 `conforms_to` Team
- **WHEN** email Links from alice to Str "a@b.cc" and from bob to Str "not an email" are asserted with home team42
- **THEN** the violation set is exactly one `range` violation naming bob's email Link, then the `range` rule Link, with Context team42

### Requirement: Cardinality rule
In a closed Context M, for each applicable `card` rule Link k on L, each checked subject x SHALL be the subject of a number of Member Links of M of type L (or below) within k's interval, else typing rule [[typing-rules#^card]] naming x and k. The checked subjects are those Links' subjects, plus the Members typed by every applicable `domain` of L when there is one. Links outside M are not counted.
Verification: proof (`card_check_iff`); differential.

#### Scenario: Missing required link
- **GIVEN** the rules `owner domain owns` and `owner card 1..1` in Team, and team42 `conforms_to` Team
- **WHEN** owns#9 of type owns is asserted with home team42 and no owner Link
- **THEN** the violation set is exactly one `card` violation naming owns#9, then the `card` rule Link, with Context team42

#### Scenario: Only member links are counted
- **GIVEN** Team with the rule `owner card 1..1`, team42 `conforms_to` Team, and one owner Link from owns#7 to alice homed in team42
- **WHEN** a second owner Link from owns#7, to bob, is asserted with home hr, which is open
- **THEN** the commit succeeds

#### Scenario: Linking the second owner in breaks the count
- **GIVEN** the previous scenario committed
- **WHEN** a Membership Link from team42 to the second owner Link is asserted with home team42
- **THEN** the violation set is exactly one `card` violation naming owns#7, then the `card` rule Link, with Context team42

#### Scenario: Retracting a member breaks a lower bound
- **GIVEN** Team with the rules `owner domain owns` and `owner card 1..1`, team42 `conforms_to` Team, and owns#8 of type owns with home team42, whose only owner Link points at alice and is homed in team42
- **WHEN** alice is retracted, which cascades her owner Link
- **THEN** the violation set is exactly one `card` violation naming owns#8, then the `card` rule Link, with Context team42 (owns#8 stays in the checked set as a Member typed by the `domain` rule's type)

### Requirement: Member cardinality
In a closed Context M, for every member cardinality k in M's rule table, on a type T (a Parameter read through the Binding), the number of Members of M typed in M by T SHALL lie within k's interval. Otherwise the FastChecker SHALL report typing rule [[typing-rules#^member-card]], naming the `card` Link k, with Context M.
Verification: proof (`memberCard_check_iff`); differential.

#### Scenario: Too few members
- **GIVEN** Team's Membership Link to Person carrying a `card 1..*` Link homed in Team
- **WHEN** team42 `conforms_to` Team is asserted with no Person among its Members
- **THEN** the violation set is exactly one `member-card` violation naming the `card` Link, with Context team42

#### Scenario: Removing the last member
- **GIVEN** the previous scenario's `card 1..*`, team42 `conforms_to` Team, and bob (of type Employee, so typed Person) linked into team42 by a Membership Link homed in team42, its only Person Member
- **WHEN** that Membership Link is retracted
- **THEN** the violation set is exactly one `member-card` violation naming the `card` Link, with Context team42

### Requirement: Refinement predicates
A refinement predicate SHALL be a Link from the refined type with one of five prelude Link types: `min_value`, `max_value` and `one_of` (a Value), `length` (a Str `min..max`) and `pattern` (a Str in the pattern syntax). The kernel checks their shape; like `refines`, they are global ([[tg.md/adr/0037-value-refinement-link-types]]).
Verification: proof (`prelude_wf`, `metaShape_check_iff`); differential.

#### Scenario: Refinement is data
- **WHEN** Age `refines` Int, a `min_value` Link from Age to Int 0 and a `max_value` Link from Age to Int 150 are asserted in one delta
- **THEN** the commit succeeds, and a scan for Links with subject Age returns the three Links

### Requirement: Value refinement semantics
A Value SHALL meet R's predicates when it lies between every `min_value` and `max_value` (inclusive, in Value order), equals one `one_of` object if R has any, has a length within every `length` interval (Unicode scalar values for Str and Iri, bytes for Bytes), and matches every `pattern`. A Value has R only if it has every type R refines.
Verification: proof (`typed_check_iff`, `refined_sub`); differential.

#### Scenario: Range bounds are inclusive
- **GIVEN** Age `refines` Int with `min_value` Int 0 and `max_value` Int 150
- **WHEN** Int 0, Int 150 and Int 151 are typed against Age
- **THEN** Int 0 and Int 150 have type Age, and Int 151 does not

#### Scenario: Enumeration
- **GIVEN** Colour `refines` Str with `one_of` Links to Str "red" and Str "green"
- **WHEN** Str "red" and Str "blue" are typed against Colour
- **THEN** Str "red" has type Colour and Str "blue" does not

#### Scenario: Length counts scalar values
- **GIVEN** Code `refines` Str with `length` Str "2..2"
- **WHEN** Str "ab" and Str "é1" (three bytes, two scalar values) and Str "abc" are typed against Code
- **THEN** Str "ab" and Str "é1" have type Code, and Str "abc" does not

#### Scenario: Refinement of a refinement
- **GIVEN** Age `refines` Int with `min_value` Int 0, and Adult `refines` Age with `min_value` Int 18
- **WHEN** Int 20 and Int -1 are typed against Adult
- **THEN** Int 20 has type Adult and Int -1 does not

### Requirement: Refinement well-formedness
Every type with a `refines` Link or a refinement predicate SHALL refine, without a cycle, one base: a Primitive with predicates that fit it (design D4), or, from M6, an atom type that is not a Primitive, carrying only External predicates ([[tg.md/adr/0064-external-predicates-are-prelude-links]]). Otherwise typing rule `refinement` names the type, with no Context. The `sub_of` condition is unchanged.
Verification: proof (`refinement_check_iff`); differential.

#### Scenario: Bound of the wrong primitive
- **GIVEN** Age `refines` Int
- **WHEN** a `min_value` Link from Age to Dec 0.5 is asserted
- **THEN** the violation set is exactly one `refinement` violation naming Age

#### Scenario: Predicate without a base
- **WHEN** a `pattern` Link from Code to Str "[A-Z]+" is asserted, and Code refines nothing
- **THEN** the violation set is exactly one `refinement` violation naming Code

#### Scenario: Refinement of an atom type
- **GIVEN** Adult `refines` Person, where Person refines nothing and is not a Primitive
- **WHEN** a `min_value` Link from Adult to Int 18 is asserted
- **THEN** the violation set is exactly one `refinement` violation naming Adult

#### Scenario: External predicate on a refined atom type
- **WHEN** Audited `refines` Report, an `external` Link from Audited to fullAudit and its `chk:mode` Link with object Str "offline 1000000" are asserted, where Report is an atom type that is not a Primitive
- **THEN** no `refinement` violation is reported

#### Scenario: Refinement cycle
- **GIVEN** B `refines` Str, and A `refines` B
- **WHEN** B `refines` A is asserted
- **THEN** the violation set is exactly two `refinement` violations, one naming A and one naming B

### Requirement: Subtyping into a value type
A `sub_of` Link into a Primitive or a refined type SHALL have a subject that refines it ([[tg.md/adr/0081-refined-value-types]]). Otherwise typing rule [[typing-rules#^refinement]] names the `sub_of` Link's subject, with no Context, whenever a `refines`, `sub_of` or predicate Link is touched.
Verification: proof (`refinement_check_iff`); differential.

#### Scenario: Subtyping into a primitive is rejected
- **WHEN** Person `sub_of` Str is asserted, where Person refines nothing
- **THEN** the violation set is exactly one `refinement` violation naming Person

#### Scenario: Subtyping into a refined type is rejected
- **GIVEN** Age `refines` Int with `min_value` Int 18, and Teen `refines` Int with `max_value` Int 19
- **WHEN** Teen `sub_of` Age is asserted
- **THEN** the violation set is exactly one `refinement` violation naming Teen, so Int 10 never gets type Age through Teen

#### Scenario: Subtyping a refinement of the type is allowed
- **GIVEN** Age `refines` Int with `min_value` Int 0, and Adult `refines` Age with `min_value` Int 18
- **WHEN** Adult `sub_of` Age is asserted
- **THEN** the commit succeeds

### Requirement: Refined types classify values
A refined type whose base is a Primitive SHALL classify Values only: a live Element whose declared type is such a type is typing rule `refined-instance`, naming the Element, then that type, with no Context ([[tg.md/adr/0081-refined-value-types]]). From M6 a refined atom type classifies Elements: an Element of it has the type only when its External predicates hold ([[openspec:certified-checking#Element obligations]]).
Verification: proof (`refinedInstance_check_iff`); differential.

#### Scenario: Atom of a refined type is rejected
- **GIVEN** Age `refines` Int
- **WHEN** an Atom x of declared type Age is asserted with home hr
- **THEN** the violation set is exactly one `refined-instance` violation naming x, then Age

#### Scenario: Refining a type that has instances is rejected
- **GIVEN** Code, a type with an Atom c1 of declared type Code homed in hr
- **WHEN** Code `refines` Str is asserted
- **THEN** the violation set is exactly one `refined-instance` violation naming c1, then Code

#### Scenario: Element of a refined atom type is allowed
- **GIVEN** Audited `refines` Report with an `external` Link to fullAudit in mode `offline 1000000`
- **WHEN** report9, of declared type Audited, is asserted
- **THEN** no `refined-instance` violation is reported

### Requirement: Refined values meet their predicates
With no `refinement` or `refined-instance` violation, every Value with a refined type R SHALL meet the predicates of R and of every type R refines; from M6 an Element may also have a refined atom type ([[tg.md/adr/0081-refined-value-types]]).
Verification: proof (`refined_sound`); differential.

#### Scenario: Refined range admits values only
- **GIVEN** Age `refines` Int with `min_value` Int 0, the rule `age range Age` in Team, and team42 `conforms_to` Team
- **WHEN** an age Link from alice to Int 30 and an age Link from bob to alice are asserted with home team42
- **THEN** the violation set is exactly one `range` violation naming the age Link to alice, then the `range` rule Link, with Context team42

### Requirement: Pattern syntax
A pattern SHALL be a Str of at most 4,096 bytes that parses under the grammar of design D6 (literals, `.`, sets, `\d`, `\w`, `\s`, escapes, groups, `|`, `*`, `+`, `?`, `{n}`, `{n,}`, `{n,m}` with n ≤ m ≤ 1,000), with at most 256 positions in its expanded core ([[tg.md/adr/0038-one-pattern-dialect]]). Unescaped `^` or `$` outside a set, back-references and anything else SHALL NOT parse.
Verification: proof (`parse_size`); differential (Rust and Lean parsers agree).

#### Scenario: Supported constructs parse
- **WHEN** `[A-Z][a-z0-9_]{2,8}(\.[a-z]+)*|-?\d+` is parsed
- **THEN** it parses

#### Scenario: Anchors are rejected
- **WHEN** a `pattern` Link from Code to Str "^[a-z]+$" is asserted
- **THEN** the violation set is exactly one `meta-shape` violation naming the Link

#### Scenario: Escaped anchors are literals
- **WHEN** Str "^a$" is matched against `\^a\$`
- **THEN** it matches

#### Scenario: Oversized repetition is rejected
- **WHEN** `(abc){100}` is parsed (300 positions)
- **THEN** it does not parse

#### Scenario: Repetition counts expanded positions
- **WHEN** `(a{200})+` (400 positions) and `(a{100})+` (200 positions) are parsed
- **THEN** the first does not parse and the second does

### Requirement: Pattern matching
A Str or Iri SHALL match a pattern when its whole sequence of Unicode scalar values is in the pattern's language (`Matches`); `.` matches any scalar value, line feed included. `matchB` SHALL decide it with Antimirov partial derivatives, holding at most positions + 1 of them, so n scalar values take at most n · (positions + 1) steps.
Verification: proof (`match_iff`, `pderiv_bound`); differential; integration (step count).

#### Scenario: Whole-value match
- **WHEN** Str "abc" is matched against `b` and against `.b.`
- **THEN** it does not match `b` and matches `.b.`

#### Scenario: Unicode scalar values
- **WHEN** Str "é" (two bytes) is matched against `.` and against `..`
- **THEN** it matches `.` and does not match `..`

#### Scenario: Dot matches line feed
- **WHEN** Str "a\nb" (with a line feed) is matched against `a.b`
- **THEN** it matches

#### Scenario: Empty alternative
- **WHEN** Str "" is matched against `a|` and against `a`
- **THEN** it matches `a|` and does not match `a`

#### Scenario: Pathological pattern stays linear
- **WHEN** a Str of 100,000 "a" followed by "b" is matched against `(a|a)*(a|a)*c`
- **THEN** the match returns false, the matcher never holds more than positions + 1 partial derivatives, and it takes at most 100,001 · (positions + 1) steps

### Requirement: External refinements without an ElpiChecker
Typing SHALL take the judgment of External predicates as a parameter, `ExtJudge := Obligation → Bool` (design D1). The FastChecker SHALL count each as holding and `deferred` SHALL list them as Obligations. M6 SHALL reject a commit for a commit-mode Obligation that does not hold, and not for an offline one ([[tg.md/adr/0039-external-refinements-fail-closed]]).
Verification: unit (`#guard`); differential (from M6).

#### Scenario: External predicate is deferred, not judged
- **GIVEN** a Signature in which Email refines Str with an `external` Link to validEmail in mode `commit 1000`, `email range Email`, and team42 conforming to it
- **WHEN** the FastChecker judges an `email` Link to Str "x" homed in team42
- **THEN** it reports no violation, and `deferred` is exactly one Obligation: predicate validEmail, mode commit 1000, Context team42, carrier the `email` Link, subject Str "x", refined type Email

#### Scenario: External predicates are stored
- **WHEN** the prelude is read
- **THEN** id 34 is the link type `external`, the stored form of External predicates

#### Scenario: No stored form in M1
- **GIVEN** a database created at a base version before M6, not yet upgraded with `upgrade_base`
- **WHEN** its prelude is read
- **THEN** it has no Link type for External predicates, and no Element has id 34

#### Scenario: Element of a refined atom type is deferred
- **GIVEN** Audited refines Report with an `external` Link to fullAudit in mode `offline 1000000`, and team42 is a closed Context
- **WHEN** the FastChecker judges a delta that asserts report9, of declared type Audited, as a Member of team42
- **THEN** it defers the Obligation (fullAudit, offline 1000000, team42, report9, report9, Audited), and report9 has type Report in team42 under every `ext`

### Requirement: Conformance
`Conforms S M` SHALL hold when the closed Context M has no [[typing-rules#^binding]], [[typing-rules#^rule-conflict]], [[typing-rules#^allowed-type]], [[typing-rules#^domain]], [[typing-rules#^range]], [[typing-rules#^card]] or [[typing-rules#^member-card]] violation. It SHALL be decided by a Bool function proved equal to it.
Verification: proof (`conforms_check_iff`).

#### Scenario: Decision agrees with the judgment
- **WHEN** `conformsB` is evaluated on every graph that `metastrudel-ref check-small --typing` enumerates
- **THEN** it returns true exactly when the violation list is empty, as `conforms_check_iff` states

### Requirement: Signature consistency
`SigConsistent S X` SHALL hold when Signature X has no [[typing-rules#^rule-conflict]] or [[typing-rules#^foreign-parameter]] violation. It SHALL be decided by a Bool function proved equal to it.
Verification: proof (`sigConsistent_check_iff`).

#### Scenario: Signature decision agrees with the judgment
- **WHEN** `sigConsistentB` is evaluated on every graph that `metastrudel-ref check-small --typing` enumerates
- **THEN** it returns true exactly when the Signature's violation list is empty, as `sigConsistent_check_iff` states

### Requirement: Refinement judgment
`RefinementsOk S` SHALL hold when there is no [[typing-rules#^refinement]] or [[typing-rules#^refined-instance]] violation. It SHALL be decided by a Bool function proved equal to it.
Verification: proof (`refinementsOk_check_iff`).

#### Scenario: Refinement decision agrees with the judgment
- **WHEN** `refinementsOkB` is evaluated on every graph that `metastrudel-ref check-small --typing` enumerates
- **THEN** it returns true exactly when the refinement violation list is empty, as `refinementsOk_check_iff` states

### Requirement: Affected contexts
`affected` SHALL be the Contexts and Signatures whose judgment a delta can change: Contexts where a touched Element is a Member before or after, subjects of touched Membership, `conforms_to` and Binding carriers, Signatures reached through extension and their conforming Contexts, and those whose rules, allowed types or Bindings name a type at or above one reaching a touched `sub_of`, `refines` or predicate Link by `refines` (design D5).
Verification: proof (`affected_complete`).

#### Scenario: Data write in another context
- **GIVEN** team42 and team7, both conforming to Team
- **WHEN** carol of type Person is asserted with home team7
- **THEN** the affected set is exactly team7

#### Scenario: Rule change reaches every conforming context
- **GIVEN** team42 and team7 conforming to Team, and Squad `extends` Team with squad1, a Context homed in lib, conforming to Squad
- **WHEN** a `card` Link on owner is asserted with home Team
- **THEN** the affected set is exactly Team, Squad, team42, team7 and squad1

#### Scenario: Membership link marks its subject
- **GIVEN** the fixture (r2d2 with home hr)
- **WHEN** a Membership Link from team42 to r2d2, homed in hr, is asserted
- **THEN** the affected set is exactly hr and team42

#### Scenario: Subtype change reaches contexts that name the supertype
- **GIVEN** team42 conforming to Team, which has the rule `owner range Person`, and Manager, a type
- **WHEN** Manager `sub_of` Person is asserted with home lib
- **THEN** the affected set is exactly lib, Team and team42

#### Scenario: Refinement change reaches refined subtypes
- **GIVEN** Age `refines` Int with `min_value` Int 0, Adult `refines` Age with `min_value` Int 18, the rule `age range Adult` in Team, team42 `conforms_to` Team, and an age Link from alice to Int 20 homed in team42
- **WHEN** a `max_value` Link from Age to Int 10 is asserted with home lib
- **THEN** team42 is affected through Adult, and the violation set is exactly one `range` violation naming the age Link, then the `range` rule Link, with Context team42

### Requirement: FastChecker verdict
`fastCheck` SHALL return the typing violations of every closed Context and Signature in `affected`, plus `refinement` and `refined-instance` violations when a `refines`, `sub_of` or predicate Link, or an Element of a refined type, is touched. On a typed-well-formed graph it SHALL accept exactly when the graph after the delta is typed-well-formed.
Verification: proof (`fastcheck_sound`, `fastcheck_exact`, `fastcheck_preserves_typedwf`).

#### Scenario: Acceptance keeps every closed context conforming
- **WHEN** any sequence of commits with the FastChecker is applied from a fresh store
- **THEN** after each successful commit every closed Context conforms, and every Signature and refinement is well-formed

#### Scenario: Rejection names only affected contexts
- **GIVEN** Team with the rule `owner card 1..1`, and team42 and team7 conforming to Team
- **WHEN** two owner Links from owns#7, to alice and to bob, are asserted with home team7
- **THEN** the violation set is exactly one `card` violation naming owns#7, then the `card` rule Link, with Context team7

### Requirement: Reachable graphs are typed-well-formed
The prelude SHALL be typed-well-formed. The guarantee is per store ([[tg.md/adr/0080-checker-lifetime-per-store]]): every graph whose last commit was made with the FastChecker SHALL be typed-well-formed, whatever Checkers the earlier commits used.
Verification: proof (`prelude_typedwf`, by decision; `commitChecked_typedwf`, by induction over runs of `RunStep` with `fastcheck_preserves_typedwf` and `fullcheck_iff`).

#### Scenario: Fresh store is typed-well-formed
- **WHEN** a new store is opened
- **THEN** it has no closed Context, no Signature and no refinement, and `fastCheck` of an empty delta reports nothing

### Requirement: Full check after another checker's commit
The FastChecker SHALL judge only the affected set when the last commit was made by the Checker named `fast`. Otherwise, including when that Checker is unknown, it SHALL judge every closed Context, Signature and refinement after the delta (`fullCheck`), and so report violations an earlier commit left ([[tg.md/adr/0080-checker-lifetime-per-store]]).
Verification: proof (`fullcheck_iff`, `commitChecked_typedwf`); integration.

#### Scenario: Violations left by a no-op commit are found
- **GIVEN** Team with the rule `owner card 1..1`, team42 `conforms_to` Team, and a later commit made with the no-op Checker that asserted two owner Links from owns#7, to alice and to bob, with home team42
- **WHEN** a commit made with the FastChecker asserts carol of type Person with home team7
- **THEN** the violation set is exactly one `card` violation naming owns#7, then the `card` rule Link, with Context team42

#### Scenario: Back to incremental checking
- **GIVEN** the previous scenario's violation repaired by a FastChecker commit that retracts the owner Link to bob
- **WHEN** a commit made with the FastChecker asserts dave of type Person with home team7
- **THEN** the FastChecker judges only the affected set, and the commit succeeds

### Requirement: Closing and opening a context
Asserting a `conforms_to` Link from M SHALL judge every rule of the new Signature's extension closure, and every Member of M, in the same commit, with the Link's Bindings. Retracting a `conforms_to` Link SHALL cascade its Bindings; M SHALL then be judged against its remaining Signatures only, and not at all once it is open.
Verification: differential; proof (follows from `fastcheck_exact` and the definition of `affected`).

#### Scenario: Closing a context with bad data is rejected
- **GIVEN** Team with the rule `owner card 1..1`, and team7, open, holding owns#9 of type owns with owner Links to alice and to bob, all homed in team7
- **WHEN** team7 `conforms_to` Team is asserted
- **THEN** the violation set is exactly one `card` violation naming owns#9, then the `card` rule Link, with Context team7

#### Scenario: Opening a context
- **GIVEN** Team with the Parameter Agent, and team42 conforming to Team with the Binding Agent → Person
- **WHEN** the `conforms_to` Link is retracted
- **THEN** the commit succeeds, the Binding is retracted by the cascade, and later writes to team42 are not judged

### Requirement: Rebinding a parameter
Retracting a Binding and asserting another of the same Parameter on the same `conforms_to` Link, in one delta, SHALL re-judge every rule of that Context that names the Parameter. A delta after which a live `conforms_to` Link lacks a Binding of a Parameter of its closure SHALL be rejected with [[typing-rules#^binding]]; retracting the Binding with its `conforms_to` Link or its Parameter is not.
Verification: differential.

#### Scenario: Rebinding to an incompatible type
- **GIVEN** Team with the Parameter Agent and the rule `owner range Agent`, team42 `conforms_to` Team with the Binding Agent → Person, and an owner Link from owns#7 to alice homed in team42
- **WHEN** one delta retracts that Binding and asserts Agent → Robot
- **THEN** the violation set is exactly one `range` violation naming the owner Link to alice, then the `range` rule Link, with Context team42

#### Scenario: Unbinding is rejected
- **GIVEN** Team with the Parameter Agent, and team42 `conforms_to` Team with the Binding Agent → Person
- **WHEN** the Binding of Agent on team42's `conforms_to` Link is retracted alone
- **THEN** the violation set is exactly one `binding` violation naming the `conforms_to` Link, then Agent, with Context team42

#### Scenario: Unbinding with the conformance is accepted
- **GIVEN** Team with the Parameter Agent, and team42 `conforms_to` Team with the Binding Agent → Person
- **WHEN** one delta retracts the Binding and the `conforms_to` Link
- **THEN** the commit succeeds

### Requirement: Typing violations
Every FastChecker violation SHALL have source `checker("fast")`, a checker rule id of category `fast` from `tg.md/typing-rules.md`, and the elements and Context fixed there: one violation per failing rule Link for `domain`, `range` and `card`, else per primary Element ([[tg.md/adr/0035-typing-violations-and-rule-ids]]). No typing rule id SHALL equal a kernel rule id. The FastChecker runs only when the kernel reports no violation.
Verification: proof (`fastcheck_source`); differential.

#### Scenario: One violation per rule link
- **GIVEN** Org with the rule `owner range Person`, Team with the Parameter Agent and the rule `owner range Agent`, Team `extends` Org, and team42 `conforms_to` Team with the Binding Agent → Person
- **WHEN** an owner Link from owns#7 to r2d2, of type Robot, is asserted with home team42
- **THEN** the violation set is exactly two `range` violations, one per `range` rule Link, each naming the owner Link, then its rule Link, with Context team42

#### Scenario: Kernel and typing violations are not mixed
- **GIVEN** Team with the rule `owner card 1..1`, and team42 `conforms_to` Team
- **WHEN** one delta retracts the type Robot, still the declared type of r2d2 (breaking `type-in-use`), and asserts two owner Links from owns#7 with home team42
- **THEN** the violation set is exactly the kernel `type-in-use` violation

### Requirement: FastChecker in Rust
`metastrudel-types` SHALL implement the core `Checker` as `FastChecker`, named `fast`, depending only on `metastrudel-core` and mirroring the Lean Bool functions. Inside an affected Context it MAY judge only the rule instances the delta can change, if its violation set equals `fastCheck` on every typed-well-formed graph.
Verification: differential; unit (`cargo tree` shows only `metastrudel-core`).

#### Scenario: Plugged into commit
- **GIVEN** Team with the rule `owner card 1..1`, and team42 `conforms_to` Team
- **WHEN** a store commits with the FastChecker as its Checker a delta asserting two owner Links from owns#7 with home team42
- **THEN** commit fails with exactly one `card` violation, with source `checker("fast")`, and nothing is written

### Requirement: Rule table cache
The FastChecker MAY cache signature views, rule tables and the type order, tagged with the store identity and last commit. A commit notice that matches its last check (same store and base) SHALL drop that check's affected entries; any other notice, or a check whose view differs from the tag in store or last commit, SHALL clear the cache. Verdicts SHALL be the same with and without the cache.
Verification: differential (cache on and off); integration.

#### Scenario: Rule change invalidates the cached table
- **GIVEN** a FastChecker that has cached Team's rule table
- **WHEN** a commit asserts `owner card 0..1` with home Team, and the next delta gives owns#7 in team42 two owner Links
- **THEN** the second commit fails with a `card` violation

#### Scenario: Commit the cache did not see
- **GIVEN** a FastChecker that has cached Team's rule table at last commit t1
- **WHEN** a commit at t2 made with the no-op Checker changes Team's rules, and the FastChecker then checks a delta
- **THEN** it rebuilds its cache from the view, and its verdict equals that of a fresh FastChecker

#### Scenario: One checker shared by two stores
- **GIVEN** a FastChecker that has cached Team's rule table for store A at last commit t1, and store B, created separately, whose last commit is also t1 and whose Team has the rule `owner card 0..1`
- **WHEN** the FastChecker checks a delta on store B that gives owns#7 two owner Links in team42
- **THEN** it clears its cache because the store identity differs, and its verdict equals that of a fresh FastChecker

### Requirement: Typing reference and differential testing
metastrudel-ref SHALL run commits with a named Checker (`none` or `fast`) and answer `typed`, `affected` and `matches` queries after each commit, in JSON format 2 ([[openspec:store#Lean reference and test vectors]]). Generated sequences that build Signatures, Parameters, rules, refinements and closed Contexts SHALL give identical outcomes in Rust and metastrudel-ref.
Verification: differential.

#### Scenario: Typing vector replay
- **WHEN** a vector with checker `fast` is replayed on the in-memory store with the FastChecker
- **THEN** every commit result, violation set, affected set and query answer equals the vector's

#### Scenario: Generated typing sequences agree
- **WHEN** 1,000 generated typing sequences run on both sides
- **THEN** every outcome is identical, at least 30% of commits are accepted, and every typing rule id is hit
