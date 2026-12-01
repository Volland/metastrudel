# Spec Delta

## Purpose

Defines how Metastrudel judges typing inside a Context (`M ⊢ x : T`): the signature view of a Signature, extension and Parameters, derived typing, the `domain`, `range`, `card` and member cardinality rules, value refinements with one pattern dialect, the conformance of closed Contexts, the affected Contexts of a delta, and the FastChecker that enforces all of it at commit, in Lean and in Rust. Typing rule ids are listed once, in `tg.md/typing-rules.md`; kernel rules stay in `tg.md/kernel-invariants.md`.

## ADDED Requirements

### Requirement: Closed contexts are the only typed contexts
A Context SHALL be closed when a live `conforms_to` Link has it as subject, and open otherwise. A Signature's rules SHALL bind only Contexts that conform to it, directly or by extension ([[tg.md/adr/0013-rules-scoped-by-home]]). An open Context SHALL never be judged. Typing SHALL judge the live Elements after the delta and its cascade; valid time plays no part.
Verification: proof (`fastcheck_open_silent`); differential.

#### Scenario: Open context accepts anything
- **GIVEN** Team with the rule `owner card 1..1`, and team7, a Context with no `conforms_to` Link
- **WHEN** an Edge owns#9 with two owner Links is asserted with home team7
- **THEN** the commit succeeds

#### Scenario: Same data in a closed context is judged
- **GIVEN** Team with the rule `owner card 1..1`, and team42 `conforms_to` Team
- **WHEN** an Edge owns#9 with two owner Links is asserted with home team42
- **THEN** the commit fails with a `card` violation naming owns#9, the `card` rule Link and team42

#### Scenario: Future-valid links count
- **GIVEN** team42 `conforms_to` Team, with the rules `name domain Person` and `name card 1..1`
- **WHEN** alice of type Person is asserted in team42 with one name Link valid from now and another valid from next year
- **THEN** the commit fails with a `card` violation naming alice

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
Verification: proof (`conforms_antitone`: more Signatures, or a larger closure, only add violations); differential.

#### Scenario: Extended rules apply
- **GIVEN** Org with the rule `owner range Person`, Team `extends` Org, and team42 `conforms_to` Team
- **WHEN** an owner Link from owns#7 to the Robot r2d2 is asserted in team42
- **THEN** the commit fails with a `range` violation naming the owner Link, Org's `range` rule Link and team42

#### Scenario: Cyclic extension is one closure
- **GIVEN** A `extends` B and B `extends` A
- **WHEN** a Context conforms to A
- **THEN** it is bound by the rules of both A and B, and the computation terminates

### Requirement: Parameters and bindings
The Parameters of S SHALL be the Parameter Members of S's extension closure. Each `conforms_to` Link c to S SHALL carry exactly one Binding per Parameter of S, and only those; rules naming a Parameter read its Binding on c. Breaches are typing rule `binding` (design D4), and a rule whose Parameter has no single Binding on c is not evaluated for c ([[tg.md/adr/0005-parameterised-signatures]]).
Verification: proof (`binding_check_iff`); differential.

#### Scenario: Bound parameter resolves a rule
- **GIVEN** Team with the Parameter Agent and the rule `owner range Agent`, and team42 `conforms_to` Team with the Binding Agent → Person
- **WHEN** an owner Link from owns#7 to alice, of type Person, is asserted in team42
- **THEN** the commit succeeds

#### Scenario: Closing without binding is rejected
- **GIVEN** Team with the Parameter Agent
- **WHEN** team42 `conforms_to` Team is asserted with no Binding of Agent
- **THEN** the commit fails with one `binding` violation naming the `conforms_to` Link, Agent and team42, and no `range` violation from rules naming Agent

#### Scenario: Two bindings of one parameter are rejected
- **WHEN** team42 `conforms_to` Team is asserted with the Bindings Agent → Person and Agent → Robot
- **THEN** the commit fails with one `binding` violation naming the `conforms_to` Link, then Agent and both Bindings sorted by id

#### Scenario: Binding to a parameter is rejected
- **GIVEN** Team with the Parameters Agent and Lead
- **WHEN** team42 `conforms_to` Team is asserted with the Bindings Agent → Lead and Lead → Person
- **THEN** the commit fails with a `binding` violation naming the Binding Agent → Lead, then Lead, and team42

#### Scenario: Binding added after closing is rejected
- **GIVEN** team42 `conforms_to` Team, committed while Team had no Parameter
- **WHEN** a Binding of a Parameter of another Signature is asserted on that `conforms_to` Link
- **THEN** the commit fails with a `binding` violation naming the Binding

#### Scenario: Parameters are inherited through extension
- **GIVEN** Org with the Parameter Agent, and Team `extends` Org
- **WHEN** team42 `conforms_to` Team is asserted with the Binding Agent → Person on that Link
- **THEN** the commit succeeds, and Org's rules that name Agent read Person in team42

#### Scenario: Disagreeing bindings across conformances are rejected
- **GIVEN** Team `extends` Org, Org with the Parameter Agent
- **WHEN** team42 conforms to Org with Agent → Person and to Team with Agent → Robot
- **THEN** the commit fails with a `binding` violation naming Agent, then both Bindings sorted by id, and team42

### Requirement: Derived typing
`Typed S M t T` SHALL be the inductive judgment with exactly these cases: an Element present in S has its declared type; typing is closed under `sub_of`; a Term with type A has each Parameter that M binds to A; a Value has its Primitive; a Value has a refined type R when it has every type R refines and meets R's predicates. `typedB` SHALL decide it ([[tg.md/adr/0007-one-declared-type]]).
Verification: proof (`typed_check_iff`, `typed_sub`).

#### Scenario: Subtype has the supertype
- **GIVEN** Employee `sub_of` Person, and bob of type Employee
- **WHEN** bob is typed in team42 against Person
- **THEN** he has type Person, in every Context

#### Scenario: Parameter typing goes through the binding
- **GIVEN** team42 `conforms_to` Team with the Binding Agent → Person, and alice of type Person
- **WHEN** alice is typed in team42 and in team7 (which binds Agent to Robot) against Agent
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
- **THEN** the commit fails with a `domain` violation naming the owner Link and the `domain` rule Link to Audited

#### Scenario: Rules apply to sub-link-types
- **GIVEN** the rule `owner card 1..1` in Team, and co_owner `sub_of` owner
- **WHEN** owns#7 in team42 gets one owner Link and one co_owner Link
- **THEN** the commit fails with a `card` violation naming owns#7

### Requirement: Rule conflicts
Types SHALL be ordered by the closure of `sub_of` and `refines`. Applicable `domain` (or `range`) types with no common lower type, or `card` intervals (or member cardinalities of one type) with an empty intersection, SHALL be a `rule-conflict`, judged on every affected Signature (Parameter-free rule sets) and closed Context ([[tg.md/adr/0036-rule-intersection-and-conflicts]]).
Verification: proof (`ruleConflict_check_iff`); differential.

#### Scenario: Extending with an incompatible cardinality
- **GIVEN** Org with the rule `owner card 2..3`, and Team with the rule `owner card 1..1`
- **WHEN** Team `extends` Org is asserted
- **THEN** the commit fails with a `rule-conflict` violation naming owner, then both `card` rule Links sorted by id, and Team

#### Scenario: Conforming to incompatible signatures
- **GIVEN** Team with the rule `owner range Person`, Fleet with the rule `owner range Robot`, and no type below both Person and Robot
- **WHEN** team42 `conforms_to` Fleet is asserted while team42 conforms to Team
- **THEN** the commit fails with a `rule-conflict` violation naming owner, then both `range` rule Links sorted by id, and team42

#### Scenario: A common subtype resolves the conflict
- **GIVEN** the two `range` rules of the previous scenario, and Cyborg `sub_of` Person and Cyborg `sub_of` Robot
- **WHEN** team42 `conforms_to` Fleet is asserted while team42 conforms to Team
- **THEN** no `rule-conflict` violation is reported

#### Scenario: Retracting the common subtype raises the conflict
- **GIVEN** the previous scenario committed, and no Cyborg instance
- **WHEN** Cyborg `sub_of` Robot is retracted
- **THEN** the commit fails with a `rule-conflict` violation naming owner and team42

### Requirement: Foreign parameters
A `domain` or `range` rule Link, or a member cardinality, whose home is a Signature S SHALL name only Parameters of S. A rule that names another Parameter SHALL be reported as typing rule `foreign-parameter`, naming the rule Link, then the Parameter, with Context S.
Verification: proof (`foreignParameter_check_iff`); differential.

#### Scenario: Parameter of another signature
- **GIVEN** Fleet with the Parameter Pilot, and Team, which does not extend Fleet
- **WHEN** the rule `owner range Pilot` is asserted with home Team
- **THEN** the commit fails with a `foreign-parameter` violation naming the `range` rule Link, Pilot and Team

### Requirement: Allowed member types
In a closed Context M, for each `conforms_to` Link c of M, every Member of M SHALL have a declared type below a type that is a Member of c's Signature closure, or below a Binding object on c, else typing rule `allowed-type`. Members whose declared type is a prelude Element or a Parameter are exempt.
Verification: proof (`allowedType_check_iff`); differential.

#### Scenario: Member of an unknown type
- **GIVEN** Team, whose members are Person, owns, owner and name, and team42 `conforms_to` Team
- **WHEN** r2d2 of type Robot is asserted with home team42
- **THEN** the commit fails with an `allowed-type` violation naming r2d2, Robot and team42

#### Scenario: Subtype of a member type is allowed
- **GIVEN** Employee `sub_of` Person, and team42 `conforms_to` Team
- **WHEN** bob of type Employee is asserted with home team42
- **THEN** no `allowed-type` violation is reported

#### Scenario: Element linked in from outside is judged
- **GIVEN** r2d2 of type Robot with home hr, and team42 `conforms_to` Team
- **WHEN** a Membership Link from team42 to r2d2 is asserted
- **THEN** the commit fails with an `allowed-type` violation naming r2d2, Robot and team42

#### Scenario: Every conformance must allow the member
- **GIVEN** team42 conforms to Team (members include Person) and to Audit (members do not)
- **WHEN** alice of type Person is asserted with home team42
- **THEN** the commit fails with an `allowed-type` violation naming alice

### Requirement: Domain rule
In a closed Context M, for every Link l that is a Member of M and every `domain` rule Link d of M's rule table applicable to l, the subject of l SHALL be typed in M by d's type. Otherwise the FastChecker SHALL report typing rule `domain`, naming l, then d, with Context M. The subject MAY be outside M; it is typed by its declared type, `sub_of` and Bindings.
Verification: proof (`domain_check_iff`); differential.

#### Scenario: Wrong subject type
- **GIVEN** the rule `owner domain owns` in Team, and team42 `conforms_to` Team
- **WHEN** an owner Link from alice to bob is asserted in team42
- **THEN** the commit fails with a `domain` violation naming the owner Link, the `domain` rule Link and team42

#### Scenario: Subject outside the context
- **GIVEN** owns#7 of type owns with home hr, and team42 `conforms_to` Team with `owner domain owns`
- **WHEN** an owner Link from owns#7 to alice is asserted with home team42
- **THEN** no `domain` violation is reported

### Requirement: Range rule
In a closed Context M, for every Link l that is a Member of M and every `range` rule Link r of M's rule table applicable to l, the object of l (an Element or a Value) SHALL be typed in M by r's type. Otherwise the FastChecker SHALL report typing rule `range`, naming l, then r, with Context M.
Verification: proof (`range_check_iff`); differential.

#### Scenario: Value of the wrong primitive
- **GIVEN** the rule `name range Str` in Team, and team42 `conforms_to` Team
- **WHEN** a name Link from alice to Int 5 is asserted in team42
- **THEN** the commit fails with a `range` violation naming the name Link, the `range` rule Link and team42

#### Scenario: Refined range checks the value
- **GIVEN** Email `refines` Str with a `pattern` Link to `[a-z]+@[a-z]+\.[a-z]+`, and the rule `email range Email` in Team
- **WHEN** email Links from alice to Str "a@b.cc" and from bob to Str "not an email" are asserted in team42
- **THEN** the commit fails with one `range` violation, naming bob's email Link

### Requirement: Cardinality rule
In a closed Context M, for each applicable `card` rule Link k on L, each checked subject x SHALL be the subject of a number of Member Links of M of type L (or below) within k's interval, else typing rule `card` naming x and k. The checked subjects are those Links' subjects, plus the Members typed by every applicable `domain` of L when there is one. Links outside M are not counted.
Verification: proof (`card_check_iff`); differential.

#### Scenario: Missing required link
- **GIVEN** the rules `owner domain owns` and `owner card 1..1` in Team, and team42 `conforms_to` Team
- **WHEN** owns#9 of type owns is asserted in team42 with no owner Link
- **THEN** the commit fails with a `card` violation naming owns#9, the `card` rule Link and team42

#### Scenario: Only member links are counted
- **GIVEN** owns#7 in team42 with one owner Link homed in team42, and the rule `owner card 1..1`
- **WHEN** a second owner Link on owns#7 is asserted with home hr, which is open
- **THEN** the commit succeeds

#### Scenario: Linking the second owner in breaks the count
- **GIVEN** the previous scenario committed
- **WHEN** a Membership Link from team42 to the second owner Link is asserted
- **THEN** the commit fails with a `card` violation naming owns#7

#### Scenario: Retracting a member breaks a lower bound
- **GIVEN** owns#7 in team42 whose only owner Link points at alice, and the rule `owner card 1..1`
- **WHEN** alice is retracted, which cascades her owner Link
- **THEN** the commit fails with a `card` violation naming owns#7, the `card` rule Link and team42

### Requirement: Member cardinality
In a closed Context M, for every member cardinality k in M's rule table, on a type T (a Parameter read through the Binding), the number of Members of M typed in M by T SHALL lie within k's interval. Otherwise the FastChecker SHALL report typing rule `member-card`, naming the `card` Link k, with Context M.
Verification: proof (`memberCard_check_iff`); differential.

#### Scenario: Too few members
- **GIVEN** Team with a Membership Link to Person carrying `card 1..*`
- **WHEN** team42 `conforms_to` Team is asserted with no Person among its Members
- **THEN** the commit fails with a `member-card` violation naming the `card` Link and team42

#### Scenario: Removing the last member
- **GIVEN** team42 with one Person Member, bob, linked in by a Membership Link
- **WHEN** that Membership Link is retracted
- **THEN** the commit fails with a `member-card` violation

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
Every type with a `refines` Link or a refinement predicate SHALL refine, without a cycle, one base Primitive, and its predicates SHALL fit that Primitive (design D4). Refining a type that is not ultimately a Primitive is outside M1. Otherwise typing rule `refinement` names the type, with no Context, in every delta that touches a `refines` Link or a predicate.
Verification: proof (`refinement_check_iff`); differential.

#### Scenario: Bound of the wrong primitive
- **GIVEN** Age `refines` Int
- **WHEN** a `min_value` Link from Age to Dec 0.5 is asserted
- **THEN** the commit fails with a `refinement` violation naming Age

#### Scenario: Predicate without a base
- **WHEN** a `pattern` Link from Code to Str "[A-Z]+" is asserted, and Code refines nothing
- **THEN** the commit fails with a `refinement` violation naming Code

#### Scenario: Refinement of an atom type
- **WHEN** Adult `refines` Person is asserted, where Person refines nothing and is not a Primitive
- **THEN** the commit fails with a `refinement` violation naming Adult

#### Scenario: Refinement cycle
- **GIVEN** B `refines` Str, and A `refines` B
- **WHEN** B `refines` A is asserted
- **THEN** the commit fails with `refinement` violations naming A and B

### Requirement: Pattern syntax
A pattern SHALL be a Str of at most 4,096 bytes that parses under the grammar of design D6: literals, `.`, sets with ranges and `^`, `\d`, `\w`, `\s`, escapes, groups, `|`, `*`, `+`, `?` and `{n}`, `{n,}`, `{n,m}` with n ≤ m ≤ 1,000, of size at most 256 ([[tg.md/adr/0038-one-pattern-dialect]]). Anything else, such as `^`, `$` or back-references, SHALL NOT parse.
Verification: proof (`parse_size`); differential (Rust and Lean parsers accept the same Strings).

#### Scenario: Supported constructs parse
- **WHEN** `[A-Z][a-z0-9_]{2,8}(\.[a-z]+)*|-?\d+` is parsed
- **THEN** it parses

#### Scenario: Anchors are rejected
- **WHEN** a `pattern` Link to Str "^[a-z]+$" is asserted
- **THEN** the commit fails with a `meta-shape` violation naming the Link

#### Scenario: Oversized repetition is rejected
- **WHEN** `(abc){100}` is parsed (size 300)
- **THEN** it does not parse

### Requirement: Pattern matching
A Str or Iri SHALL match a pattern when its whole sequence of Unicode scalar values is in the pattern's language (`Matches`, defined inductively). `matchB` SHALL decide it with Antimirov partial derivatives, holding at most size + 1 of them at any step, so its work is linear in the input length.
Verification: proof (`match_iff`, `pderiv_bound`); differential; integration (cost bound of design D6).

#### Scenario: Whole-value match
- **WHEN** Str "abc" is matched against `b` and against `.b.`
- **THEN** it does not match `b` and matches `.b.`

#### Scenario: Unicode scalar values
- **WHEN** Str "é" (two bytes) is matched against `.` and against `..`
- **THEN** it matches `.` and does not match `..`

#### Scenario: Empty alternative
- **WHEN** Str "" is matched against `a|` and against `a`
- **THEN** it matches `a|` and does not match `a`

#### Scenario: Pathological pattern stays linear
- **WHEN** a Str of 100,000 "a" followed by "b" is matched against `(a|a)*(a|a)*c`
- **THEN** the match returns false, and the matcher never holds more than size + 1 partial derivatives

### Requirement: External refinements without an ElpiChecker
Typing SHALL take the judgment of External predicates (M6) as a parameter. The FastChecker SHALL count each as holding for its own violations and defer it to the ElpiChecker. With no ElpiChecker, a deferred commit-mode predicate SHALL reject the commit and an offline one SHALL NOT ([[tg.md/adr/0039-external-refinements-fail-closed]]). M1 stores no External predicate.
Verification: unit (`#guard` on a hand-built signature view).

#### Scenario: External predicate is deferred, not judged
- **GIVEN** a hand-built signature view in which Email refines Str with `External(validEmail, commit)` and `email range Email`
- **WHEN** the FastChecker judges an email Link to Str "x"
- **THEN** it reports no violation, and lists the predicate validEmail for that Link as deferred with mode commit

#### Scenario: No stored form in M1
- **WHEN** the prelude is read
- **THEN** it has no Link type for External predicates, and the id 34 is not used

### Requirement: Conformance
`Conforms S M` SHALL hold when the closed Context M has no `binding`, `rule-conflict`, `allowed-type`, `domain`, `range`, `card` or `member-card` violation; `SigConsistent S X` when Signature X has no `rule-conflict` or `foreign-parameter` violation; `RefinementsOk S` when no type has a `refinement` violation. Each SHALL be decided by a Bool function proved equal to it.
Verification: proof (`conforms_check_iff`, `sigConsistent_check_iff`, `refinementsOk_check_iff`).

#### Scenario: Decision agrees with the judgment
- **WHEN** `conformsB` is evaluated on every graph that `metastrudel-ref check-small --typing` enumerates
- **THEN** it returns true exactly when the violation list is empty, as `conforms_check_iff` states

### Requirement: Affected contexts
`affected` SHALL be the set of Contexts and Signatures whose judgment a delta can change: Contexts where a touched Element is a Member before or after, subjects of touched Membership, `conforms_to` and Binding carriers, Signatures reached through extension and their conforming Contexts, and those whose rules name a type above a touched `sub_of`, `refines` or predicate (design D5).
Verification: proof (`affected_complete`); differential.

#### Scenario: Data write in another context
- **GIVEN** team42 and team7, both conforming to Team
- **WHEN** a Person is asserted with home team7
- **THEN** team7 is affected and team42 is not

#### Scenario: Rule change reaches every conforming context
- **GIVEN** team42 and team7 conforming to Team, and Squad `extends` Team with squad1 conforming to Squad
- **WHEN** a `card` Link on owner is asserted with home Team
- **THEN** Team, Squad, team42, team7 and squad1 are affected

#### Scenario: Membership link marks its subject
- **GIVEN** r2d2 with home hr
- **WHEN** a Membership Link from team42 to r2d2, homed in hr, is asserted
- **THEN** team42 is affected

#### Scenario: Subtype change reaches contexts that name the supertype
- **GIVEN** team42 conforming to Team, which has the rule `owner range Person`
- **WHEN** Employee `sub_of` Person is asserted
- **THEN** team42 and Team are affected

### Requirement: FastChecker verdict
`fastCheck` SHALL return the typing violations of every closed Context and Signature in `affected`, plus `refinement` violations when a `refines` Link or predicate is touched. On a typed-well-formed graph (every closed Context conforms, every Signature is consistent, every refinement well-formed) it SHALL accept exactly when the graph after the delta is typed-well-formed.
Verification: proof (`fastcheck_sound`, `fastcheck_exact`, `fastcheck_preserves_typedwf`).

#### Scenario: Acceptance keeps every closed context conforming
- **WHEN** any sequence of commits with the FastChecker is applied from a fresh store
- **THEN** after each successful commit every closed Context conforms, and every Signature and refinement is well-formed

#### Scenario: Rejection names only affected contexts
- **GIVEN** team42 and team7 conforming to Team
- **WHEN** a delta breaks `owner card 1..1` in team7 only
- **THEN** every violation names team7

### Requirement: Reachable graphs are typed-well-formed
The prelude SHALL be typed-well-formed, and every graph reached from it by commits whose Checker is the FastChecker SHALL be typed-well-formed.
Verification: proof (`prelude_typedwf`, by decision; `commitChecked_typedwf`, by induction with `fastcheck_preserves_typedwf`).

#### Scenario: Fresh store is typed-well-formed
- **WHEN** a new store is opened
- **THEN** it has no closed Context, no Signature and no refinement, and `fastCheck` of an empty delta reports nothing

### Requirement: Closing and opening a context
Asserting a `conforms_to` Link from M SHALL judge every rule of the new Signature's extension closure, and every Member of M, in the same commit, with the Link's Bindings. Retracting a `conforms_to` Link SHALL cascade its Bindings; M SHALL then be judged against its remaining Signatures only, and not at all once it is open.
Verification: differential; proof (follows from `fastcheck_exact` and the definition of `affected`).

#### Scenario: Closing a context with bad data is rejected
- **GIVEN** team7, open, holding owns#9 with two owner Links
- **WHEN** team7 `conforms_to` Team (`owner card 1..1`) is asserted
- **THEN** the commit fails with a `card` violation naming owns#9 and team7

#### Scenario: Opening a context
- **GIVEN** team42 conforming to Team, with a Binding of Agent
- **WHEN** the `conforms_to` Link is retracted
- **THEN** the commit succeeds, the Binding is retracted by the cascade, and later writes to team42 are not judged

### Requirement: Rebinding a parameter
Retracting a Binding and asserting a new Binding of the same Parameter on the same `conforms_to` Link, in one delta, SHALL re-judge every rule of that Context that names the Parameter, with the new type. A delta that retracts a Binding without asserting a replacement SHALL be rejected with `binding`.
Verification: differential.

#### Scenario: Rebinding to an incompatible type
- **GIVEN** team42 with the Binding Agent → Person, the rule `owner range Agent`, and an owner Link to alice, of type Person
- **WHEN** one delta retracts that Binding and asserts Agent → Robot
- **THEN** the commit fails with a `range` violation naming alice's owner Link

#### Scenario: Unbinding is rejected
- **WHEN** the Binding of Agent on team42's `conforms_to` Link is retracted alone
- **THEN** the commit fails with a `binding` violation naming the `conforms_to` Link and Agent

### Requirement: Typing violations
Every FastChecker violation SHALL have source `checker("fast")`, a typing rule id from `tg.md/typing-rules.md`, and the elements and Context fixed there, with one violation per failing rule Link ([[tg.md/adr/0035-typing-violations-and-rule-ids]]). No typing rule id SHALL equal a kernel rule id. The FastChecker runs only when the kernel reports no violation.
Verification: proof (`fastcheck_source`; disjoint names by `decide`); differential.

#### Scenario: One violation per rule link
- **GIVEN** owner with the rule `range Person` in Org and `range Agent` (bound to Person) in Team, Team `extends` Org, team42 `conforms_to` Team
- **WHEN** an owner Link to r2d2, of type Robot, is asserted in team42
- **THEN** the violation set holds two `range` violations, one per `range` rule Link, each naming the owner Link and team42

#### Scenario: Kernel and typing violations are not mixed
- **WHEN** a delta breaks `type-in-use` and also a `card` rule
- **THEN** the violation set holds only the kernel violation

### Requirement: FastChecker in Rust
`metastrudel-types` SHALL implement the core `Checker` as `FastChecker`, named `fast`, depending only on `metastrudel-core` and mirroring the Lean Bool functions. Inside an affected Context it MAY judge only the rule instances the delta can change, if its violation set equals `fastCheck` on every typed-well-formed graph.
Verification: differential; unit (`cargo tree` shows only `metastrudel-core`).

#### Scenario: Plugged into commit
- **WHEN** a store commits with the FastChecker as its Checker and the delta breaks `owner card 1..1` in team42
- **THEN** commit fails with the FastChecker's violations, each with source `checker("fast")`, and nothing is written

### Requirement: Rule table cache
The FastChecker MAY cache signature views, rule tables and the type order. An entry SHALL be dropped when a notified commit puts its Signature or Context in `affected`, and the whole cache when a check's view builds on a last commit the cache was not notified of. Verdicts SHALL be the same with and without the cache.
Verification: differential (cache on and off); integration.

#### Scenario: Rule change invalidates the cached table
- **GIVEN** a FastChecker that has cached Team's rule table
- **WHEN** a commit asserts `owner card 0..1` with home Team, and the next delta gives owns#7 in team42 two owner Links
- **THEN** the second commit fails with a `card` violation

#### Scenario: Commit the cache did not see
- **GIVEN** a FastChecker that has cached Team's rule table at last commit t1
- **WHEN** a commit at t2 made with the no-op Checker changes Team's rules, and the FastChecker then checks a delta
- **THEN** it rebuilds its cache from the view, and its verdict equals that of a fresh FastChecker

### Requirement: Typing reference and differential testing
metastrudel-ref SHALL run commits with a named Checker (`none` or `fast`) and answer `typed`, `affected` and `matches` queries after each commit, in JSON format 2 ([[openspec:store#Lean reference and test vectors]]). Generated sequences that build Signatures, Parameters, rules, refinements and closed Contexts SHALL give identical outcomes in Rust and metastrudel-ref.
Verification: differential.

#### Scenario: Typing vector replay
- **WHEN** a vector with checker `fast` is replayed on the in-memory store with the FastChecker
- **THEN** every commit result, violation set, affected set and query answer equals the vector's

#### Scenario: Generated typing sequences agree
- **WHEN** 1,000 generated typing sequences run on both sides
- **THEN** every outcome is identical, at least 30% of commits are accepted, and every typing rule id is hit
