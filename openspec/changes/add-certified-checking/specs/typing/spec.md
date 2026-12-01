# Spec Delta

## MODIFIED Requirements

### Requirement: Refinement well-formedness
Every type with a `refines` Link or a refinement predicate SHALL refine, without a cycle, one base: a Primitive, with predicates that fit it (design D4), or, from M6, an atom type that is not a Primitive, carrying only External predicates ([[tg.md/adr/0064-external-predicates-are-prelude-links]]). A `sub_of` Link into a refined type SHALL have a subject that refines it ([[tg.md/adr/0081-refined-value-types]]). Otherwise typing rule `refinement` names the type (for `sub_of`, the subject), with no Context, whenever a `refines`, `sub_of` or predicate Link is touched.
Verification: proof (`refinement_check_iff`); differential.

#### Scenario: Bound of the wrong primitive
- **GIVEN** Age `refines` Int
- **WHEN** a `min_value` Link from Age to Dec 0.5 is asserted
- **THEN** the violation set is exactly one `refinement` violation naming Age

#### Scenario: Predicate without a base
- **WHEN** a `pattern` Link from Code to Str "[A-Z]+" is asserted, and Code refines nothing
- **THEN** the violation set is exactly one `refinement` violation naming Code

#### Scenario: Decidable predicate on a refined atom type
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

#### Scenario: Subtyping into a refined type is rejected
- **GIVEN** Age `refines` Int with `min_value` Int 18, and Teen `refines` Int with `max_value` Int 19
- **WHEN** Teen `sub_of` Age is asserted
- **THEN** the violation set is exactly one `refinement` violation naming Teen, so Int 10 never gets type Age through Teen

#### Scenario: Subtyping a refinement of the type is allowed
- **GIVEN** Age `refines` Int with `min_value` Int 0, and Adult `refines` Age with `min_value` Int 18
- **WHEN** Adult `sub_of` Age is asserted
- **THEN** the commit succeeds

### Requirement: Refined types classify values
A refined type whose base is a Primitive SHALL classify Values only: a live Element whose declared type is such a type is typing rule `refined-instance`, naming the Element, then that type, with no Context ([[tg.md/adr/0081-refined-value-types]]). From M6 a refined atom type classifies Elements: an Element of it has the type only when its External predicates hold ([[openspec:certified-checking#Element obligations]]). With no `refinement` or `refined-instance` violation, every Value with a refined type R SHALL meet the predicates of R and of every type R refines.
Verification: proof (`refinedInstance_check_iff`, `refined_sound`); differential.

#### Scenario: Atom of a refined type is rejected
- **GIVEN** Age `refines` Int
- **WHEN** an Atom x of declared type Age is asserted with home hr
- **THEN** the violation set is exactly one `refined-instance` violation naming x, then Age

#### Scenario: Refining a type that has instances is rejected
- **GIVEN** Code, a type with an Atom c1 of declared type Code homed in hr
- **WHEN** Code `refines` Str is asserted
- **THEN** the violation set is exactly one `refined-instance` violation naming c1, then Code

#### Scenario: Refined range admits values only
- **GIVEN** Age `refines` Int with `min_value` Int 0, the rule `age range Age` in Team, and team42 `conforms_to` Team
- **WHEN** an age Link from alice to Int 30 and an age Link from bob to alice are asserted with home team42
- **THEN** the violation set is exactly one `range` violation naming the age Link to alice, then the `range` rule Link, with Context team42

#### Scenario: Element of a refined atom type is allowed
- **GIVEN** Audited `refines` Report with an `external` Link to fullAudit in mode `offline 1000000`
- **WHEN** report9, of declared type Audited, is asserted
- **THEN** no `refined-instance` violation is reported

### Requirement: External refinements without an ElpiChecker
Typing SHALL take the judgment of External predicates as a parameter, `ExtJudge := Obligation → Bool` (design D1), with M1's `ExtMode := commit (budget : Nat) | offline (budget : Nat)`. The FastChecker SHALL count each as holding, and `deferred` SHALL list, as Obligations, the External predicates met by the typing of affected closed Contexts, including Elements of refined atom types. M6 SHALL reject a commit for a deferred commit-mode Obligation it does not hold, and not for an offline one ([[tg.md/adr/0039-external-refinements-fail-closed]]).
Verification: unit (`#guard`); differential (from M6).

#### Scenario: External predicate is deferred, not judged
- **GIVEN** a Signature in which Email refines Str with an `external` Link to validEmail in mode `commit 1000`, `email range Email`, and team42 conforming to it
- **WHEN** the FastChecker judges an `email` Link to Str "x" homed in team42
- **THEN** it reports no violation, and `deferred` is exactly one Obligation: predicate validEmail, mode commit 1000, Context team42, carrier the `email` Link, subject Str "x", refined type Email

#### Scenario: External predicates are stored
- **WHEN** the prelude is read
- **THEN** id 34 is the link type `external`, the stored form of External predicates

#### Scenario: Element of a refined atom type is deferred
- **GIVEN** Audited refines Report with an `external` Link to fullAudit in mode `offline 1000000`, and team42 is a closed Context
- **WHEN** the FastChecker judges a delta that asserts report9, of declared type Audited, as a Member of team42
- **THEN** it defers the Obligation (fullAudit, offline 1000000, team42, report9, report9, Audited), and report9 has type Report in team42 under every `ext`
