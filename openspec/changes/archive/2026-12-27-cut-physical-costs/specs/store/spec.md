# store

## MODIFIED Requirements

### Requirement: Pattern scans
A read view SHALL answer a scan pattern that constrains any combination of shape, home, declared type (exactly, or with its subtype closure), subject, object and member-of Context. A pattern with no member-of constraint scans the scope All. The result SHALL be exactly the set of visible versions that match every given constraint; the order of results is not part of the contract.
Verification: differential (results equal the Lean filter as sets, for all 64 constraint combinations).

#### Scenario: Outgoing links
- **WHEN** a scan asks for Links with subject owns#7
- **THEN** it returns exactly owns#7's visible role Links

#### Scenario: Value lookup
- **WHEN** a scan asks for Links of type name with object Str "Alice"
- **THEN** it returns every visible name Link with that object, and no Link whose object is a different Primitive

#### Scenario: Member-scoped scan
- **GIVEN** alice with home team42, and bob linked into team42 by a Membership Link
- **WHEN** a scan asks for Atoms that are members of team42
- **THEN** it returns alice and bob

#### Scenario: Subtype closure
- **GIVEN** Employee `sub_of` Person, alice of type Person and bob of type Employee
- **WHEN** a scan asks for declared type Person with its subtype closure
- **THEN** it returns alice and bob

#### Scenario: Membership subtype made in the same commit
- **WHEN** one commit makes link type staff, its `sub_of` Link to Membership and a staff Link from team42 to bob whose id is below the `sub_of` Link's, and a scan asks for the Members of team42
- **THEN** it returns bob

## ADDED Requirements

### Requirement: Member filters read the candidate's membership
When a scan constrains member-of and takes its candidates from another index, the store SHALL decide membership from the versions that make each candidate a Member, and SHALL NOT read the other Members of the Context.
Verification: integration (the versions-touched counter).

#### Scenario: Member filter on another index
- **GIVEN** a Context with about 2,000 Members, and 10 Elements of type Rare, 5 of them Members
- **WHEN** a scan asks for the Members of the Context with type Rare
- **THEN** it returns 5 Elements and the store reads at most 84 versions
