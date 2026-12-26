## MODIFIED Requirements

### Requirement: Multi-valued properties are noted
Several Links of key k, or of a subtype of it, with a Value object from one Element SHALL give one row per Value. The result of a Cypher query that accesses k as `v.k` SHALL then carry the run-time note `multi-valued-property` with k and the first such Element by id, computed in the run's view and scope. Looking for the note SHALL draw on the run's budget.
Verification: differential (the note appears exactly when an accessed key has several Values on one Element); integration; unit.

#### Scenario: Single-valued keys give no note
- **GIVEN** a view where every Element has at most one age Link
- **WHEN** the notes for the key age are computed
- **THEN** there is none

#### Scenario: A subtype of the key counts
- **GIVEN** nick, a subtype of name, and alice with one name Link and one nick Link
- **WHEN** `MATCH (p:Person) RETURN p, p.name` runs
- **THEN** there are two rows for alice, and the note names the key name and alice

#### Scenario: Only property accesses are inspected
- **WHEN** a query uses name only in a property map, compares a node with itself, or is a SPARQL query
- **THEN** it has no accessed key, and its result carries no note

#### Scenario: The scan for the note draws on the run's budget
- **GIVEN** a request whose version limit is enough for the rows of `MATCH (p:Person) RETURN p.name` but not for the scan after them
- **WHEN** it runs
- **THEN** the result is a run error with outcome exhausted

### Requirement: Requests carry run budgets
A request SHALL accept a version limit, a step limit, a deadline and a cancellation token ([[tg.md/adr/0074-budgets-across-engines]]). Unset limits SHALL take the defaults of [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]: version limit 10,000,000, no deadline and no answer limit.
Verification: integration (small budgets over both engines).

#### Scenario: Step limit of the request ends the run
- **GIVEN** a request with step limit 1
- **WHEN** `ASK { ?x a ms:Person . ?x ms:knows ?y }` runs on either engine
- **THEN** the run ends with outcome exhausted

#### Scenario: Passed deadline ends the run
- **GIVEN** a request whose deadline has passed
- **WHEN** it runs on either engine
- **THEN** the result is a run error with outcome exhausted

#### Scenario: Cancelled request ends the run
- **GIVEN** a request whose cancellation token is set
- **WHEN** it runs on either engine
- **THEN** the result is a run error with outcome cancelled

### Requirement: Result rows are streamed
Rust SHALL assemble result rows from the run's answer stream one Answer at a time, and SHALL materialise rows only to sort them for `ORDER BY`; its assembly SHALL agree with the Lean `assemble`. A caller SHALL be able to receive each row as it is assembled and to stop the run. Rows received before a run error are not a result.
Verification: differential (streaming assembly in Rust against Lean `assemble`); integration; unit.

#### Scenario: A stream stops after its slice
- **GIVEN** a run with 100 Answers and no `ORDER BY`
- **WHEN** its rows are streamed with offset 2 and limit 3
- **THEN** three rows are returned and five Answers are received

#### Scenario: A sink stops the run
- **GIVEN** a query with five Answers and a caller that stops at the first row
- **WHEN** it is streamed
- **THEN** the caller receives one row, and the run ends truncated

#### Scenario: A fault after some rows is a run error
- **GIVEN** a view that fails after the last row was handed out and before the run ends
- **WHEN** the query is streamed
- **THEN** the result is a run error with outcome failed

### Requirement: Front-end limits
Compiling SHALL reject with kind `limit`, naming the limit and its value: source text over 64 KiB; nesting of groups, patterns or expressions deeper than 64; more than 64 optional parts, counting Cypher property accesses; more than 256 union branches; a Compiled program of more than 4,096 clauses. A run SHALL end with a run error of kind `limit` when `ORDER BY` would sort more than 1,000,000 rows. A request MAY set lower or higher values.
Verification: unit (one test per limit).

#### Scenario: Deep nesting is rejected
- **WHEN** a SPARQL query with 65 nested groups is compiled
- **THEN** compilation fails with kind `limit`, naming `depth` and 64

#### Scenario: Rows stream without ORDER BY
- **GIVEN** a request whose sort limit is 1 and a store with 3 Persons
- **WHEN** `MATCH (p:Person) RETURN p` is streamed
- **THEN** the caller receives 3 rows, each as its Answer arrives, and no limit is reached

#### Scenario: Sort limit
- **GIVEN** a request whose sort limit is 1,000 and a store with 2,000 Persons
- **WHEN** `MATCH (p:Person) RETURN p ORDER BY p` runs
- **THEN** the result is a run error of kind `limit`, naming `sorted-rows` and 1,000
