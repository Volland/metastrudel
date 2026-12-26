# command-line Specification

## Purpose

Defines the `metastrudel` command: how it creates a durable store, imports data into one and queries it, on redb and on SQLite, and how it reports success and failure.

## Requirements

### Requirement: Stores are created explicitly
`create --engine redb|sqlite --store PATH` SHALL make an empty durable store of that engine at PATH. It SHALL refuse a PATH that exists, whatever it holds, and leave it unchanged. A missing engine SHALL be a usage error. No other command SHALL create a store.
Verification: e2e, since it is about files and processes.

#### Scenario: A created store is usable
- **WHEN** a store is created with each engine
- **THEN** the file is a database of that engine, and it can be filled and queried

#### Scenario: An existing path is refused
- **GIVEN** a file that is not a store
- **WHEN** `create` names it
- **THEN** the command fails and the file is unchanged

#### Scenario: Import does not create a store
- **WHEN** `import` names a store that does not exist
- **THEN** the command fails and no file is made

### Requirement: The engine is read from the file
`query` and `import` SHALL find the engine of a store from the content of its file, never from its name.
Verification: e2e.

#### Scenario: A misleading file name
- **GIVEN** a SQLite store in a file named `graph.redb`
- **WHEN** it is imported into and queried
- **THEN** both commands succeed

### Requirement: Import file format
An import file SHALL be UTF-8 text with one JSON object on each line that is not blank. The `kind` of an object SHALL be one of these, with these fields and no others:

| kind | required | optional |
|---|---|---|
| `type` | `name` | `sub_of` |
| `link_type` | `name` | `sub_of` |
| `attribute` | `name` | `sub_of` |
| `context` | `name` | `in` |
| `atom` | `name`, `type` | `in`, `attributes` |
| `link` | `type`, `from`, and one of `to` and `value` | `in` |

Verification: unit.

#### Scenario: An unknown field is an error
- **WHEN** a line has a field that its kind does not take, or has one field twice
- **THEN** the import fails and names the line and the field

### Requirement: Import attributes
`attributes` SHALL be an object from Attribute names to a value or an array of values. Each value SHALL give one Link from the Atom, with the Atom's Home.
Verification: e2e.

#### Scenario: Attributes and links are queried
- **GIVEN** a file that declares Person, knows and age, and alice, aged 30, who knows bob
- **WHEN** it is imported and Cypher asks for the age of whoever knows bob
- **THEN** the one row holds 30

### Requirement: Import homes
`in` SHALL name the Context that is the Element's Home. Without it, the Home SHALL be the home library.
Verification: e2e.

#### Scenario: A context becomes a scope
- **GIVEN** a file that puts alice in the Context team42 and bob in none
- **WHEN** it is imported and Person is queried in the scope team42
- **THEN** alice is returned and bob is not

### Requirement: Import value forms
A JSON string, boolean, and integer in the range of Int SHALL give a Str, Bool and Int. Every other Value SHALL be an object with one key: `dec` (a decimal in a string), `time` or `duration` (integer microseconds), `iri` (a string) or `bytes` (hexadecimal).
Verification: unit; property test that writing a Value in this form and reading it gives the same Value.

#### Scenario: Values round trip
- **WHEN** any Value is written in the import form and read back
- **THEN** it is the same Value

### Requirement: Import values are exact
A JSON number with a fraction or an exponent, an integer out of range, and null SHALL be errors, so that no Value is rounded or guessed.
Verification: unit.

#### Scenario: A bare fraction is rejected
- **WHEN** a line holds the value `1.5`
- **THEN** the import fails, and the message says to write `{"dec": "1.5"}`

### Requirement: Import names
A name SHALL resolve to the Element the file declares by it, in any order of lines, or else to the one the home library already names.
Verification: unit.

#### Scenario: Later lines are found
- **WHEN** a Link comes before the lines that declare its ends
- **THEN** the import succeeds

#### Scenario: A second file builds on the first
- **GIVEN** a file that declared Person and alice
- **WHEN** a second file with the same home declares carol, a Person who knows alice
- **THEN** the import succeeds and makes no second Person or alice

### Requirement: Import name errors
These SHALL be errors: a name that resolves to nothing or to more than one Element, two declarations of one name in a file, and a name used where its Element does not fit, such as an Atom as a type.
Verification: unit.

#### Scenario: An unknown name is an error
- **WHEN** a Link names an end that neither the file nor the library has
- **THEN** the import fails and names the line and the name

### Requirement: Import stores names
Every declared name SHALL be stored as a `q:Name` of the home library ([[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]). New named Elements and Links SHALL have fresh ids.
Verification: e2e.

#### Scenario: A declared name is found by a query
- **WHEN** a file that declares Person and alice is imported and SPARQL asks for the Elements of type `ms:Person`
- **THEN** alice is the one answer

### Requirement: Import is one checked commit
An import SHALL assert everything in one commit judged by the FastChecker, or change nothing. A failure SHALL name the line for a fault in the file (the first line that cannot be read, or else the first with a wrong name), and every Violation, with names where they are known, for a rejected commit.
Verification: e2e.

#### Scenario: A faulty last line changes nothing
- **WHEN** the last line of a file is not valid
- **THEN** the import fails and the store has no new commit

#### Scenario: A violation changes nothing
- **WHEN** the FastChecker rejects what a file asserts
- **THEN** the import fails, prints the Violations, and the store has no new commit

### Requirement: Repeating an import changes nothing
A declared name that the home library already gives to an Element of the same declared type and Home SHALL stand for that Element, and one of another declared type or Home SHALL be an error. A Link SHALL be left out when a live Link of the same type, subject, object and Home exists, or when the file gives it twice. When nothing is left to assert, import SHALL make no commit and succeed.
Verification: e2e; property test over generated files.

#### Scenario: The same file twice
- **WHEN** a file is imported twice into one library
- **THEN** the second import succeeds, asserts nothing and makes no commit

#### Scenario: A changed declaration is refused
- **GIVEN** alice, declared a Person
- **WHEN** a file declares alice a Robot
- **THEN** the import fails and changes nothing

### Requirement: Import chooses and reports the library
`--home` SHALL name the library to import into, which SHALL be a live Element of type `q:Library`. Without it, import SHALL make a new library homed in Root in the same commit. On success import SHALL print one JSON object with the library's id, the number of Elements asserted, the number of declared Elements and Links that were already there, and the transaction time of the commit, or null when there was none.
Verification: e2e.

#### Scenario: The printed library is queried
- **WHEN** a file is imported without `--home`
- **THEN** a query with the printed id as `--home` finds its names

#### Scenario: A home that is not a library
- **WHEN** `--home` names an Element that is absent or is not a library
- **THEN** the import fails and changes nothing

### Requirement: Exit codes
A command SHALL exit with 0 on success, with 2 on a usage error and with 1 on any other failure. On failure it SHALL print the reason to standard error and nothing to standard output.
Verification: e2e.

#### Scenario: Failures print no result
- **WHEN** an import fails and when a query fails
- **THEN** standard output is empty and the exit code is not 0
