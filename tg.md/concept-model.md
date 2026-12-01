---
type: Concept
specs: ["adr:0002", "adr:0003", "adr:0004", "adr:0005", "adr:0006", "adr:0007", "adr:0008", "adr:0009", "adr:0010", "adr:0011", "adr:0012", "adr:0013", "adr:0016"]
---
# Concept model

Nestor's data model in five terms: Element, Link, Type, Context, Signature. Everything else is a bootstrap type built from them. The glossary lives in `CONTEXT.md`.

## Element

Anything stored with an identity, carrying one type, one home context and a bitemporal time. An element is either an Atom (pure identity) or a Link.

## Link

An element connecting a subject element to an object (an element or a value), whose type is its predicate. Roles, attributes and memberships are all link types.

## Type

An element that classifies elements in a lower layer (Data, Schema, Meta). Node, Edge, Context, Role, Attribute and Membership are bootstrap types.

## Context

An element that groups elements and is the frame in which typing is judged (`M ⊢ x : T`). It is closed when it has a signature and open when it has none.

## Home and Member

Every element has exactly one home (the context it is asserted in), and it is a member of its home plus of any context that links it through a Membership link.

Home ends the regress: a Membership link is itself an element, so it needs a home that is not given by another membership.

## Signature

A context whose members are the types another context may use: schema stored as level-1 data. A context is closed by a `conforms_to` link to a signature.

Link types carry their rules as links on themselves: `domain`, `range` and `card`. Each rule binds only the signature that is its home, so signatures can share a link type and differ in rules. `sub_of`, `refines` and `key` are global. `extends` and multiple conformance combine rules by intersection. The Lean `Constraint` list is the decoding of a signature context, not a separate store.

## Parameters and bindings

The only form of type dependency: a signature declares type parameters, and each `conforms_to` link binds them, so `M ⊢ x : Agent` resolves through M's binding.

A type depends on a value only through refinement by a decidable predicate. Anything stronger is a user Elpi rule that runs at commit time under a budget, or offline.

## Layers

Three fixed, named tiers: Data, Schema and Meta. Schema types classify only Data, and Meta types classify any lower layer. Meta is axiomatic, so the checker implements it and nothing types it.

Parameters range over Schema types only, so v1 needs no universe polymorphism. The Lean spec keeps `level : Fin 3` so that `universe_strict` holds.

## Declared and derived types

Every element has one declared type, stored and global. Other classifications are derived inside a context through subtyping, bindings, refinements or user rules. Scoped queries search for derived types.

A link in M may point at an element outside M. M types that endpoint by its declared type plus subtyping and bindings only. Refinements are evaluated over M's members alone.

## Assert and retract

Elements are immutable. Assert creates one, and retract closes its transaction time. There is no update. Changing a value means retracting a link and asserting a new one, and reclassifying uses derived types or a `succeeds` link.

Moving between contexts means adding or retracting a membership link. Home never changes, because provenance is permanent.

## Values

Values come from eight fixed primitives (Bool, Int, Dec, Str, Bytes, Time, Duration, Iri), with no cross-primitive equality. Scalar user types are refinements, and structured ones are atoms.

A type is content-addressed when some of its link types are marked `key`: id = hash(home, type, key links). Equal content collapses within a home. Stored queries use this Merkle-style, with α-normalised variables.

## Scope and absence

`not G` in scope M means G has no proof from M's members as of the query time: negation-as-failure over a snapshot, with stratification required. Closed and open describe typing only, never query meaning.

The planner may attach an informational note to a negation over an open context, but it never rejects the query.

## Stored queries

One language, one stored form, two engines: users write the Nestor DSL, every query is stored as the `q:` metagraph, and Datalog or lean-elpi run it per rule SCC.

Queries are Data typed by the Schema-layer `q:` vocabulary. They are built from two atom forms: Match (a five-slot element pattern, mapping 1:1 onto a scan) and Call (a positional rule-defined predicate).

A unary surface atom `p X` means derived typing in the current scope, not the declared type.
