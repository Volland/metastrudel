# Metastrudel

A database whose native model is a typed metagraph: everything stored is an element, elements are connected by links, and every element is typed inside a context.

## Language

### The five core terms

**Element**:
Anything stored with an identity. Every element has exactly one **Type**, one home **Context** and a time.
_Avoid_: row, statement, record, object, El, Any

**Link**:
An **Element** that connects a subject element to an object, which is either an element or a **Value**. A link's type is its predicate.
_Avoid_: triple, incidence, inc, assertion, assert, edge (an edge is something else, see below)

**Type**:
An **Element** that classifies elements in a lower **Layer**. User (Schema) types classify only Data.
_Avoid_: kind, class, label, ty

**Context**:
An **Element** that groups other elements and the frame in which their typing is judged. A context with a **Signature** is closed. One without is open.
_Avoid_: metavertex, ctx, named graph, subgraph, scope

**Signature**:
A **Context** whose members are the **Types**, link types, **Parameters** and **Rules** that another context may use. It is the schema, stored as ordinary data in the Schema **Layer**.
_Avoid_: schema, sig, ontology, constraint list

### Layers

**Layer**:
One of three fixed tiers: **Data**, **Schema** and **Meta**. A Schema **Type** classifies only Data. A Meta type may classify any lower layer.
_Avoid_: level, universe, Ty₀/Ty₁/Ty₂, stratum

**Data**:
The layer of user atoms and links, including stored queries.

**Schema**:
The layer of user-defined **Types**, **Link types**, **Signatures** and **Parameters**, including the query vocabulary (`q:`).

**Meta**:
The fixed bootstrap prelude shipped by Metastrudel: **Root**, the base types (Type, Link type, Signature, Parameter, Role, Attribute, Node, Edge, Context), the Meta link types (Membership, Subtype of, Refines, domain/range/card, key, Conforms to, Extends, Succeeds) and the eight **Primitives**. The kernel implements it, and users cannot extend it in v1: no client link may have a Meta element as its subject.
_Avoid_: meta-schema, prelude (as a user-facing word)

### Built from the core

**Atom**:
An **Element** that is not a **Link**. It is pure identity, and everything said about it is said through links.
_Avoid_: node (a node is one kind of atom)

**Value**:
A literal with no identity of its own, of one of eight fixed **Primitives**. A value only appears as the object of a **Link**.
_Avoid_: literal, scalar, attribute value, struct value

**Primitive**:
One of the eight fixed value types in **Meta**: Bool, Int, Dec, Str, Bytes, Time, Duration, Iri. Values of different primitives are never equal. A Time is microseconds since 1970-01-01T00:00:00Z (UTC), and a Duration is microseconds.
_Avoid_: datatype, xsd type, scalar type

Users get new scalar types by **Refines** (for example, `Email` refines Str). Structured "values" such as Money are **Atoms** with attribute links.

**Key mark**:
A `key` **Link** from a **Type** to a **Link type**. It says that links of that link type on instances of the type are part of their identity. A mark may carry a `card` saying how many such links an instance has; without one, it has exactly one. Marks are not inherited by subtypes and cannot change once the type has any instance, live or retracted.
_Avoid_: key attribute, unique constraint

**Key link**:
A **Link** whose type is key-marked on its subject's declared type, which makes it part of its subject's identity. It is asserted and retracted only together with its subject, and it has its subject's home and valid interval. A key link may carry key links of its own. A link whose type is key-marked is always a key link of its subject.
_Avoid_: identity attribute, primary key, natural key

**Content-addressed type**:
A **Type** with one or more **Key marks**. An instance's id is the hash of its home, its type and its key links, including key links on those links, so equal content in the same home is the same element (two `€5` Money atoms in one context are one atom). Its instances are timeless: valid at all times, so asserting the same content again is a no-op. Content ids have the top bit set, and every other id has it clear. Stored queries are content-addressed. A hash collision is rejected, never merged.
_Avoid_: value object, struct, interned

**Node**, **Edge**:
Bootstrap **Types** of **Atom**. An edge is an atom whose declared type is Edge or a subtype of it; it is the subject of role links. A node is an atom whose declared type is Node or a subtype of it. Users add their own atom types by subtyping, never by changing the kernel.

**Role**:
A Meta type whose instances are **Link types** from an **Edge** to the edge's player. `owner` is a Role; an `owner` link is a role link.
_Avoid_: role-player, incidence

**Attribute**:
A Meta type whose instances are **Link types** whose object is a **Value**. `name` is an Attribute; a `name` link is an attribute link.
_Avoid_: property, ownership, assert

**Membership**:
The Meta **Link type** whose subject is a **Context** and whose object is a member of that context. A link of a subtype of Membership is also a membership link.
_Avoid_: contains-row

**Role**, **Attribute** and **Membership** are not kernel shapes. A user defines a link type as an instance of Link type, Role or Attribute, and extends Membership by **Subtype of**.

### Typing rules as data

**Link type**:
A **Type** of **Link**, which declares its rules with attribute links on itself: `domain` (allowed subjects), `range` (allowed objects) and `card` (how many).
_Avoid_: predicate declaration, property definition, edgeTy, attrTy

**Conforms to**:
The **Link** from a **Context** to the **Signature** it must satisfy. A context with such a link is **closed**, and one without it is **open**.
_Avoid_: has schema, typed by, sig

**Parameter**:
A type slot declared by a **Signature** (for example, `Agent` in `Team`). A **Link type** rule may name it in place of a fixed type. A parameter is also the link type of its own **Bindings**, which is why Parameter is a subtype of Link type.
_Avoid_: type variable, generic, in_ctx, slot

**Binding**:
A **Link** from a **Conforms to** link that fills one **Parameter** for that context. The parameter is the binding's type: `(team42 conforms_to Team) ─Agent→ Person`.
_Avoid_: instantiation, argument, assignment

**Rule**:
A `domain`, `range` or `card` link on a **Link type** (a `card` may also sit on a signature's Membership link, as a member cardinality). A rule binds only contexts that conform to the **Signature** that is the rule's **Home**. A `card` on a **Key mark** is not a rule: it is part of identity and binds everywhere.
_Avoid_: constraint, restriction, validation

**Extends**:
A **Link** from one **Signature** to another, which makes the first enforce both rule sets. Where they overlap, rules intersect, so extending can only tighten.
_Avoid_: inherits, imports, includes

**Certificate**:
A proof term, produced by a user typing rule written in LF on lean-elpi, that the Lean kernel has checked. It turns "the rule said yes" into "it is proved".
_Avoid_: proof object, witness, attestation

**Subtype of** / **Refines**:
Links between **Types** of the same kind. *Subtype of* adds a type to a hierarchy. *Refines* narrows a type with a decidable predicate, which attaches through a link type added to the prelude at M1. Both are global: what a type *is* does not depend on context. Clients cannot subtype Type, Link type, Role, Attribute, Parameter or Signature.
_Avoid_: extends, inherits, isa

Typing is **dependent** in exactly one way: a context fills its signature's parameters. A type may depend on a value only through **Refines**.

### Classification

**Declared type**:
The single **Type** stored with an **Element**, which is the same in every context. "What is this?" always has exactly one answer.
_Avoid_: rdf:type, class, label, primary type

**Derived type**:
A **Type** that an element has *inside* a given context (`M ⊢ x : T`), obtained through **Subtype of**, **Bindings**, **Refines** or a user rule. "alice is an Employee" always means "an Employee in some context".
_Avoid_: secondary type, inferred class, role (a role is a link type), multi-typing

### Being in a context

**Home**:
The one **Context** in which an **Element** is asserted: who said it. Every element has exactly one home, the home is always a live context, and a context cannot be retracted while it is a home. A type that is the declared type of a live context cannot leave the Context family.
_Avoid_: source, graph, provenance context, asserted-in

**Root**:
The prelude **Context** that is its own **Home** and the home of the prelude. Every chain of homes ends at Root. It is open. Its members are only what is homed in it: Root is not the global view, which is the scope **All**.
_Avoid_: default graph, global context, top

**Member**:
An **Element** is a member of a **Context** if that context is its **Home**, or if a **Membership** link (of type Membership or a subtype) connects the context to it. "What is in M?" always means "what are M's members?"
_Avoid_: contained, inside, belongs to

### Querying

**Scope**:
The **Context** a goal is judged in (`M |- G`), or **All**. In M, only M's **Members** are visible, including links on outside elements only when those links are themselves members of M. **All** is the global view: every element visible in the view. It is not a Context.
_Avoid_: graph, namespace, view

**Absence**:
What `not G` means: G has no proof from the scope's members as of the query time. It is the same in open and closed contexts.
_Avoid_: falsity, closed-world negation

**Metastrudel DSL**:
The one language users write queries, rules and signatures in: Elpi syntax with Metastrudel's vocabulary. Whichever engine runs it, it is always stored as a **Stored query** metagraph.
_Avoid_: TSL, query language (generic), Elpi (that is the syntax and an engine), Datalog (that is a fragment and an engine)

**Stored query**:
A query or rule set kept as ordinary Data: a **Context** of type `q:Program`, built from only two atom forms, **Match** and **Call**. Every element of a stored query has one home, the context that stores it (by convention a `q:Library` context), and the `q:` vocabulary has fixed ids reserved for shipped vocabularies.
_Avoid_: saved query, query object, QueryGraph (that is the in-memory form)

**Match**:
A query atom that stands for "an **Element** like this": up to five slots (id, home, type, subject, object), each a variable, a reference or a value.
_Avoid_: scan atom, triple pattern, EDB atom

**Call**:
A query atom that invokes a rule-defined predicate with positional arguments.
_Avoid_: IDB atom, predicate call, goal

**Closed** and **open** describe what may be *written* into a context (typing). They never change what a query *means*.

**Datalog fragment**:
Rules that are function-free and first-order, with no `pi`, `=>`, cut or CHR, and with stratified negation. Such rules run bottom-up in the Datalog engine. All other rules run on lean-elpi.
_Avoid_: simple rules, first-order rules, EDB rules

### Change over time

**Assert**:
The only way to write: it creates a new, immutable **Version** of an **Element**. Its identity, home, declared type, subject and object never change afterwards.
_Avoid_: insert, create, put, update, upsert

**Retract**:
The only way to undo: it closes the transaction time of an **Element**'s live **Version**. Nothing is deleted or edited.
_Avoid_: delete, remove, update

**Version**:
One assert of an id, with its own valid and transaction intervals. An id may have several versions with disjoint transaction intervals. They agree on home, declared type, subject and object, and differ only in time.
_Avoid_: revision, row, tuple

**Live**:
An **Element** is live when it has a **Version** whose transaction interval is open. Valid time plays no part: an element valid only next year is live.
_Avoid_: current, active, existing, visible (visible is relative to a view)

**Delta**:
The set of asserts and retracts of one transaction, including the **Cascade**. It is judged as a whole against the previous commit; its order has no meaning.
_Avoid_: batch, changeset, write set

**Well-formed**:
A graph in which every kernel rule holds. The prelude is well-formed, and every commit keeps it so.

**Cascade**:
The **Links** that a **Retract** also retracts: every live link touching the retracted element, transitively. A link never outlives its subject or its object. Structure does not cascade, it blocks: a type in use, a home in use, a type that is the object of a `domain` or `range` rule, and a key link without its subject each reject the retract. A block lifts when the delta, including its cascade, retracts the dependent.
_Avoid_: on-delete, orphan cleanup

**Succeeds**:
A Meta **Link** from a new atom to the atom it replaces, used when an identity really changes (for example, a Lead becomes a Customer).
_Avoid_: same_as, becomes, migrates to

## Flagged ambiguities

- **"In a context"**: resolved. "In" always means **Member**. **Home** is used only for provenance, and the home context always counts as membership.
- **"Global view"**: resolved. It is the scope **All**, not Root and not any Context.
- **"Live"**: resolved. Live is about transaction time only. What a reader sees is **visible** in a view, which may also filter on valid time.
- **"Reference"**: resolved. The reference is the Lean executable `metastrudel-ref`. The Rust store used in tests is the in-memory store.
- **"Layer" vs "level"**: resolved. The word is Layer everywhere, in Lean too.
- **EDB / IDB**: allowed only when describing engines (stored facts and rule-defined predicates). The query atoms are **Match** and **Call**.
- **"Edge"** in the predesign also meant the row that links a player. That row is now a **Link** (of a **Role** type). An **Edge** is only ever the atom being linked.

## Example dialogue

> **Dev:** When I set `alice.name = "Alice"`, what gets stored?
> **Expert:** Two **Elements**: the **Atom** `alice` and a **Link** from `alice` to the **Value** `"Alice"`. The link's type is the **Attribute** `name`.
> **Dev:** And `alice owns laptop`?
> **Expert:** An **Edge** atom of type `owns`, plus two **Links**: an `owner` **Role** link to `alice` and an `item` **Role** link to `laptop`. Each link is an element, so you can timestamp it, retract it, or link *to* it.
> **Dev:** So where does "team" come in?
> **Expert:** A team is a **Context**. Its **Signature** says that members must be persons and that each `owns` edge needs exactly one owner. Whether `alice` is well-typed is always asked *inside* a context.
