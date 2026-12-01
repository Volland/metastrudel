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

## Proposed terms (milestones M1–M7)

Terms introduced by the proposed changes in `openspec/changes/`. They are binding vocabulary for those specs now; each change's glossary task moves its terms into the sections above when it is implemented, and a change that is dropped removes them.

### M1 Typing (`add-typing`)

Terms for `CONTEXT.md` (task 1.3), each with one line:

- **FastChecker**: the Checker named `fast` that enforces a Context's Signatures at commit over the decidable fragment, in Lean (`fastCheck`) and in Rust.
- **Signature view**: the rules, member types, Parameters and member cardinalities of one Signature, decoded from its Members and the rule Links homed in it (`decodeSig`).
- **Rule table**: the rules that bind one closed Context: the union, over its `conforms_to` Links, of each Signature's extension closure, with Parameters read through that Link's Bindings.
- **Conformance**: a closed Context conforms when it breaks no rule of its rule table (`Conforms`). _Avoid_: validity, compliance.
- **Affected context**: a Context or Signature whose typing a delta can change, and so the only kind the FastChecker judges for that delta.
- **Rule conflict**: rules that no type can meet together: `domain` or `range` types with no common lower type, or cardinalities with an empty intersection.
- **Refinement predicate**: a `min_value`, `max_value`, `one_of`, `length` or `pattern` Link from a refined type, narrowing the Values it admits. _Avoid_: facet, constraint.
- **Base primitive**: the one Primitive that a refined type's `refines` chain ends at.
- **Pattern**: the Str object of a `pattern` Link, in Metastrudel's own regular-expression syntax, matched against a whole Value. _Avoid_: regex flavour.
- **Typed-well-formed**: a graph in which every closed Context conforms, every Signature is free of rule conflicts and foreign Parameters, and every refinement is well-formed.

### M2 Codec (`add-query-codec`)

- **Shipped vocabulary**: Schema elements with fixed ids in `[2^15, 2^16)`, homed in Root and present from store creation, like the prelude but not part of Meta. The `q:` vocabulary is the only one in v1. Clients cannot retract them or link from them. _Avoid_: built-in schema, system types.
- **Library**: a **Context** of type `q:Library` that is the home of stored queries, the predicates they define and the **Names** they use. _Avoid_: module, package, namespace.
- **Name**: a `q:Name` atom that gives an **Element** a surface spelling for the queries of the scope it is a member of. _Avoid_: label, alias, identifier.
- **Canonical program**: the decoded form of a **Stored query**: names replaced by ids, sugar removed, and variables numbered by binding order. Engines read only this form. _Avoid_: AST (unqualified), parse tree, QueryGraph (that is the set of stored elements).
- **Codec**: the Lean functions that turn DSL text into a **Stored query** and back (parse, encode, decode, print). _Avoid_: compiler, serializer.

### M3 Query (`add-query-engine`)

**Answer**:
An assignment of a **Term** to each answer variable of a query. The result of a query is the set of its answers: no duplicates and no order.
_Avoid_: binding (a **Binding** fills a **Parameter**), row, tuple, solution, result row

**Variable**:
A named placeholder in a query, filled by an **Answer** or by a witness. Inside the engine a variable is a number unique within one query; its name is only a hint.
_Avoid_: logic variable (in user-facing text), placeholder, slot (a slot is a position of a **Match**)

**Safe**:
A query is safe when every variable it needs is bound by a **Match** that is not under a negation before it is used: answer variables, comparison variables, scope variables and the variables a negation shares with the goals around it.
_Avoid_: range-restricted, well-moded

**Plan**:
The goals of a query reordered within each conjunction, each **Match** with its access path (lookup or scan). Every valid plan has the same **Answers**.
_Avoid_: query plan tree, execution plan, strategy

**Run**:
One execution of a query against one read view, with its own time, arguments, budget and cancellation flag. It ends complete, truncated, exhausted or cancelled.
_Avoid_: session, invocation, execution

**History scan**:
A store read that returns the assert and retract events whose transaction time lies in a range.
_Avoid_: changelog, change data capture, time-range query, audit log

### M4 Reasoning (`add-reasoning`)

- **Rule-defined predicate**: a predicate whose meaning is given by `q:Clause` elements homed with it, and reached only through a **Call**. _Avoid_: IDB predicate, view, derived relation.
- **Rule set**: the clauses stored in one `q:Program`. _Avoid_: rule (a **Rule** is a `domain`, `range` or `card` link), ruleset, theory.
- **Rule base**: the clauses of every rule-defined predicate a goal can reach, as visible in one view.
- **Derived fact**: an answer of a rule-defined predicate in a scope and a view. It is never stored and has no id, home or time. _Avoid_: inferred triple, materialised fact.
- **Answer set**: the set of answers of one solve: tuples of Terms with every variable bound, with no order and no duplicates. _Avoid_: result rows, bindings stream.
- **Route**: the engine an SCC of a rule base runs on, `datalog` or `lean-elpi`, fixed at plan time. _Avoid_: backend choice, dispatch.
- **Stratum**: a group of SCCs evaluated together, after every SCC it reads under `not`.
- **Budget**: the step limit, slice size, deadline and answer limit of one solve. A solve that hits it ends **exhausted**, **truncated** or **cancelled**, never silently complete. _Avoid_: timeout (one part of it), gas.
- **Host predicate**: a predicate that lean-elpi answers by calling Metastrudel (`metastrudel.scan`, `metastrudel.get`, `metastrudel.member`, `metastrudel.call`, `metastrudel.lt`, `metastrudel.le`). _Avoid_: builtin, foreign predicate.

### M5 Persistence (`add-persistent-stores`)

**Compaction**:
The one operation that removes **Versions**: it removes every version whose transaction interval ended before the **Horizon** it is given. It is not a commit and takes no transaction time.
_Avoid_: garbage collection, GC, vacuum, purge, delete

**Horizon**:
The transaction time below which a store has compacted its history. It never decreases. A view below the horizon is refused; every view at or after it answers as if no compaction had happened.
_Avoid_: cutoff, watermark, retention point

**Retained version**:
A **Version** that compaction has not removed: one that is **Live**, or whose transaction interval ends at or after the **Horizon**. The kernel judges commits against retained versions only.
_Avoid_: surviving version, kept row

**Durable store**:
A store whose successful commits survive a crash (the process being killed, or the machine losing power). The redb and SQLite stores are durable; the in-memory store is not.
_Avoid_: persistent store, disk store, database (for the store)

**Database**:
The files at one path that a **Durable store** opens: a format header, one record per retained version, and derived indexes. One process opens a database at a time.
_Avoid_: db file, data directory, store (for the files)

**Retention policy**:
The rule a **Durable store** is opened with that decides how much history to keep: a duration, a number of recent commits, or both. A background task turns it into a **Horizon** and runs **Compaction** to it. The default keeps everything.
_Avoid_: TTL, retention period, auto-vacuum, GC schedule

### M6 Certified checking (`add-certified-checking`)

Terms for `CONTEXT.md` (task 0.3):

- **External predicate**: a refinement predicate that the FastChecker cannot decide, stored as an `external` Link from a refined type to a checking predicate, with a mode: commit with a fuel budget, or offline. _Avoid_: external rule, custom constraint, validator.
- **Checking predicate**: the rule-defined predicate an External predicate names, called with a Context and a subject. _Avoid_: rule (a Rule is a `domain`, `range` or `card` Link), check function.
- **External obligation**: one need, found by the FastChecker, for a subject to have a refined type with an External predicate, in one Context. _Avoid_: task, job, deferred check.
- **Judging view**: what a checking predicate may read for one obligation: the Meta and Schema Layers, the Context's Members, the Links on the Context, and the homes of the predicates it reaches. _Avoid_: sandbox, frame (in prose).
- **Verdict**: the recorded outcome of judging one External obligation offline, kept as Data in the Ledger. It is **current** while its judging view is unchanged, and **stale** after. _Avoid_: result row, check status.
- **Ledger**: the shipped Context `chk:Ledger` that holds Verdicts, written only by the offline checker. _Avoid_: audit log, verdict table.
- **Pending**: an offline External obligation that is live and has no current Verdict. _Avoid_: queued, dirty.
- **Certificate** (refined): add "It states that the checking predicate's judgment is derivable from the facts it lists, and those facts are checked against the judging view."

### M7 Front-ends (`add-query-frontends`)

- **Front-end**: a translator from a foreign query notation (SPARQL or Cypher) into a Metastrudel DSL program. It is read-only and never a stored form. _Avoid_: query language (generic), dialect.
- **Compiled query**: what a front-end returns: a DSL program, its result shape and its request modifiers.
- **Request modifier**: ordering, offset or limit applied by a front-end to the answer set of one run. It is part of the request, never of the stored query. _Avoid_: solution modifier (that is SPARQL's term for the source syntax).
- **Binding shape**: which projected variables a front-end row binds, carried as one bound flag per variable. _Avoid_: null value, null marker.
- **Projection** (RDF projection, property-graph projection): the view of one scope at one time as an RDF dataset or a property graph, used only to define and test a front-end's meaning. _Avoid_: export, mapping.
- **Well-designed**: an optional pattern whose variables that also occur outside it all occur in the pattern it is optional to.
- Note under _Flagged ambiguities_: the words named graph, triple pattern, label, relationship, property and null name front-end source syntax only. In Metastrudel terms they are a Context scope, a Match, derived typing, a Link, an Attribute link and an unbound variable.

## Example dialogue

> **Dev:** When I set `alice.name = "Alice"`, what gets stored?
> **Expert:** Two **Elements**: the **Atom** `alice` and a **Link** from `alice` to the **Value** `"Alice"`. The link's type is the **Attribute** `name`.
> **Dev:** And `alice owns laptop`?
> **Expert:** An **Edge** atom of type `owns`, plus two **Links**: an `owner` **Role** link to `alice` and an `item` **Role** link to `laptop`. Each link is an element, so you can timestamp it, retract it, or link *to* it.
> **Dev:** So where does "team" come in?
> **Expert:** A team is a **Context**. Its **Signature** says that members must be persons and that each `owns` edge needs exactly one owner. Whether `alice` is well-typed is always asked *inside* a context.
