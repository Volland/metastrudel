# Metastrudel — Dependently Typed Metagraph DB — Design Handover

**Status:** design handover. History wherever an OpenSpec spec covers the topic, and the plan for milestones with no spec yet. On conflict the order is Lean source, specs, `tg.md/kernel-invariants.md`, ADRs, then this file (ADR 0027).
**Languages:** Rust (storage, planner, executor), Lean 4 (spec, proofs, reference checker **and the Elpi runtime via [lean-elpi](https://github.com/Volland/lean-elpi)**), Elpi / λProlog (query and type DSL)
**No OCaml anywhere:** Elpi is lean-elpi, a native Lean 4 implementation.
**Date:** 2026-11-25

---

## 1. Purpose

A database whose native model is a **typed metagraph**: vertices, edges, incidences, attribute assertions and metavertices (graph fragments) are all first-class elements with identity. Typing is **dependent and context-relative**: an element's type is judged inside a metavertex (`M ⊢ x : T`).

It closes the gaps found in TypeDB-style models:

| Gap in TypeDB-style models | Answer here |
|---|---|
| Role-player link has no identity | a role is a `Link`, and every link is an element |
| Attribute ownership not reifiable | an attribute is a `Link`, and every link is an element |
| No common root across entity / relation / attribute | one `Element` structure with two shapes: Atom and Link |
| No subgraph-as-value / scoped query | a `Context` is an element, and typing is relative to a context |
| Types are not data | types and signatures are elements, in three named layers (Data / Schema / Meta) |
| Closed schema only | open or closed per context (gradual), with signatures that take type parameters |

The query language, the **Metastrudel DSL**, is **homoiconic**: a query or rule compiles to a metagraph that uses the same kernel and can be stored, versioned, typed and queried like any other data.

## 2. Hard requirements

1. **Query, Store and Reasoning are separate, swappable modules**, connected only through traits defined in `metastrudel-core`.
2. The kernel data model is specified in Lean 4. The Rust implementation must be differentially tested against it.
3. Queries and rules round-trip losslessly: `decode(encode(q)) ≡ q` (up to α-equivalence).
4. Write-time type checking is limited to a **decidable fragment** with predictable cost. Anything stronger is opt-in and runs at commit time with a budget, or offline.
5. Bitemporal: every statement has valid time and transaction time.

## 3. Non-goals (v1)

- Distributed storage / replication.
- Full Cypher or SPARQL compliance (they can come later as front-ends compiling to the Query IR).
- Running Lean on the storage/scan hot path. Lean (lean-elpi) runs only for parsing, codec work, higher-order reasoning and Elpi typing rules. Scans, joins and the FastChecker stay in Rust.
- Any OCaml dependency (the reference Elpi implementation is not used).
- Arbitrary dependent type checking on write.

---

## 4. Architecture

```
        ┌─────────────────── front-ends ───────────────────┐
        │ metastrudel-dsl-elpi  (later: metastrudel-dsl-sparql, -cypher)│
        └────────────────────────┬─────────────────────────┘
                                 │ QueryGraph (a metagraph)
                      ┌──────────▼──────────┐
                      │    metastrudel-query     │ planner + executor
                      └────┬───────────┬────┘
        ReadView / Store   │           │  Reasoner trait
     ┌─────────────────────▼──┐   ┌────▼──────────────────────┐
     │ metastrudel-store (trait)   │   │ metastrudel-reason (trait)     │
     ├────────────────────────┤   ├───────────────────────────┤
     │ metastrudel-store-mem       │   │ metastrudel-reason-datalog     │ first-order
     │ metastrudel-store-redb      │   │ metastrudel-reason-elpi        │ higher-order
     │ metastrudel-store-sqlite    │   └────────────┬──────────────┘
     └───────────▲────────────┘                │ C ABI (metastrudel-lean-sys)
                 │                             ▼
     ┌───────────┴────────────┐   ┌───────────────────────────┐
     │ metastrudel-tx              │   │ lean/ Metastrudel              │
     │   ◄──► metastrudel-types    │   │  libmetastrudel_lean (static)  │
     │   (decidable checker)  │   │  lean-elpi interpreter    │
     └───────────▲────────────┘   │  Codec (AST ⇄ Element)    │
                 │                │  parser / printer         │
     ┌───────────┴────────────┐   └───────────────────────────┘
     │ metastrudel-core            │ ids, kernel, values, traits (no I/O)
     └────────────────────────┘

   lean/Metastrudel: kernel spec + proofs + metastrudel-ref ── test vectors ──► Rust CI
```

**Dependency rule:** every crate depends on `metastrudel-core`. Store, query and reasoning crates **never depend on each other**, only on traits. `metastrudel-engine` is the only crate that wires the concrete implementations together.

---

## 5. Kernel data model

Decisions: ADR 0002–0010 in `tg.md/adr/`. Glossary: `CONTEXT.md`. Invariants: `tg.md/kernel-invariants.md`.

### 5.1 Lean specification (history; the Lean source is normative, ADR 0027)

```lean
-- lean/Metastrudel/Kernel.lean
structure Id where raw : UInt128      -- ULID / UUIDv7, or a content hash (§5.5)

inductive Layer | data | schema | meta -- ADR 0006; derived, never stored
  deriving DecidableEq, Repr, Ord

inductive Value                        -- 8 closed primitives (ADR 0009)
  | bool (b : Bool) | int (i : Int64) | dec (d : Decimal) | str (s : String)
  | bytes (b : ByteArray) | time (t : Timestamp) | duration (d : Duration) | iri (s : String)

inductive Term | ref (id : Id) | val (v : Value)

structure TimeIv where
  valid : Interval Timestamp
  tx    : Interval Timestamp

-- The only kernel structure. Immutable once asserted (ADR 0008).
structure Element where
  id   : Id
  home : Id                  -- the Context it is asserted in (provenance), exactly one
  type : Id                  -- declared type, global (ADR 0007); for a link, its predicate
  link : Option (Id × Term)  -- none = Atom; some (subject, object) = Link (ADR 0002)
  time : TimeIv

def Element.isAtom (e : Element) := e.link.isNone
def Element.isLink (e : Element) := e.link.isSome
```

There are **two shapes, and only two.** Node, Edge, Context, Role, Attribute, Membership and Signature are **prelude types** (§5.2), not kernel constructors. Users extend the model by subtyping prelude types, never by changing the kernel.

**Home and membership** (ADR 0003):

- `home x = M`: x is asserted in M. Exactly one per element, and it never changes.
- `member M x :⇔ home x = M ∨ ∃ live l, l.type ∈ subtypes Membership ∧ l.link = some (M, .ref x)` (ADR 0022).
- Homes form a tree under the prelude context `Root`, which is its own home (ADR 0021).
- "What is in M" always means `member M`. Home is used only for "who said this".

### 5.2 Layers and the prelude

There are three named layers (ADR 0006). The layer is derived by the first case that applies (ADR 0017):

1. A prelude element is **Meta**. Meta is axiomatic and closed: the kernel implements it.
2. A link has the layer of its subject.
3. An atom whose declared type is `Type`, `LinkType`, `Role`, `Attribute`, `Signature` or `Parameter` is **Schema**.
4. An atom whose declared type is `Node`, `Edge` or `Context` is **Data**.
5. An atom whose declared type is a Schema element is **Data**.

**Layer rule:** a Schema type classifies only Data. A Meta type classifies any lower layer. A Schema type can therefore never classify a Schema element, so no user-built paradox is possible, and Meta ends the tower without `Type : Type`.

Prelude (`lean/Metastrudel/Prelude.lean`, mirrored in `metastrudel-core`). The ids, declared types and prelude links are fixed in `tg.md/kernel-invariants.md` (rule `prelude-table`):

| Prelude element | Is a | Meaning |
|---|---|---|
| `Root` | context | its own home, and the home of the prelude (ADR 0021) |
| `Type` | atom type | classifies Schema atom types (`Person`) |
| `LinkType` | atom type | classifies Schema link types (`name`, `owner`) |
| `Signature` | atom type, `sub_of Context` | a Schema context whose members are types |
| `Parameter` | atom type, `sub_of LinkType` | a type slot of a signature (§5.3) |
| `Node`, `Edge`, `Context` | atom types | base atom types that users subtype |
| `Role`, `Attribute` | atom types, `sub_of LinkType` | classify user link types: edge→player (`owner : Role`), owner→value (`name : Attribute`) |
| `Membership` | link type | context→member; used directly and extended by `sub_of` (ADR 0022) |
| `Bool` … `Iri` | atom types | the eight primitive types, used as `range` objects |
| `sub_of`, `refines` | link types | type → type of the same kind (ADR 0031); a refinement's predicate attaches at M1 through a prelude link type added then |
| `domain`, `range`, `card` | link types | the rules on a link type (§5.3) |
| `key` | link type | a key mark, type → link type: links of that type are part of an instance's identity (§5.5, ADR 0019) |
| `conforms_to` | link type | Context → Signature; closes the context |
| `extends` | link type | Signature → Signature; enforces both rule sets, intersected (§5.3) |
| `succeeds` | link type | new atom → the atom it replaces (ADR 0008) |

### 5.3 Signatures, parameters and bindings

A **Signature** is a Schema-layer Context whose members are types (ADR 0004). It holds no constraint list, only links. Facts about types split in two (ADR 0013):

- **What a type is** is global, wherever it is asserted: `sub_of`, `refines`, `key` and the declared type.
- **What is allowed** is scoped: `domain`, `range`, `card` and member `card` are enforced only by the signature that is the rule link's **home**. Two signatures can therefore share the link type `owner` and give it different cardinalities.

In the example below, every rule link has home `Team`:

```
owns   : Type,      sub_of Edge                         -- an edge type
owner  : Role,      domain = owns, range = Agent, card = 1..1
item   : Role,      domain = owns, range = Asset, card = 1..*
name   : Attribute, domain = Node, range = Str,   card = 1..1
Agent  : Parameter                                       -- a type slot of Team
Team   : Signature, members {Person, Asset, owns, owner, item, name, Agent}
Team ─Membership→ Person  with card = 1..*               -- member cardinality is a link on the membership link
```

**Closing a context.** `team42 ─conforms_to→ Team` closes team42. A context with no `conforms_to` link is open. A context may conform to several signatures and must satisfy all of them.

**Extension.** `Team ─extends→ Org` makes Team enforce Org's rules as well as its own. Where rules from several signatures (through extension or multiple conformance) apply to the same link type, they combine by **intersection**: domains and ranges by common subtypes, cardinalities by overlapping intervals. An extension can only tighten. An empty intersection is a schema error, raised when the extending or conforming link is asserted. The extender must bind the extended signature's parameters, or re-declare them as its own.

**Bindings** (ADR 0005). A binding is a link **from the `conforms_to` link**. Its type is the parameter and its object is the bound type: `(team42 ─conforms_to→ Team) ─Agent→ Person`. A parameter is therefore both a type slot and the link type of its own bindings. One context can conform to several signatures, each with its own bindings, and each binding is timed and retractable.

**Typing judgment** (`lean/Metastrudel/Typing.lean`):

```lean
-- declared typing is global; derived typing is relative to M (ADR 0007)
def Declared (g : Graph) (x : Element) (t : Id) : Prop := x.type = t
inductive Typed (g : Graph) (M : Id) : Term → Id → Prop
  | declared : member g M x → Declared g x t → Typed g M (.ref x.id) t
  | outside  : ¬ member g M x → Declared g x t → Typed g M (.ref x.id) t   -- endpoints outside M
  | sub      : Typed g M x s → SubOf g s t → Typed g M x t
  | bound    : Typed g M x t → Binds g M p t → Typed g M x p                -- parameter via M's binding
  | refined  : member g M x → Typed g M x b → Refines g r b P → P g M x → Typed g M x r
  | prim     : v.prim = p → Typed g M (.val v) (primTy p)

def Conforms (g : Graph) (M : Id) (S : Id) : Prop := ...   -- every member and member-link obeys S's rules
instance : Decidable (Conforms g M S) := ...
```

`decodeSig : Graph → SigId → Sig` turns a signature context into the in-memory rule table that the FastChecker uses. `Sig` and `Constraint` survive as this decoded view only.

### 5.4 Physical row (Rust)

Every element is one row. Data, schema and stored queries all live in the same table.

```rust
// metastrudel-core/src/element.rs
pub struct Element {
    pub id:      Id,            // u128
    pub home:    Id,            // asserted-in context
    pub ty:      Id,            // declared type; for a link, its predicate
    pub link:    Option<(Id, Term)>,  // None = Atom; Some((subject, object)) = Link
    pub valid:   Interval,
    pub tx:      Interval,
}
// One Element value is one version; an id may have several (ADR 0018).
pub enum Term  { Ref(Id), Val(Value) }
pub enum Value { Bool(bool), Int(i64), Dec(Decimal), Str(SmolStr), Bytes(Bytes),
                 Time(Timestamp), Duration(Duration), Iri(SmolStr) }
```

Required logical indexes (the store decides how to implement them):

| Index | Key order | Serves |
|---|---|---|
| `by_id` | id | point lookup |
| `spo` | subject, ty, object | outgoing links: an edge's players, an owner's attributes |
| `ops` | object, ty, subject | incoming links: reverse adjacency, value lookup (`Val` objects sort by primitive, then value) |
| `by_home` | home, ty | named-graph and provenance scans |
| `by_type` | ty, id | type extent (subtype closure is done by the planner) |
| `members` | ctx, member | derived: the `by_home` rows ∪ live `Membership` links |
| `time` | event time, kind, id | the assert and retract events of every version (assert at `tx.start`, retract at `tx.end`), for history scans (M3, ADR 0049) |

### 5.5 Values and identity

- Values come from the 8 primitives only. There is no cross-primitive equality (`Int 1 ≠ Dec 1.0`), because a link type's `range` fixes the encoding.
- Scalar user types are refinements, for example `Email refines Str by regex`.
- Structured "values" are atoms with attribute links, for example Money = `amount : Dec` + `currency : Iri`.
- A type is **content-addressed** when it has a key mark, a `key` link from the type to a link type (ADR 0012, ADR 0019). An instance's id is `hash(home, type, sorted key entries)`, where a key entry is a key link's type, its object and the key entries of the key links on it. Key links are themselves content-addressed by their subject and key entry. A collision is rejected, never merged (ADR 0020). Content ids have the top bit set and every other id has it clear (ADR 0030). Content-addressed elements are timeless, so equal content in the same home is one element whenever it is asserted (ADR 0029). Marks are permanent once the type has an instance, and each mark fixes how many key links an instance has (ADR 0034). The same content in another context is a different element, and it is shared through Membership instead.
- The atom and its key links are asserted in one transaction. A key link cannot be retracted without retracting its subject, because that would change the subject's identity.

### 5.6 Writes

Assert and retract are the only writes (ADR 0008). The invariants in `tg.md/kernel-invariants.md` are normative:

- **Lifetime containment:** a link's valid and tx intervals lie within those of its subject and its element object.
- **Cascade:** retracting an element retracts every live link touching it, transitively. The cascade is added to the delta before checking.
- **Blocks** (ADR 0024): a type in use, a type that is the object of a live `domain` or `range` link, a context that is a home, and a key link without its subject each reject the retract.
- **Versions** (ADR 0018): an id may be asserted again after retraction, as a new version with the same home, type, subject and object.
- **Deltas** are judged as sets against the previous commit, and a rejected commit reports the set of all kernel violations.

---

## 6. Typing

### 6.1 Two checkers, one trait

History: the change `add-typing` and ADRs 0035–0039 and 0080–0082 govern §6.1 and §6.2. Membership acyclicity is dropped in M1 (see the departures table in `add-typing`), and `External(rule_id, mode)` became the `external` Link (ADR 0064). From M6 (`add-certified-checking`) the composed checker is `TxChecker` in `metastrudel-tx`: the tx guard, the FastChecker, then the ElpiChecker, with External predicates judged per obligation (ADRs 0060, 0083, 0084); the `Checker` trait below is the M1 shape.

```rust
// metastrudel-core/src/check.rs
pub trait Checker: Send + Sync {
    // one read-only view of the last commit plus the delta and its cascade (ADR 0033);
    // an empty result accepts, and each violation has source = checker(name)
    fn check_delta(&self, view: &PostDeltaView, delta: &Delta) -> Vec<Violation>;
}
```

- `metastrudel-types::FastChecker` is native Rust and incremental over the decidable fragment. It runs on every write transaction.
- `metastrudel-reason-elpi::ElpiChecker` runs user-defined typing rules on lean-elpi (ADR 0014). It is opt-in per signature and runs at commit with a fuel budget, or asynchronously ("offline"). Rules written as **LF** signatures (lean-elpi's λΠ layer) yield proof terms. In offline mode these are exported and checked by the Lean kernel as **certificates**, so a user typing rule can be proved, not just run.

### 6.2 Decidable fragment (FastChecker)

History: governed by `add-typing` and ADRs 0035–0039 and 0080–0082 (see §6.1).

The FastChecker compiles each signature context with `decodeSig` into a rule table keyed by `(signature, link type)`, with the `extends` closure intersected in. The table is cached per signature and invalidated by any assert or retract on the signature's members, on its rule links, or on a signature it extends. It checks:

- Nothing from the kernel: the **layer rule** (§5.2) and the **kernel invariants** (§5.6) are enforced by `metastrudel-core::kernel` before any checker runs, so the FastChecker always sees a delta that already satisfies them.
- **Declared-type membership** in closed contexts: every member's declared type is in (or a subtype of a type in) the signature.
- **`sub_of` DAG reachability**, and **acyclicity** of membership between contexts (`sub_of` acyclicity is a kernel rule).
- **Link-type rules** from every signature the context conforms to, intersected: `domain` and `range` (a type, or a parameter resolved by finite binding lookup), and `card` per subject within the context.
- **Member cardinality:** a `card` on a signature's Membership link to a type.
- **Value refinements** on primitives: range, enum, regex (linear-time engine only), length.

Anything else is a `refines` whose predicate is `External(rule_id, mode)` with `mode ∈ {commit(budget), offline}`, run by the ElpiChecker.

### 6.3 Incremental strategy

History: `add-typing` governs the affected set; membership fan-in statistics are out of scope in M1.

A delta, including its cascade, touches a set of elements. Compute the **affected contexts**: the `home` of every touched row, plus every `M` with `member M x` for a touched `x` (one hop via `ops` on Membership), plus the subject's contexts for every touched link. Re-check only the rules of those contexts' signatures that mention the touched types. Retracting a member can break a cardinality in every containing context, which is the main cost driver, so keep membership fan-in statistics. Changing a binding re-checks every rule in that context that names the parameter. A schema change invalidates the compiled rule table of its signature.

---

## 7. The Metastrudel DSL and the homoiconic query

There is **one language, one stored form, and two engines** (ADR 0016):

```
you write   Metastrudel DSL  (Elpi syntax + Metastrudel vocabulary, §7.2)
              │  lean-elpi parser → Codec.lean (§7.3)
stored as   q: metagraph  (q:Program / q:Clause / q:Match / q:Call: ordinary Data)
              │  planner decodes and routes each rule SCC (§8.3)
runs on     q:Match → scans  ·  q:Call → Datalog (Datalog-fragment SCCs) | lean-elpi (the rest)
```

Users write only the Metastrudel DSL. Datalog is a fragment of it, not a separate syntax. Every query, rule set and signature is stored as the `q:` metagraph, whichever engine later runs it. Engines are backends and never define syntax or storage.

### 7.1 Why Elpi (and why lean-elpi)

lean-elpi means the Elpi AST, the interpreter, the query codec and the kernel spec all live in **one Lean codebase**. The encode/decode theorems (§9) are therefore about the code that actually runs, not about a model of it.

- λProlog `=>` (hypothetical implication) is exactly the context-relative judgment `M ⊢ G`: load the context's facts as assumptions, then prove `G`.
- `pi x\` gives fresh names for binders and generated ids.
- Constraint handling rules (CHR) and modes make typing rules executable.

### 7.2 Surface examples

The surface reads like Datalog over the glossary (ADR 0011). A constant in predicate position is resolved by what it *is*:

| Surface form | When `p` is | Means |
|---|---|---|
| `p X` | an atom type | `M ⊢ X : p`: **derived** typing in the current scope (ADR 0007) |
| `p S O` | a link type | a live link of type `p` from `S` to `O` |
| `el E H T S O` | (explicit) | the full element pattern, including id and home |
| `p T1 … Tn` | a rule-defined predicate | an IDB call |

```elpi
% --- schema (Schema layer): a signature with a parameter --------
signature team [
  param agent,
  type person, type asset,
  type owns (sub_of edge),
  role owner owns agent (card 1 1),
  role item  owns asset (card 1 inf),
  attribute name node str (card 1 1),
  member person (card 1 inf)
].

% --- a context closes itself and binds the parameter ------------
conforms team42 team [agent := person].

% --- user typing rule (opt-in, ElpiChecker) -----------------------
of M X active_agent :- of M X agent, status X active.

% --- scoped query: everything below is judged inside M ----------
query owners_in M X A :-
  M |- ( owns E, owner E X, item E A, name X N, N != "" ).

% --- contexts as values: an edge between two contexts -----------
query linked_teams M1 M2 :-
  depends_on E, from E M1, to E M2,
  conforms M1 team, conforms M2 team.
```

`M |- G` judges G in the scope M: it replaces the scope around it, so scopes do not accumulate (ADR 0046). The query engine pushes the innermost scope onto each Match of G; nothing is materialised (§8.2).

### 7.3 Encoding a query as a metagraph

History: covered by the `query-codec` spec (change `add-query-codec`, ADRs 0040–0044 and 0078), which governs the encoding. The lines below were fixed to match it; where they differ, the spec wins.

The query language is a **Schema-layer vocabulary over the existing kernel** (prefix `q:`), not new kernel shapes (ADR 0011). The canonical encoding is written in Lean over a canonical query AST (`lean/Metastrudel/Query.lean`, `Codec.lean`); `Normalize.lean` and `Present.lean` map the lean-elpi term AST to and from it, and `Export.lean` exports it through the C ABI. The Rust `metastrudel-codec` crate holds the wire-format mirror, the `q:` link ids it reads, and loading stored queries from a view. It contains no encoding logic of its own.

There are exactly **two query atom forms**:

| Elpi construct | Metagraph encoding |
|---|---|
| **EDB atom** (any stored-element pattern: `owns E`, `owner E X`, `el E H T S O`) | atom of type `q:Match`, with up to five slot links `q:id`, `q:home`, `q:type` (exact) or `q:isa` (with subtypes), `q:subject`, `q:object`, and an optional `q:shape`. A missing slot is a wildcard. Maps 1:1 onto `ScanPattern` (ADR 0044) |
| **IDB atom** `p t1..tn` | atom of type `q:Call`, with a `q:pred` link to the predicate element and `q:arg` links, each carrying a `q:pos = i` attribute (a link on a link). `q:pos` is key-marked on `q:arg`, so position is part of the Call's id (ADR 0019) |
| typing atom `p X` (derived) | `q:Call` of the prelude predicate `of` with args `(scope, X, p)` |
| program / rule set | Context of type `q:Program` |
| clause `H :- B` | Context of type `q:Clause`, a member of the program. Its atoms are linked by `q:head` / `q:body` (subtypes of Membership). Every element of a stored query has the same home: the context that stores it, by convention a `q:Library` (ADR 0032) |
| logic variable | atom of type `q:Var` keyed by its `q:index`, the binding position in its clause. Names are a `q:hints` Str Link on the clause (`"X E"`), a non-key hint only; identity is the id |
| constant / element ref | a `q:Const` node keyed by a `q:target` Link to the element; the slot or arg Link points at the `q:Const`, so a query pins live data and types (ADR 0040) |
| literal | slot or arg link object = `Val(v)`. In the lean-elpi AST, Int and Str are native literals. Bool, Dec, Bytes, Time, Duration and Iri are tagged applications (`metastrudel.dec "1.50"`). `float` is never used (`tg.md/constraints.md`) |
| `pi x\ G` | Context of type `q:Pi`, with a binder `q:Var` and the body as members |
| `C => G` | node of type `q:Hyp`: `q:assume` Links to `q:HypClause` atoms (not `q:Clause`, so they are no rules; ADR 0078) and `q:body` Links for `G` |
| `M \|- G` | node of type `q:Within`: a `q:scope` slot for `M` and `q:body` Links for `G` |
| conjunction order | `q:pos = i` on the `q:body` membership link (order is semantic for Elpi cuts) |

Consequences:

- A stored query is ordinary data. "All queries that touch type `owns`" is a normal query: `q:Match` atoms whose `q:type` or `q:isa` slot holds the `q:Const` of `owns`.
- Because a constant is a `q:Const` that refers to its element by id, renaming a type does not break stored queries.
- Stored queries are Data-layer elements typed by the Schema-layer `q:` vocabulary, so they can be type-checked, versioned and time-travelled.
- **Ids are Merkle content hashes** (ADR 0012). Every structural `q:` link is `key`. `q:Var` ids come from the variable's binding position in its clause (de Bruijn-style), so α-equivalent queries have the same id. The home is part of the hash, so identical queries collapse within a context and are shared across contexts through Membership. Structure is carried by key links and `q:` Membership subtypes, never by home, so ids form no cycle. The `q:` vocabulary (and `of`) has fixed ids in `[2^15, 2^16)`, fixed by the M2 change, so a query has the same id in every store (ADR 0032). Content-addressed elements are timeless (ADR 0029).
- `q:hints` names and any annotations are non-key links, so they never change a query's id.
- Round-trip law (proved in Lean, tested in Rust): `decode ∘ encode = id` up to α-equivalence. `encode` is a pure function of the AST and the home; there is no fresh-id supply. The surface sugar is normalised to `q:Match` / `q:Call`, so `render` prints the canonical form, and the law holds modulo sugar.

### 7.4 Front-end trait

History covered by `openspec/specs/frontends`: front-ends translate to the Metastrudel DSL, run unstored, and store only on request (ADRs 0065, 0089). M7 is built in `add-query-frontends`.

```rust
pub trait Frontend {
    fn parse(&self, src: &str) -> Result<SurfaceAst>;
    fn compile(&self, ast: &SurfaceAst, home: Id) -> Result<QueryGraph>;  // pure: ids are content hashes
    fn render(&self, q: &QueryGraph) -> Result<String>;   // pretty-print back
}
```

`QueryGraph` is a `Vec<Element>` plus a root context id. Executing a stored query is `load(root) → QueryGraph → plan`.

Every `Frontend` produces the same `q:` metagraph: the Metastrudel DSL now, and SPARQL/Cypher subsets later (M7). The stored form never depends on the front-end. The default `Frontend` impl (`metastrudel-dsl-elpi`) calls the **lean-elpi parser and printer** through `metastrudel-lean-sys`, so the grammar has a single source of truth. A pure-Rust parser can be added later behind the same trait if startup cost or the build footprint matters.

---

## 8. Module contracts

### 8.1 Store (`metastrudel-core::store`)

History: the code in `crates/metastrudel-core/src/store.rs` is normative (ADR 0027); this is its shape at M0. From M3, `ReadView` reads are fallible (`get -> Result<Option<Element>, StoreError>`, `scan -> Scan<'_>` with fallible items), and history is a stream with a limit and a cursor (ADRs 0058, 0075, 0049). Durable stores, compaction, the horizon and the view registry are governed by the `persistence` and `store` specs of `add-persistent-stores` (ADRs 0055–0059, 0072, 0085–0087) and `tg.md/persistence.md`.

```rust
pub trait Store: Send + Sync {
    type View<'a>: ReadView where Self: 'a;
    type Tx<'a>: WriteTx where Self: 'a;
    fn view(&self, at: AsOf) -> Result<Self::View<'_>, StoreError>;   // FutureView after the last commit
    fn write(&self) -> Result<Self::Tx<'_>, StoreError>;              // WriteBusy while another writer is open
    fn durable(&self) -> bool;
    fn last_commit(&self) -> Timestamp;
    fn counters(&self) -> Counters;                                    // versions touched (M3; was `stats`)
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Result<History<'_>, StoreError>;                            // events of [lo, hi), limited, resumable (M3)
    fn compact(&self, h: Timestamp) -> Result<Compaction, StoreError>; // removes versions closed at or before h (M5, ADR 0055)
    fn horizon(&self) -> Timestamp;                                    // views before it are refused
}

pub trait Stats {                                    // advisory planner statistics; they read no version (M3, ADR 0048)
    fn versions(&self) -> u64;
    fn estimate(&self, p: &ScanPattern) -> u64;
    fn distinct(&self, k: IndexKey) -> u64;
}

pub trait ReadView: Stats {
    fn as_of(&self) -> AsOf;                         // resolved; never Now
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError>;   // fallible from M3 (ADR 0075)
    fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a>;              // a stream of Result<Element, StoreError>
}

pub trait WriteTx {
    fn put(&mut self, e: NewElement);                // no tx interval: the store assigns it
    fn retract(&mut self, id: Id);                   // closes tx interval at commit, never deletes
    fn snapshot(&self) -> Vec<Element>;              // every version as of the last commit (the kernel's input)
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError>;   // only kernel::commit builds a CheckedDelta; fallible in durable stores (M5)
    // … delta(), get(), clock_now(), hash()
}
// For reference, the predesign spelled the retract as `fn retract(&mut self, id: Id) -> Result<()>`.
// metastrudel-core::kernel::commit(tx, checker): normalise → cascade → kernel checks → checker → tx.apply
pub struct CommitResult { pub tx: Timestamp, pub asserted: Vec<Id>, pub retracted: Vec<Id>, pub noops: Vec<Id> }

pub struct ScanPattern {
    pub shape: Option<Shape>,        // Atom | Link
    pub home: Option<Id>, pub ty: Option<TyFilter>,   // TyFilter may ask for the subtype closure
    pub subject: Option<Id>, pub object: Option<Term>,
    pub member_of: Option<Id>,       // member-scoped scan; None scans the scope All
}
// Tx(t): every valid time. Now = Bitemporal at the last commit and the clock. A tx after the last commit is refused.
pub enum AsOf { Now, Tx(Timestamp), Bitemporal { valid: Timestamp, tx: Timestamp } }
```

Implementations: `metastrudel-store-mem` (BTreeMaps, used for tests and as the reference), `metastrudel-store-redb`, `metastrudel-store-sqlite`. The same conformance suite (the library crate `metastrudel-store-conformance`, generic over `S: Store`) must pass for each. A store has one writer at a time, and is opened with a `Clock` (ADR 0026, ADR 0023).

### 8.2 Query (`metastrudel-query`)

History: `add-query-engine` governs. `RunOptions` has no `args`, adds `deadline`, and a run may end `Failed` (ADR 0075); `M |- G` follows ADRs 0046 and 0079.

- `prepare(&Answer, &Query) -> Result<Query, EngineError>`: annotate, instantiate the arguments, refuse a Call (`call-needs-reasoner`, until M4) and an unsafe query (`unsafe-variable`), opening no view (design D3, D4).
- `Planner::new(&dyn Stats).plan(&Query) -> Result<Plan, EngineError>`: per flattened conjunction, filters as soon as they are eligible, otherwise the eligible Match of least estimated cost; each Match gets a lookup or a scan with its bound slots pushed (design D5, D6).
- `Executor::run(&Plan, &dyn ReadView, Scope, RunOptions) -> Run`: `Run` is an iterator of `Answer`s over one view, with answer and version limits, a deadline and a cancellation flag; `run.outcome()` is `Complete`, `Truncated`, `Exhausted`, `Cancelled` or `Failed` (design D7, ADR 0075).
- A `q:Match` atom becomes one lookup or scan. From M4 a `q:Call` atom is delegated to a `Reasoner` (§8.3).
- `M |- G` sets the scope of every Match in `G` to `M`, the innermost scope (ADR 0046); from M4, the hypothetical clauses of `M`, if any, go to the reasoner.

### 8.3 Reasoning (`metastrudel-reason`)

History: `add-reasoning` governs, with ADRs 0043, 0079 and 0052.

lean-elpi runs in-process through `Elpi.Host` alone: `Host.declareHost` declares the host predicates (`metastrudel.scan`, `get`, `member`, `call`, `lt`, `le`), `Host.HostFn` answers them and `Host.runSliceIO` runs a query in resumable fuel slices (lean-elpi 0.4.4, ADR 0052). `Reasoner` is the trait of `metastrudel-core::reason`, not the sketch below.

```rust
pub trait Reasoner: Send + Sync {
    fn capabilities(&self) -> Caps;   // FirstOrder | HigherOrder | Hypothetical | Negation(Stratified)
    fn solve(&self, rules: &QueryGraph, goal: &QueryGraph,
             edb: &dyn ReadView, budget: Budget) -> Result<Solutions>;
}
```

- Both reasoners take rules and goals as the decoded `QueryGraph` (the `q:` metagraph), never as text. For lean-elpi, `Codec.lean` decodes to `Elpi.Host.Ast`. For Datalog, `metastrudel-reason-datalog` decodes `q:Clause` / `q:Match` / `q:Call` into its Rust rule IR.
- `metastrudel-reason-datalog` is native, semi-naive and stratified, and it is a first-class engine (ADR 0015). It handles the function-free, first-order fragment bottom-up, so it is the default for recursion (paths, transitive membership, left-recursive rules) and for set-at-a-time evaluation over large graphs.
- **Routing is static, per predicate, at plan time.** Build the predicate dependency graph of the rules a query uses. A strongly connected component goes to Datalog if it and everything it depends on is in the Datalog fragment: function-free, first-order, no `pi` / `=>` / cut / CHR, and stratified negation. Otherwise it goes to lean-elpi. A lean-elpi rule may call a Datalog predicate through the host predicate `metastrudel.call`. A Datalog rule never calls lean-elpi, so Datalog stays pure.
- **Agreement law:** on the Datalog fragment, the two engines return the same **answer set** wherever lean-elpi terminates. Datalog's set may be larger only because lean-elpi failed to terminate. This is checked differentially: Rust Datalog against a naive least-fixpoint evaluator in `metastrudel-ref` (Lean, with `Datalog.lean` stating the semantics), and against lean-elpi on terminating programs.
- `metastrudel-reason-elpi` handles higher-order, `pi`, `=>`, CHR and the user typing rules. It runs on **lean-elpi**, the project's logic-programming engine, and Metastrudel relies on it instead of building its own (ADR 0014):
  - **Only through `Elpi.Host`**, lean-elpi's stable host surface: `loadUnits`, `buildGoal`, `runSlice` / `solveSliced`, `addFacts`, `ast`, `predSig?`. Metastrudel never imports engine internals.
  - **In-process from the start.** `libmetastrudel_lean` is Metastrudel's Lean package (lean-elpi as a Lake dependency) compiled as a static library. `metastrudel-lean-sys` follows lean-elpi's proven C ABI and Rust trampoline pattern (`ffi/leanelpi.c`, `bindings/rust`): one runtime init, panics caught at the boundary.
  - **EDB access** goes through lean-elpi **host predicates** (`declareHost`): `metastrudel.scan`, `metastrudel.get` and `metastrudel.member` call back synchronously into Rust's `ReadView`, so facts are pulled lazily. Payloads are Metastrudel's byte encoding of `Element`. JSON term trees are used only as a debug fallback.
  - **Budgets and cancellation** use resumable fuel slices: Rust runs a slice, checks its cancellation flag, and resumes or drops the query.
  - **Snapshots** (for offline checks and tests) are bulk-loaded with `Host.addFacts`.
  - A **sidecar** (`lake exe metastrudel-elpi`, stdio) is built from the same code. It is an optional crash-isolation and debug mode, not a milestone.
- `metastrudel-engine` applies the per-SCC routing above. `Caps` tells the router what each reasoner accepts.

### 8.4 Transactions (`metastrudel-tx`)

History: `metastrudel-tx` arrives in M6 (`add-certified-checking`), not M1; compaction follows ADRs 0055 and 0087 (`add-persistent-stores`). The composition order, the per-obligation fuel and the Ledger are governed by `add-certified-checking` (ADRs 0060, 0061, 0083, 0084), and the commit budget is the mode's `commit N`, not a `[check]` setting (design D4); the paragraph below is the M1 shape.

Commit order is owned by `metastrudel-core::kernel::commit`: cascade → kernel checks → the supplied `Checker` → apply, or abort with the set of `Violation`s, each naming the rule, the element ids and the context. `metastrudel-tx` (from M1) only composes the `FastChecker` and the optional `ElpiChecker(commit, budget)` into that one `Checker`. Retraction only closes intervals; physical removal is compaction, specified in the `persistence` spec (manual `compact` and the retention policy), not here.

---

## 9. Lean side

History: the `Query.lean` / `Codec.lean` lines and theorem 1 are covered by the `query-codec` spec: the codec works on a canonical AST, with `Normalize.lean`, `Present.lean`, `Wire.lean`, `Vocab.lean` and `Export.lean` beside it.

```
lean/Metastrudel/
  Kernel.lean      -- §5.1
  Sig.lean         -- §5.3, Conforms + Decidable instance
  Typing.lean      -- Typed judgment, layers
  Query.lean       -- canonical query AST, node ids, Encodable, LocalsOk
  Datalog.lean     -- least-fixpoint semantics of the Datalog fragment over decoded q:Clause, stratification check (Decidable), naive evaluator for metastrudel-ref
  Laws.lean        -- theorems
  Ref.lean         -- executable reference checker (lake exe metastrudel-ref)
  Codec.lean       -- canonical AST ⇄ Element encoding (encode, decode, clausesOf, retractProgram)
  Elpi/Builtins.lean  -- metastrudel.scan, metastrudel.get, metastrudel.member as lean-elpi host predicates (declareHost)
  Elpi/LF.lean        -- LF signatures for certified user typing rules; certificate export to Lean (ADR 0014)
  Elpi/Prelude.lean   -- |- , of, sig helpers (embeds elpi/prelude.elpi)
  Export.lean      -- @[export metastrudel_*] C ABI surface: parse, print, encode, decode, solve, check
  Sidecar.lean     -- lake exe metastrudel-elpi (optional debug and crash-isolation mode, ADR 0014)
```

`lakefile.lean` (package `Metastrudel`) requires `lean-elpi` as a git dependency and builds three targets: the executables `metastrudel-ref` and `metastrudel-elpi`, and the static library `metastrudel_lean`.

### 9.1 C ABI contract (`metastrudel-lean-sys`)

- `metastrudel_init()` / `metastrudel_finalize()` wrap `lean_initialize_runtime_module` and module init. Call them once per process, from a dedicated thread pool registered with the Lean runtime.
- All payloads cross the boundary as **byte buffers** (the storage encoding of `Element`, also used by the debug sidecar), never as raw `lean_object*`. That keeps refcounting inside Lean, and there is one serializer.
- Callbacks from Lean into Rust (`metastrudel.scan`) receive an opaque `ReadView` handle plus a `ScanPattern` buffer and return an iterator handle. A Rust panic must never unwind into Lean; catch it at the boundary and return an error code.
- Budgets: every `solve`/`check` takes a step limit, which is checked inside the lean-elpi interpreter loop, plus a cancellation flag that Rust polls.

Theorems to state (proofs can lag the code, but the statements land first):

1. `decode_encode : decode (encode h q) ≈α q` (modulo surface sugar; §7.3), and `encode_alpha : q₁ ≈α q₂ → encode h q₁ = encode h q₂`. History: `query-codec` states them over the canonical AST, where α-equivalence is equality of normal forms and `normalize` removes the sugar
2. `fastcheck_sound : fastCheck g d = ok → ∀ m ∈ affected d, Conforms (g ⊕ d) m (sig m)`
3. `affected_complete`: contexts outside `affected d` keep their conformance after `d`
4. `retract_monotone_time`: as-of queries before the retract timestamp are unchanged
5. `universe_strict`: outside Meta, an element's declared type is in a strictly higher layer (ADR 0017)

**Bridge:** `metastrudel-ref` reads and writes a JSON test-vector format (graph, delta, expected verdict / query, expected encoding). Rust CI runs property tests (`proptest`) that generate graphs, run the Rust FastChecker, and compare against `metastrudel-ref`. The codec needs no differential test because Rust calls the Lean codec directly. Instead, test the marshalling across the boundary: `rust → bytes → Lean → bytes → rust` is the identity.

---

## 10. Repository layout

### 10.1 Names

| Thing | Name |
|---|---|
| Project / product | **Metastrudel** |
| GitHub repo | `metastrudel` (fallback `metastrudel-db` if taken) |
| Rust crate prefix | `metastrudel-*` (lib names `metastrudel_*`) |
| CLI binary | `metastrudel` (crate `metastrudel-cli`) |
| Lean package (lake) | `Metastrudel`, root namespace `Metastrudel` |
| Lean static lib | `metastrudel_lean` → `libmetastrudel_lean.a` |
| Lean executables | `metastrudel-ref` (the reference), `metastrudel-elpi` (debug sidecar) |
| C ABI symbol prefix | `metastrudel_` |
| Elpi builtins namespace | `metastrudel.` (`metastrudel.scan`, `metastrudel.get`, `metastrudel.member`) |
| Query vocabulary prefix | `q:` (types `q:Clause`, `q:Match`, `q:Call`, …) |
| Database file extension | `.metastrudel` |

crates.io, GitHub and domain availability has **not** been checked. If `metastrudel` is taken on crates.io, keep the crate names (they are all prefixed) and publish the umbrella crate as `metastrudel-db`.

### 10.2 Tree

```
metastrudel/
├── Cargo.toml                    (workspace)
├── crates/
│   ├── metastrudel-core/              kernel types, codecs, kernel checks and commit driver, traits (Store, ReadView, Checker, IdGen, Clock, Reasoner, Frontend)
│   ├── metastrudel-id/                monotonic ULID generator, system clock
│   ├── metastrudel-store-conformance/ conformance suite as a library, generic over Store (`run_all`), plus the vector format
│   ├── metastrudel-ref-bridge/        dev-only: talks to `metastrudel-ref serve` for differential tests
│   ├── xtask/                         `cargo xtask save-vector`
│   ├── metastrudel-types/             Sig model, FastChecker
│   ├── metastrudel-codec/             q: vocabulary ids + binary Element (de)serializer (logic lives in Lean)
│   ├── metastrudel-lean-sys/          build.rs runs `lake build metastrudel_lean`, links libmetastrudel_lean + Lean runtime
│   ├── metastrudel-dsl-elpi/          Frontend impl delegating to lean-elpi parse/print
│   ├── metastrudel-query/             planner, executor
│   ├── metastrudel-reason-datalog/    native semi-naive Datalog
│   ├── metastrudel-reason-elpi/       Reasoner on lean-elpi, in-process (sidecar only as a debug mode)
│   ├── metastrudel-store-mem/
│   ├── metastrudel-store-redb/
│   ├── metastrudel-store-sqlite/
│   ├── metastrudel-tx/                composes FastChecker and ElpiChecker into one Checker (from M1)
│   ├── metastrudel-engine/            wiring + config (choose store / reasoner / frontend)
│   └── metastrudel-cli/               binary `metastrudel`
├── lean/
│   ├── lakefile.lean             package Metastrudel; requires lean-elpi; targets metastrudel_lean, metastrudel-ref, metastrudel-elpi
│   ├── lean-toolchain
│   └── Metastrudel/                   §9
├── elpi/
│   ├── prelude.elpi              |- , member, of, sig helpers
│   └── q_vocab.elpi              query vocabulary declarations
├── testvectors/                  generated by metastrudel-ref (`v1/`, plus `v1/regressions/`), consumed by Rust tests
├── fuzz/                         cargo-fuzz target for the storage decoder
├── scripts/                      sorry-count.sh, check-rule-ids.sh, gen-scenario-tests.py
└── docs/
```

`metastrudel-engine` config example:

```toml
[store]     impl = "redb"   path = "db.metastrudel"
[reasoner]  default = "datalog"  fallback = "lean-elpi"
            lean_elpi_mode = "inprocess"      # or "sidecar" (debug)
            sidecar_bin = "lean/.lake/build/bin/metastrudel-elpi"
[frontend]  impl = "elpi"
```

---

## 11. Milestones

History: the milestone order is M0 → M1 → M2 → M3 → M5 → M4 → M6, and M7 is covered by `openspec/specs/frontends`; each milestone after M0 is an OpenSpec change in `openspec/changes/`.

1. **M0 Kernel:** Lean `Kernel` and the kernel laws, plus the Rust `metastrudel-core`, `metastrudel-store-mem`, and the store conformance suite. JSON test vectors. (`Sig` moves to M1.)
2. **M1 Typing:** `FastChecker` for the §6.2 fragment, incremental affected-context computation, and differential tests against `metastrudel-ref`.
3. **M2 Codec:** the `q:` vocabulary, `Codec.lean` on the lean-elpi AST with the round-trip theorem, parse/print/encode/decode exported in-process (ADR 0014), and the Rust marshalling round-trip test. Stored queries are queryable.
4. **M3 Query:** planner and executor over EDB-only queries, `M |- G` scoping, bitemporal `AsOf`.
5. **M4 Reasoning:** `metastrudel-reason-datalog` (semi-naive, stratified negation), `metastrudel-reason-elpi` in-process on lean-elpi through `Elpi.Host`, static per-SCC routing, and the agreement law tests.
6. **M5 Persistence:** `metastrudel-store-redb` and `metastrudel-store-sqlite` pass the conformance suite, compaction.
7. **M6 Certified checking:** the ElpiChecker for user typing rules at commit and offline, with LF rules and Lean-kernel certificates in offline mode.
8. **M7 Front-ends:** optional SPARQL / Cypher subsets that compile to `QueryGraph`. History covered by `openspec/specs/frontends`: front-ends translate to the DSL, run unstored, and store only on request (ADRs 0065, 0089).

## 12. Open questions

1. **[Resolved: ADR 0012]** **Id allocation for query encoding:** content-addressed ids (hash of the α-normal form) would make identical queries collapse to one stored element. That's good for caching but conflicts with per-query annotations. Default proposal: random ids plus a `q:hash` assertion.
2. **[Resolved 2026-12-01: covered; see `tg.md/constraints.md`]** **lean-elpi feature coverage:** confirm which Elpi features the DSL relies on are present in lean-elpi: `=>`, `pi`, cut, modes, CHR constraints, and a step counter for budgets. Missing ones are either added to lean-elpi or removed from the DSL in §7.2. Also confirm whether lean-elpi exposes its term AST as a public Lean type the codec can pattern-match on.
3. **[Resolved: ADR 0053, 0088]** **Lean runtime in-process:** the Lean runtime's threading model (task manager, thread registration) vs Rust's async executor. lean-elpi's host callbacks run synchronously on the calling thread, which fits a dedicated OS thread pool for Lean calls, with Rust talking to it over channels. Confirm with a benchmark at M4.
4. **[Resolved: ADR 0002, 0003]** **Membership representation:** an implicit membership edge per ctx (current design) vs a dedicated `contains` row kind. The dedicated kind is faster but breaks the "everything is El" uniformity.
5. **[Resolved: ADR 0006, not needed in v1]** **Universe polymorphism:** needed for generic signatures (e.g. a `List`-like metavertex over any level)? Defer unless M2 needs it.
6. **[Resolved: ADR 0010]** **Negation and open contexts:** closed-world negation is only sound inside closed (`sig = some`) contexts. Should the planner reject `not` over an open context, or warn?
7. **[Resolved: ADR 0009]** **Value equality across types:** `Int 1` vs `Dec 1.0` in `assert_by_attr_val`. Proposal: there's no cross-type equality, and the canonical encoding comes from the attribute's value type.
8. **[Resolved: ADR 0041]** **Constant resolution in the surface DSL:** the lean-elpi AST names constants by string, but the codec needs `Ref(id)`. How does a surface name (`owns`, `team42`) resolve to an element id: through a `name` attribute in scope, through a prelude-qualified form, or through a literal id syntax (`#01HF…`)? This also decides how `render` prints references. History: covered by the `query-codec` spec: names resolve through `q:Name` atoms of the encoding scope, `metastrudel.ref "<32 hex digits>"` is the literal id form, and `present` prints a name only when it resolves back.
9. **[Resolved: ADR 0014]** **ABI reuse:** reuse lean-elpi's ABI and host-predicate design, with Metastrudel's byte encoding of `Element`.
10. **[Resolved: ADR 0015, kept]** **Native Datalog reasoner:** kept as the bottom-up engine for the first-order fragment, routed per SCC.

## 13. Glossary

The canonical glossary is `CONTEXT.md`. These are the core terms:

- **Element:** anything stored with an identity, with one home, one declared type and a time. Either an Atom or a Link.
- **Atom:** an element with no subject or object; pure identity.
- **Link:** an element from a subject to an object (an element or a value). Its type is its predicate. Roles, attributes and memberships are links.
- **Type:** an element that classifies elements. It is either declared (global, stored) or derived (inside a context).
- **Context:** an element that groups members and frames typing. It is closed by `conforms_to`, and otherwise open.
- **Signature:** a context of types; the schema as data. It may declare **Parameters**, which each context **binds**.
- **Home / Member:** where an element is asserted (exactly one) / what is in a context (home ∪ Membership links).
- **Layer:** Data, Schema or Meta.
- **EDB / IDB:** stored facts / rule-derived predicates.
- **QueryGraph:** the in-memory form of a stored query (the stored elements are the **Stored query**; the decoded form is the **Canonical program**).
