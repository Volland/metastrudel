# Nestor — Dependently Typed Metagraph DB — Design Handover

**Status:** design handover, ready for implementation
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

The query language, the **Nestor DSL**, is **homoiconic**: a query or rule compiles to a metagraph that uses the same kernel and can be stored, versioned, typed and queried like any other data.

## 2. Hard requirements

1. **Query, Store and Reasoning are separate, swappable modules**, connected only through traits defined in `nestor-core`.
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
        │ nestor-dsl-elpi  (later: nestor-dsl-sparql, -cypher)│
        └────────────────────────┬─────────────────────────┘
                                 │ QueryGraph (a metagraph)
                      ┌──────────▼──────────┐
                      │    nestor-query     │ planner + executor
                      └────┬───────────┬────┘
        ReadView / Store   │           │  Reasoner trait
     ┌─────────────────────▼──┐   ┌────▼──────────────────────┐
     │ nestor-store (trait)   │   │ nestor-reason (trait)     │
     ├────────────────────────┤   ├───────────────────────────┤
     │ nestor-store-mem       │   │ nestor-reason-datalog     │ first-order
     │ nestor-store-redb      │   │ nestor-reason-elpi        │ higher-order
     │ nestor-store-sqlite    │   └────────────┬──────────────┘
     └───────────▲────────────┘                │ C ABI (nestor-lean-sys)
                 │                             ▼
     ┌───────────┴────────────┐   ┌───────────────────────────┐
     │ nestor-tx              │   │ lean/ Nestor              │
     │   ◄──► nestor-types    │   │  libnestor_lean (static)  │
     │   (decidable checker)  │   │  lean-elpi interpreter    │
     └───────────▲────────────┘   │  Codec (AST ⇄ Element)    │
                 │                │  parser / printer         │
     ┌───────────┴────────────┐   └───────────────────────────┘
     │ nestor-core            │ ids, kernel, values, traits (no I/O)
     └────────────────────────┘

   lean/Nestor: kernel spec + proofs + nestor-ref ── test vectors ──► Rust CI
```

**Dependency rule:** every crate depends on `nestor-core`. Store, query and reasoning crates **never depend on each other**, only on traits. `nestor-engine` is the only crate that wires the concrete implementations together.

---

## 5. Kernel data model

Decisions: ADR 0002–0010 in `docs/adr/`. Glossary: `CONTEXT.md`. Invariants: `tg.md/kernel-invariants.md`.

### 5.1 Lean specification (normative)

```lean
-- lean/Nestor/Kernel.lean
structure Id where raw : UInt128      -- ULID / UUIDv7, or a content hash (§5.5)

inductive Layer | data | schema | meta -- ADR 0006; derived, never stored
  deriving DecidableEq, Repr, Ord

inductive Value                        -- 8 closed primitives (ADR 0009)
  | bool (b : Bool) | int (i : Int) | dec (d : Decimal) | str (s : String)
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
- `member M x :⇔ home x = M ∨ ∃ live l : Membership, l.link = some (M, .ref x)`.
- "What is in M" always means `member M`. Home is used only for "who said this".

### 5.2 Layers and the prelude

There are three named layers (ADR 0006). The layer is derived:

- A **Data** element has a Schema or Meta declared type.
- A **Schema** element (a user type, link type, signature or parameter) has a Meta declared type.
- **Meta** elements are the prelude. They are axiomatic: the checker implements them, and nothing types them.
- A link's layer is the layer of its subject.

**Layer rule:** a Schema type classifies only Data. A Meta type classifies any lower layer. A Schema type can therefore never classify a Schema element, so no user-built paradox is possible, and Meta ends the tower without `Type : Type`.

Prelude (fixed ids; `lean/Nestor/Prelude.lean`, mirrored in `nestor-core`):

| Prelude element | Is a | Meaning |
|---|---|---|
| `Type` | atom type | classifies Schema atom types (`Person`) |
| `LinkType` | atom type | classifies Schema link types (`name`, `owner`) |
| `Signature` | atom type, `sub_of Context` | a Schema context whose members are types |
| `Parameter` | atom type, `sub_of LinkType` | a type slot of a signature (§5.3) |
| `Node`, `Edge`, `Context` | atom types | base atom types that users subtype |
| `Role`, `Attribute`, `Membership` | link types | base link types: edge→player, owner→value, context→member |
| `sub_of`, `refines` | link types | type → type, and type → refinement predicate |
| `domain`, `range`, `card` | link types | the rules on a link type (§5.3) |
| `key` | link type | marks a link type as part of its subject's identity; makes the subject type content-addressed (§5.5) |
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

**Typing judgment** (`lean/Nestor/Typing.lean`):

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
// nestor-core/src/element.rs
pub struct Element {
    pub id:      Id,            // u128
    pub home:    Id,            // asserted-in context
    pub ty:      Id,            // declared type; for a link, its predicate
    pub subject: Option<Id>,    // Some ⇔ link
    pub object:  Option<Term>,  // Some ⇔ link (invariant: subject.is_some() == object.is_some())
    pub valid:   Interval,
    pub tx:      Interval,
}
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
| `time` | tx.start | time travel and as-of queries |

### 5.5 Values and identity

- Values come from the 8 primitives only. There is no cross-primitive equality (`Int 1 ≠ Dec 1.0`), because a link type's `range` fixes the encoding.
- Scalar user types are refinements, for example `Email refines Str by regex`.
- Structured "values" are atoms with attribute links, for example Money = `amount : Dec` + `currency : Iri`.
- A type is **content-addressed** when one or more of its link types are marked `key` (ADR 0012). An instance's id is `hash(home, type, sorted key links (type, object))`. Key links are themselves content-addressed by `(subject, type, object)`. Equal content in the same home is therefore one element. The same content in another context is a different element, and it is shared through Membership instead.
- The atom and its key links are asserted in one transaction. A key link cannot be retracted without retracting its subject, because that would change the subject's identity.

### 5.6 Writes

Assert and retract are the only writes (ADR 0008). The invariants in `tg.md/kernel-invariants.md` are normative:

- **Lifetime containment:** a link's valid and tx intervals lie within those of its subject and its element object.
- **Cascade:** retracting an element retracts every live link touching it, transitively. The cascade is added to the delta before checking.
- **Type in use:** retracting a type that is the declared type of a live element, or that a live signature rule mentions, is rejected.

---

## 6. Typing

### 6.1 Two checkers, one trait

```rust
// nestor-core/src/check.rs
pub trait Checker: Send + Sync {
    fn check_delta(&self, view: &dyn ReadView, delta: &Delta)
        -> Result<CheckReport, Violation>;
}
```

- `nestor-types::FastChecker` is native Rust and incremental over the decidable fragment. It runs on every write transaction.
- `nestor-reason-elpi::ElpiChecker` runs user-defined typing rules on lean-elpi (ADR 0014). It is opt-in per signature and runs at commit with a fuel budget, or asynchronously ("offline"). Rules written as **LF** signatures (lean-elpi's λΠ layer) yield proof terms. In offline mode these are exported and checked by the Lean kernel as **certificates**, so a user typing rule can be proved, not just run.

### 6.2 Decidable fragment (FastChecker)

The FastChecker compiles each signature context with `decodeSig` into a rule table keyed by `(signature, link type)`, with the `extends` closure intersected in. The table is cached per signature and invalidated by any assert or retract on the signature's members, on its rule links, or on a signature it extends. It checks:

- **Layer rule** (§5.2) and the **kernel invariants** (§5.6): containment, a complete cascade, type in use.
- **Declared-type membership** in closed contexts: every member's declared type is in (or a subtype of a type in) the signature.
- **`sub_of` DAG reachability**, and **acyclicity** of `sub_of` and of membership between contexts.
- **Link-type rules** from every signature the context conforms to, intersected: `domain` and `range` (a type, or a parameter resolved by finite binding lookup), and `card` per subject within the context.
- **Member cardinality:** a `card` on a signature's Membership link to a type.
- **Value refinements** on primitives: range, enum, regex (linear-time engine only), length.

Anything else is a `refines` whose predicate is `External(rule_id, mode)` with `mode ∈ {commit(budget), offline}`, run by the ElpiChecker.

### 6.3 Incremental strategy

A delta, including its cascade, touches a set of elements. Compute the **affected contexts**: the `home` of every touched row, plus every `M` with `member M x` for a touched `x` (one hop via `ops` on Membership), plus the subject's contexts for every touched link. Re-check only the rules of those contexts' signatures that mention the touched types. Retracting a member can break a cardinality in every containing context, which is the main cost driver, so keep membership fan-in statistics. Changing a binding re-checks every rule in that context that names the parameter. A schema change invalidates the compiled rule table of its signature.

---

## 7. The Nestor DSL and the homoiconic query

There is **one language, one stored form, and two engines** (ADR 0016):

```
you write   Nestor DSL  (Elpi syntax + Nestor vocabulary, §7.2)
              │  lean-elpi parser → Codec.lean (§7.3)
stored as   q: metagraph  (q:Program / q:Clause / q:Match / q:Call: ordinary Data)
              │  planner decodes and routes each rule SCC (§8.3)
runs on     q:Match → scans  ·  q:Call → Datalog (Datalog-fragment SCCs) | lean-elpi (the rest)
```

Users write only the Nestor DSL. Datalog is a fragment of it, not a separate syntax. Every query, rule set and signature is stored as the `q:` metagraph, whichever engine later runs it. Engines are backends and never define syntax or storage.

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

`M |- G` is sugar for "assume the facts of M, then prove G" (`facts_of M => G`). The engine may implement it without materialising anything (§8.3).

### 7.3 Encoding a query as a metagraph

The query language is a **Schema-layer vocabulary over the existing kernel** (prefix `q:`), not new kernel shapes (ADR 0011). The canonical encoding is written in Lean (`lean/Nestor/Codec.lean`) directly over the lean-elpi term AST, and it is exported through the C ABI. The Rust `nestor-codec` crate only holds the `q:` vocabulary ids and the marshalling. It contains no encoding logic of its own.

There are exactly **two query atom forms**:

| Elpi construct | Metagraph encoding |
|---|---|
| **EDB atom** (any stored-element pattern: `owns E`, `owner E X`, `el E H T S O`) | atom of type `q:Match`, with up to five slot links `q:id`, `q:home`, `q:type`, `q:subject`, `q:object`. A missing slot is a wildcard. Maps 1:1 onto `ScanPattern` |
| **IDB atom** `p t1..tn` | atom of type `q:Call`, with a `q:pred` link to the predicate element and `q:arg` links, each carrying a `q:pos = i` attribute (a link on a link) |
| typing atom `p X` (derived) | `q:Call` of the prelude predicate `of` with args `(scope, X, p)` |
| program / rule set | Context of type `q:Program` |
| clause `H :- B` | Context of type `q:Clause`, a member of the program. Its atoms are linked by `q:head` / `q:body` (subtypes of Membership) |
| logic variable | atom of type `q:Var`, with attribute `q:hint = "X"` (the name is a hint only; identity is the id) |
| constant / element ref | slot or arg link object = `Ref(id)`, so a query points at live data and types |
| literal | slot or arg link object = `Val(v)`. In the lean-elpi AST, Int and Str are native literals. Bool, Dec, Bytes, Time, Duration and Iri are tagged applications (`nestor.dec "1.50"`). `float` is never used (`tg.md/constraints.md`) |
| `pi x\ G` | Context of type `q:Pi`, with a binder `q:Var` and the body as members |
| `G => H` / `M \|- G` | Context of type `q:Hyp`, with sub-contexts `q:assume` and `q:goal` |
| conjunction order | `q:pos = i` on the `q:body` membership link (order is semantic for Elpi cuts) |

Consequences:

- A stored query is ordinary data. "All queries that touch type `owns`" is a normal query: `q:Match` atoms whose `q:type` slot links to `owns`.
- Because constants are `Ref(id)`, renaming a type does not break stored queries.
- Stored queries are Data-layer elements typed by the Schema-layer `q:` vocabulary, so they can be type-checked, versioned and time-travelled.
- **Ids are Merkle content hashes** (ADR 0012). Every structural `q:` link is `key`. `q:Var` ids come from the variable's binding position in its clause (de Bruijn-style), so α-equivalent queries have the same id. The home is part of the hash, so identical queries collapse within a context and are shared across contexts through Membership.
- `q:hint` names and any annotations are non-key links, so they never change a query's id.
- Round-trip law (proved in Lean, tested in Rust): `decode ∘ encode = id` up to α-equivalence. `encode` is a pure function of the AST and the home; there is no fresh-id supply. The surface sugar is normalised to `q:Match` / `q:Call`, so `render` prints the canonical form, and the law holds modulo sugar.

### 7.4 Front-end trait

```rust
pub trait Frontend {
    fn parse(&self, src: &str) -> Result<SurfaceAst>;
    fn compile(&self, ast: &SurfaceAst, ids: &mut dyn IdGen) -> Result<QueryGraph>;
    fn render(&self, q: &QueryGraph) -> Result<String>;   // pretty-print back
}
```

`QueryGraph` is a `Vec<Element>` plus a root context id. Executing a stored query is `load(root) → QueryGraph → plan`.

Every `Frontend` produces the same `q:` metagraph: the Nestor DSL now, and SPARQL/Cypher subsets later (M7). The stored form never depends on the front-end. The default `Frontend` impl (`nestor-dsl-elpi`) calls the **lean-elpi parser and printer** through `nestor-lean-sys`, so the grammar has a single source of truth. A pure-Rust parser can be added later behind the same trait if startup cost or the build footprint matters.

---

## 8. Module contracts

### 8.1 Store (`nestor-store`)

```rust
pub trait Store: Send + Sync {
    type R<'a>: ReadView where Self: 'a;
    type W<'a>: WriteTx  where Self: 'a;
    fn read(&self, at: AsOf) -> Result<Self::R<'_>>;
    fn write(&self) -> Result<Self::W<'_>>;
}

pub trait ReadView {
    fn get(&self, id: Id) -> Result<Option<Element>>;
    fn scan(&self, p: &ScanPattern) -> Result<Box<dyn Iterator<Item = Result<Element>> + '_>>;
    fn stats(&self) -> &dyn Stats;   // cardinalities for the planner
}

pub trait WriteTx: ReadView {
    fn put(&mut self, s: Element) -> Result<()>;
    fn retract(&mut self, id: Id, at: Timestamp) -> Result<()>;  // closes tx interval, never deletes
    fn commit(self, checker: &dyn Checker) -> Result<CommitInfo>;
}

pub struct ScanPattern {
    pub shape: Option<Shape>,        // Atom | Link
    pub home: Option<Id>, pub ty: Option<TyFilter>,   // TyFilter may ask for the subtype closure
    pub subject: Option<Id>, pub object: Option<Term>,
    pub within: Option<Id>,          // member-scoped scan (§5.1)
}
pub enum AsOf { Now, Tx(Timestamp), Bitemporal { valid: Timestamp, tx: Timestamp } }
```

Implementations: `nestor-store-mem` (BTreeMaps, used for tests and as the reference), `nestor-store-redb`, `nestor-store-sqlite`. The same conformance test suite (`nestor-store/tests/conformance.rs`, generic over `S: Store`) must pass for each.

### 8.2 Query (`nestor-query`)

- `Planner::plan(&QueryGraph, &dyn Stats) -> Plan`: join ordering over `q:Match` / `q:Call` atoms, with index choice from `ScanPattern`.
- `Executor::run(&Plan, &dyn ReadView, Option<&dyn Reasoner>) -> Stream<Bindings>`.
- A `q:Call` atom (an IDB predicate) is delegated to the `Reasoner`. A `q:Match` atom (EDB) becomes one scan.
- `M |- G` compiles to `within = M` on every scan in `G`, plus delegating the hypothetical clauses of `M`, if any, to the reasoner.

### 8.3 Reasoning (`nestor-reason`)

```rust
pub trait Reasoner: Send + Sync {
    fn capabilities(&self) -> Caps;   // FirstOrder | HigherOrder | Hypothetical | Negation(Stratified)
    fn solve(&self, rules: &QueryGraph, goal: &QueryGraph,
             edb: &dyn ReadView, budget: Budget) -> Result<Solutions>;
}
```

- Both reasoners take rules and goals as the decoded `QueryGraph` (the `q:` metagraph), never as text. For lean-elpi, `Codec.lean` decodes to `Elpi.Host.Ast`. For Datalog, `nestor-reason-datalog` decodes `q:Clause` / `q:Match` / `q:Call` into its Rust rule IR.
- `nestor-reason-datalog` is native, semi-naive and stratified, and it is a first-class engine (ADR 0015). It handles the function-free, first-order fragment bottom-up, so it is the default for recursion (paths, transitive membership, left-recursive rules) and for set-at-a-time evaluation over large graphs.
- **Routing is static, per predicate, at plan time.** Build the predicate dependency graph of the rules a query uses. A strongly connected component goes to Datalog if it and everything it depends on is in the Datalog fragment: function-free, first-order, no `pi` / `=>` / cut / CHR, and stratified negation. Otherwise it goes to lean-elpi. A lean-elpi rule may call a Datalog predicate through the host predicate `nestor.call`. A Datalog rule never calls lean-elpi, so Datalog stays pure.
- **Agreement law:** on the Datalog fragment, the two engines return the same **answer set** wherever lean-elpi terminates. Datalog's set may be larger only because lean-elpi failed to terminate. This is checked differentially: Rust Datalog against a naive least-fixpoint evaluator in `nestor-ref` (Lean, with `Datalog.lean` stating the semantics), and against lean-elpi on terminating programs.
- `nestor-reason-elpi` handles higher-order, `pi`, `=>`, CHR and the user typing rules. It runs on **lean-elpi**, the project's logic-programming engine, and Nestor relies on it instead of building its own (ADR 0014):
  - **Only through `Elpi.Host`**, lean-elpi's stable host surface: `loadUnits`, `buildGoal`, `runSlice` / `solveSliced`, `addFacts`, `ast`, `predSig?`. Nestor never imports engine internals.
  - **In-process from the start.** `libnestor_lean` is Nestor's Lean package (lean-elpi as a Lake dependency) compiled as a static library. `nestor-lean-sys` follows lean-elpi's proven C ABI and Rust trampoline pattern (`ffi/leanelpi.c`, `bindings/rust`): one runtime init, panics caught at the boundary.
  - **EDB access** goes through lean-elpi **host predicates** (`declareHost`): `nestor.scan`, `nestor.get` and `nestor.member` call back synchronously into Rust's `ReadView`, so facts are pulled lazily. Payloads are Nestor's byte encoding of `Element`. JSON term trees are used only as a debug fallback.
  - **Budgets and cancellation** use resumable fuel slices: Rust runs a slice, checks its cancellation flag, and resumes or drops the query.
  - **Snapshots** (for offline checks and tests) are bulk-loaded with `Host.addFacts`.
  - A **sidecar** (`lake exe nestor-elpi`, stdio) is built from the same code. It is an optional crash-isolation and debug mode, not a milestone.
- `nestor-engine` applies the per-SCC routing above. `Caps` tells the router what each reasoner accepts.

### 8.4 Transactions (`nestor-tx`)

Order: open write → `put`/`retract` → compute the delta → `FastChecker` → optional `ElpiChecker(commit, budget)` → commit, or abort with a `Violation` that names the context, constraint and element ids. Retraction only closes intervals; physical GC is a separate compaction job.

---

## 9. Lean side

```
lean/Nestor/
  Kernel.lean      -- §5.1
  Sig.lean         -- §5.3, Conforms + Decidable instance
  Typing.lean      -- Typed judgment, universe levels
  Query.lean       -- query AST, encode/decode
  Datalog.lean     -- least-fixpoint semantics of the Datalog fragment over decoded q:Clause, stratification check (Decidable), naive evaluator for nestor-ref
  Laws.lean        -- theorems
  Ref.lean         -- executable reference checker (lake exe nestor-ref)
  Codec.lean       -- canonical Elpi AST ⇄ Element encoding (on lean-elpi terms)
  Elpi/Builtins.lean  -- nestor.scan, nestor.get, nestor.member as lean-elpi host predicates (declareHost)
  Elpi/LF.lean        -- LF signatures for certified user typing rules; certificate export to Lean (ADR 0014)
  Elpi/Prelude.lean   -- |- , of, sig helpers (embeds elpi/prelude.elpi)
  Export.lean      -- @[export nestor_*] C ABI surface: parse, print, encode, decode, solve, check
  Sidecar.lean     -- lake exe nestor-elpi (phase 1 stdio server)
```

`lakefile.lean` (package `Nestor`) requires `lean-elpi` as a git dependency and builds three targets: the executables `nestor-ref` and `nestor-elpi`, and the static library `nestor_lean`.

### 9.1 C ABI contract (`nestor-lean-sys`)

- `nestor_init()` / `nestor_finalize()` wrap `lean_initialize_runtime_module` and module init. Call them once per process, from a dedicated thread pool registered with the Lean runtime.
- All payloads cross the boundary as **byte buffers** (the same binary `Element` encoding as the sidecar protocol), never as raw `lean_object*`. That keeps refcounting inside Lean, and phases 1 and 2 share one serializer.
- Callbacks from Lean into Rust (`nestor.scan`) receive an opaque `ReadView` handle plus a `ScanPattern` buffer and return an iterator handle. A Rust panic must never unwind into Lean; catch it at the boundary and return an error code.
- Budgets: every `solve`/`check` takes a step limit, which is checked inside the lean-elpi interpreter loop, plus a cancellation flag that Rust polls.

Theorems to state (proofs can lag the code, but the statements land first):

1. `decode_encode : decode (encode h q) ≈α q` (modulo surface sugar; §7.3), and `encode_alpha : q₁ ≈α q₂ → encode h q₁ = encode h q₂`
2. `fastcheck_sound : fastCheck g d = ok → ∀ m ∈ affected d, Conforms (g ⊕ d) m (sig m)`
3. `affected_complete`: contexts outside `affected d` keep their conformance after `d`
4. `retract_monotone_time`: as-of queries before the retract timestamp are unchanged
5. `universe_strict : Typed g m x t → level x < level t`

**Bridge:** `nestor-ref` reads and writes a JSON test-vector format (graph, delta, expected verdict / query, expected encoding). Rust CI runs property tests (`proptest`) that generate graphs, run the Rust FastChecker, and compare against `nestor-ref`. The codec needs no differential test because Rust calls the Lean codec directly. Instead, test the marshalling across the boundary: `rust → bytes → Lean → bytes → rust` is the identity.

---

## 10. Repository layout

### 10.1 Names

| Thing | Name |
|---|---|
| Project / product | **Nestor** |
| GitHub repo | `nestor` (fallback `nestor-db` if taken) |
| Rust crate prefix | `nestor-*` (lib names `nestor_*`) |
| CLI binary | `nestor` (crate `nestor-cli`) |
| Lean package (lake) | `Nestor`, root namespace `Nestor` |
| Lean static lib | `nestor_lean` → `libnestor_lean.a` |
| Lean executables | `nestor-ref` (reference checker), `nestor-elpi` (sidecar) |
| C ABI symbol prefix | `nestor_` |
| Elpi builtins namespace | `nestor.` (`nestor.scan`, `nestor.get`, `nestor.contains`) |
| Query vocabulary prefix | `q:` (types `q:Clause`, `q:Atom`, …) |
| Database file extension | `.nestor` |

crates.io, GitHub and domain availability has **not** been checked. If `nestor` is taken on crates.io, keep the crate names (they are all prefixed) and publish the umbrella crate as `nestor-db`.

### 10.2 Tree

```
nestor/
├── Cargo.toml                    (workspace)
├── crates/
│   ├── nestor-core/              kernel types, Element, Value, traits (Store, ReadView, Checker, Reasoner, Frontend)
│   ├── nestor-types/             Sig model, FastChecker
│   ├── nestor-codec/             q: vocabulary ids + binary Element (de)serializer (logic lives in Lean)
│   ├── nestor-lean-sys/          build.rs runs `lake build nestor_lean`, links libnestor_lean + Lean runtime
│   ├── nestor-dsl-elpi/          Frontend impl delegating to lean-elpi parse/print
│   ├── nestor-query/             planner, executor
│   ├── nestor-reason-datalog/    native semi-naive Datalog
│   ├── nestor-reason-elpi/       Reasoner on lean-elpi: sidecar (phase 1), in-process (phase 2)
│   ├── nestor-store-mem/
│   ├── nestor-store-redb/
│   ├── nestor-store-sqlite/
│   ├── nestor-tx/
│   ├── nestor-engine/            wiring + config (choose store / reasoner / frontend)
│   └── nestor-cli/               binary `nestor`
├── lean/
│   ├── lakefile.lean             package Nestor; requires lean-elpi; targets nestor_lean, nestor-ref, nestor-elpi
│   ├── lean-toolchain
│   └── Nestor/                   §9
├── elpi/
│   ├── prelude.elpi              |- , contains, of, sig helpers
│   └── q_vocab.elpi              query vocabulary declarations
├── testvectors/                  generated by nestor-ref, consumed by Rust tests
└── docs/
```

`nestor-engine` config example:

```toml
[store]     impl = "redb"   path = "db.nestor"
[reasoner]  default = "datalog"  fallback = "lean-elpi"
            lean_elpi_mode = "sidecar"        # or "inprocess"
            sidecar_bin = "lean/.lake/build/bin/nestor-elpi"
[frontend]  impl = "elpi"
[check]     elpi_commit_budget_steps = 100000
```

---

## 11. Milestones

1. **M0 Kernel:** Lean `Kernel`/`Sig` plus the Rust `nestor-core`, `nestor-store-mem`, and the store conformance suite. JSON test vectors.
2. **M1 Typing:** `FastChecker` for the §6.2 fragment, incremental affected-context computation, and differential tests against `nestor-ref`.
3. **M2 Codec:** the `q:` vocabulary, `Codec.lean` on the lean-elpi AST with the round-trip theorem, the `nestor-elpi` sidecar exposing parse/print/encode/decode, and the Rust marshalling round-trip test. Stored queries are queryable.
4. **M3 Query:** planner and executor over EDB-only queries, `M |- G` scoping, bitemporal `AsOf`.
5. **M4 Reasoning:** `nestor-reason-datalog` (semi-naive, stratified negation), `nestor-reason-elpi` in-process on lean-elpi through `Elpi.Host`, static per-SCC routing, and the agreement law tests.
6. **M5 Persistence:** `nestor-store-redb` and `nestor-store-sqlite` pass the conformance suite, compaction.
7. **M6 Certified checking:** the ElpiChecker for user typing rules at commit and offline, with LF rules and Lean-kernel certificates in offline mode.
8. **M7 Front-ends:** optional SPARQL / Cypher subsets that compile to `QueryGraph`.

## 12. Open questions

1. **[Resolved: ADR 0012]** **Id allocation for query encoding:** content-addressed ids (hash of the α-normal form) would make identical queries collapse to one stored element. That's good for caching but conflicts with per-query annotations. Default proposal: random ids plus a `q:hash` assertion.
2. **[Resolved 2026-12-01: covered; see `tg.md/constraints.md`]** **lean-elpi feature coverage:** confirm which Elpi features the DSL relies on are present in lean-elpi: `=>`, `pi`, cut, modes, CHR constraints, and a step counter for budgets. Missing ones are either added to lean-elpi or removed from the DSL in §7.2. Also confirm whether lean-elpi exposes its term AST as a public Lean type the codec can pattern-match on.
3. **Lean runtime in-process:** the Lean runtime's threading model (task manager, thread registration) vs Rust's async executor. lean-elpi's host callbacks run synchronously on the calling thread, which fits a dedicated OS thread pool for Lean calls, with Rust talking to it over channels. Confirm with a benchmark at M4.
4. **[Resolved: ADR 0002, 0003]** **Membership representation:** an implicit membership edge per ctx (current design) vs a dedicated `contains` row kind. The dedicated kind is faster but breaks the "everything is El" uniformity.
5. **[Resolved: ADR 0006, not needed in v1]** **Universe polymorphism:** needed for generic signatures (e.g. a `List`-like metavertex over any level)? Defer unless M2 needs it.
6. **[Resolved: ADR 0010]** **Negation and open contexts:** closed-world negation is only sound inside closed (`sig = some`) contexts. Should the planner reject `not` over an open context, or warn?
7. **[Resolved: ADR 0009]** **Value equality across types:** `Int 1` vs `Dec 1.0` in `assert_by_attr_val`. Proposal: there's no cross-type equality, and the canonical encoding comes from the attribute's value type.
8. **Constant resolution in the surface DSL:** the lean-elpi AST names constants by string, but the codec needs `Ref(id)`. How does a surface name (`owns`, `team42`) resolve to an element id: through a `name` attribute in scope, through a prelude-qualified form, or through a literal id syntax (`#01HF…`)? This also decides how `render` prints references.
9. **[Resolved: ADR 0014]** **ABI reuse:** reuse lean-elpi's ABI and host-predicate design, with Nestor's byte encoding of `Element`.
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
- **QueryGraph:** the metagraph encoding of an Elpi program or query.
