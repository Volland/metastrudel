---
type: Concept
openspec: [kernel, store, persistence, typing, query-codec, query, reasoning, frontends, certified-checking]
---
# Concept model

Metastrudel's data model in five terms: Element, Link, Type, Context, Signature. Everything else is a bootstrap type built from them. The glossary lives in `CONTEXT.md`.

## Element

Anything stored with an identity, carrying one type, one home context and a bitemporal time. An element is either an Atom (pure identity) or a Link.

- decided_by:: [[tg.md/adr/0002-two-shape-kernel]]

## Link

An element connecting a subject element to an object (an element or a value), whose type is its predicate. Roles, attributes and memberships are all link types.

- decided_by:: [[tg.md/adr/0002-two-shape-kernel]]

## Type

An element that classifies elements in a lower layer (Data, Schema, Meta). Node, Edge, Context, Role, Attribute and Membership are bootstrap types.

- decided_by:: [[tg.md/adr/0002-two-shape-kernel]] {aspect: "types are elements"}
- decided_by:: [[tg.md/adr/0006-three-named-layers]] {aspect: "classifies a lower layer"}
- decided_by:: [[tg.md/adr/0007-one-declared-type]] {aspect: "one declared type"}

## Context

An element that groups elements and is the frame in which typing is judged (`M ⊢ x : T`). It is closed when it has a signature and open when it has none.

- decided_by:: [[tg.md/adr/0002-two-shape-kernel]] {aspect: "a context is a type of atom"}
- decided_by:: [[tg.md/adr/0004-signatures-are-contexts]] {aspect: "closed by a signature"}

## Home and Member

Every element has exactly one home (the context it is asserted in), and it is a member of its home plus of any context that links it through a Membership link.

Home ends the regress: a Membership link is itself an element, so it needs a home that is not given by another membership. Homes form a tree under the prelude context Root, which is its own home; a home is always a live context, and a context cannot be retracted while it is a home. A type whose instances are homes cannot leave the Context family. Membership is not transitive, so Root's members are only what is homed in it; the global view is the scope All, not a context.

A Membership link is a link whose type is Membership or a subtype of it. A link type cannot enter or leave that family while it has live links.

- decided_by:: [[tg.md/adr/0003-home-implies-membership]]
- decided_by:: [[tg.md/adr/0021-root-context-and-home-integrity]] {aspect: "Root and home integrity"}
- decided_by:: [[tg.md/adr/0022-membership-by-subtype]] {aspect: "membership through subtypes"}
- decided_by:: [[tg.md/adr/0028-global-view-is-a-scope]] {aspect: "Root is not the global view"}
- decided_by:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {aspect: "Context family frozen while in use"}

## Signature

A context whose members are the types, link types, parameters and rules another context may use: schema stored as data in the Schema layer. A context is closed by a `conforms_to` link to a signature.

Link types carry their rules as links on themselves: `domain`, `range` and `card`. Each rule binds only the signature that is its home, so signatures can share a link type and differ in rules. `sub_of`, `refines` and `key` are global. `extends` and multiple conformance combine rules by intersection. The Lean `Constraint` list is the decoding of a signature context, not a separate store.

The rules that bind a closed Context form its **rule table**: the union, over its `conforms_to` Links, of each Signature's extension closure, read through the signature view (`decodeSig`). Every rule Link must hold, and rules that no type can meet together are a rule conflict ([[typing-rules#^rule-conflict]]). The **FastChecker** (checker `fast`) enforces the rule table at commit over the affected Contexts, with the typing rule ids of [[typing-rules]]; after a commit made with another checker it checks the whole graph.

- decided_by:: [[tg.md/adr/0004-signatures-are-contexts]]
- decided_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {aspect: "rules scoped by home"}
- decided_by:: [[tg.md/adr/0036-rule-intersection-and-conflicts]] {aspect: "rule table and rule conflicts"}
- decided_by:: [[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]] {aspect: "card conflicts on one exact link type"}
- decided_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {aspect: "the FastChecker's violations and rule ids"}
- decided_by:: [[tg.md/adr/0080-checker-lifetime-per-store]] {aspect: "full check after a foreign checker's commit"}

## Parameters and bindings

The only form of type dependency: a signature declares type parameters, and each `conforms_to` link binds them, so `M ⊢ x : Agent` resolves through M's binding.

A type depends on a value only through refinement by a decidable predicate. Anything stronger is a user Elpi rule that runs at commit time under a budget, or offline.

Parameters are inherited through `extends`, and each `conforms_to` Link carries exactly one Binding per Parameter ([[typing-rules#^binding]]). A closed Context **conforms** when it breaks no rule of its rule table (`Conforms`); a graph is typed-well-formed when every closed Context conforms, every Signature is consistent and every refinement is well-formed.

- decided_by:: [[tg.md/adr/0005-parameterised-signatures]]
- decided_by:: [[tg.md/adr/0036-rule-intersection-and-conflicts]] {aspect: "conformance: every rule Link must hold"}

## Layers

Three fixed, named tiers: Data, Schema and Meta. Schema types classify only Data, and Meta types classify any lower layer. Meta is axiomatic, so the checker implements it and nothing types it.

Parameters range over Schema types only, so v1 needs no universe polymorphism.

The layer is one ordered function: a prelude element is Meta; a link has its subject's layer; an atom typed by Type, LinkType, Role, Attribute, Signature or Parameter is Schema; an atom typed by Node, Edge, Context or a Schema type is Data; anything else has no layer and is rejected. The kernel also checks the subject and object kinds of every Meta link. Outside Meta, a declared type is always in a strictly higher layer (`universe_strict`).

- decided_by:: [[tg.md/adr/0006-three-named-layers]]
- decided_by:: [[tg.md/adr/0017-layer-assignment]] {aspect: "the layer function"}
- decided_by:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {aspect: "Meta link shapes"}

## Declared and derived types

Every element has one declared type, stored and global. Other classifications are derived inside a context through subtyping, bindings, refinements or user rules. Scoped queries search for derived types.

A link in M may point at an element outside M. M types that endpoint by its declared type plus subtyping and bindings only. Refinements are evaluated over M's members alone.

Derived typing is one judgment, `Typed` (`M ⊢ x : T`), used by the FastChecker and by queries. A refined type classifies Values only: no Element has it as declared type ([[typing-rules#^refined-instance]]), and a type enters it by `sub_of` only if it refines it ([[typing-rules#^refinement]]). The FastChecker defers External predicates, and from M6 they are judged outside it. An External predicate is a prelude `external` Link with a mode, `commit N` or `offline N`. A commit-mode one is judged at commit and fails closed. An offline one passes at commit and is judged later, and its result is a Verdict, an ordinary Element in the Ledger Context. A Verdict can carry a Certificate, a proof term that states derivability from its listed facts and that the Lean kernel checks with no new axiom. Queries judge External predicates as not holding, whatever Verdicts exist.

- decided_by:: [[tg.md/adr/0007-one-declared-type]]
- decided_by:: [[tg.md/adr/0081-refined-value-types]] {aspect: "refined types classify Values only"}
- decided_by:: [[tg.md/adr/0039-external-refinements-fail-closed]] {aspect: "External predicates deferred before M6"}
- decided_by:: [[tg.md/adr/0060-commit-mode-fails-closed]] {aspect: "commit mode fails closed"}
- decided_by:: [[tg.md/adr/0061-offline-verdicts-are-data]] {aspect: "Verdicts are data in the Ledger"}
- decided_by:: [[tg.md/adr/0062-external-rules-read-a-judging-view]] {aspect: "checking predicates read the judging view"}
- decided_by:: [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]] {aspect: "Certificates"}
- decided_by:: [[tg.md/adr/0064-external-predicates-are-prelude-links]] {aspect: "the external Link"}
- decided_by:: [[tg.md/adr/0070-verdict-currency-by-frame-digest]] {aspect: "currency"}
- decided_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]] {aspect: "of stays fail-closed"}
- decided_by:: [[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]] {aspect: "changed frames"}
- decided_by:: [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]] {aspect: "faults abort"}

## Assert and retract

Elements are immutable. Assert creates one, and retract closes its transaction time. There is no update. Changing a value means retracting a link and asserting a new one, and reclassifying uses derived types or a `succeeds` link.

An id has versions with disjoint transaction intervals, and at most one is live, meaning its transaction interval is open. A retracted id may be asserted again as a new version with the same home, type, subject and object; that is how a valid interval is corrected and how retracted content returns.

Only compaction removes versions: those closed at or before the horizon.

A transaction is judged as a set against the previous commit. Links touching a retracted element cascade; a type in use, a home in use, a rule's type and a key link block the retract instead.

Moving between contexts means adding or retracting a membership link. Home never changes, because provenance is permanent.

- decided_by:: [[tg.md/adr/0008-immutable-elements]]
- decided_by:: [[tg.md/adr/0018-versions-and-reassertion]] {aspect: "versions and re-assertion"}
- decided_by:: [[tg.md/adr/0023-bitemporal-time-model]] {aspect: "time and liveness"}
- decided_by:: [[tg.md/adr/0024-retraction-policy]] {aspect: "cascade and blocks"}
- decided_by:: [[tg.md/adr/0026-store-isolation]] {aspect: "deltas judged against the previous commit"}
- decided_by:: [[tg.md/adr/0055-compaction-horizon]] {aspect: "only compaction removes versions"}

## Values

Values come from eight fixed primitives (Bool, Int, Dec, Str, Bytes, Time, Duration, Iri), with no cross-primitive equality. Scalar user types are refinements, and structured ones are atoms.

A type is content-addressed when it carries a key mark, a `key` link from the type to a link type: id = hash(home, type, key entries), with the top bit set. A key entry covers a key link's type, its object and the key links on that link, recursively. Marks are permanent once the type has an instance, and each mark fixes how many key links an instance has. Content-addressed elements are timeless, so equal content collapses within a home whenever it is asserted. Stored queries use this Merkle-style, with α-normalised variables, one home per query and fixed ids for the `q:` vocabulary.

The hash is not assumed injective: an assert whose content id already belongs to different content is rejected. Hashing uses a frozen identity encoding, separate from the storage encoding.

A refined type narrows the Values of its base primitive with **refinement predicates**: `min_value`, `max_value`, `one_of`, `length` and `pattern` Links from the refined type (prelude ids 29–33). A `pattern` is matched against the whole Value in Metastrudel's one pattern dialect, by partial derivatives ([[typing-rules#^refinement]]).

- decided_by:: [[tg.md/adr/0009-closed-primitives]]
- decided_by:: [[tg.md/adr/0012-content-addressed-ids]] {aspect: "content addressing"}
- decided_by:: [[tg.md/adr/0019-key-marks-and-recursive-content-ids]] {aspect: "key marks and key entries"}
- decided_by:: [[tg.md/adr/0020-identifier-space]] {aspect: "collisions"}
- decided_by:: [[tg.md/adr/0025-identity-and-storage-encodings]] {aspect: "identity encoding"}
- decided_by:: [[tg.md/adr/0029-content-addressed-elements-are-timeless]] {aspect: "timeless values"}
- decided_by:: [[tg.md/adr/0030-id-kinds-are-tagged]] {aspect: "id kind bit"}
- decided_by:: [[tg.md/adr/0034-key-marks-are-permanent-and-complete]] {aspect: "permanent, counted marks"}
- decided_by:: [[tg.md/adr/0037-value-refinement-link-types]] {aspect: "refinement predicates"}
- decided_by:: [[tg.md/adr/0038-one-pattern-dialect]] {aspect: "the pattern dialect"}

## Scope and absence

`not G` in scope M means G has no proof from M's members as of the query's view: negation-as-failure over a snapshot, with stratification required.

In the scope All, it means no proof from any visible element. Closed and open describe typing only, never query meaning.

Scopes do not accumulate: a goal is judged in its innermost `M |- …`, and the engine pushes that scope onto each Match. A query's result is a set of Answers, with no duplicates and no order. Without Calls (M3), a query's negations are stratified by construction, since a negation only tests stored elements.

The planner may attach an informational note to a negation over an open context, but it never rejects the query.

With Calls (M4), a rule-defined predicate means the stratified perfect model of its rule base, indexed by (scope, predicate): a Call in scope M reads M's members, and `q.here` inside a clause is the scope of the Call. A Derived fact is never stored and has no id, home or time. Negation over a Call needs a stratified rule base; a solve that did not complete is never read as absence.

- decided_by:: [[tg.md/adr/0010-negation-is-scoped-absence]]
- decided_by:: [[tg.md/adr/0028-global-view-is-a-scope]] {aspect: "the scope All"}
- decided_by:: [[tg.md/adr/0045-query-answers-are-sets]] {aspect: "Answers are sets"}
- decided_by:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {aspect: "innermost scope"}
- decided_by:: [[tg.md/adr/0050-derived-facts-are-not-stored]] {aspect: "derived facts are never stored"}
- decided_by:: [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]] {aspect: "a rule set reads the caller's scope"}
- decided_by:: [[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]] {aspect: "optional parts"}

In the SPARQL front-end (M7), `GRAPH` reads the named graph of a member Context and `NOT EXISTS` is this absence over the pattern. Optional parts inside `EXISTS` are dropped unless a filter of the group reads their variables.

## Stored queries

One language, one stored form, two engines: users write the Metastrudel DSL, every query is stored as the `q:` metagraph, and Datalog or lean-elpi run it per rule SCC.

Queries are Data typed by the Schema-layer `q:` vocabulary. They are built from two atom forms: Match (a five-slot element pattern, mapping 1:1 onto a scan) and Call (a positional rule-defined predicate).

A unary surface atom `p X` means derived typing in the current scope, not the declared type.

- decided_by:: [[tg.md/adr/0011-match-and-call]] {aspect: "Match and Call"}
- decided_by:: [[tg.md/adr/0016-one-language-one-stored-form]] {aspect: "one language, one stored form"}
- decided_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {aspect: "lean-elpi engine"}
- decided_by:: [[tg.md/adr/0015-two-reasoning-engines]] {aspect: "Datalog engine and routing"}
- decided_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {aspect: "query homes and vocabulary ids"}
- decided_by:: [[tg.md/adr/0040-query-constants-are-nodes]] {aspect: "every term a node, constants as q:Const"}
- decided_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {aspect: "names through q:Name atoms"}
- decided_by:: [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]] {aspect: "predicates keyed by home, name and arity"}
- decided_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {aspect: "one Lean decoder, canonical AST"}
- decided_by:: [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]] {aspect: "q:type and q:isa slots, shape"}
- decided_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]] {aspect: "query time is a run parameter"}
- decided_by:: [[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]] {aspect: "a predicate's clauses share its home"}
- decided_by:: [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] {aspect: "Datalog safety is judged left to right"}
- decided_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {aspect: "front-ends"}

The `frontends` spec (M7): SPARQL and Cypher subsets are translators to this stored form. A front-end query compiles to the same `q:` metagraph as a DSL query, runs unstored, and is stored only on request.

The `query` spec states how a query runs (M3): the `metastrudel-query` engine checks safety, plans the body from the store's advisory statistics and streams its Answers over one read view, as of a time given to the run, not stored with the query.

The `query-codec` spec states the stored form: a program is a `q:Program` atom whose clauses, goals and terms are content-addressed nodes homed in the program's library, and only the codec reads or writes those nodes: the Lean exports (parse, normalise, encode, decode, present) and `metastrudel-codec`, which loads them from a view and stores the `q:hints` Links.

The `reasoning` spec states how Calls are answered (M4): the rule base of a goal is the clauses homed with each predicate it reaches, read from the run's view; each SCC routes to the Datalog engine when it and everything below it is in the safe, stratified fragment, and to lean-elpi otherwise. Routing reads the rule base only, never data or budgets, and the two engines give the same answer set wherever lean-elpi completes. The builtin `of` is M1's typing judgment in the scope, never extended by stored clauses.
