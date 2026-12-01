# Architecture decision records

Numbered decision records in MADR form, typed `Decision`. Cite one by its full name, `[[tg.md/adr/<file>]]`, with a typed edge that says why.

- [[0001-record-architecture-decisions]] — Architecture decisions are recorded as numbered markdown records that live in the typed graph, next to the code.
- [[0002-two-shape-kernel]] — The kernel stores two shapes, Atom and Link. Node, Edge, Context, Type and the rest are bootstrap types.
- [[0003-home-implies-membership]] — An element is a member of its home context, and of every context that links it by a Membership link.
- [[0004-signatures-are-contexts]] — A signature is a context whose members are types, and rules are links on link types.
- [[0005-parameterised-signatures]] — Signatures take type parameters, bound per conforming context. A type depends on a value only through refinement.
- [[0006-three-named-layers]] — Three named layers: Data, Schema and Meta. Meta is a fixed prelude that users cannot extend.
- [[0007-one-declared-type]] — Every element has one global declared type. Any other classification is derived inside a context.
- [[0008-immutable-elements]] — Elements are immutable. Assert and retract are the only writes.
- [[0009-closed-primitives]] — Values come from eight fixed primitives. There are no composite values.
- [[0010-negation-is-scoped-absence]] — `not G` means G has no proof from the scope's members at the query time. Closed and open are about typing only.
- [[0011-match-and-call]] — A stored query is built from two atom forms: Match, an element pattern, and Call, a rule-defined predicate.
- [[0012-content-addressed-ids]] — A content-addressed id is the hash of the element's home, type and key links.
- [[0013-rules-scoped-by-home]] — What a type is holds globally. Domain, range and cardinality rules bind only the signature that asserts them.
- [[0014-rely-on-lean-elpi]] — lean-elpi is the logic-programming engine, used in-process through its host API.
- [[0015-two-reasoning-engines]] — Datalog-fragment rules run bottom-up in a native engine and everything else on lean-elpi, routed per rule SCC.
- [[0016-one-language-one-stored-form]] — Users write one language, every query is stored as the q: metagraph, and engines are backends below it.
- [[0017-layer-assignment]] — The layer of an element is given by five ordered cases, and strictness holds outside Meta.
- [[0018-versions-and-reassertion]] — An id has versions with disjoint transaction intervals, and a retracted id can be asserted again.
- [[0019-key-marks-and-recursive-content-ids]] — A key mark is a `key` link from a type to a link type, and content ids cover key links on key links.
- [[0020-identifier-space]] — Ids are 128 bits. Content-id collisions are detected and rejected, and no injectivity axiom is assumed.
- [[0021-root-context-and-home-integrity]] — The prelude has a Root context that is its own home, and a home is always a live context.
- [[0022-membership-by-subtype]] — A link of a subtype of Membership confers membership, and that family is frozen while its links exist.
- [[0023-bitemporal-time-model]] — Transaction time is assigned by the store, valid time by the client, and live means recorded.
- [[0024-retraction-policy]] — Retracting an element cascades to its links. Types, homes, rule targets and key links block instead.
- [[0025-identity-and-storage-encodings]] — Content ids hash a frozen identity encoding, kept apart from the versioned storage encoding.
- [[0026-store-isolation]] — A store has one writer at a time, and views never go past the last commit.
- [[0027-proof-first-and-source-precedence]] — Verification prefers a Lean proof, then a differential test. On conflict the Lean source wins.
- [[0028-global-view-is-a-scope]] — The global view is the scope All, which shows every visible element. It is not a Context, and Root is only the top of the home tree.
- [[0029-content-addressed-elements-are-timeless]] — A content-addressed Atom and its key links are valid at all times, and re-asserting identical content while it is live is always a no-op.
- [[0030-id-kinds-are-tagged]] — Hash-derived ids have the top bit set and every other id has it clear, so no client can take a content id with an unrelated element.
- [[0031-meta-link-shapes-and-frozen-families]] — Each prelude link type has fixed subject and object kinds that the kernel checks, and a type cannot enter or leave the Context family while it has instances.
- [[0032-stored-query-homes-and-vocabulary-ids]] — Every element of a stored query has the home of the context that stores it, and the q: vocabulary has fixed ids in a reserved sub-range.
- [[0033-violation-model-and-post-delta-view]] — A violation names its source with a fixed granularity, and kernel checks and checkers judge one read-only view of the last commit plus the delta.
- [[0034-key-marks-are-permanent-and-complete]] — A key mark cannot change while its type has any instance, each mark fixes how many key links an instance has, and a marked link is always a key link.
