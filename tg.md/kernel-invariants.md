---
type: Requirement
openspec: [kernel, store]
---
# Kernel invariants

Rules every store and checker must uphold, whatever the implementation. This file is the single list of kernel rules: a rule id here is the rule id a kernel Violation carries.

The kernel checks run in `metastrudel-core` before any Checker, so a FastChecker or user rule always judges a delta that already satisfies them. A graph that satisfies every rule here is **well-formed**. A spec requirement that cites a rule adds scenarios, never conditions: a condition that is missing here is a defect in this file.

## Deltas

A transaction is judged as a set of asserts and retracts against the state left by the previous commit, never step by step.

<rule id="delta-set" strength="must">

The order of operations in a delta has no meaning. Identical operations collapse. Every check sees the state before the delta plus the whole delta, including the cascade, so an element may refer to another element asserted in the same delta. A delta that changes no version (an empty delta, or one whose asserts are all no-ops) commits nothing and takes no transaction time.

</rule>

<rule id="unknown-id" strength="must">

Retracting an id that has no live version before the delta is rejected.

</rule>

<rule id="violations" strength="must">

A rejected commit reports every violation of the delta as a set. A violation is `(source, rule, elements, context?)`: `source` is `kernel` or `checker(name)`, and a kernel violation's `rule` is a rule id from this file. A checker runs only when there is no kernel violation.

There is one kernel violation per rule and primary element. Its `elements` list starts with the primary element, followed by the related elements sorted by id. An element that fails `malformed` or `dangling-ref` is not evaluated by any other rule.

| Rule | Primary element | Related elements | Context |
|---|---|---|---|
| `unknown-id` | the retracted id | — | — |
| `malformed` | the element | — | — |
| `dangling-ref` | the asserted element | the ids it names that are not live after the delta | — |
| `id-kind` | the element | — | — |
| `layer` | the element | its declared type | — |
| `prelude` | the client element, or the prelude element retracted | — | — |
| `meta-shape` | the link | — | — |
| `sub-cycle` | the lowest-id `sub_of` link on a cycle | the other links of that cycle | — |
| `home` | the element | its home | — |
| `home-in-use` | the retracted context | the live elements homed in it | the retracted context |
| `member-type`, `context-type` | the `sub_of` link | the types or link types with live instances that block it | — |
| `containment` | the link | the subject or object whose interval it exceeds | — |
| `type-in-use` | the retracted type | its live instances and the `domain` / `range` links naming it | — |
| `key-mark` | the `key` link (or its `card` link) | the marked type | — |
| `key-hash` | the element | — | — |
| `key-stable` | the key link | its subject | — |
| `id-collision` | the asserted element | — | — |
| `duplicate-id` | the id | — | — |
| `no-update` | the id | — | — |

</rule>

- decided_by:: [[tg.md/adr/0026-store-isolation]] {aspect: "checks run against the previous commit plus the delta"}
- decided_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {aspect: "violation sets as the differential oracle"}
- decided_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {aspect: "violation source and granularity"}

## Shape and references

Every element is an Atom or a Link, and everything it points at exists.

<rule id="malformed" strength="must">

An element is rejected when a value is outside its primitive's bounds, when an interval is empty or reversed, or when a Membership link has a Value as its object.

Value bounds: Int, Time and Duration are 64-bit signed. Time is microseconds since 1970-01-01T00:00:00Z (UTC), and Duration is microseconds. Dec is a mantissa below 2^96 in magnitude with a scale of at most 28, normalised so the mantissa has no trailing decimal zeros and zero has scale 0. Str and Iri are valid UTF-8, compared bytewise and not normalised, and an Iri is non-empty. Str, Iri and Bytes are at most 1,048,576 bytes.

</rule>

<rule id="dangling-ref" strength="must">

The declared type, the home, the subject and an element object of an asserted element each have a live version in the state after the delta. The subject chain of a Link ends at an Atom.

</rule>

- decided_by:: [[tg.md/adr/0002-two-shape-kernel]] {aspect: "two shapes"}
- decided_by:: [[tg.md/adr/0009-closed-primitives]] {aspect: "eight primitives"}
- decided_by:: [[tg.md/adr/0025-identity-and-storage-encodings]] {aspect: "value bounds"}

## Layers and prelude

Every element has exactly one layer, computed by one fixed function, and the Meta layer is closed.

<rule id="layer-fn" strength="must">

The layer of an element is given by the first case that applies:

1. A prelude element, and a shipped link type (the `q:` link types and Attributes `[32800, 32825)` and the `chk:` link types `[40962, 40977)`), is Meta.
2. A Link has the layer of its subject. A Link whose subject chain does not reach an Atom within as many steps as the graph has elements has no layer.
3. An Atom whose declared type is the prelude type Type, LinkType, Role, Attribute, Signature or Parameter is Schema.
4. An Atom whose declared type is the prelude type Node, Edge or Context is Data.
5. An Atom whose declared type is a Schema element is Data.

An element that no case covers has no layer.

</rule>

<rule id="prelude-table" strength="must">

The ids `[0, 2^16)` are reserved: the prelude uses `[1, 2^15)`, shipped vocabularies (such as the `q:` query vocabulary) use `[2^15, 2^16)`, and 0 is never an id. The prelude is exactly the elements below, and the initial graph of every store is the prelude followed by the shipped vocabularies: `q:` from M2 ([[kernel-invariants#^q-vocab-table]]) and `chk:` from M6. Each has home Root, a valid interval from the minimum Timestamp and a transaction interval from 0, both open.

| Id | Element | Shape | Declared type |
|---|---|---|---|
| 1 | Root | Atom | Context |
| 2 | Type | Atom | Type |
| 3 | LinkType | Atom | Type |
| 4 | Signature | Atom | Type |
| 5 | Parameter | Atom | Type |
| 6 | Role | Atom | Type |
| 7 | Attribute | Atom | Type |
| 8 | Node | Atom | Type |
| 9 | Edge | Atom | Type |
| 10 | Context | Atom | Type |
| 11–20 | Membership, sub_of, refines, domain, range, card, key, conforms_to, extends, succeeds | Atom | LinkType |
| 21–28 | Bool, Int, Dec, Str, Bytes, Time, Duration, Iri | Atom | Type |
| 29–33 | min_value, max_value, one_of, length, pattern | Atom | LinkType |
| 34 | external | Atom | LinkType |
| 64 | Signature `sub_of` Context | Link | sub_of |
| 65 | Parameter `sub_of` LinkType | Link | sub_of |
| 66 | Role `sub_of` LinkType | Link | sub_of |
| 67 | Attribute `sub_of` LinkType | Link | sub_of |

Ids 29–33 are the refinement predicate link types of M1 ([[tg.md/adr/0037-value-refinement-link-types]]). Id 34 is M6's `external`, the link type of External predicates ([[tg.md/adr/0064-external-predicates-are-prelude-links]]). The shipped `q:` vocabulary (M2) is the 141 Elements of [[kernel-invariants#^q-vocab-table]], and the shipped `chk:` vocabulary (M6) is the 16 Elements of [[kernel-invariants#^chk-vocab-table]].

An atom type is an element whose declared type is Type. A link type is an element whose declared type is LinkType, Role, Attribute or Parameter. A **type** is an atom type or a link type. A **context** is an element whose declared type is Context or a subtype of it. Membership and the other Meta link types are used directly as the declared type of links, and users extend Membership with `sub_of`.

</rule>

<rule id="q-vocab-table" strength="must">

The shipped `q:` vocabulary (M2) is exactly the 141 Elements below: 21 atom types, 25 link types, 21 `q:Builtin` atoms, 14 `sub_of` Links, 41 key marks and 19 `card` Links. Each has home Root and the prelude's intervals. Ids are append-only: an id is never reused or reassigned, and a later Element takes an id from the free part of `[2^15, 2^16)` ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]], [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]). `lean/Metastrudel/Vocab.lean` is the source of the table.

Atom types (declared type Type). The ten marked "(C)" each have a `sub_of` Link to Context: ids 33024–33032 for the first nine in this order, and 33037 for `q:HypClause`:

| Id | Type | | Id | Type |
|---|---|---|---|---|
| 32768 | `q:Library` (C) | | 32778 | `q:Or` |
| 32769 | `q:Program` (C) | | 32779 | `q:Not` (C) |
| 32770 | `q:Clause` (C) | | 32780 | `q:Pi` (C) |
| 32771 | `q:Match` | | 32781 | `q:Sigma` (C) |
| 32772 | `q:Call` | | 32782 | `q:Hyp` (C) |
| 32773 | `q:Var` | | 32783 | `q:Within` (C) |
| 32774 | `q:Const` | | 32784 | `q:Pred` |
| 32775 | `q:App` | | 32785 | `q:Sym` |
| 32776 | `q:Lam` | | 32786 | `q:Builtin` |
| 32777 | `q:And` (C) | | 32787 | `q:Name` |
| | | | 32788 | `q:HypClause` (C) |

Link types. `q:clause`, `q:head`, `q:body` and `q:assume` have declared type LinkType and a `sub_of` Link to Membership, ids 33033–33036 in this order. The six marked "attr" have declared type Attribute; the rest have declared type LinkType:

| Id | Link type | | Id | Link type | | Id | Link type |
|---|---|---|---|---|---|---|---|
| 32800 | `q:clause` | | 32809 | `q:object` | | 32818 | `q:right` |
| 32801 | `q:head` | | 32810 | `q:shape` | | 32819 | `q:scope` |
| 32802 | `q:body` | | 32811 | `q:pred` | | 32820 | `q:pos` (attr, Int) |
| 32803 | `q:assume` | | 32812 | `q:arg` | | 32821 | `q:index` (attr, Int) |
| 32804 | `q:id` | | 32813 | `q:fun` | | 32822 | `q:symbol` (attr, Str) |
| 32805 | `q:home` | | 32814 | `q:target` | | 32823 | `q:arity` (attr, Int) |
| 32806 | `q:type` | | 32815 | `q:binder` | | 32824 | `q:hints` (attr, Str) |
| 32807 | `q:isa` | | 32816 | `q:term` | | | |
| 32808 | `q:subject` | | 32817 | `q:left` | | | |

Key marks, ids 33088–33128 in this order (T → L, with the `card` of the mark where it has one). Each `card` Link has its own id, 33152–33170, in the order of the marks that carry one:

| Ids | Marks |
|---|---|
| 33088–33090 | `q:Program` → `q:clause` `0..*`; `q:Clause` → `q:head`; `q:Clause` → `q:body` `0..*` |
| 33091–33097 | `q:Match` → `q:id`, `q:home`, `q:type`, `q:isa`, `q:subject`, `q:object`, `q:shape`, each `0..1` |
| 33098–33101 | `q:Call` → `q:pred`; `q:Call` → `q:arg` `0..*`; `q:App` → `q:fun`; `q:App` → `q:arg` `0..*` |
| 33102–33105 | `q:Var` → `q:index`; `q:Const` → `q:target`; `q:Lam` → `q:binder`; `q:Lam` → `q:term` |
| 33106–33108 | `q:And` → `q:body` `0..*`; `q:Or` → `q:left`; `q:Or` → `q:right` |
| 33109–33117 | `q:Not` → `q:body` `0..*`; `q:Pi` → `q:binder`; `q:Pi` → `q:body` `0..*`; `q:Sigma` → `q:binder`; `q:Sigma` → `q:body` `0..*`; `q:Hyp` → `q:assume` `0..*`; `q:Hyp` → `q:body` `0..*`; `q:Within` → `q:scope`; `q:Within` → `q:body` `0..*` |
| 33118–33120 | `q:Pred` → `q:symbol`; `q:Pred` → `q:arity`; `q:Sym` → `q:symbol` |
| 33121–33124 | `q:clause` → `q:pos`; `q:body` → `q:pos`; `q:arg` → `q:pos`; `q:assume` → `q:pos` |
| 33125–33126 | `q:Name` → `q:symbol`; `q:Name` → `q:target` |
| 33127–33128 | `q:HypClause` → `q:head`; `q:HypClause` → `q:body` `0..*` |

Shipped `q:Builtin` atoms (declared type `q:Builtin`), with their surface spelling:

| Id | Spelling | | Id | Spelling | | Id | Spelling |
|---|---|---|---|---|---|---|---|
| 32896 | `fail` | | 32903 | `=` | | 32910 | `+` |
| 32897 | `!` (cut) | | 32904 | `!=` | | 32911 | `-` |
| 32898 | `of` | | 32905 | `<` | | 32912 | `*` |
| 32899 | `q.answer` | | 32906 | `=<` | | 32913 | `div` |
| 32900 | `q.here` | | 32907 | `>` | | 32914 | `mod` |
| 32901 | `q.atom` | | 32908 | `>=` | | 32915 | `[]` |
| 32902 | `q.link` | | 32909 | `is` | | 32916 | `::` |

</rule>

<rule id="chk-vocab-table" strength="must">

The shipped `chk:` vocabulary of M6 is 17 Elements with ids in `[40960, 41024)` (40960 to 40976 used), each with home Root and the prelude's intervals. The ids are append-only like `q:`'s. No `chk:` link type is a Membership type or a `sub_of` subtype of one.

| Id | Element | Shape | Declared type |
|---|---|---|---|
| 40960 | `chk:Ledger` | Atom | Context |
| 40961 | `chk:Verdict` | Atom | Type |
| 40962–40973 | `chk:carrier`, `chk:subject`, `chk:context`, `chk:refined`, `chk:predicate`, `chk:judgedAt`, `chk:outcome`, `chk:steps`, `chk:stepLimit`, `chk:engine`, `chk:certificate`, `chk:note` | Atom | LinkType |
| 40974 | `chk:mode` | Atom | LinkType |
| 40975 | `chk:frameDigest` | Atom | LinkType |
| 40976 | `chk:lfSource` | Atom | LinkType |

`chk:Ledger` homes every Verdict; a Verdict is an Atom of type `chk:Verdict` with the Links of the other types ([[tg.md/adr/0061-offline-verdicts-are-data]]). `chk:mode` marks the mode Str on an `external` Link ([[tg.md/adr/0064-external-predicates-are-prelude-links]]), and `chk:frameDigest` holds the digest of the judging view a Verdict was judged in ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]). `chk:lfSource` is a Str Link from a checking predicate's Atom to its LF source, the signature a Certificate is checked against ([[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]).

</rule>

<rule id="layer" strength="must">

The layer function assigns Meta, Schema or Data to the element, an Atom's declared type is an atom type and a Link's is a link type, and for an element outside Meta the declared type's layer is strictly above the element's.

</rule>

<rule id="prelude" strength="must">

No element of the reserved range (the prelude or a shipped vocabulary) is ever retracted. No client element has an id in the reserved range, and no client Link has an element of the reserved range as its subject.

</rule>

<rule id="meta-shape" strength="must">

A client Link whose declared type is a prelude link type, a link type that descends from Membership, or a Parameter has the subject and object below.

| Declared type | Subject | Object |
|---|---|---|
| `sub_of` | a type | a type of the same kind (both atom types or both link types), other than Type, LinkType, Role, Attribute, Parameter and Signature |
| `refines` | a type | a type of the same kind |
| `min_value`, `max_value`, `one_of` | an atom type | a Value |
| `length` | an atom type | a Str `min..max` in the `card` syntax |
| `pattern` | an atom type | a Str that parses as a pattern ([[tg.md/adr/0038-one-pattern-dialect]]) |
| `external` | an atom type | an Element (the checking predicate) |
| `key` | a type | a link type |
| Membership or a descendant | a context | an Element |
| `conforms_to` | a context | an element whose declared type is Signature |
| `extends` | an element whose declared type is Signature | an element whose declared type is Signature |
| `domain`, `range` | a link type | a type |
| `card` | a link type, a Membership link, or a `key` link | a Str `min..max`, where `min` and `max` are decimal naturals with `min ≤ max`, or `max` is `*` |
| `succeeds` | an Atom | an Atom |
| a Parameter (a binding) | a `conforms_to` link | a type |
| `external` (from M6) | an atom type | an Element |

</rule>

<rule id="sub-cycle" strength="must">

The `sub_of` links live at any one time form no cycle.

</rule>

- decided_by:: [[tg.md/adr/0006-three-named-layers]]
- decided_by:: [[tg.md/adr/0017-layer-assignment]]
- decided_by:: [[tg.md/adr/0021-root-context-and-home-integrity]] {aspect: "Root in the prelude"}
- decided_by:: [[tg.md/adr/0022-membership-by-subtype]] {aspect: "sub_of acyclicity"}
- decided_by:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {aspect: "meta-shape"}
- decided_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {aspect: "reserved sub-ranges"}
- decided_by:: [[tg.md/adr/0037-value-refinement-link-types]] {aspect: "prelude ids 29–33 and their meta-shape rows"}
- decided_by:: [[tg.md/adr/0038-one-pattern-dialect]] {aspect: "the kernel parses pattern objects"}

## Home

Every element is asserted in exactly one Context, and that Context outlives it.

<rule id="home" strength="must">

An element's home is a live context, and following home links from any element reaches the Root context. Root is its own home.

</rule>

<rule id="home-in-use" strength="must">

Retracting a Context is rejected while it is the home of a live element, unless the delta, including its cascade, retracts that element.

</rule>

<rule id="member-type" strength="must">

A `sub_of` link that would change whether a link type descends from Membership is rejected, on assert and on retract (cascaded or not), while that link type or one of its subtypes has a live link.

</rule>

<rule id="context-type" strength="must">

A `sub_of` link that would change whether a type descends from Context is rejected, on assert and on retract (cascaded or not), while that type or one of its subtypes has a live instance.

</rule>

- decided_by:: [[tg.md/adr/0003-home-implies-membership]]
- decided_by:: [[tg.md/adr/0021-root-context-and-home-integrity]]
- decided_by:: [[tg.md/adr/0022-membership-by-subtype]] {aspect: "member-type"}
- decided_by:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {aspect: "context-type"}

## Lifetime containment

A link never outlives what it touches: its valid and tx intervals lie within those of its subject and of its object, when the object is an element.

<rule id="containment" strength="must">

`link.valid ⊆ subject.valid ∩ object.valid`, and the same holds for `tx`, where subject and object stand for their versions that are live at the link's transaction start. Value objects have no lifetime and do not constrain the link. A key link's valid interval is checked against its subject only.

</rule>

<rule id="cascade" strength="must">

Retracting an element also retracts every live link whose subject or object is that element, transitively (links on links). The cascade is added to the delta before any check runs. The one exception is a `domain` or `range` link whose *object* is the retracted element: it blocks instead (`type-in-use`). Rule links whose subject is the retracted link type cascade like any other link.

</rule>

<rule id="type-in-use" strength="must">

Retracting a type is rejected while it is the declared type of a live element, or the object of a live `domain` or `range` link, unless the delta, including its cascade, retracts that element or that link.

</rule>

<example>

<input>

Retract `alice`, who is homed in `hr`, is a member of the closed context Team-42 through a Membership link, and is the owner player of `owns#7` (`owner card 1..1` in Team-42's signature).

</input>

<output>

The cascade retracts alice's `name` link, the `owner` link and Team-42's Membership link to her. The kernel finds no violation. With a signature checker, the commit is rejected with a checker violation of rule `card` naming `owns#7` and Team-42, unless the same transaction also retracts `owns#7` or asserts a new owner.

</output>

</example>

- refines:: [[kernel-invariants#Immutability]]

- decided_by:: [[tg.md/adr/0008-immutable-elements]] {aspect: "links never outlive their ends"}
- decided_by:: [[tg.md/adr/0024-retraction-policy]] {aspect: "cascade and type-in-use"}
- decided_by:: [[tg.md/adr/0023-bitemporal-time-model]] {aspect: "intervals"}
- decided_by:: [[tg.md/adr/0029-content-addressed-elements-are-timeless]] {aspect: "key links are contained by their subject only"}

## Content identity

A content-addressed element's id is a pure function of its home, its type and its key links, and it stays valid for the element's whole life.

<rule id="key-mark" strength="must">

A key mark is a `key` link from a type T to a link type L, optionally carrying a `card` link. Asserting or retracting a key mark on T, or its `card` link, is rejected while T has an instance in any version, live or retracted. Marks are not inherited through `sub_of`. Asserting a key mark from T to L is also rejected while L is the declared type of a live Link that is not a key link of its subject in the state after the delta, because that Link would break `key-hash`.

"Any version" and "every earlier version" here mean any retained version: compaction removes closed versions at or before the horizon, and the kernel judges only what is retained.

- decided_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {aspect: "retained versions only"}

</rule>

<rule id="key-hash" strength="must">

A key link of x is a link on x whose type is key-marked on x's declared type. A Link whose declared type is key-marked on any type must be a key link of its subject. An instance of a key-marked type has, for each mark, a number of key links of the marked type that lies within the mark's `card`, or exactly one when the mark has no `card`.

A key link's key entry is `(type, object, sorted key entries of its own key links)`. An Atom of a key-marked type has `id = H_el(home, type, sorted key entries)`, and a key link has `id = H_kl(subject, key entry)`, both with bit 127 set. Such an Atom and its key links have the valid interval `[min Timestamp, ∞)`, and a key link has its subject's home.

</rule>

<rule id="id-kind" strength="must">

An Atom of a key-marked type and every key link have an id with bit 127 set. Every other client element has an id with bit 127 clear.

</rule>

<rule id="key-stable" strength="must">

Key links are asserted and retracted only in the transaction that asserts or retracts their subject. A retract that would cascade to a key link without its subject is rejected.

</rule>

<rule id="id-collision" strength="must">

Asserting a content id that already has a version with different key content is rejected.

"Any version" and "every earlier version" here mean any retained version: compaction removes closed versions at or before the horizon, and the kernel judges only what is retained.

- decided_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {aspect: "retained versions only"}

</rule>

- refines:: [[kernel-invariants#Immutability]]

- decided_by:: [[tg.md/adr/0012-content-addressed-ids]]
- decided_by:: [[tg.md/adr/0019-key-marks-and-recursive-content-ids]]
- decided_by:: [[tg.md/adr/0020-identifier-space]] {aspect: "id-collision"}
- decided_by:: [[tg.md/adr/0029-content-addressed-elements-are-timeless]] {aspect: "timeless values"}
- decided_by:: [[tg.md/adr/0030-id-kinds-are-tagged]] {aspect: "id-kind"}
- decided_by:: [[tg.md/adr/0034-key-marks-are-permanent-and-complete]] {aspect: "permanent and counted marks"}

## Immutability

An element's id, home, declared type, subject and object never change after assert. Only its transaction interval closes, and assert and retract are the only writes.

<rule id="duplicate-id" strength="must">

At most one version of an id is live. Asserting an id that is live before the delta and not retracted by it is rejected, and so is asserting one id twice with different fields in one delta. The exception: asserting a live content-addressed element (an Atom of a key-marked type, or a key link) with identical home, declared type, subject, object and key content is a no-op; its valid interval is fixed by `key-hash`.

</rule>

<rule id="no-update" strength="must">

An id with no live version before the delta, or whose live version the delta retracts, may be asserted as a new version. The new version has the same home, declared type, subject and object as every earlier version; only its valid interval may differ.

"Any version" and "every earlier version" here mean any retained version: compaction removes closed versions at or before the horizon, and the kernel judges only what is retained.

- decided_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {aspect: "retained versions only"}

</rule>

- decided_by:: [[tg.md/adr/0008-immutable-elements]]
- decided_by:: [[tg.md/adr/0018-versions-and-reassertion]] {aspect: "duplicate-id and no-update"}
- decided_by:: [[tg.md/adr/0029-content-addressed-elements-are-timeless]] {aspect: "no-op compares key content"}
