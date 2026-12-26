# query-codec Specification

## Purpose

Defines how queries and rules are stored as data: the shipped `q:` vocabulary, the canonical query AST, the surface syntax and its name resolution, the encoding into content-addressed Elements and the decoding that inverts it, how a stored query is validated, read and retracted, and the C ABI and Lean runtime through which Rust reaches the one codec, written in Lean.

## Requirements

### Requirement: Shipped q: vocabulary
The store SHALL contain from creation the 141 `q:` vocabulary Elements of [[kernel-invariants#^q-vocab-table]], with their fixed ids, homed in Root with the prelude's intervals ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]). `Vocab.lean` SHALL be the source of the table.
Verification: proof (`base_wf : WF blake3 (prelude ++ qVocab)`, by `decide +kernel`); unit (`#guard`s on the ids; a Rust fresh-store test).

#### Scenario: Fresh store has the q: vocabulary
- **WHEN** a new store is opened
- **THEN** every Element of the table is readable by its fixed id, with home Root and the declared type the table gives

#### Scenario: Vocabulary ids are the same in every store
- **GIVEN** two stores opened independently
- **WHEN** `q:Call` and the mark `q:arg` → `q:pos` are read in each
- **THEN** both have the ids 32772 and 33123 in both stores

#### Scenario: Hypothetical clause type is shipped
- **WHEN** a new store is opened
- **THEN** `q:HypClause` is readable by id 32788 with declared type Type and home Root, with a `sub_of` Link to Context (id 33037) and the key marks `q:HypClause` → `q:head` (33127) and `q:HypClause` → `q:body` `0..*` (33128)

#### Scenario: Vocabulary layers
- **WHEN** the Layers of `q:Match`, of the mark `q:Call` → `q:arg` and of the builtin `=` are computed
- **THEN** they are Schema, Schema and Data

### Requirement: Shipped ids are append-only
The `q:` ids SHALL be append-only: a later change that adds a vocabulary Element takes an id from the free part of the shipped range and SHALL never reuse or reassign a shipped id. Every such addition changes the base version that the on-disk header records ([[tg.md/adr/0072-base-version-on-disk]]).
Verification: unit (a CI check of `q-vocab.json` against the previous corpus).

#### Scenario: Vocabulary ids are append-only
- **GIVEN** the `q-vocab.json` of the previous release of the corpus
- **WHEN** the current `q-vocab.json` is compared with it
- **THEN** every earlier id is present with the same fields, and any new id was free in the earlier table

### Requirement: Program and clause structure
A stored query SHALL be a `q:Program` atom and the Elements reachable from it by key Links. A program has a `q:clause` key Link per clause, a clause is a `q:Clause` with one `q:head` key Link to a Call and a `q:body` key Link per goal, and each of these Links carries `q:pos`, its 1-based position. All are content-addressed, so goal order is part of the id.
Verification: proof (`decode_encode`; `encode_keyHash`).

#### Scenario: A clause is a context of its goals
- **GIVEN** the clause `owners X :- owns E, owner E X.` stored in library L
- **WHEN** the members of its `q:Clause` atom are scanned
- **THEN** they are its head Call and its two body goals, each reached by a `q:head` or `q:body` Link

#### Scenario: Goal order is identity
- **WHEN** `p X :- a X, b X.` and `p X :- b X, a X.` are encoded in one home
- **THEN** the two `q:Clause` atoms have different ids

#### Scenario: Empty body
- **WHEN** the fact `p 1.` is encoded
- **THEN** its `q:Clause` has a `q:head` Link and no `q:body` Link

### Requirement: Goal blocks
A body goal SHALL be a Match, a Call, or a block: `q:Or` (`q:left` and `q:right`, each a `q:And` of goals), `q:Not`, `q:Pi` and `q:Sigma` (with `q:binder` to a `q:Var`), `q:Hyp` (with `q:assume` to `q:HypClause` atoms, [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]) or `q:Within` (with `q:scope` to a term). Each block holds its goals by `q:body` Links with `q:pos`, and `q:And` appears only as a branch of `q:Or`.
Verification: proof (`decode_encode`); unit (`#guard` per block).

#### Scenario: Disjunction branches
- **WHEN** `p X :- (a X ; b X, c X).` is encoded
- **THEN** the body is one `q:Or` whose left `q:And` holds one goal and whose right `q:And` holds two

#### Scenario: Hypothetical clause
- **WHEN** `p X :- (q X :- r X) => s X.` is encoded
- **THEN** the body is one `q:Hyp` with one `q:assume` Link to a `q:HypClause` and one `q:body` goal, and the program holds no `q:Clause` other than p's

#### Scenario: Assumed clause in the wrong type
- **GIVEN** a hand-asserted `q:Hyp` whose `q:assume` Link points at a `q:Clause`
- **WHEN** the program holding it is decoded
- **THEN** decode fails with `malformed-node` naming the `q:Hyp`

### Requirement: Match atoms
A Match SHALL be a `q:Match` atom with at most one key Link for each slot `q:id`, `q:home`, `q:type` or `q:isa`, `q:subject`, `q:object` and `q:shape` ([[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]). A missing slot matches anything; `q:type` matches the declared type exactly and `q:isa` it or any subtype; `q:shape` is `q.atom` or `q.link`. Only `q:object` MAY hold a Value.
Verification: proof (`decode_encode`); unit (`#guard`s per scenario).

#### Scenario: Link-type sugar matches subtypes
- **GIVEN** a Link type part_of with `sub_of` Membership
- **WHEN** `meta.membership M X` is encoded
- **THEN** the Match has a `q:isa` slot for Membership, `q:subject` and `q:object` for M and X, and no `q:type` or `q:shape` slot

#### Scenario: Full element pattern is exact
- **WHEN** `el E H owns S O` is encoded
- **THEN** the Match has `q:id`, `q:home`, `q:type` (owns), `q:subject` and `q:object` slots, and `q:shape` points at `q.link`

#### Scenario: Wildcard slot
- **WHEN** `el E _ owns _ _` is encoded
- **THEN** the Match has only `q:id`, `q:type` and `q:shape`

### Requirement: Call atoms and argument positions
A Call SHALL be a `q:Call` atom with one `q:pred` key Link to a predicate (a `q:Pred`, a `q:Builtin`, or an element named by a `q:Name` or an explicit id) and one `q:arg` key Link per argument, whose `q:pos` key Link holds its 1-based position, so position is part of the Call's id ([[tg.md/adr/0019-key-marks-and-recursive-content-ids]]). A comparison or arithmetic goal SHALL be a Call of the matching builtin.
Verification: proof (`decode_encode`); unit (`#guard`s per scenario).

#### Scenario: Argument order is identity
- **WHEN** `reach X Y` and `reach Y X` are encoded as single-goal bodies of two clauses in one home
- **THEN** the two Calls have different ids, and so do their `q:arg` Links

#### Scenario: Comparison is a builtin Call
- **WHEN** `N != ""` is encoded
- **THEN** it is a Call whose `q:pred` is the builtin 32904, with arguments the variable N at position 1 and the Value Str "" at position 2

### Requirement: Terms are nodes
Every term-carrying Link (`q:arg`, a Match slot other than `q:shape`, `q:scope`, `q:term`) SHALL have as object a Value or a node: `q:Var` (key `q:index`), `q:Const` (key `q:target`, the referenced Element), `q:App` (`q:fun` and `q:arg` Links) or `q:Lam` (`q:binder`, `q:term`). A constant SHALL never be a direct reference ([[tg.md/adr/0040-query-constants-are-nodes]]).
Verification: proof (`decode_encode`, with no hypothesis on referenced Elements).

#### Scenario: A constant is shared within a home
- **WHEN** two programs in library L both mention the type owns
- **THEN** L holds one `q:Const` for owns, and both programs refer to it

#### Scenario: A query over queries
- **GIVEN** a `q:Var` element v of library L
- **WHEN** a query in L names v with `metastrudel.ref` and is encoded and decoded
- **THEN** the decoded term is the constant v, not a variable

#### Scenario: List terms
- **WHEN** `len [A, B] 2` is encoded
- **THEN** its first argument is a `q:App` of `::` whose second argument is a `q:App` of `::` ending in the `q:Const` of `[]`

### Requirement: Value syntax
Str and non-negative Int SHALL be written natively, and every Primitive also as `metastrudel.<tag>` applied to one payload, as the Value payload requirements give. Encoding SHALL accept every listed input form, and printing SHALL write only the canonical form. A bad payload or a Value outside [[kernel-invariants#^malformed]] SHALL fail with `bad-value`, and a float with `float-number` ([[constraints#Constraints#lean-elpi literal set]]).
Verification: proof (`normalize_present`); unit.

#### Scenario: Float is rejected
- **WHEN** `price X 1.5` is encoded
- **THEN** encoding fails with `float-number` at that clause's position

#### Scenario: Out-of-range Int
- **WHEN** `age X 9223372036854775808` is encoded
- **THEN** encoding fails with `bad-value`

### Requirement: Int and Bool payloads
An Int SHALL also be written `metastrudel.int "<i>"` with i := `-`? (`0` | [1-9][0-9]*), within 64-bit signed; it prints natively when non-negative and as `metastrudel.int "-n"` otherwise, since Elpi has no negative literal. A Bool SHALL be written and printed `metastrudel.bool "true"` or `metastrudel.bool "false"`. Arithmetic such as `- 5` is a Call or `q:App` of the builtin `-`, never a Value.
Verification: proof (`normalize_present`); unit.

#### Scenario: Negative Int prints in tagged form
- **WHEN** `delta X (metastrudel.int "-5")` is encoded and printed
- **THEN** the object is Int -5, and the printed text has `metastrudel.int "-5"`

#### Scenario: Bool payload
- **WHEN** `active X (metastrudel.bool "true")` and `active X (metastrudel.bool "yes")` are encoded
- **THEN** the first gives Bool true, and the second fails with `bad-value`

### Requirement: Dec payload
A Dec SHALL be written `metastrudel.dec "<d>"` with d := `-`? (`0` | [1-9][0-9]*) (`.` [0-9]+)?, a mantissa below 2^96 in magnitude and at most 28 fraction digits after normalisation. It SHALL print normalised: no trailing fraction zeros, no `.` when the scale is 0, and zero as `"0"`, for example `metastrudel.dec "-0.25"`.
Verification: proof (`normalize_present`); unit.

#### Scenario: Dec is normalised
- **WHEN** `price X (metastrudel.dec "1.50")` is encoded and printed
- **THEN** the object is Dec 1.5, and the printed text has `metastrudel.dec "1.5"`

#### Scenario: Dec with a leading zero is rejected
- **WHEN** `price X (metastrudel.dec "01.5")` is encoded
- **THEN** encoding fails with `bad-value`

### Requirement: Bytes and Iri payloads
Bytes SHALL be written and printed `metastrudel.bytes "<x>"` with x := ([0-9a-f][0-9a-f])*, lowercase hex of at most 1,048,576 bytes; `""` is the empty Bytes. An Iri SHALL be written and printed `metastrudel.iri "<s>"` with s non-empty UTF-8 of at most 1,048,576 bytes, not otherwise validated.
Verification: proof (`normalize_present`); unit.

#### Scenario: Bytes are lowercase hex
- **WHEN** `blob X (metastrudel.bytes "00ff")` and `blob X (metastrudel.bytes "00FF")` are encoded
- **THEN** the first gives the two bytes 0x00 0xff, and the second fails with `bad-value`

#### Scenario: Empty Iri is rejected
- **WHEN** `see X (metastrudel.iri "")` is encoded
- **THEN** encoding fails with `bad-value`

### Requirement: Time and Duration payloads
A Time SHALL be an Int of microseconds since 1970-01-01T00:00:00Z (UTC), and a Duration an Int of microseconds, each within 64-bit signed. Each SHALL be written `metastrudel.time n` or `metastrudel.duration n` with a native non-negative n, or with a Str payload in the Int grammar, and SHALL print natively when non-negative and with the Str payload otherwise.
Verification: proof (`normalize_present`); unit.

#### Scenario: Time payload
- **WHEN** `at X (metastrudel.time 1735689600000000)` and `at X (metastrudel.time "-1")` are encoded and printed
- **THEN** they give Time 1735689600000000 and Time -1 microseconds, printed as written

### Requirement: Match and typing sugar
Encoding SHALL rewrite, in body positions only, `p X` with p an atom type to the Call `of S X p`, S the innermost `M |- …` scope or `q.here`; `p S O` with p a link type to a Match with `q:isa` p; `el E H T S O` to a Match with five slots and shape Link, `el E H T` with three slots, `q.atom E H T` with shape Atom; `_` in a Match slot to an omitted slot. Other arities SHALL fail with `bad-arity`; `q.match` with both T and I, with `bad-slot`.
Verification: proof (`normalize_present`); unit.

#### Scenario: Typing sugar in scope
- **GIVEN** person is an atom type named in L
- **WHEN** `q1 M X :- M |- (person X).` is encoded
- **THEN** the body is a `q:Within` with scope M whose goal is the Call `of M X person`

#### Scenario: Both type slots in the explicit form
- **WHEN** `q.match E _ owns owns _ _ _` is encoded
- **THEN** encoding fails with `bad-slot`

#### Scenario: Wrong arity for a type
- **WHEN** `person X Y` is encoded with person an atom type
- **THEN** encoding fails with `bad-arity` naming person

### Requirement: The scope constant q.here
Encoding SHALL leave `q.here` as the shipped constant 32900 and never resolve it. In the clause of a predicate it SHALL stand for the scope of the Call being evaluated; only in the clause a run starts from (an ad-hoc goal, or the stored query run) SHALL it stand for the run's scope. The engines that evaluate clauses substitute it.
Verification: unit (`#guard`); integration (in the query engine and reasoning changes).

#### Scenario: q.here is left for evaluation
- **GIVEN** person is an atom type named in L
- **WHEN** `adult X :- person X.` is encoded in L
- **THEN** the body is the Call `of q.here X person` with `q.here` the shipped constant 32900, so the clause id is the same whatever scope later calls `adult`

### Requirement: Goal sugar
Encoding SHALL rewrite `\+ G` to `not G`, `G <= H` to `H => G` and `M |- G` to a `q:Within` with scope M; flatten nested conjunctions and drop `true` conjuncts, so a body of only `true` is empty; and write Dec, Bytes and explicit ids in normal form. No other surface form is rewritten ([[tg.md/adr/0011-match-and-call]]).
Verification: proof (`normalize_present`); unit (`#guard` per rule).

#### Scenario: Fact written with true
- **WHEN** `p 1 :- true.` and `p 1.` are encoded in one home
- **THEN** both give the same `q:Clause`, with no `q:body` Link

### Requirement: Canonical printing
Every canonical form SHALL have an explicit spelling, `q.match E H T I S O K` for a Match and `q.call P A1 … An` for a Call. Printing SHALL choose one spelling per form: the link-type form or `el`/`q.atom` when the Match fits one, else `q.match`; a Call by its predicate's name only when encoding that text reads it back as the same Call, else `q.call`. It SHALL never print `\+`, `<=`, unary typing sugar or `true` conjuncts.
Verification: proof (`normalize_present`); unit.

#### Scenario: Sugar is not printed back
- **GIVEN** owner is a link type named in L
- **WHEN** `p X :- \+ owner X _.` is encoded and printed
- **THEN** the text is `p X0 :- not (owner X0 _).`

#### Scenario: Unnamed predicate prints in explicit form
- **GIVEN** a stored Call whose predicate has no name in the printing scope
- **WHEN** it is printed
- **THEN** it is written as `q.call (metastrudel.ref "<hex>") …`, and encoding that text gives the same Call

#### Scenario: Call of a type prints explicitly
- **GIVEN** person is an atom type named in L, and a stored Call whose predicate is person with one argument
- **WHEN** it is printed
- **THEN** it is written as `q.call person X0`, because `person X0` would encode to the Call `of q.here X0 person`

### Requirement: Name resolution
A constant name SHALL resolve by the first rule that applies ([[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]): an enclosing binder; a shipped name (`meta.<name>`, `q.<name>`, builtin spellings); `metastrudel.ref "<32 hex digits>"`; the name table; in predicate position, the library predicate of that name and arity; as the head of a compound term, the library function symbol. Otherwise it SHALL fail with `unknown-name`.
Verification: proof (`normalize_present`); unit.

#### Scenario: Unknown constant
- **WHEN** `status X active` is encoded and no rule resolves active
- **THEN** encoding fails with `unknown-name` naming active

#### Scenario: Printing falls back to an explicit id
- **GIVEN** a stored query that refers to bob, and no `q:Name` for bob in the printing scope
- **WHEN** it is printed
- **THEN** bob appears as `metastrudel.ref "<bob's id in hex>"`, and encoding that text gives the same query

### Requirement: Predicates are created on use
The predicate rule of name resolution SHALL never fail: a name in predicate position that no earlier rule resolves SHALL become the library predicate of that name and arity, and encoding emits its `q:Pred` and lists it among the locals. A predicate with no clause is reported by the reasoning milestone as `unknown-predicate` when it is called.
Verification: unit.

#### Scenario: A new predicate name is created
- **WHEN** `p X :- reahc X Y.` is encoded in L, and L has no `q:Name` for reahc
- **THEN** encoding succeeds, and the body Calls the `q:Pred` of L with symbol "reahc" and arity 2, which the locals list

### Requirement: Name table
The encoder SHALL read names only from a table of (symbol, target id, target's declared type), built from the `q:Name` atoms that are members of the encoding scope (by default the library). A symbol with two targets SHALL fail with `ambiguous-name` when used.
Verification: unit (`#guard`s); integration (the Rust table reader over a view).

#### Scenario: Name from the library
- **GIVEN** a `q:Name` with symbol "team42" and target team42, homed in L
- **WHEN** `in_team X :- meta.membership team42 X.` is encoded in L
- **THEN** the Match's `q:subject` slot is the `q:Const` of team42

#### Scenario: Ambiguous name
- **GIVEN** two `q:Name` atoms in L with symbol "alice" and different targets
- **WHEN** a query in L mentions alice
- **THEN** encoding fails with `ambiguous-name` naming alice

### Requirement: Predicates and function symbols
A predicate that a library names SHALL be a `q:Pred` atom homed in it, keyed by `q:symbol` and `q:arity`, and a function symbol a `q:Sym` keyed by `q:symbol` ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]); encoding SHALL emit them.
Verification: proof (`encode_keyHash`); unit.

#### Scenario: One predicate per name and arity
- **WHEN** two programs in L use `reach X Y`, and a third uses `reach X`
- **THEN** the first two Calls point at one `q:Pred`, and the third at another

### Requirement: Clause heads
A clause head SHALL be a Call of a library predicate of the encoding home with as many arguments as its arity. A head that Calls `of`, another builtin, a type, an element named by a `q:Name` or explicit id, or another library's predicate SHALL fail with `head-not-predicate`. The only exception is the `q.answer` head of an ad-hoc goal.
Verification: proof (`isEncodable_iff`); unit.

#### Scenario: Type as a clause head
- **WHEN** `person X :- employee X.` is encoded with person an atom type
- **THEN** encoding fails with `head-not-predicate`, because typing sugar is not applied to a head

#### Scenario: of as a clause head
- **WHEN** `of S X person :- employee X.` is encoded
- **THEN** encoding fails with `head-not-predicate`

### Requirement: Alpha-normal form
Encoding SHALL number each clause's variables by first binding site in a fixed traversal (head arguments, then goals in order, parts in field order): a named variable at its first occurrence, a `pi`, `sigma` or `x\` binder where it stands, each `_` anew; hypothetical clauses share their outer clause's numbering ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]). Decode SHALL reject other numberings with `non-canonical`.
Verification: proof (`encode_alpha`, `normalize_normal`).

#### Scenario: Renaming variables keeps the id
- **WHEN** `owners X :- owns E, owner E X.` and `owners Y :- owns F, owner F Y.` are encoded in L
- **THEN** both give the same `q:Program` id

#### Scenario: Binders are numbered where they stand
- **WHEN** `p X :- pi y\ q X y.` is encoded
- **THEN** X has index 0, y has index 1, and the `q:Pi` binder is the `q:Var` with index 1

#### Scenario: Non-canonical numbering is rejected
- **GIVEN** a hand-asserted clause whose first variable occurrence is the `q:Var` with index 1
- **WHEN** it is decoded
- **THEN** decode fails with `non-canonical`

### Requirement: Encodable programs
The codec laws SHALL hold for `Normal`, `Encodable` programs (D3). `Encodable H h ls q` SHALL hold iff: only a Match `object` slot holds a Value and a `q:Within` scope is a variable or constant; Values are within [[kernel-invariants#^malformed]] and named ids below 2^128; heads are as Clause heads requires; local and builtin Calls have their arity; nesting is at most 4,096; indices, positions and key-Link counts per node are below 2^32.
Verification: proof (`isEncodable_iff`); unit.

#### Scenario: Normalised programs are encodable
- **WHEN** any text that parses and normalises without error is normalised
- **THEN** the program is `Normal`, `Encodable` and `LocalsOk` with the returned locals

### Requirement: Program locals
The locals ls of a program q (its library predicates and function symbols, whose ids `normalize` computes with H in home h) SHALL satisfy `LocalsOk H h ls q`: no duplicates, each local's id occurs in q, and ls is in order of first occurrence. `normalize` and `decode` SHALL return only `Normal`, `Encodable` programs with `LocalsOk` locals, and `decodeLocals` SHALL return the locals of an encoding.
Verification: proof (`isLocalsOk_iff`, `normalize_good`, `decode_encodable`, `decodeLocals_encode`).

#### Scenario: Locals are decoded
- **GIVEN** the encoding of `owners X :- owns E, owner E X.` in L
- **WHEN** its locals are decoded from the root
- **THEN** the result is the one local `pred "owners" 1`, the list `normalize` returned

### Requirement: Encoding checks its input
Because a Rust caller can build any program, the ABI `encode` SHALL check `isEncodable` first and fail with the code of the first failing condition (`bad-slot`, `bad-value`, `head-not-predicate`, `bad-arity` or `too-large`), and SHALL return status 2 when `LocalsOk` fails.
Verification: integration (one Rust test per condition).

#### Scenario: Hand-built program with a Value subject
- **WHEN** Rust passes `metastrudel_encode` a canonical program whose Match has the Value Int 5 in its subject slot
- **THEN** the call returns status 1 with `bad-slot`

### Requirement: Query content ids
`encode H h q ls` SHALL be a pure function of the hash, the home h, the canonical program q and its locals, with no fresh-id supply. Every Element it returns SHALL be content-addressed with the id [[kernel-invariants#^key-hash]] computes, homed in h, and timeless. The same program in the same home SHALL have the same ids in every store, and the same program in two homes SHALL have different ids.
Verification: proof (`encode_keyHash`); unit (golden ids in `golden-query-ids.json`).

#### Scenario: Golden query ids are stable
- **WHEN** the pinned golden programs are encoded in the pinned home
- **THEN** their root ids equal the ids recorded in the corpus

#### Scenario: Same program in two libraries
- **WHEN** one program is encoded in libraries L1 and L2
- **THEN** the two root ids differ

### Requirement: Root ids are injective
When the id function `hashToId ∘ H` is injective, two `Normal`, `Encodable` programs of one home with equal root ids SHALL be equal. An id keeps 127 bits of the hash, so injectivity of H alone is not enough; injectivity of the blake3 ids is assumed, never proved, so this law is stated with it as a hypothesis.
Verification: proof (`rootId_injective`).

#### Scenario: Different programs, different roots
- **WHEN** `p X :- a X.` and `p X :- b X.` are encoded in L
- **THEN** the two `q:Program` ids differ

### Requirement: Decode inverts encode
For every `Good` program q with locals ls whose encoding in h is `CollisionFree` (no id shared), `decode H h (rootId H h q) (encode H h q ls)` SHALL return q. Whenever decode succeeds on Elements g with root r and result q, r SHALL be `rootId H h q`, and g SHALL hold, for every Element of the encoding, one with the same id, home, declared type and link; decode ignores other fields and other Elements.
Verification: proof (`decode_encode`, `encode_decode`); integration (through the C ABI).

#### Scenario: Round trip
- **WHEN** any canonical program is encoded and decoded
- **THEN** the result equals the program

#### Scenario: Extra elements are ignored
- **GIVEN** the Elements of an encoded program plus the `q:hints` Links and unrelated Elements of the same library
- **WHEN** they are decoded from the program's root
- **THEN** the result is the program

### Requirement: Decode rejects malformed graphs
Decode SHALL fail, never guess, with `not-a-program` (the root is not a `q:Program` of h), `missing-node`, `malformed-node` (a node of the wrong type, home or key Links, an id that is not its [[kernel-invariants#^key-hash]] under H, both `q:type` and `q:isa`, positions not 1..n, or a walk out of its fuel `|g| + 1`), `too-large` or `non-canonical`, naming the offending id (the root when out of fuel).
Verification: proof (`encode_decode`); unit (one vector per error).

#### Scenario: Missing node
- **WHEN** a program is decoded from its encoding with one `q:Var` removed
- **THEN** decode fails with `missing-node` naming that id

#### Scenario: Gap in positions
- **GIVEN** a hand-asserted Call with arguments at positions 1 and 3
- **WHEN** it is decoded
- **THEN** decode fails with `malformed-node` naming the Call

#### Scenario: Node with a wrong id
- **GIVEN** an Element list, passed through the ABI, in which a `q:Var` with index 0 has an id other than its key hash
- **WHEN** the program referring to it is decoded
- **THEN** decode fails with `malformed-node` naming that id

#### Scenario: Node of another home
- **GIVEN** the encoding of a program in L2, whose `q:Const` for owns is then referenced from a hand-built program of L1
- **WHEN** the L1 program is decoded with home L1
- **THEN** decode fails with `malformed-node` naming the `q:Const`

#### Scenario: Both type slots are rejected
- **GIVEN** a hand-asserted `q:Match` with a `q:type` and a `q:isa` key Link
- **WHEN** the program holding it is decoded
- **THEN** decode fails with `malformed-node` naming the Match

### Requirement: Surface round trip
For every `Normal`, `Encodable`, `Presentable` (design D3) program q with `LocalsOk` locals, printing q and encoding the text in the same home with the same names SHALL give q and its locals again; printing any other program SHALL fail. The printed text SHALL equal the user's text up to α-renaming and the sugar rewrites, with variable names from `q:hints` when usable, else `X0`, `X1`, ….
Verification: proof (`normalize_present`, no parser); unit (a property test of `parse (print q)`).

#### Scenario: Text survives a round trip
- **WHEN** a stored program is printed and the text is encoded again in its library
- **THEN** the root id is the same

#### Scenario: Printing without hints
- **GIVEN** a stored clause with no `q:hints` Link
- **WHEN** it is printed
- **THEN** its variables are named `X0`, `X1`, … in index order

#### Scenario: Shadowed library name
- **GIVEN** a stored program with the library predicate owner, and a `q:Name` owner in the printing scope for another node
- **WHEN** it is printed
- **THEN** printing fails with `ambiguous-name`

### Requirement: Variable name hints
`normalize`, and so the ABI `parse`, SHALL return one hint per clause: its variable names in index order as one space-separated Str. Rust SHALL store it as a non-key `q:hints` Link with a fresh id, only when the clause has no live `q:hints` Link. Printing SHALL use it only when it is the clause's one hint and its names are distinct, valid Elpi names, one per variable, and not constants of the clause.
Verification: proof (`hints_length`); unit; integration.

#### Scenario: Parse returns one hint per clause
- **WHEN** the text `p X :- q X Y. p Z :- r Z.` is parsed
- **THEN** the hints are "X Y" and "Z", in clause order

#### Scenario: Hints restore names
- **WHEN** `owners X :- owns E, owner E X.` is stored and printed
- **THEN** the text uses X and E

#### Scenario: Shared clause keeps the first hint
- **GIVEN** `p A :- q A.` stored in L with its hint "A"
- **WHEN** `p B :- q B.` is stored in L
- **THEN** no second `q:hints` Link is asserted, and printing uses A

### Requirement: Unsupported constructs are rejected
Encoding SHALL reject with `unsupported-construct` and the source position: `kind`, `type`, `pred` and mode declarations, `accumulate`, `namespace` blocks, macros, CHR, clause names and attributes, variable goals, variable-headed terms and quoted Lean terms. LF declarations are out of scope until M6. An unshipped builtin SHALL fail with `unsupported-builtin`, a syntax error with `parse-error`. Nothing SHALL be dropped silently.
Verification: unit (one `#guard` or vector per construct).

#### Scenario: Mode declaration
- **WHEN** a program with `pred reach i:node, o:node.` is encoded
- **THEN** encoding fails with `unsupported-construct` at that declaration

#### Scenario: Variable goal
- **WHEN** `call_it G :- G.` is encoded
- **THEN** encoding fails with `unsupported-construct`

#### Scenario: Type declaration
- **WHEN** a program with `type node type.` is encoded
- **THEN** encoding fails with `unsupported-construct` at that declaration

#### Scenario: Unknown builtin
- **WHEN** a body uses a lean-elpi builtin that is not in the shipped table
- **THEN** encoding fails with `unsupported-builtin` naming it

### Requirement: Parsing through Elpi.Host only
Parsing and printing SHALL use only lean-elpi's stable `Elpi.Host` API and its public `Elpi.Host.Ast` ([[tg.md/adr/0014-rely-on-lean-elpi]]). A Host API that reports every source construct, including those its AST does not represent, and a printer of `Elpi.Host.Ast` SHALL be requested from lean-elpi rather than built on engine internals.
Verification: unit (a build check that no Metastrudel module imports an `Elpi` module outside `Elpi.Host` and `Elpi.Host.Ast`).

#### Scenario: No engine internals
- **WHEN** the imports of every module under `lean/Metastrudel` are listed
- **THEN** none is an `Elpi` module other than `Elpi.Host` or `Elpi.Host.Ast`

### Requirement: Ad-hoc goals
A goal G written on its own SHALL be encoded as a one-clause program whose head is the Call `q.answer V1 … Vn`, where V1 … Vn are the named variables of G in order of first occurrence. Its answer variables are those head arguments; its scope is chosen when it runs. It SHALL print as `?- G.`, the parser SHALL read text that starts with `?-` as an ad-hoc goal, and no other clause head SHALL be `q.answer`.
Verification: proof (`decode_encode`); unit.

#### Scenario: Goal with two variables
- **WHEN** the goal `owns E, owner E X` is encoded
- **THEN** the program has one clause with head `q.answer E X`

#### Scenario: Ad-hoc goal prints as a query
- **WHEN** the encoding of the goal `owns E, owner E X` is printed with no hints
- **THEN** the text is `?- of q.here X0 owns, owner X0 X1.` (unary typing sugar is never printed), and encoding that text gives the same program

### Requirement: Stored-query homes
Every Element that encoding emits SHALL have the home h given to encode ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]). h SHALL be a live context; it SHOULD be a `q:Library` context, which clients create with a fresh id. Encoding a program twice in one home SHALL be a no-op after the first commit.
Verification: differential (commits of encoded programs on the Rust store and metastrudel-ref agree); integration.

#### Scenario: Second store of the same program
- **GIVEN** a program committed in L
- **WHEN** an α-equivalent program is encoded in L and committed
- **THEN** the commit succeeds, every assert is a no-op, and it takes no transaction time

### Requirement: Encoded programs commit
For every `Normal`, `Encodable` q with `LocalsOk` locals, committing `encode H h q ls` to a well-formed graph that holds the vocabulary, a live context h and every non-local Element q refers to (constants, other homes' predicates and symbols, `q:Within` scopes) SHALL succeed with no kernel violation.
Verification: proof (`encode_commits`, which MAY land as a tracked `sorry`); differential (generated programs on both sides).

#### Scenario: Commit of a new program
- **GIVEN** library L, and owns and owner named in L
- **WHEN** the encoding of `owners X :- owns E, owner E X.` is committed
- **THEN** the commit succeeds and every emitted Element is live

#### Scenario: Dangling constant
- **WHEN** a program whose constant refers to a retracted Element is committed
- **THEN** the commit fails with a `dangling-ref` violation whose primary element is the asserted `q:target` key Link of that `q:Const` (the asserted element that names the retracted id, [[kernel-invariants#^dangling-ref]])

### Requirement: Stored queries are queryable
A stored query SHALL be ordinary Data: every scan of [[openspec:store#Pattern scans]] SHALL find its Elements, and no index or path SHALL be reserved for them.
Verification: integration (scans over committed programs on the in-memory store); differential (the same scans in metastrudel-ref).

#### Scenario: Queries that touch a type
- **GIVEN** three stored programs in L, two of which match on owns
- **WHEN** the `q:target` Links with object owns are scanned, then the Match slot Links whose object is that `q:Const`
- **THEN** exactly the Matches of those two programs are found

### Requirement: Stored-query validity
A stored query SHALL be judged valid by the kernel (the key marks fix each node's key Links and their counts) and by decode. The `q:` vocabulary SHALL ship no Signature in this change, so a `q:Library` with no `conforms_to` Link is open and the typing checker does not judge it.
Verification: differential (key-link counts of hand-built `q:` nodes on both sides); unit.

#### Scenario: Call without a predicate
- **WHEN** a `q:Call` atom with no `q:pred` key Link is asserted
- **THEN** the commit fails with a `key-hash` violation naming it

### Requirement: Query references pin their targets
`q:target`, `q:pred` and `q:fun` SHALL stay key Links, so retracting an element that a live stored query names SHALL be rejected with `key-stable` until every program that names it is retracted ([[tg.md/adr/0077-query-references-pin-their-targets]]).
Verification: differential (retracting a referenced element on both sides).

#### Scenario: A named element is pinned
- **GIVEN** `owners X :- owns E, owner E X.` committed in L
- **WHEN** a transaction retracts the type owns
- **THEN** the commit fails with a `key-stable` violation on the `q:target` Link of L's `q:Const` for owns

### Requirement: Retracting a stored query
The codec SHALL provide `retractProgram H h root g`: given the live Elements g of home h and a live `q:Program` root of h, the Delta that retracts the root and the nodes of h only it reaches, keeping any node that a live Element outside the set refers to. When no live Element of another home refers to an Element of h (`HomeClosed`), committing it SHALL succeed and leave every other live program of h decoding the same.
Verification: proof (`retractProgram_commits`); differential; integration.

#### Scenario: Retract a program, then its target
- **GIVEN** the same program, the only one in L that names owns
- **WHEN** the Delta of `retractProgram` for its root is committed, and then owns is retracted
- **THEN** both commits succeed

#### Scenario: Shared nodes stay
- **GIVEN** programs P1 and P2 in L that share the clause `p X :- q X.`
- **WHEN** the Delta of `retractProgram` for P1 is committed
- **THEN** P2 still decodes to the same program, and the shared clause, its Call and its `q:Var` stay live

### Requirement: Clauses of a predicate
The clauses of a library predicate p SHALL be the live `q:Clause` atoms homed in p's home whose head Calls p, never a `q:HypClause` ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]). `clausesOf H h p g` SHALL return them decoded, in id order, or the first decode error among the live `q:Clause` atoms of h. Consumers SHALL build rule bases from `clausesOf` and `clauseHeads`, never by scanning `q:` Elements.
Verification: proof (`clausesOf_sound`, `clausesOf_complete`); integration.

#### Scenario: Hypothetical clause is not a rule
- **GIVEN** `p X :- (q X :- r X) => s X.` committed in L, and no other clause of q
- **WHEN** `clausesOf` is computed for the `q:Pred` q/1 of L
- **THEN** the result is empty

#### Scenario: Clauses of two programs
- **GIVEN** `reach X Y :- edge X Y.` in program P1 and `reach X Z :- edge X Y, reach Y Z.` in program P2, both in L
- **WHEN** `clausesOf` is computed for reach/2 of L
- **THEN** it returns both clauses, decoded, in id order

### Requirement: Clause heads of a home
`clauseHeads H h g` SHALL list each live `q:Clause` atom of h whose clause node and head Call node pass the node checks of decoding, with the predicate the head Calls, in id order, without decoding the rest of the clause or checking the head. It never fails, so a consumer can read a stored clause's head before deciding to decode it, including a head the encoder refuses.
Verification: unit.

#### Scenario: Head of a clause the encoder refuses
- **GIVEN** `p 1.` and a `q:Clause` whose head Calls `of`, both committed in L as raw Elements
- **WHEN** `clauseHeads` is computed for L
- **THEN** it lists both clauses, the second with `of`, while decoding the second fails with `malformed-node`

### Requirement: Decoding one clause
`decodeClause H h c g` SHALL decode the one `q:Clause` atom c of home h with the walk and checks of `decode`, and SHALL fail with `not-a-clause` for any other node, including a `q:HypClause`.
Verification: proof (`decodeClause_encode`); unit.

#### Scenario: Decoding a hypothetical clause as a rule
- **WHEN** `decodeClause` is given a `q:HypClause`
- **THEN** it fails with `not-a-clause` naming it

### Requirement: Decoded query interface
The decoded form SHALL be the Lean `Query.Program` (design D3) and its mirror in `metastrudel-core::query`, whose types hold no logic beyond construction and equality; other modules there, such as the query engine's form and conversion, are not bound by this. Engines and the planner SHALL read stored queries only through the decoded form and `clausesOf`, never by reading `q:` Elements.
Verification: integration; unit (only `metastrudel-codec` reads `q:` Elements).

#### Scenario: Engine reads the decoded form
- **WHEN** a stored program is loaded for planning
- **THEN** the caller receives a `Query.Program` value whose goals are Matches, Calls and blocks, with no `q:` Element in it

### Requirement: Codec exported over the C ABI
`Export.lean` SHALL be the only module with `@[export metastrudel_*]`. It SHALL export `parse` (→ program, locals, hints), `print`, `encode` (→ Elements), `decode` (→ program, locals), `clauses`, `heads`, `retract`, `echo`, `init`, `finalize`, `abi_version` and `buf_free`, each prefixed `metastrudel_` with the arguments of design D9, and `metastrudel-lean-sys` SHALL link them statically.
Verification: integration (one Rust test per entry point).

#### Scenario: Encode through the ABI
- **WHEN** Rust passes the canonical program of `owners X :- owns E, owner E X.` and home L to `metastrudel_encode`
- **THEN** it receives the same Element bytes as metastrudel-ref writes for that vector

### Requirement: ABI payloads and statuses
Every payload SHALL cross the ABI as a byte buffer in the codec wire format (design D8), never as a `lean_object*`. A call SHALL return status 0 (success), 1 (codec error, with the error in the buffer), 2 (malformed request), 3 (runtime not ready) or 4 (internal failure). A Lean exception SHALL become status 4, and no panic or exception SHALL unwind across the boundary.
Verification: proof (`decodeWire_encodeWire`, `encodeWire_decodeWire`); integration.

#### Scenario: Malformed request
- **WHEN** Rust passes a truncated buffer to `metastrudel_decode`
- **THEN** the call returns status 2 and the process continues

#### Scenario: Codec error is returned as data
- **WHEN** Rust passes `price X 1.5` to `metastrudel_parse`
- **THEN** the call returns status 1 and the buffer decodes to `float-number` with the clause position

### Requirement: ABI request limits
A request SHALL be status 2 when it exceeds 64 MiB, has an unknown format byte or payload kind, does not decode, or nests terms, goals or text brackets deeper than 4,096; the limits are checked before recursive Lean code runs. A wire `Nat` SHALL be a big-endian `u32`, and a wire `Bool` one byte, 0 or 1.
Verification: proof (`decodeWire_total`); integration; fuzz through `metastrudel_echo`.

#### Scenario: Deep nesting is refused
- **WHEN** Rust passes `metastrudel_parse` a clause whose body nests 10,000 parentheses
- **THEN** the call returns status 2 and the process continues

#### Scenario: Unknown payload kind
- **WHEN** Rust passes a buffer with magic `MSQW`, format byte 1 and payload-kind byte 200
- **THEN** the call returns status 2

### Requirement: Codec error codes
A codec error SHALL carry one code, the offending id or source position, and a detail text. The codes SHALL be 1 `parse-error`, 2 `unsupported-construct`, 3 `unsupported-builtin`, 4 `float-number`, 5 `bad-value`, 6 `unknown-name`, 7 `ambiguous-name`, 8 `bad-arity`, 9 `bad-slot`, 10 `head-not-predicate`, 11 `not-a-program`, 12 `missing-node`, 13 `malformed-node`, 14 `non-canonical`, 15 `too-large` and 16 `not-a-clause`.
Verification: unit (`#guard` on `CodecError`; a Rust mirror test).

#### Scenario: Value in a subject slot
- **WHEN** `el E H T 5 O` is encoded
- **THEN** encoding fails with code 9 `bad-slot`

### Requirement: Lean runtime lifecycle
The C ABI SHALL have three states, Uninitialised, Ready and Finalised, with no re-initialisation. `init` SHALL move Uninitialised to Ready and do nothing in Ready; `finalize` SHALL move Ready to Finalised and do nothing in Finalised; `init` when Finalised, `finalize` when Uninitialised, and every codec call outside Ready SHALL return status 3. `abi_version` (returning 1) and `buf_free` SHALL work in every state.
Verification: integration (one test per state and call).

#### Scenario: Call after finalize
- **WHEN** `metastrudel_decode` is called after `metastrudel_finalize`
- **THEN** it returns status 3

#### Scenario: No re-initialisation
- **WHEN** `metastrudel_init` is called after `metastrudel_finalize`
- **THEN** it returns status 3, and every later codec call also returns status 3

### Requirement: Lean worker pool
`metastrudel-lean-sys` SHALL check `metastrudel_abi_version() = 1` before `init` and refuse to start otherwise. It SHALL own the Lean worker pool ([[tg.md/adr/0088-lean-pool-ownership-and-priority]]): every call into Lean runs on a registered pool worker while the Rust caller blocks, and one worker is reserved for commit-path checks and codec calls, so they never wait behind offline solves.
Verification: integration.

#### Scenario: Concurrent callers
- **WHEN** eight Rust threads encode different programs at once
- **THEN** each receives the result it would get alone

#### Scenario: Codec call while solves fill the pool
- **GIVEN** every unreserved worker is running a long offline solve
- **WHEN** a Rust thread calls `encode`
- **THEN** the call runs on the reserved worker and returns without waiting for a solve to end

### Requirement: Marshalling round trip
For every canonical program and every list of Elements, Rust → bytes → Lean → bytes → Rust SHALL be the identity, and the bytes Lean returns SHALL equal the bytes Rust sent. Encoding a generated canonical program through the ABI and decoding the result through the ABI SHALL return the program.
Verification: integration (proptest over generated programs and Elements; this is the FFI boundary, so a Lean proof cannot cover the Rust side).

#### Scenario: Program bytes are unchanged by Lean
- **WHEN** a generated canonical program is serialised in Rust, passed through `metastrudel_echo`, and read back in Rust
- **THEN** the program and the bytes are unchanged

#### Scenario: Encode then decode through the ABI
- **WHEN** a generated canonical program is encoded and the Elements decoded through the ABI
- **THEN** the result equals the program

### Requirement: Codec test vectors
metastrudel-ref SHALL write one codec vector per `query-codec` scenario that a codec call or commit sequence shows under `testvectors/v1/query-codec/` (source, name table, home, and the expected Elements, root id and printed text or error), plus `q-vocab.json` and `golden-query-ids.json`. `serve` SHALL answer `parse`, `print`, `encode`, `decode`, `clauses` and `retract` under vector format 1, and the corpus SHALL be regenerated when the vocabulary grows.
Verification: integration (replay); unit.

#### Scenario: Codec vector replay
- **WHEN** the Rust harness replays a codec vector through the ABI
- **THEN** the Elements, root id, printed text or error equal the vector's
