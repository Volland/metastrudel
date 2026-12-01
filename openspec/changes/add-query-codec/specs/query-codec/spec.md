## ADDED Requirements

### Requirement: Shipped q: vocabulary
The store SHALL contain from creation the 136 `q:` vocabulary Elements of the vocabulary table (design D1; task 1.5 moves it to `tg.md/kernel-invariants.md`), with their fixed ids, homed in Root with the prelude's intervals ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]). `Vocab.lean` SHALL be the source of the table.
Verification: proof (`base_wf : WF blake3 (prelude ++ qVocab)`, by `decide +kernel`); unit (`#guard`s on the ids; a Rust fresh-store test).

#### Scenario: Fresh store has the q: vocabulary
- **WHEN** a new store is opened
- **THEN** every Element of the table is readable by its fixed id, with home Root and the declared type the table gives

#### Scenario: Vocabulary ids are the same in every store
- **GIVEN** two stores opened independently
- **WHEN** `q:Call` and the mark `q:arg` → `q:pos` are read in each
- **THEN** both have the ids 32772 and 33123 in both stores

#### Scenario: Vocabulary layers
- **WHEN** the Layers of `q:Match`, of the mark `q:Call` → `q:arg` and of the builtin `=` are computed
- **THEN** they are Schema, Schema and Data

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
A body goal SHALL be a Match, a Call, or a block: `q:Or` (`q:left` and `q:right`, each a `q:And` of goals), `q:Not`, `q:Pi` and `q:Sigma` (with `q:binder` to a `q:Var`), `q:Hyp` (with `q:assume` to `q:Clause` atoms) or `q:Within` (with `q:scope` to a term). Each block holds its goals by `q:body` Links with `q:pos`, and `q:And` appears only as a branch of `q:Or`.
Verification: proof (`decode_encode`); unit (`#guard` per block).

#### Scenario: Disjunction branches
- **WHEN** `p X :- (a X ; b X, c X).` is encoded
- **THEN** the body is one `q:Or` whose left `q:And` holds one goal and whose right `q:And` holds two

#### Scenario: Hypothetical clause
- **WHEN** `p X :- (q X :- r X) => s X.` is encoded
- **THEN** the body is one `q:Hyp` with one `q:assume` Link to a `q:Clause` and one `q:body` goal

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
Int and Str SHALL be written natively, and the other Primitives as `metastrudel.bool`, `metastrudel.dec`, `metastrudel.bytes`, `metastrudel.time`, `metastrudel.duration` or `metastrudel.iri` applied to one payload (design D5). A Value outside [[kernel-invariants#^malformed]], an Int beyond 64 bits or a bad payload SHALL fail with `bad-value`, and a float with `float-number` ([[constraints#Constraints#lean-elpi literal set]]).
Verification: proof (`normalize_present`); unit.

#### Scenario: Dec is normalised
- **WHEN** `price X (metastrudel.dec "1.50")` is encoded and printed
- **THEN** the object is Dec 1.5, and the printed text has `metastrudel.dec "1.5"`

#### Scenario: Float is rejected
- **WHEN** `price X 1.5` is encoded
- **THEN** encoding fails with `float-number` at that clause's position

#### Scenario: Out-of-range Int
- **WHEN** `age X 9223372036854775808` is encoded
- **THEN** encoding fails with `bad-value`

### Requirement: Match and typing sugar
Encoding SHALL rewrite: `p X` with p an atom type to the Call `of S X p`, S being the scope of the innermost `M |- …` or `q.here`; `p S O` with p a link type to a Match with `q:isa` p; `el E H T S O` to a Match with five slots and shape Link, `el E H T` with three slots, `q.atom E H T` with shape Atom; `_` in a Match slot to an omitted slot. Other arities SHALL fail with `bad-arity`.
Verification: proof (`normalize_present`); unit.

#### Scenario: Typing sugar in scope
- **GIVEN** person is an atom type named in L
- **WHEN** `q1 M X :- M |- (person X).` is encoded
- **THEN** the body is a `q:Within` with scope M whose goal is the Call `of M X person`

#### Scenario: Wrong arity for a type
- **WHEN** `person X Y` is encoded with person an atom type
- **THEN** encoding fails with `bad-arity` naming person

### Requirement: Goal sugar
Encoding SHALL rewrite `\+ G` to `not G`, `G <= H` to `H => G` and `M |- G` to a `q:Within` with scope M; flatten nested conjunctions and drop `true` conjuncts, so a body of only `true` is empty; and write Dec, Bytes and explicit ids in normal form. No other surface form is rewritten ([[tg.md/adr/0011-match-and-call]]).
Verification: proof (`normalize_present`); unit (`#guard` per rule).

#### Scenario: Fact written with true
- **WHEN** `p 1 :- true.` and `p 1.` are encoded in one home
- **THEN** both give the same `q:Clause`, with no `q:body` Link

### Requirement: Canonical printing
Every canonical form SHALL have an explicit spelling, `q.match E H T I S O K` for a Match and `q.call P A1 … An` for a Call. Printing SHALL choose one spelling per form: the link-type form or `el`/`q.atom` when the Match fits one, else `q.match`; a Call's name when its predicate has one, else `q.call`. It SHALL never print `\+`, `<=`, unary typing sugar or `true` conjuncts.
Verification: proof (`normalize_present`); unit.

#### Scenario: Sugar is not printed back
- **GIVEN** owner is a link type named in L
- **WHEN** `p X :- \+ owner X _.` is encoded and printed
- **THEN** the text is `p X0 :- not (owner X0 _).`

#### Scenario: Unnamed predicate prints in explicit form
- **GIVEN** a stored Call whose predicate has no name in the printing scope
- **WHEN** it is printed
- **THEN** it is written as `q.call (metastrudel.ref "<hex>") …`, and encoding that text gives the same Call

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
A predicate that a library names SHALL be a `q:Pred` atom homed in it, keyed by `q:symbol` and `q:arity`, and a function symbol a `q:Sym` keyed by `q:symbol` ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]); encoding SHALL emit them. A clause head SHALL be a Call of a predicate or of `of`, else `head-not-predicate`.
Verification: proof (`encode_keyHash`); unit.

#### Scenario: One predicate per name and arity
- **WHEN** two programs in L use `reach X Y`, and a third uses `reach X`
- **THEN** the first two Calls point at one `q:Pred`, and the third at another

#### Scenario: Type as a clause head
- **WHEN** `person X :- employee X.` is encoded with person an atom type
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

### Requirement: Query content ids
`encode h q` SHALL be a pure function of the home h and the canonical program q, with no fresh-id supply. Every Element it returns SHALL be content-addressed with the id [[kernel-invariants#^key-hash]] computes, homed in h, and timeless. The same program in the same home SHALL have the same ids in every store, and the same program in two homes SHALL have different ids.
Verification: proof (`encode_keyHash`); unit (golden query ids pinned in `testvectors/v1/golden-query-ids.json`).

#### Scenario: Golden query ids are stable
- **WHEN** the pinned golden programs are encoded in the pinned home
- **THEN** their root ids equal the ids recorded in the corpus

#### Scenario: Same program in two libraries
- **WHEN** one program is encoded in libraries L1 and L2
- **THEN** the two root ids differ

### Requirement: Decode inverts encode
For every canonical program q in α-normal form and every home h, `decode h (rootId h q) (encode h q)` SHALL return q. Whenever decode succeeds on a set of Elements g with root r, every Element of `encode h q` SHALL be in g and r SHALL be `rootId h q`, so decode accepts exactly the encodings and ignores other Elements.
Verification: proof (`decode_encode`, `encode_decode`); integration (the same law through the C ABI, see the requirement on marshalling).

#### Scenario: Round trip
- **WHEN** any canonical program is encoded and decoded
- **THEN** the result equals the program

#### Scenario: Extra elements are ignored
- **GIVEN** the Elements of an encoded program plus the `q:hints` Links and unrelated Elements of the same library
- **WHEN** they are decoded from the program's root
- **THEN** the result is the program

### Requirement: Decode rejects malformed graphs
Decode SHALL fail, never guess, with `not-a-program` (the root is not a `q:Program` of home h), `missing-node` (a referenced node is absent), `malformed-node` (wrong declared type or key Links for a position, both `q:type` and `q:isa`, or positions not exactly 1..n) or `non-canonical`. Each error SHALL name the offending id.
Verification: proof (`encode_decode`); unit (one vector per error).

#### Scenario: Missing node
- **WHEN** a program is decoded from its encoding with one `q:Var` removed
- **THEN** decode fails with `missing-node` naming that id

#### Scenario: Gap in positions
- **GIVEN** a hand-asserted Call with arguments at positions 1 and 3
- **WHEN** it is decoded
- **THEN** decode fails with `malformed-node` naming the Call

#### Scenario: Both type slots are rejected
- **GIVEN** a hand-asserted `q:Match` with a `q:type` and a `q:isa` key Link
- **WHEN** the program holding it is decoded
- **THEN** decode fails with `malformed-node` naming the Match

### Requirement: Surface round trip
For every canonical program q in α-normal form, printing q and encoding the text in the same home with the same names SHALL give q again. The printed text SHALL equal the user's text up to α-renaming and the sugar rewrites, with variable names from `q:hints` when usable, else `X0`, `X1`, ….
Verification: proof (`normalize_present`, no parser); unit (a Lean property test of `parse (print q)`; the parser is unverified, [[constraints#Constraints#lean-elpi trust boundary]]).

#### Scenario: Text survives a round trip
- **WHEN** a stored program is printed and the text is encoded again in its library
- **THEN** the root id is the same

#### Scenario: Printing without hints
- **GIVEN** a stored clause with no `q:hints` Link
- **WHEN** it is printed
- **THEN** its variables are named `X0`, `X1`, … in index order

### Requirement: Variable name hints
Encoding SHALL return, per program clause, its variable names in index order as one space-separated `q:hints` Str. It SHALL be stored as a non-key Link with a fresh id, only when the clause has no live `q:hints` Link, so it never changes an id. Printing SHALL use it only when it is the clause's one hint and its names are distinct, valid Elpi names, one per variable, and not constants of the clause.
Verification: unit; integration.

#### Scenario: Hints restore names
- **WHEN** `owners X :- owns E, owner E X.` is stored and printed
- **THEN** the text uses X and E

#### Scenario: Shared clause keeps the first hint
- **GIVEN** `p A :- q A.` stored in L with its hint "A"
- **WHEN** `p B :- q B.` is stored in L
- **THEN** no second `q:hints` Link is asserted, and printing uses A

### Requirement: Unsupported constructs are rejected
Encoding SHALL reject with `unsupported-construct` and the source position: `kind`, `type`, `pred` and mode declarations, `accumulate`, `namespace` blocks, macros, CHR, clause names and attributes, variable goals and quoted Lean terms. A builtin outside the shipped table SHALL fail with `unsupported-builtin`, and a syntax error with `parse-error`. Nothing SHALL be dropped silently.
Verification: unit (one `#guard` or vector per construct).

#### Scenario: Mode declaration
- **WHEN** a program with `pred reach i:node, o:node.` is encoded
- **THEN** encoding fails with `unsupported-construct` at that declaration

#### Scenario: Variable goal
- **WHEN** `call_it G :- G.` is encoded
- **THEN** encoding fails with `unsupported-construct`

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
A goal G written on its own SHALL be encoded as a one-clause program whose head is the Call `q.answer V1 … Vn`, where V1 … Vn are the named variables of G in order of first occurrence. Its answer variables are those head arguments; its scope is chosen when it runs, and `q.here` stands for it.
Verification: proof (`decode_encode` covers it as a program); unit.

#### Scenario: Goal with two variables
- **WHEN** the goal `owns E, owner E X` is encoded
- **THEN** the program has one clause with head `q.answer E X`

### Requirement: Stored-query homes
Every Element that encoding emits SHALL have the home h given to encode ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]). h SHALL be a live context; it SHOULD be a `q:Library` context, which clients create with a fresh id. Encoding a program twice in one home SHALL be a no-op after the first commit.
Verification: differential (commits of encoded programs on the Rust store and metastrudel-ref agree); integration.

#### Scenario: Second store of the same program
- **GIVEN** a program committed in L
- **WHEN** an α-equivalent program is encoded in L and committed
- **THEN** the commit succeeds, every assert is a no-op, and it takes no transaction time

### Requirement: Encoded programs commit
Committing the Elements of `encode h q` to a well-formed graph that holds the vocabulary, a live context h and every Element its constants refer to SHALL succeed with no kernel violation.
Verification: proof (`encode_commits`, which MAY land as a tracked `sorry`); differential (generated programs encoded through the ABI and committed on the Rust store and on metastrudel-ref).

#### Scenario: Commit of a new program
- **GIVEN** library L, and owns and owner named in L
- **WHEN** the encoding of `owners X :- owns E, owner E X.` is committed
- **THEN** the commit succeeds and every emitted Element is live

#### Scenario: Dangling constant
- **WHEN** a program whose constant refers to a retracted Element is committed
- **THEN** the commit fails with a `dangling-ref` violation naming the `q:Const`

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

### Requirement: Decoded query interface
The decoded form SHALL be the Lean `Query.Program` (design D3) and its plain mirror in `metastrudel-core::query`, with no logic beyond construction and equality. Engines and the planner SHALL read stored queries only through it, never by reading `q:` Elements.
Verification: integration (the marshalling round trip); unit (a check that only `metastrudel-codec` reads `q:` Elements).

#### Scenario: Engine reads the decoded form
- **WHEN** a stored program is loaded for planning
- **THEN** the caller receives a `Query.Program` value whose goals are Matches, Calls and blocks, with no `q:` Element in it

### Requirement: Codec exported over the C ABI
`Export.lean` SHALL be the only module with `@[export metastrudel_*]`, exporting `parse` (text, names, home → program, locals), `print` (Elements, root, names → text), `encode` (program, locals, home → Elements, hints), `decode` (Elements, home, root → program), `echo` (any payload, read and rewritten), `init`, `finalize`, `abi_version` and `buf_free`, all prefixed `metastrudel_`. `metastrudel-lean-sys` SHALL link them statically.
Verification: integration (one Rust test per entry point).

#### Scenario: Encode through the ABI
- **WHEN** Rust passes the canonical program of `owners X :- owns E, owner E X.` and home L to `metastrudel_encode`
- **THEN** it receives the same Element bytes as metastrudel-ref writes for that vector

### Requirement: ABI payloads and statuses
Every payload SHALL cross the ABI as a byte buffer in the codec wire format (design D8), never as a `lean_object*`. A call SHALL return status 0 (success), 1 (codec error, with the error in the buffer), 2 (malformed request), 3 (runtime not initialised) or 4 (internal failure). A Lean exception SHALL become status 4, and no panic or exception SHALL unwind across the boundary.
Verification: proof (`decodeWire_encodeWire`, `encodeWire_decodeWire`); integration (each status from Rust).

#### Scenario: Malformed request
- **WHEN** Rust passes a truncated buffer to `metastrudel_decode`
- **THEN** the call returns status 2 and the process continues

#### Scenario: Codec error is returned as data
- **WHEN** Rust passes `price X 1.5` to `metastrudel_parse`
- **THEN** the call returns status 1 and the buffer decodes to `float-number` with the clause position

### Requirement: Codec error codes
A codec error SHALL carry one code, the offending id or source position, and a detail text. The codes SHALL be 1 `parse-error`, 2 `unsupported-construct`, 3 `unsupported-builtin`, 4 `float-number`, 5 `bad-value`, 6 `unknown-name`, 7 `ambiguous-name`, 8 `bad-arity`, 9 `bad-slot`, 10 `head-not-predicate`, 11 `not-a-program`, 12 `missing-node`, 13 `malformed-node` and 14 `non-canonical`.
Verification: unit (`#guard` that `CodecError` has these codes; a Rust test of the mirror).

#### Scenario: Value in a subject slot
- **WHEN** `el E H T 5 O` is encoded
- **THEN** encoding fails with code 9 `bad-slot`

### Requirement: Lean runtime lifecycle
`metastrudel_init` SHALL initialise the Lean runtime and the `Metastrudel` modules once per process, and further calls SHALL return success without effect. Every call into Lean SHALL run on a worker thread registered with the Lean runtime, owned by `metastrudel-lean-sys`; Rust callers on any thread block until it answers. After `metastrudel_finalize`, every call SHALL return status 3.
Verification: integration (concurrent calls from several Rust threads; calls after finalize).

#### Scenario: Concurrent callers
- **WHEN** eight Rust threads encode different programs at once
- **THEN** each receives the result it would get alone

#### Scenario: Call after finalize
- **WHEN** `metastrudel_decode` is called after `metastrudel_finalize`
- **THEN** it returns status 3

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
metastrudel-ref SHALL write one codec vector per `query-codec` scenario under `testvectors/v1/query-codec/`, holding the source, name table and home and the expected Elements, root id and printed text or the expected error, plus `q-vocab.json` and `golden-query-ids.json`. Its `serve` mode SHALL answer `parse`, `print`, `encode` and `decode` requests.
Verification: integration (Rust replays every vector through the ABI); unit (`gen` is deterministic).

#### Scenario: Codec vector replay
- **WHEN** the Rust harness replays a codec vector through the ABI
- **THEN** the Elements, root id, printed text or error equal the vector's
