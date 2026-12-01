# Design

## Context

M0 built the kernel and the store. M2 (`add-query-codec`) adds the `q:` vocabulary, `Codec.lean` and the `Frontend` trait; M3 (`add-query-engine`) adds the query semantics, the planner and executor, scopes and `AsOf` runs; M4 (`add-reasoning`) adds rule-defined predicates on the Datalog engine and lean-elpi. This change, M7, adds SPARQL and Cypher as optional input notations on top of all three. It writes no new storage, kernel rule or engine.

Three records shape it. [[tg.md/adr/0016-one-language-one-stored-form]] fixes one stored form, which [[tg.md/adr/0065-query-front-ends-are-translators]] reads as "front-ends translate into the DSL". [[tg.md/adr/0009-closed-primitives]] and [[tg.md/adr/0010-negation-is-scoped-absence]] fix values and negation, which SPARQL and Cypher treat differently. The proof-first policy ([[tg.md/adr/0027-proof-first-and-source-precedence]]) puts the parsers, translators, projections and reference evaluators in Lean, so the translation that runs is the one the theorems are about.

Motivation: see proposal.md (Why). Requirements: see `specs/frontends`.

## Goals / Non-Goals

**Goals:**

- A precise, closed SPARQL subset and Cypher subset, each with a grammar, and a precise error for everything else.
- One translation per language into DSL programs in the non-recursive Datalog fragment, so every front-end query runs on the existing engines and is stored like any query.
- A stated reference semantics per language and a law that the translation preserves it, proved where feasible and tested differentially everywhere.
- Printing back where the translation can be inverted.

**Non-Goals:**

- Writes, rules and signatures in SPARQL or Cypher ([[tg.md/adr/0065-query-front-ends-are-translators]]).
- Aggregation and bag semantics ([[tg.md/adr/0067-front-end-answers-are-sets]]).
- Recursion: SPARQL `*`, `+`, `?` paths and Cypher variable-length relationships. They need recursive auxiliary predicates and the M4 recursion semantics; a later change can add them on top of the same translation.
- RDF or property-graph import and export. The test loaders in D10 are test-only.
- SPARQL entailment regimes beyond what derived typing gives, SPARQL-star, GQL.

## Interfaces assumed

The changes that own these interfaces are written concurrently. This change depends on them as stated; task 0.2 checks each against the archived specs and raises a delta in the owning change if one is missing.

| Id | From | Assumed interface (as drafted in `add-query-codec`, `add-query-engine` and `add-reasoning`) |
|---|---|---|
| A1 | M2 | Encoding of a `Query.Program` (the canonical query AST, [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]) into a stored query in a given home: pure, content-addressed, with `decode_encode` and α-normal form (M2 requirements Alpha-normal form, Query content ids, Decode inverts encode). |
| A2 | M2 | The `Frontend` trait of `docs/predesign.md` §7.4 (`parse`, `compile`, `render`) and the DSL printer, which prints one spelling per canonical form (M2 Surface sugar). |
| A3 | M2 | Name resolution through `q:Name` atoms in the encoding scope, explicit ids `metastrudel.ref "<hex>"`, and `unknown-name` / `ambiguous-name` errors; the encoder receives a table of (symbol, target id, target's declared type) and reads nothing else ([[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]). The front-end builds the same table for its IRIs and names, and prints names from the same atoms. |
| A4 | M2 | The canonical forms: Match with slots id, home, `q:type` (exact) or `q:isa` (with subtypes, [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]), subject, object and `q:shape` (`q.atom` / `q.link`); Call; `not` (`q:Not`); `M \|- G` (`q:Within`); the builtins `of`, `=`, `!=`, `<`, `=<`; and `q:hints` for variable names. |
| A5 | M3 | `Eval.lean`: `eval g a s q` with `mem_eval_iff : Safe q → (τ ∈ eval g a s q ↔ IsAnswer g a s q τ)`; answers are sets ([[tg.md/adr/0045-query-answers-are-sets]]); a scope term is an id or a variable bound outside the scoped conjunction, and scopes do not accumulate ([[tg.md/adr/0046-scopes-do-not-accumulate]]); a run takes one `AsOf` ([[tg.md/adr/0047-query-time-is-a-run-parameter]]). |
| A6 | M3 | Comparisons: `=` and `!=` are Term equality; `<` and `=<` hold only between two Values of the same Primitive, in its order, and are false otherwise, including when either side is an id (M3 requirement Comparisons). So `K =< K` holds exactly when K is a Value. |
| A7 | M3/M4 | The typing atom `p X` is the Call `of S X p` and needs a reasoner (M3 Calls need a reasoner); M4 judges derived typing. |
| A8 | M4 | The Datalog fragment with ordered safety ([[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]), stratification, least-fixpoint semantics that extend `eval` (M4 Reasoning extends query semantics), predicates keyed by home, name and arity ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]]), and clauses homed with their predicate and reading the caller's scope ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]). |

If A4's shape slot or A6's comparison rule are not in M2/M3 as archived, the front-ends cannot translate Cypher node patterns or filters, so task 0.2 blocks every task from 3.1 on. The translation uses disjunction only through several clauses of an auxiliary predicate, never `q:Or`, which M3 refuses.

## Decisions

### D1. Front-ends translate into DSL programs ([[tg.md/adr/0065-query-front-ends-are-translators]])

`translate : Source.Query → NameTable → Except FrontendError Compiled`, with `Compiled := { program : Query.Program, entry : PredName, shape : ResultShape, modifiers : Modifiers }`. `compile src home` applies the M2 encoder to `c.program` in `home` and keeps `c.shape` and `c.modifiers`; `compile_eq_encode` pins that there is no second encoder. The DSL text is the M2 printer applied to `c.program`.

- *Motivated by* [[tg.md/adr/0016-one-language-one-stored-form]] and the trust boundary constraint `[[constraints#Constraints#lean-elpi trust boundary]]`: verified claims stop at the codec, so the front-end must reach the codec, not bypass it.
- *Alternative:* emit `q:` elements directly. Rejected: a second encoder with its own id obligations.
- *Alternative:* translate in Rust. Rejected: the translation would be implemented once in Rust and specified once in Lean, and only a differential test would link them; in Lean, the theorems are about the code that runs.

### D2. Lean holds the whole front-end; Rust marshals

Lexers, parsers, printers, `translate`, `lift`, the projections and the reference evaluators are total Lean functions in `Metastrudel/Frontend/` (spec modules: structural recursion or `termination_by`; the parser recurses on the remaining token count). `Export.lean` exposes `metastrudel_frontend_compile(lang, src, home, name-table) → bytes`, `metastrudel_frontend_render(lang, compiled) → bytes` and `metastrudel_frontend_assemble(shape, answers) → rows` with byte buffers only. Names are resolved as M2 does (A3): a Lean pass collects the names a query uses, Rust looks up their `q:Name` atoms in the view, and Lean translates with the resulting name table, so the Lean side stays pure.

`metastrudel-frontends` (Rust) implements `Frontend` for `SparqlFrontend` and `CypherFrontend` plus `compile_request(src, home, view) -> Result<CompiledRequest, FrontendError>`, applies request modifiers, and serialises results. It depends only on `metastrudel-core`, `metastrudel-codec` and `metastrudel-lean-sys`, which keeps the crate dependency rule.

- *Alternative:* a Rust parser beside the Lean one. Rejected for now: two grammars to keep equal. Predesign §7.4 allows a pure-Rust parser later behind the same trait, tested differentially against Lean.

### D3. The subsets and the construct table

The grammars are the ones in the spec requirements SPARQL subset and Cypher subset. Each lexer recognises every keyword of the full language, so that an excluded construct is reported as `unsupported` with a stable construct name, not as `syntax`. The construct names (the closed list used in errors and in tests) are:

| Language | Construct names |
|---|---|
| SPARQL, `read-only` | `INSERT`, `DELETE`, `LOAD`, `CLEAR`, `CREATE`, `DROP`, `COPY`, `MOVE`, `ADD` |
| SPARQL, `unsupported` | `CONSTRUCT`, `DESCRIBE`, `FROM`, `FROM NAMED`, `GROUP BY`, `HAVING`, `select-expression`, `aggregate`, `BIND`, `VALUES`, `SERVICE`, `subquery`, `path-*`, `path-+`, `path-?`, `path-!`, `collection`, `blank-property-list`, `function`, `arithmetic`, `IN`, `order-expression`, `variable-class`, `optional-in-minus`, `quoted-triple` |
| Cypher, `read-only` | `CREATE`, `MERGE`, `SET`, `DELETE`, `REMOVE`, `FOREACH`, `LOAD CSV` |
| Cypher, `unsupported` | `WITH`, `UNWIND`, `CALL`, `USE`, `count`, `collect`, `sum`, `avg`, `min`, `max`, `function`, `variable-length`, `shortestPath`, `list`, `map-expression`, `CASE`, `arithmetic`, `string-predicate`, `regex`, `IN`, `parameter`, `XOR`, `exists-subquery`, `label-expression`, `return-expression` |

`firstError_min` is stated over the list of faults that the checker collects in one left-to-right pass: the reported error is the minimum by span start.

### D4. Mapping onto Elements ([[tg.md/adr/0066-foreign-graph-concepts-map-onto-elements]])

| Source construct | DSL translation (M2 canonical forms) |
|---|---|
| `s p o` | `p S O`: Match with `q:isa` p, subject S, object O |
| `(a)-[r:p]->(b)` | `q.match R _ _ p A B link` with `q:isa` p, plus `q.atom A _ _` and `q.atom B _ _` (Atoms that are members of the scope) |
| `s ?p o` | `q.match _ _ P S O link` with `q:type` P (P binds the declared type) |
| `?x a C`, `(x:C)` | typing atom `C X` (the Call `of S X C`) |
| Cypher node in no relationship | `q.atom X _ _`, plus its labels |
| `v.k` (Cypher) | implicit optional part `k V K, K =< K` (K is a Value, A6) |
| `{k: lit}` | `k V lit` |
| `GRAPH c { P }` | `c \|- P` |
| `GRAPH ?g { P }` | `Context G, G \|- P`, where `Context G` is judged in the request scope |
| IRI | a reference to the id from the literal id or the name table |
| literal | the Value per the literal table of ADR 0068, in M2 Value syntax |
| `x < y`, `x <= y`, `x > y`, `x >= y` | `X < Y`, `X =< Y`, `Y < X`, `Y =< X` |

A SPARQL blank node in a query is a variable that is never projected. `SELECT *` projects the in-scope variables in order of first occurrence, without blank-node variables.

### D5. Optional parts, bound flags and filters ([[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]])

The entry predicate is `ans(B1, V1, …, Bn, Vn)`: for each projected variable a Bool flag and a Term, with the filler `false` when the flag is `false`. For a well-designed `P OPTIONAL { Q FILTER f }` with shared variables S and new variables N:

```
left_i(S)            :- P.
opt_i(S, true,  N)   :- left_i(S), Q, T(f).
opt_i(S, false, F̄)  :- left_i(S), not ex_i(S).        % F̄: one filler per variable of N
ex_i(S)              :- Q, T(f).
```

and the enclosing clause uses `left_i(S), opt_i(S, B_i, N)`. A UNION branch that lacks a projected variable sets its flag to `false`. Every clause lists its positive goals first, then comparisons, then negations, so ordered safety (A8) holds by construction; that is the core of `sparql_translate_fragment`.

Filters use the Kleene translation. For a comparison `x < y`, `T = (Bx = true, By = true, X < Y)` and `F = (Bx = true, By = true, Y =< X)`; T(¬φ) = F(φ); T(φ ∧ ψ) = T(φ), T(ψ); F(φ ∧ ψ) = F(φ) ; F(ψ), where `;` becomes two clauses of an auxiliary predicate; dually for ∨. `BOUND(?v)` is `Bv = true` for T and `Bv = false` for F. A row is kept when T(φ) holds. Because the order builtins fail on incomparable Values (A6), T and F are both false there, which is exactly "unknown". `kleene_sound` states:

```lean
theorem kleene_sound (φ : Expr) (ρ : Row) :
    (holds (T φ) ρ ↔ eval3 φ ρ = .true) ∧ (holds (F φ) ρ ↔ eval3 φ ρ = .false)
```

`MINUS`, `NOT EXISTS` and negated Cypher path predicates become `not ex_j(S)`; `EXISTS` and positive path predicates become `ex_j(S)`. `ex_j`'s body drops optional parts. MINUS with S = ∅ is dropped. Cypher relationship uniqueness adds `R1 != R2` for each pair of relationship variables in one `MATCH`.

- *Motivated by* [[tg.md/adr/0010-negation-is-scoped-absence]] and [[tg.md/adr/0009-closed-primitives]].
- *Alternative:* one entry predicate per binding shape. Rejected in ADR 0069: exponential in the number of optional parts.

### D6. Set semantics and request modifiers ([[tg.md/adr/0067-front-end-answers-are-sets]])

`Modifiers := { order : List (Key × Dir), offset : Nat, limit : Option Nat }` and `ResultShape := { columns : List (Name × Var), lang : Lang }`. The front-end runs the entry predicate once in one view (A5), assembles rows (`assemble` in Lean, exported), deduplicates, and applies the modifiers. `resultOrder` compares the sort keys, then every column in order, using `none < ref < value` for SPARQL and `ref < value < none` for Cypher, ids as unsigned 128-bit integers, and Values by the kernel order (`Value.lt`). `DESC` reverses one key. `resultOrder_total` proves it is a strict total order on rows of one shape, so sorting and slicing are deterministic. Without `ORDER BY`, a `LIMIT` k may pass k as the run's answer limit.

`ASK` runs with answer limit 1 and returns whether any answer exists.

### D7. Reference semantics and the soundness laws

The reference evaluators are written in Lean in the style of the specifications they follow, over projections of a `View` and a `Scope`, and with bag results so that the law visibly includes the deduplication step:

- `rdfProj : View → Scope → Query → RdfDataset` and `pgProj : View → Scope → Query → PropertyGraph` (the query argument fixes which classes and labels are materialised as typing triples or labels).
- `Sparql.Ref.eval : RdfDataset → Sparql.Query → List Solution`: the W3C SPARQL 1.1 algebra (§18.2 translation to `BGP`, `Join`, `LeftJoin`, `Filter`, `Union`, `Minus`, `Graph`, `Project`, `Distinct`, `Reduced`, `OrderBy`, `Slice`), with the value table of ADR 0068 in place of the XPath operator table, and error treated as unknown.
- `Cypher.Ref.eval : PropertyGraph → Cypher.Query → List Row`: openCypher 9 for the accepted clauses (homomorphic node matching, relationship isomorphism per `MATCH`, `OPTIONAL MATCH` producing nulls, three-valued `WHERE`), with the same value table.

```lean
theorem sparql_translate_sound
    (q : Sparql.Query) (V : View) (S : Scope) (nt : NameTable)
    (hwf : WF V.graph) (hnt : nt.consistent V) (c : Compiled)
    (ht : Sparql.translate q nt = .ok c) :
    rows V S c = dedup (Sparql.Ref.evalUnmodified (rdfProj V S q) q)

theorem cypher_translate_sound … (hsv : singleValued V S) … :
    rows V S c = dedup (Cypher.Ref.evalUnmodified (pgProj V S q) q)
```

`rows V S c := assemble c.shape (eval g a S c.program)`, as a set, where `eval` is the M3 semantics extended by M4's least fixpoint for Calls (A5, A8) and `V = (g, a)`. Modifiers are proved separately, by applying the same `applyModifiers` with `resultOrder` to both sides. The proofs go by induction on the algebra, with one lemma per operator (BGP ↔ Match conjunction, LeftJoin ↔ D5 for well-designed patterns, Filter ↔ `kleene_sound`, Minus ↔ `not`, Graph ↔ `|-` with A5's innermost-scope rule). They may land as tracked `sorry`s (tasks 5.4 and 5.5); the differential tests of task 8 cover them meanwhile.

Deviations from W3C and openCypher, all following from ADRs 0066–0069 and each a test classification reason: numeric promotion and mixed-type equality; ordering across Primitives; bag multiplicities; `?p` never binding `rdf:type`; language tags and doubles; non-well-designed patterns; multi-valued properties in Cypher; Cypher ordering of mixed types.

### D8. Variables and identity

Source variable names become `q:hints`. `translate` commutes with consistent renaming up to α (`sparql_translate_rename`), and with the M2 α-normal form the root id is unchanged. Fresh variables (blank nodes, path joins, implicit properties) are named by their position, so `translate` is deterministic.

### D9. Printing back

`lift : Query.Program → Option Source.Query` recognises exactly the shapes D5 produces (entry with flags, `left_i` / `opt_i` / `ex_i`, Kleene auxiliaries) and rebuilds a normalised source AST: abbreviations expanded, paths expanded, prefixes replaced by full IRIs or `ms:` names. `sparql_lift_translate : translate q nt = .ok c → (lift c.program).bind (translate · nt) = .ok c` (and the Cypher twin) is a proof; `parse (print a) = .ok a` on normalised ASTs is a property test. `render` prints names from the `q:Name` atoms of A3. A program outside the image fails with `not-expressible` and the first construct `lift` cannot read (`recursion`, `pi`, `hypothetical`, `cut`, `non-flag-entry`).

### D10. Test corpora

- **W3C SPARQL 1.1** (`data-sparql11` and `data-r2`, query evaluation tests only), vendored with its licence into `testvectors/frontends/sparql/w3c/`. A test-only loader turns RDF data into Elements: each IRI resource is an Atom named by its IRI, each predicate a link type named by its IRI, each `rdf:type` set a synthetic type that is `sub_of` every class of the resource (ADR 0007), each named graph a Context. Tests whose data uses unsupported literals are `excluded`. Expected `pass` groups: `basic`, `triple-match`, `optional` and `optional-filter` (well-designed cases), `bound`, `distinct`, `graph` (when the dataset comes from the manifest, not from `FROM`), `negation` (`NOT EXISTS`, `MINUS`), `solution-seq` and `sort` without mixed numeric types, `boolean-effective-value` for supported operators, `exists`. Expected `deviation` or `excluded`: `aggregates`, `bind`, `bindings`, `construct`, `functions`, `grouping`, `project-expression`, `property-path` (recursive), `subquery`, `service`, `type-promotion`, `open-world`, `i18n`, `expr-equals` (promotion), `csv-tsv-res`, `json-res`, `syntax-update-*`, `update-*`, `entailment`.
- **openCypher TCK** features `clauses/match`, `clauses/match-where`, `clauses/optional-match`, `clauses/return`, `clauses/return-orderby`, `clauses/return-skip-limit`, `clauses/union`, `expressions/boolean`, `expressions/comparison`, `expressions/null`. The setup loader asserts an Atom per node (a synthetic type `sub_of` each label for multi-label nodes), a Link per relationship and an Attribute link per property; graphs with float, list or map properties are `excluded`. Scenarios whose expected rows repeat are `deviation` (set semantics), those with `WITH`, `UNWIND`, aggregation or variable length are `excluded`.

The classification is checked in as JSON (`{test, status, reason, adr?}`); the first full run fixes it and later changes need review. CI reports counts per status.

### D11. Verification mapping

| Theorem | Verifies |
|---|---|
| `compile_eq_encode` | Front-ends translate into the DSL |
| `firstError_min` | First fault is reported |
| `resolveIri_literalId` | IRIs denote Elements |
| `literal_total` | Literals map to Primitives |
| `wellDesigned_check_iff` | Optional patterns are well-designed |
| `kleene_sound` | Filters use three-valued logic, Comparisons follow closed primitives |
| `resultOrder_total` | Result order |
| `rdfProj_member`, `pgProj_member` | RDF projection, Property-graph projection |
| `sparql_translate_fragment`, `cypher_translate_fragment` | Translations are safe Datalog |
| `sparql_translate_rename`, `cypher_translate_rename` | Variable names do not change identity |
| `sparql_lift_translate`, `cypher_lift_translate` | Printing back |
| `sparql_translate_sound`, `cypher_translate_sound` | the two semantic preservation requirements, and the mapping, optional, absence, existence, GRAPH and set requirements |

Not proofs: the parsers (unit corpora, a print/parse property test and fuzzing, because a parser proof needs a second grammar formalism), the Rust marshalling and serialisation (unit, golden files), requests and time travel (integration, because they cross the store), and the conformance corpora (integration). Differential tests compare the Rust engines running translated queries with `Sparql.Ref.eval` / `Cypher.Ref.eval` in `metastrudel-ref` on generated views.

## Constraints

- **lean-elpi literal set** (`[[constraints#Constraints#lean-elpi literal set]]`): binds D4's literal table; Dec is never a float. Strength: must.
- **lean-elpi trust boundary** (`[[constraints#Constraints#lean-elpi trust boundary]]`): binds D1 and D7; the soundness theorems are about `eval` and the codec, not about lean-elpi's solver. Strength: must.
- **Crate dependency rule** (`docs/predesign.md` §4): binds D2; `metastrudel-frontends` does not depend on the query or reasoning crates.
- **W3C Software and Document License, Apache 2.0** (test-suite licences): bind D10; the vendored suites keep their licence files.

## Risks / Trade-offs

- **[Soundness proofs are large]** → They may land as tracked `sorry`s, with the differential tests and conformance corpora as the backstop, and the `sorry` baseline may not grow afterwards.
- **[Interfaces are assumed from concurrent changes]** → Task 0.2 gates implementation on them; the table above is the checklist.
- **[Users expect W3C or openCypher behaviour]** → Each deviation is recorded with its ADR in the corpus manifests, and the DSL text of every query is shown on request (`--explain`).
- **[Implicit optional parts for Cypher properties make large programs]** → Linear in the number of property accesses (D5), with one `left_i` per optional level.
- **[Lean parser speed]** → Parsing is per query and small; a pure-Rust parser can be added behind the same trait if a benchmark shows the need.

## Migration Plan

Additive: a new crate, new Lean modules and new test data. Nothing stored changes. Rollback means reverting the change; stored queries compiled from SPARQL or Cypher remain ordinary stored queries and stay runnable from the DSL.

## Open Questions

Defaults chosen here, to confirm at task 0.1:

- `?x a ?C` (a variable class) is rejected, and `?p` never binds `rdf:type`. Supporting them needs `of` to enumerate types (A7 in another mode).
- A SPARQL predicate and a Cypher relationship type match subtypes of the link type (`q:isa`, as the DSL link atom does), while a variable predicate binds the declared type.
- A Cypher relationship needs both ends to be Atoms that are members of the scope; a Link to an outside Atom is visible to SPARQL but not to Cypher.
- `GRAPH ?g` ranges over Contexts that are members of the request scope (all visible Contexts under All).
- Cypher `1.5` is an exact Dec, not a float.
- Query parameters (`$p`) are rejected, because a parameter would change the stored query's id or need a new `q:` form.
- `FROM` and `FROM NAMED` are rejected; the request's scope is the dataset.
- Cypher `WITH` is out of scope, although a projection-only `WITH` would fit D5.
