# Metastrudel code review: M2 query codec, steps 1–4

**Resolution.** None yet. This review is a handoff for the next session: nothing in the repository was changed, and no finding has been applied. When the findings are applied, add §10 (resolution map) as in `docs/review/SPEC_REVIEW.md`.

Reviewed on 2026-12-03 against commit `0fda267` ("M2 step 4: normalize, surface parse/print, present, retract and the full codec ABI") on `main`, with a clean working tree. The specification reviews are in `docs/review/SPEC_REVIEW.md` (round 3) and its `-r1`, `-r2` predecessors. This is the first review of implementation code, so its findings use a new series, `QCI-` (query codec implementation), which does not overlap round 3's `QC-01` to `QC-13`.

**Scope.** The implementation of the OpenSpec change `add-query-codec` as far as its tasks are done (steps 1–4):
- `lean/Metastrudel/{Query,Codec,Normalize,Present,Surface,Export}.lean`;
- `lean/ffi/metastrudel.c` and `crates/metastrudel-lean-sys`;
- each of these against the change's `design.md`, `tasks.md` and `specs/query-codec/spec.md`.

`Wire.lean` was only skimmed (theorem names). The Lean test modules were read only where a finding cites them. The other Rust crates (`metastrudel-core::query`, `metastrudel-codec`, `metastrudel-dsl-elpi`) are out of scope.

**Method.** One reviewer read the files in scope, then tested each suspected defect by evaluating a probe file with `lake env lean` against the built library. Appendix A holds the probes, so every result marked RAN can be reproduced.

**Citations.** `codec/` stands for `openspec/changes/add-query-codec/`. `D`, `T` and `S` mean its `design.md`, `tasks.md` and `specs/query-codec/spec.md`, so `codec/D D3` is decision D3 and `codec/S "Surface round trip"` is that requirement. Lean files are cited as `File.lean:line` under `lean/Metastrudel/`. `ADR nnnn` = `tg.md/adr/nnnn-*.md`.

**Labels.** RAN is a result of evaluating code at `0fda267`; the probe is in Appendix A. FACT is what the code or text says, cited. INFERENCE is what follows from it. OPINION is taste. In the findings table, *Evidence* is RAN or FACT as marked, and *Problem* is INFERENCE unless marked otherwise.

---

## 1. Executive summary

**Maturity.** The codec is well structured and honest about what is proved: every law is stated as a Lean theorem, the open ones are `sorry` and counted against a baseline, and the hash is a parameter, which is what made the laws testable. That structure exposes the problems. Two stated theorems are false as written, one of them because of a real normaliser bug, and the canonical form admits programs that have no defined meaning or no faithful text.

**Top 5 risks.**
1. Two false theorems. `decode_encode` fails under its own `CollisionFree` hypothesis (QCI-01). `encode_alpha` fails because a `pi`-bound clause head becomes a library predicate (QCI-02).
2. The canonical form is too wide. `Normal` does not enforce variable scope (QCI-04), and `.app f []` is a second representation of a constant (QCI-05). Stored-query validity is "the kernel plus decode", so M3 and M4 will receive such programs.
3. `print` can emit text that reparses to a different program, without an error (QCI-05).
4. The limits that protect the unverified parser and the process do not hold: the bracket prescan can be bypassed (QCI-06), and `guarded` cannot catch the failures that can happen (QCI-19, QCI-20).
5. Decode, encode and `clausesOf` are quadratic in the number of Elements, and `clausesOf` decodes the whole library for each predicate (QCI-08, QCI-09).

**Top 5 strengths.** The hash is a parameter of every definition. Open proofs are counted and gated (`sorry` baseline 14). Partial conformance is declared in the annotations. The C shim's lifecycle is a small, documented state machine. Only two lean-elpi modules may be imported, and a check enforces it.

---

## 2. Inventory and traceability map

### 2.1 Files in scope

| Path | Lines | Status at `0fda267` | Purpose |
|---|---|---|---|
| `lean/Metastrudel/Query.lean` | 631 | T 3.1 open | Canonical AST, `Normal`, `Encodable`, `LocalsOk`, node ids |
| `lean/Metastrudel/Codec.lean` | 805 | T 3.2 done; T 3.3, 3.6, 3.7 open | `encode`, `decode`, `decodeLocals`, `decodeClause`, `clausesOf`, `retractProgram`, the round-trip laws |
| `lean/Metastrudel/Normalize.lean` | 761 | T 3.4 open | `normalize` from `Elpi.Host.Ast`, `AlphaEq`, `encode_alpha` |
| `lean/Metastrudel/Present.lean` | 423 | T 3.5 open | `present`, `presentError`, `normalize_present` |
| `lean/Metastrudel/Surface.lean` | 117 | T 4.1 done | `parse`, `print`, the bracket prescan |
| `lean/Metastrudel/Wire.lean` | 1,313 | T 4.2 done; skimmed only | Wire format `MSQW` and its laws |
| `lean/Metastrudel/Export.lean` | 247 | T 4.3 done | `@[export metastrudel_*_impl]` functions, `guarded` |
| `lean/ffi/metastrudel.c` | 159 | T 4.3 done | Plain C signatures, lifecycle, buffer copy |
| `crates/metastrudel-lean-sys` | — | T 1.2 done; T 7.1 open | Build script, raw bindings, lifecycle test |

Still open in `tasks.md` and so not reviewable: 0.2, 0.3, 5.1, 7.1, 8.1, 8.2, 9.1–9.5, 10.x, 11.1.

### 2.2 Dependency map

```
Elpi.Host ──► Surface ──► Normalize ──► Query ◄── Present
                 │            │           ▲          │
                 │            └──────► Codec ◄───────┘
                 ▼                        ▲
              Export ◄── Wire             │ (Identity: contentId, keyLinkId)
                 ▼
         ffi/metastrudel.c ──► metastrudel-lean-sys
```

### 2.3 Requirement → code → law

Only the requirements a finding touches are listed. "Open" means the theorem is `sorry` at `0fda267`.

| Requirement (codec/S) | Code | Law | Gaps |
|---|---|---|---|
| "Decode inverts encode" | `Codec.lean:472` | `decode_encode`, `decodeLocals_encode`, open | false as stated (QCI-01) |
| "Query content ids", "Root ids are injective" | `Codec.lean:191` | `encode_keyHash`, `rootId_injective`, open | hypothesis too weak (QCI-01); entries written three times (QCI-10) |
| "Alpha-normal form" | `Normalize.lean:559`, `Query.lean:305` | `encode_alpha`, open | false as stated (QCI-02); positions (QCI-03); no scope (QCI-04) |
| "Unsupported constructs are rejected" | `Normalize.lean:559` (`confidence: partial`), `Surface.lean:64` | — | bound-name heads (QCI-02); builtins under `\|-` (QCI-07) |
| "Surface round trip", "Canonical printing" | `Present.lean:316` | `normalize_present`, open | text that does not reparse to itself (QCI-05) |
| "Encodable programs" | `Query.lean` `Term.ok`, `isEncodable` | `isEncodable_iff` | `.app f []` accepted (QCI-05); ad-hoc counts unchecked (QCI-14) |
| "Parsing through Elpi.Host only" | `Surface.lean:64` | — | prescan bypass (QCI-06) |
| "Encoded programs commit", "Stored-query homes" | — | `encode_commits`, open | narrower than the spec (QCI-13) |
| "Clauses of a predicate", "Decoding one clause" | `Codec.lean:486`, `:496` | `decodeClause_encode`, open | whole-library decode (QCI-09) |
| "Ad-hoc goals" | `Surface.lean:64`, `Normalize.lean` | — | inferred from clause count (QCI-14) |
| "Codec error codes" | `Codec.lean:54` (`confidence: partial`) | — | numbering (QCI-16); code reuse (QCI-17) |
| "Codec exported over the C ABI", "ABI request limits" | `Export.lean:144` | `Wire.lean:1250` | uncatchable failures (QCI-19); memory (QCI-20) |
| "Lean runtime lifecycle" | `metastrudel.c:57` | lifecycle test | init retry (QCI-21); threads (QCI-22) |

### 2.4 What could not be read or run

- `tg` was not on `PATH`, and the `tg` MCP server failed to start for the same reason. So `tg search`, `tg ontology`, `tg check`, `tg ontology check` and `tg trace --gaps` were not run.
- `openspec` was not on `PATH`, so `openspec validate add-query-codec --strict` was not run.
- `cargo test` was not run.
- Tool results that were obtained: `lake build` passes (148 jobs), and `scripts/sorry-count.sh` gives 14, equal to `lean/.sorry-baseline`.
- A native stack overflow was not demonstrated. Two probes meant to show one (300,000 payloads through `echo`, a 300,000-element `::` chain) ran past the time limit in the interpreter and were stopped.

---

## 3. What works well

These are worth protecting, so the fixes do not break them.

1. **The hash is a parameter.** FACT: `encode`, `decode`, `rootId`, `localId` and `CollisionFree` all take `H : Bytes → Bytes`. This is why QCI-01 could be shown by evaluation, with a hash that collides on two chosen inputs.
2. **Open proofs are counted.** FACT: the ten open laws are `sorry`, `scripts/sorry-count.sh` reports 14, and `lean/.sorry-baseline` holds 14. A new `sorry` fails the check.
3. **Partial conformance is declared.** FACT: `Normalize.lean:567` and `Codec.lean:54` carry `{confidence: partial}`, and the `Normalize` module comment admits the builtin gap behind QCI-07.
4. **Every check has a Bool form.** FACT: `isNormal`, `isEncodable`, `isLocalsOk` and `presentError` are computable, so every probe in Appendix A is a one-line `#eval`.
5. **A small, documented lifecycle.** FACT: `metastrudel.c` lines 9–12 state Uninitialised → Ready → Finalised with the result of each call in each state, and `crates/metastrudel-lean-sys/tests/lifecycle.rs` tests it. No `lean_object*` crosses the public functions.
6. **The parser boundary is enforced.** FACT: `lean/ImportCheck.lean` allows only `Elpi.Host` and `Elpi.Host.Ast`, as codec/S "Parsing through Elpi.Host only" requires.
7. **Specification first, fast path second.** FACT: `natBE_eq_fast` links a fast implementation to the specification function by `@[csimp]`. QCI-08 should be fixed the same way.

---

## 4. Findings

Severity is judged by impact on correctness:
- **Critical**: a stated theorem is false, shown by a counterexample that was run.
- **High**: likely wrong behaviour, a guarantee of the spec or design that does not hold, or an obligation that cannot be proved.
- **Medium**: a design weakness that will cost a later milestone or a proof.
- **Low**: wording, or a hazard with no present effect.

Lens: T = testability, P = provability, R = reliability, A = architecture, C = conformance to the spec or design. Effort: S < 1 day, M = days, L = a week or more.

### 4.1 Canonical form and codec laws (`Query.lean`, `Codec.lean`)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QCI-01 | Critical | P | `Codec.lean:646` `CollisionFree`; `decode_encode` (`:716`), `decodeLocals_encode`, `decodeClause_encode`, `encode_keyHash`, `encode_commits`; codec/D D3; codec/S "Decode inverts encode" | `CollisionFree` is `Nodup` on the ids of `encode`'s output, taken after `eraseDups`. Two different nodes of one type whose ids collide become the same atom Element and are merged, so `CollisionFree` still holds. The merged atom carries the key Links of both nodes, and `readNode` rejects it. For the laws stated with `blake3` the hypothesis cannot be refuted, but it is too weak to prove them. | RAN (A.1): with a hash that collides on the two `q:Var` atoms of `ownersQ`, the program is `Good`, `CollisionFree` is true, and `decode` fails with `malformed-node: id is not the key hash`. | State collision-freedom before deduplication: the id function is injective on the `(type, entries)` of the nodes of the encoding and on the `(subject, entry)` of its key Links. Update codec/D D3, codec/S "Decode inverts encode" and `tg.md/decisions.md`. | M |
| QCI-04 | High | P/A | `Query.lean:308` `sites`, `Normal`; codec/S "Alpha-normal form", "Stored-query validity" | `sites` treats a use of a binder's index after the binder has closed as an ordinary later use. An ill-scoped program is `Good`, encodes and decodes. Only `presentError` notices. Stored-query validity is "the kernel plus decode", so M3 and M4 receive programs whose meaning nobody defines. | RAN (A.3): `illScoped` passes `isNormal`, `isEncodable`, `isLocalsOk` and round-trips through `decode`; `presentError` gives "a binder index used outside its binder". | Make scope part of `Normal`: carry the stack of open binders through the event walk and reject a use of a closed binder's index with `non-canonical`. Or use de Bruijn indices for bound variables. Then drop the matching case from `presentError`. | M |
| QCI-10 | Medium | A/P | `Query.lean` `goalId`, `clauseNodeId`; `Codec.lean` `goalEls`, `clauseEls` and the decoders; `slotObj`/`termObj`, `slotEls`/`termEls` | The key entries of each node shape are written three times: for the id, for the Elements, and in the decoder. `Slot` repeats the leaf cases of `Term` in the same way. Each open round-trip proof must show that the three agree. | FACT: the three definitions per shape, at the locations cited. | One function from a node to its `(type, entries)`, with ids and Elements both derived from it. "The ids `encode` writes are the ids the AST names" then holds by definition, and the round-trip proofs reduce to one lemma per shape. Do this before attempting the proofs. | M |
| QCI-11 | Low | P | `Codec.lean` decode walk; codec/S "Decode rejects malformed graphs" | The walk carries fuel `\|g\| + 1` and the depth budget `maxDepth + 1`, and both decrease together. The depth budget alone gives termination. The fuel adds a "fuel suffices" obligation to `decode_encode`. | FACT: both counters in the walk; T 3.2 "key-Link walk with fuel `\|g\| + 1`". | Remove the fuel, and with it the out-of-fuel case of the requirement. | S |
| QCI-12 | Medium | A | `q:Builtin` in `Vocab.lean`; `builtinArity` | Predicates (`fail`, `=`), constants (`q.here`, `[]`) and function symbols (`+`, `::`) share one type, and `builtinArity` covers 10 of the 21. A constant can be called and a predicate applied. A function-symbol local can be called and a predicate local applied, in the same way. | RAN (A.7): `p X :- q.here X.` and `p X :- X = (fail 1).` both normalise. | Give builtins a kind (predicate, constant, function symbol) and an arity for all 21, and check both in `Encodable`. See question 3 in §7. | M |
| QCI-13 | Medium | C/P | `Codec.lean:77` `liveLibrary`; `encode_commits` (`:747`); codec/S "Stored-query homes", "Encoded programs commit"; codec/D D3 | `encode_commits` assumes `liveLibrary`, whose declared type is `q:Library`. The spec and design say a stored query may live in any live context. | FACT: the hypothesis of `encode_commits` and the definition of `liveLibrary`. | Weaken the hypothesis to "h is a live context", or narrow the spec. See question 4 in §7. | S |
| QCI-14 | Medium | A/C | `Normalize.lean` (`adHocOk := a.clauses.size == 1`); `Query.lean:561` `isEncodable`; codec/S "Ad-hoc goals" | Ad-hoc is inferred from the data. Any one-clause program whose head is `q.answer` is accepted as ad-hoc, though `Surface.parse` knows whether the text was a `?-` goal. The ad-hoc branch of `isEncodable` also skips the `u32Ok` bounds on the clause's argument and body counts. | RAN (A.7): `q.answer Y X :- owner X Y.` normalises. FACT: the ad-hoc branch at `Query.lean:561`. | Pass the intent from `Surface.parse` to `normalize`. Apply `u32Ok` in both branches. | S |
| QCI-15 | Low | P | `Codec.lean` `clauseIds`, `keyChildren`, `readNode` (`:223–257`) | `clauseIds` and `keyChildren` filter on `live`; `readNode` does not. Callers are expected to pass live Elements only. That precondition is not stated and not in a type. | FACT: the three functions. | State the precondition on `decode`, or filter once at entry. | S |

### 4.2 Normaliser (`Normalize.lean`)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QCI-02 | Critical | C/P | `Normalize.lean:372` `headPred`, called from `normHyps` (`:412`); `encode_alpha` (`:756`); codec/S "Unsupported constructs are rejected", "Alpha-normal form" | `headPred` never looks at `env.binders`. A hypothetical clause whose head is a `pi`-bound name becomes a library predicate named after the bound variable. Renaming the binder changes the root, and `AlphaEq` relates the two programs (the heads correspond through `boundAs`), so `encode_alpha` is false. It also breaks the rule that variable-headed forms are `unsupported-construct`. | RAN (A.2): `p X :- pi q\ (q X :- r X) => s X.` creates the local `q/1`; with the binder renamed to `t` it creates `t/1` and a different root. `p X :- pi q\ q X.` is rejected, because `normCall` does check. | In `normHyps` or `headPred`, reject a head whose name is in `env.binders` with `unsupported-construct`. Add a `#guard` in `NormalizeTests.lean`. | S |
| QCI-03 | Medium | P | `Normalize.lean` `AlphaClause` (requires `c.pos = d.pos`); `encode_alpha` | The law does not cover a renaming that changes a name's length, because that shifts the column of every later clause. So it says nothing about most real renamings. | FACT: the `pos` conjunct of `AlphaClause`. | State the law for success only: `normalize a₁ = .ok (q, ls, _) → ∃ hs, normalize a₂ = .ok (q, ls, hs)`. Or compare errors without positions. | S |
| QCI-07 | Medium | C | `Normalize.lean:297` `goalOfTerm`; `Surface.lean` `hostRejects`; codec/S "Unsupported constructs are rejected" | The goal under `M \|- G` arrives as a term and is classified by `goalOfTerm`, a second goal grammar that cannot tell builtins apart. An unshipped builtin there becomes a library predicate. `hostRejects` answers a related question by running the parser on a concatenated string. | RAN (A.6): `p X :- print X.` gives `unsupported-builtin`; `p X :- M \|- (print X).` creates `print/1`. | Get the classification from lean-elpi: a `Goal` form for `\|-`, or an exposed `isBuiltin`. Add it to the requests of T 0.2. | M (needs lean-elpi) |
| QCI-17 | Low | C | `normalize`, empty source program; codec/S "Codec error codes" | `normalize` returns `not-a-program` for an empty source. The spec defines that code as "the root is not a `q:Program` of h". | FACT: both texts. | Use another existing code, or widen the definition in the spec. | S |
| QCI-18 | Low | C | `Query.lean:494`, doc comment of `Term.ok` | The comment says "no Value inside a compound". The code allows it, and the spec needs it (`N != ""`). | FACT: the comment and the definition. | Correct the comment. | S |

### 4.3 Surface text (`Present.lean`, `Surface.lean`)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QCI-05 | High | C/T | `Present.lean:393` `presentError`; `Query.lean:494` `Term.ok`; `PresentTests.lean`; codec/S "Surface round trip" ("printing any other program SHALL fail") | For `Good`, `Presentable` programs outside the image of `normalize`, which decode or a Rust-built program can supply, `print` emits text that does not reparse to the same program. (a) `.app f []` prints as `(f)` and reparses as `.const f`: a different program, and no error. (b) A local predicate named `Foo` or `a b` prints text that fails to reparse. `presentError` is `none` in all three. The property test draws programs from surface text, so it covers only the image of `normalize`. `normalize_present` itself may still hold, because the failures are in the unverified AST-to-text step. | RAN (A.4): the three cases, with the printed text and the reparse result. Also RAN and fine: `.hyp [] b`, `.or [] r`, and a Str with a quote, a backslash and a newline. | Reject `.app f []` in `Term.ok`, and so in decode: it is a second representation of `.const f`. In `presentError`, require every local's name to be `constLike`. Add a generator over the canonical AST to the round-trip property test. | M |
| QCI-06 | High | R | `Surface.lean:29` `bracketScan`; codec/D D4 (the prescan keeps the Host parser within the worker's stack); T 4.1 | `bracketScan` skips string literals and `%` comments but not `/* … */`, which the Host lexer does skip (`.lake/packages/lean-elpi/Elpi/Core/Parser.lean`, near line 141). Closing brackets inside a block comment lower the counted depth. Nesting without brackets (`::`, `x\`, `not`, `;`) is never counted. So the unverified parser can be made to recurse to any depth the request size allows. | RAN (A.5): a text of real depth 5,000 passes the prescan, and the Host parser runs on it. 5,000 of each bracket-free form reaches the parser and is rejected only afterwards (`too-large` from `finish`). Not demonstrated: a native stack overflow. | Skip block comments in `bracketScan`. Bound the token count or the operator nesting as well, or ask lean-elpi for a depth-limited parse (T 0.2). | S, then M |

### 4.4 Performance and API shape (`Codec.lean`)

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QCI-08 | High | R/A | `Codec.lean:223–257` `findEl`, `readNode`, `readSubs`; `keyReach` in `retractProgram`; codec/S "ABI request limits" | `findEl` and the key-Link filters scan the whole Element list for every node, so decode, encode and `clausesOf` are quadratic. The 64 MiB request limit allows inputs several orders of magnitude larger than the measured ones. `keyReach` recomputes the children of every seen node each round and is worse than quadratic on deep programs (FACT, not measured). | RAN (A.8), in the interpreter, for 50 / 100 / 200 clauses (1,757 / 3,507 / 7,007 Elements): encode 2.0 / 4.7 / 13.1 s; decode 11.9 / 44.8 / 183.3 s. Native code will be faster by a constant factor, with the same growth. | Keep the list functions as the specification. Add an indexed implementation (id → Element, subject → Links) linked by `@[csimp]`, as `natBE_eq_fast` does. | M |
| QCI-09 | Medium | A | `Codec.lean:496` `clausesOf`; codec/S "Clauses of a predicate" | `clausesOf` decodes every live `q:Clause` of the library and then filters by predicate, so an engine that asks per predicate pays for the whole library each time. One malformed clause anywhere makes it fail for every predicate. The second point is in the spec ("or the first decode error"). | RAN (A.8): `clausesOf` for one predicate takes 2.1 / 6.1 / 20.6 s on the same inputs. | Consider one `rulesOf` call that returns the clauses grouped by predicate. See question 5 in §7 for the failure rule. | M |

### 4.5 ABI and shim (`Export.lean`, `metastrudel.c`)

Every row here is from reading. None was run.

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| QCI-16 | Low | T | `Codec.lean` `CodecErrorCode.num := ctorIdx + 1`; codec/S "Codec error codes" | The wire numbers follow declaration order, and the guard compares against a hand-written list in the same order. Reordering the constructors and the list together changes the numbers and passes. | FACT: the definition and the guard. | Guard on `(num, name)` pairs, which pins the 16 numbers of the spec. | S |
| QCI-19 | High | R | `Export.lean:145` `guarded`; `decodeRequest.go`; codec/S "Codec exported over the C ABI" | `guarded` wraps a pure total function in `try … catch`. The failures that can happen are stack overflow and out of memory, and both abort the process. `decodeRequest.go` is not tail-recursive and uses one frame per payload, and a request may hold millions of 10-byte payloads. | FACT: `guarded` and `go`. INFERENCE: the abort; not demonstrated (§2.4). | Make `decodeRequest` tail-recursive or bound the payload count. Make this the first target of the fuzz task T 9.5. | S |
| QCI-20 | Medium | R | `Export.lean:145` `guarded`; `Wire.lean` decoders; `metastrudel.c:25` `MAX_REQUEST` | The request is converted to `List UInt8`, and the wire decoders work on that list. A 64 MiB request becomes a linked list of 64 million cells, more than 1.5 GB by estimate. | FACT: the conversion. INFERENCE: the size (64 M cells of at least 24 bytes). | Decode from the `ByteArray` with an index, or lower the limit. | M |
| QCI-21 | Medium | R/C | `metastrudel.c:58–80` `metastrudel_init`; codec/D D9 | When the module initialiser fails, the state stays Uninitialised, so a retry calls `lean_initialize` a second time. The function also calls `lean_initialize`, where D9 names `lean_initialize_runtime_module`. | FACT: lines 62–74, and D9. | Add a terminal failed state, or record that the runtime is initialised separately from Ready. Align the call with D9, or D9 with the call. | S |
| QCI-22 | Low | R | `metastrudel.c:45–50` `ensure_thread` | It calls `lean_initialize_thread`, and nothing calls `lean_finalize_thread`. This is harmless with the fixed pool of T 7.1 and a leak for short-lived caller threads. | FACT: the function; no call to `lean_finalize_thread` in the file. | Document that only pool threads may call, or finalise the thread with a destructor. | S |

### Lenses with no findings

- **Lifecycle state machine (R).** No finding beyond QCI-21 and QCI-22: the transitions are under one mutex, and calls outside Ready return status 3.
- **Buffer ownership across the ABI (R).** No finding: the response is copied into a `malloc` buffer, freed by `metastrudel_buf_free`, and `free(NULL)` is safe.
- **Wire format (P).** Not reviewed, so no claim either way.

---

## 5. Proposed new or changed ADRs and decisions

ADR numbers are from the titles in `tg.md/adr/`. The ADR texts were not re-read for this review, so "amends" is the reviewer's best match.

| # | Title | One-line decision | Why |
|---|---|---|---|
| A1 | Collision-freedom is stated before deduplication | The codec laws assume the id function is injective on the nodes and key Links of the encoding, not `Nodup` on the deduplicated output | QCI-01; amends codec/D D3 and `tg.md/decisions.md` |
| A2 | Variable scope is part of the canonical form | `Normal` rejects a use of a binder's index outside its binder, so decode rejects it too | QCI-04; amends ADR 0043 and codec/S "Alpha-normal form" |
| A3 | One representation per term | `.app f []` is not canonical; a constant is always `.const f` | QCI-05; amends ADR 0040 or 0043 |
| A4 | Builtins have a kind and an arity | Each shipped builtin is a predicate, a constant or a function symbol, and `Encodable` checks its use | QCI-12; touches the vocabulary table (`q-vocab-table`), so it needs the append-only rule checked |
| A5 | Parser input is bounded by more than brackets | The prescan matches the Host lexer on comments, and a second bound covers bracket-free nesting | QCI-06; amends codec/D D4 |

---

## 6. Test and verification strategy

Priority: P0 means before any of the open round-trip proofs is attempted, P1 before the change archives, P2 before 1.0.

| Property | Tool | Priority | Finding |
|---|---|---|---|
| A `pi`-bound head is `unsupported-construct`; renaming a binder keeps the root | `#guard` in `NormalizeTests.lean` | P0 | QCI-02 |
| `decode_encode` under the restated hypothesis, with a colliding `H` as a negative test | `#guard` with `H'` of A.1, then Lean proof | P0 | QCI-01 |
| An ill-scoped program is not `Normal` and does not decode | `#guard` on `illScoped` of A.3 | P0 | QCI-04 |
| `print` then `parse` is the identity, or `print` fails, for programs generated from the canonical AST and not from text | property test in `PresentTests.lean` with an AST generator | P0 | QCI-05 |
| The prescan rejects every text whose real depth exceeds `maxDepth`, with block comments and bracket-free nesting in the generator | `#guard` cases, then a property test against the Host lexer | P1 | QCI-06 |
| An unshipped builtin is rejected in every goal position, including under `\|-` | `#guard` in `NormalizeTests.lean` | P1 | QCI-07 |
| Decode time grows linearly (or n log n) with the Element count | a timing test on 50 / 100 / 200 / 400 clauses in native code | P1 | QCI-08, QCI-09 |
| The ABI never aborts on arbitrary bytes, including millions of small payloads and deep nesting | cargo-fuzz through `metastrudel_echo` and `metastrudel_decode` (T 9.5) | P1 | QCI-06, QCI-19, QCI-20 |
| The 16 error numbers of the spec are pinned by number and name | `#guard` on `(num, name)` pairs | P1 | QCI-16 |
| A failed `metastrudel_init` can be retried or is terminal, and the test says which | test in `lifecycle.rs` with a failing initialiser | P2 | QCI-21 |

---

## 7. Open questions for the authors

1. **Collisions.** Should the laws assume injectivity on the nodes of one encoding (enough for `decode_encode`), or on the encoding together with the graph it is committed into (needed for `encode_commits`)? (QCI-01)
2. **Bound variables.** Scope check on the current numbering, or de Bruijn indices? The second removes the scope case and the alpha-renaming of binders, and changes the stored form and the golden ids. (QCI-04)
3. **Builtin kinds.** Is calling a constant (`q.here X`) or applying a predicate (`fail 1`) meant to be legal and given a meaning by M3, or should the codec reject it? (QCI-12)
4. **Homes.** Is a stored query's home any live context, as the spec says, or a `q:Library`, as `encode_commits` assumes? (QCI-13)
5. **One bad clause.** Should a malformed `q:Clause` make `clausesOf` fail for every predicate of the library, as the spec now says, or only for its own predicate? (QCI-09)
6. **Request limit.** Is 64 MiB a real requirement? A lower limit removes most of QCI-08 and QCI-20. (QCI-08, QCI-20)
7. **lean-elpi.** Can the two requests of T 0.2 be extended with a depth-limited parse and a goal form (or `isBuiltin`) for `|-`? (QCI-06, QCI-07)

---

## 8. Roadmap

### Do now (before any open proof is attempted)

1. QCI-02: reject bound-name heads, with a test. It is small and a real bug.
2. QCI-05: reject `.app f []` and non-`constLike` local names; add the AST-level generator to the round-trip property test.
3. QCI-01, QCI-03: restate `CollisionFree` and `encode_alpha`; update codec/D D3, the spec and `tg.md/decisions.md`.
4. QCI-04: add scope to `Normal`.

### Next (before the change archives)

5. QCI-06, QCI-07: fix the prescan for block comments; raise the depth and classification needs with lean-elpi.
6. QCI-10, then QCI-08 and QCI-09: the node-shape refactor and the indexed implementation, before the six open round-trip proofs.
7. QCI-19, QCI-20, QCI-21: the ABI hazards, together with the fuzz task T 9.5 and the pool task T 7.1.
8. QCI-13, QCI-14: align `encode_commits` and the ad-hoc rule with the spec.

### Later

9. QCI-11, QCI-12, QCI-15, QCI-16, QCI-17, QCI-18, QCI-22.

After any change, the project checklist applies: update `tg.md/`, then run `tg check` and `tg ontology check`. Both need `tg` on `PATH`, which it was not in this session.

---

## 9. Self-check

- **Every finding has a citation.** Each row names a file and a line or a definition, and the spec or design text it is judged against.
- **Each Critical is a stated theorem shown false by a counterexample that was run**: QCI-01 (A.1) and QCI-02 (A.2).
- **Each High is a guarantee that does not hold or likely wrong behaviour.** QCI-04, QCI-05, QCI-06 and QCI-08 were run. QCI-19 was not: it rests on reading `guarded` and `decodeRequest.go`, and the abort is an inference.
- **What was not run is marked.** All of §4.5, QCI-03, QCI-10, QCI-11, QCI-13, QCI-15, QCI-17, QCI-18, and the `keyReach` remark in QCI-08 are from reading only.
- **Times are interpreter times.** The growth in QCI-08 is the finding; the absolute numbers are not.
- **What works was listed**: §3, so it is not lost in the fixes.
- **Not checked**: `tg check`, `tg ontology check`, `tg trace --gaps`, `openspec validate` and `cargo test` (§2.4). ADR texts were not re-read (§5).

---

## Appendix A. Probes

Put a probe file outside the repository and run it from `lean/` with `lake env lean <file>`. Do not name a helper `show`: it is a keyword. Every probe starts with:

```lean
import Metastrudel
open Metastrudel Metastrudel.Query Metastrudel.Query.Examples

def ls2 : List Local := [ownersL, ownerL]
def sh (t : String) : String :=
  match parseNormalize blake3 [] lib t with
  | .ok (q, ls, _) => s!"ok root={(rootId blake3 lib q).raw % 1000000} locals={repr ls}"
  | .error e => "error " ++ e.code.name ++ ": " ++ e.detail
```

### A.1 QCI-01

```lean
def b0 := elIdentityBytes lib Q.Var (canonEntries [⟨Q.index, .val (.int 0), []⟩])
def b1 := elIdentityBytes lib Q.Var (canonEntries [⟨Q.index, .val (.int 1), []⟩])
def H' : Bytes → Bytes := fun b => if b == b1 then blake3 b0 else blake3 b
#eval (ownersQ.isNormal, isEncodable H' lib ls2 ownersQ, isLocalsOk H' lib ls2 ownersQ) -- (true, true, true)
#eval decide (CollisionFree H' lib ownersQ ls2)                                        -- true
#eval (decode H' lib (rootId H' lib ownersQ) ((encode H' lib ownersQ ls2).map toElement)).isOk -- false
-- error: malformed-node "id is not the key hash"
```

### A.2 QCI-02

```lean
#eval sh "p X :- pi q\\ (q X :- r X) => s X."  -- ok, locals p/1, q/1, r/1, s/1
#eval sh "p X :- pi t\\ (t X :- r X) => s X."  -- ok, locals p/1, t/1, r/1, s/1, a different root
#eval sh "p X :- pi q\\ q X."                  -- error unsupported-construct
```

### A.3 QCI-04

```lean
def illScoped : Program :=
  ⟨[.mk owners [.var 0] [.pi 1 [.call owner [.var 1, .var 0]], .call owner [.var 1, .var 0]]]⟩
#eval (illScoped.isNormal, isEncodable blake3 lib ls2 illScoped, isLocalsOk blake3 lib ls2 illScoped) -- all true
#eval (decode blake3 lib (rootId blake3 lib illScoped) ((encode blake3 lib illScoped ls2).map toElement)).isOk -- true
#eval (presentError blake3 [] lib ls2 illScoped).map (·.detail) -- some "a binder index used outside its binder"
```

### A.4 QCI-05

```lean
def rt (N : NameTable) (ls : List Local) (q : Program) : String :=
  let txt := presentText blake3 N lib ls [] q
  let back := match parseNormalize blake3 N lib txt with
    | .ok (q', ls', _) => s!"ok same={q' == q && ls' == ls}"
    | .error e => "error " ++ e.code.name ++ ": " ++ e.detail
  s!"presentError={(presentError blake3 N lib ls q).map (·.detail)} text={txt} reparse={back}"

#eval rt [("owns", owns, P.Type_)] ls2 ⟨[.mk owners [.var 0] [.call owner [.var 0, .app owns []]]]⟩
-- presentError=none, text "owners X0 :- owner X0 (owns).", reparse ok same=false
#eval rt [] [.pred "Foo" 1] ⟨[.mk (localId blake3 lib (.pred "Foo" 1)) [.var 0] []]⟩
-- presentError=none, text "Foo X0.", reparse error unsupported-construct
#eval rt [] [.pred "a b" 1] ⟨[.mk (localId blake3 lib (.pred "a b" 1)) [.var 0] []]⟩
-- presentError=none, text "a b X0.", reparse error unknown-name: b
```

### A.5 QCI-06

```lean
def hidden : String :=
  "p X :- X = " ++ String.join (List.replicate 50
    (String.ofList (List.replicate 100 '(') ++ " /* " ++ String.ofList (List.replicate 100 ')') ++ " */ ")) ++
  "1" ++ String.ofList (List.replicate 5000 ')') ++ "."
#eval (bracketScan hidden maxDepth).isSome  -- false, though the real depth is 5,000
#eval sh hidden                             -- ok: the Host parser ran at depth 5,000
```

Bracket-free nesting: 5,000 repetitions of `1 :: `, `x\ `, `not ` or `a ; ` each reach the parser and give `too-large` from `finish`, not from the prescan.

### A.6 QCI-07

```lean
#eval sh "p X :- print X."          -- error unsupported-builtin: print
#eval sh "p X :- M |- (print X)."   -- ok, creates the library predicate print/1
```

### A.7 QCI-12 and QCI-14

```lean
#eval sh "p X :- q.here X."            -- ok
#eval sh "p X :- X = (fail 1)."        -- ok
#eval sh "q.answer Y X :- owner X Y."  -- ok, accepted as an ad-hoc program
```

### A.8 QCI-08 and QCI-09

This probe uses its own header in place of the common one. It takes about five minutes in the interpreter.

```lean
import Metastrudel
open Metastrudel Metastrudel.Query Metastrudel.Query.Examples Metastrudel.Export Metastrudel.Wire

def prog (n : Nat) : String := String.join ((List.range n).map fun i => s!"p{i} X Y :- q{i} X Z, r{i} Z Y.\n")
def t (n : Nat) : IO Unit := do
  match parseNormalize blake3 [] lib (prog n) with
  | .error e => IO.println e.detail
  | .ok (q, ls, _) =>
    let a ← IO.monoMsNow
    let g := (encode blake3 lib q ls).map toElement
    IO.println s!"n={n} elements={g.length}"
    let b ← IO.monoMsNow
    let ok := (decode blake3 lib (rootId blake3 lib q) g).isOk
    let c ← IO.monoMsNow
    let cs := (clausesOf blake3 lib (localId blake3 lib (.pred "p0" 2)) g).map (·.length)
    let d ← IO.monoMsNow
    IO.println s!"  encode {b - a} ms, decode {c - b} ms ok={ok}, clausesOf(one pred) {d - c} ms {repr cs}"
#eval t 50
#eval t 100
#eval t 200
```

| Clauses | Elements | encode | decode | `clausesOf` for one predicate |
|---|---|---|---|---|
| 50 | 1,757 | 2.0 s | 11.9 s | 2.1 s |
| 100 | 3,507 | 4.7 s | 44.8 s | 6.1 s |
| 200 | 7,007 | 13.1 s | 183.3 s | 20.6 s |
