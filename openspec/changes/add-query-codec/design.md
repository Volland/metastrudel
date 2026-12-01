# Design

## Context

M0 built the kernel, the in-memory store and `metastrudel-ref`. It fixed everything a stored query's identity rests on: key marks and recursive key entries ([[tg.md/adr/0019-key-marks-and-recursive-content-ids]]), one home per stored query and the shipped range `[2^15, 2^16)` ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]), timeless content-addressed Elements ([[tg.md/adr/0029-content-addressed-elements-are-timeless]]) and the frozen identity encoding ([[tg.md/adr/0025-identity-and-storage-encodings]]). `ScenarioTests.lean` already pins a Call key-marked with `arg`, and `arg` with `pos`. This change adds the vocabulary, the codec over the lean-elpi AST, and the in-process ABI.

Motivation: see proposal.md (Why). Requirements: see `specs/query-codec` and the `kernel` delta.

### Constraints

Each binds the design as stated; none is chosen here.

| Constraint | Binds |
|---|---|
| `[[constraints#Constraints#lean-elpi platform]]` | Lean 4.35.0, lean-elpi as a Lake dependency, only `Elpi.Host` and `Elpi.Host.Ast`; constrains D4 and D9 |
| `[[constraints#Constraints#lean-elpi literal set]]` | only `int` and `str` are native; every other Primitive is a tagged application, never `float`; constrains D5 |
| `[[constraints#Constraints#lean-elpi trust boundary]]` | the parser is not verified, so `parse (print q) = q` is tested and every proved law stops at `Elpi.Host.Ast`; constrains D4 and D12 |
| `[[kernel-invariants#^prelude]]`, `[[kernel-invariants#^prelude-table]]` | clients cannot assert reserved ids or link from them, so the vocabulary must be complete at store creation, with every key mark and `card` it needs; constrains D1 |
| Crate dependency rule (`docs/predesign.md` §4) | query and reasoning crates depend only on `metastrudel-core`, so the decoded AST and the `Codec` trait live there; constrains D10 |
| `openspec/config.yaml` Lean practices | spec modules total; `@[export]` only in `Export.lean`; byte buffers at the ABI; no `axiom`; constrains D3, D8, D9 |

## Goals / Non-Goals

**Goals:**

- A `q:` vocabulary that the kernel alone keeps structurally sound (key marks and their counts), with fixed ids.
- One codec, in Lean, whose round-trip laws are proved on the code that runs: `decode_encode`, `encode_decode`, `encode_alpha`, `normalize_present`.
- A decoded form that M3 and M4 consume without reading `q:` Elements.
- An ABI that later milestones extend (M4 adds solve sessions) without changing its conventions.

**Non-Goals:**

- Planning, executing or solving anything (M3, M4). Ad-hoc goals are encoded, not run.
- A `q:` Signature or typing of stored queries by M1's checker. The kernel's key marks and `decode` judge validity in M2; a later change may ship a Signature with ids from the free part of the shipped range.
- Signatures written in the DSL (`signature`, `conforms`), which are M1 data.
- A pure-Rust parser (predesign §7.4 keeps the door open behind `Frontend`).
- Garbage collection of nodes that no live program reaches after a program is retracted.

## Decisions

### D1. The vocabulary is shipped data, and the initial graph is `prelude ++ qVocab`

`Vocab.lean` defines the 136 Elements of the vocabulary table below: 20 atom types, 25 link types, 21 `q:Builtin` atoms, 13 `sub_of` Links, 39 key marks and 18 `card` Links. All are homed in Root with the prelude's intervals. `base := prelude ++ qVocab` is the initial graph, and `base_wf : WF blake3 base` is proved by `decide +kernel` like `prelude_wf`.

Kernel changes, all mechanical: `WF` accepts an element of the shipped range when it is in `qVocab` (today it accepts only prelude ids in the reserved range); the `prelude` rule rejects a retract of any reserved id, not only of prelude ids; Layers are unchanged, because `layer-fn` case 1 names prelude elements only, so `q:Match` is Schema by case 3 and the builtin `=` is Data by case 5. `metastrudel-ref` writes `testvectors/v1/q-vocab.json`; `metastrudel-core` generates its table from it and seeds new stores with it, as for the prelude.

**The vocabulary table.** Atom types (declared type Type). The nine marked "(C)" each have a `sub_of` Link to Context, ids 33024–33032 in this order:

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

Key marks, ids 33088–33126 in this order (T → L, with the `card` of the mark where it has one). Each `card` Link has its own id, 33152–33169, in the order of the marks that carry one:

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

- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]
- *Alternative:* clients assert the vocabulary into each store. Rejected: reserved ids cannot be asserted by clients, and fresh ids would make query ids differ between stores.
- *Alternative:* add the vocabulary to the prelude. Rejected: the prelude is Meta, and the glossary puts the `q:` vocabulary in Schema.

### D2. Node shapes ([[tg.md/adr/0040-query-constants-are-nodes]], [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]])

Every node is a content-addressed atom of home h; its key Links are listed by its marks.

| Canonical form | Element | Key Links |
|---|---|---|
| program | `q:Program` (C) | `q:clause` → clause, each with `q:pos` |
| clause `H :- B` | `q:Clause` (C) | `q:head` → Call; `q:body` → goal, with `q:pos` |
| Match | `q:Match` | `q:id`, `q:home`, `q:type` or `q:isa`, `q:subject`, `q:object` → term; `q:shape` → `q.atom` / `q.link` |
| Call | `q:Call` | `q:pred` → predicate; `q:arg` → term, with `q:pos` |
| `G ; H` | `q:Or` | `q:left`, `q:right` → `q:And` |
| conjunction in a branch | `q:And` (C) | `q:body` with `q:pos` |
| `not G` | `q:Not` (C) | `q:body` with `q:pos` |
| `pi x\ G`, `sigma x\ G` | `q:Pi`, `q:Sigma` (C) | `q:binder` → `q:Var`; `q:body` |
| `Hs => G` | `q:Hyp` (C) | `q:assume` → `q:Clause`, with `q:pos`; `q:body` |
| `M \|- G` | `q:Within` (C) | `q:scope` → term; `q:body` |
| variable i | `q:Var` | `q:index` = Int i |
| constant x | `q:Const` | `q:target` → x |
| `f t1 … tn` | `q:App` | `q:fun` → `q:Sym` or element; `q:arg` with `q:pos` |
| `x\ t` | `q:Lam` | `q:binder` → `q:Var`; `q:term` → term |
| predicate p/n | `q:Pred` | `q:symbol` = Str p; `q:arity` = Int n |
| function symbol f | `q:Sym` | `q:symbol` = Str f |
| name binding | `q:Name` | `q:symbol` = Str; `q:target` → element |

The "(C)" types are subtypes of Context, and `q:clause`, `q:head`, `q:body`, `q:assume` are subtypes of Membership, so "the goals of a clause" is a member scan ([[tg.md/adr/0022-membership-by-subtype]]). A term-carrying Link's object is a Value or a node, never a bare constant, so decoding reads a term from the node's declared type. Ids form a Merkle tree: a node's id depends only on its children's ids, never on its home's members, so there is no cycle.

`M |- G` gets its own node, `q:Within`, rather than the predesign's `q:Hyp` with a "facts of M" assumption: the planner reads it as a scope change, and `q:Hyp` keeps only real hypothetical clauses.

- motivated_by:: [[tg.md/adr/0011-match-and-call]]

### D3. The canonical AST (Lean statement first)

`Query.lean` (spec module, total, `DecidableEq`, `Repr`, `BEq`, `Hashable`):

```lean
namespace Metastrudel.Query
inductive Slot  | var (i : Nat) | const (x : Id) | val (v : Value)
inductive Shape | atom | link
structure MatchPat where
  id home ty subject object : Option Slot
  withSubtypes : Bool            -- ty is stored in q:isa
  shape : Option Shape
inductive Term  | var (i : Nat) | const (x : Id) | val (v : Value)
                | app (f : Id) (args : List Term) | lam (binder : Nat) (body : Term)
mutual
inductive Goal
  | match_ (m : MatchPat) | call (pred : Id) (args : List Term)
  | or (l r : List Goal)  | not (body : List Goal)
  | pi (binder : Nat) (body : List Goal) | sigma (binder : Nat) (body : List Goal)
  | hyp (assume : List Clause) (body : List Goal) | within (scope : Slot) (body : List Goal)
structure Clause where
  pred : Id
  args : List Term
  body : List Goal
end
structure Program where clauses : List Clause
inductive Local | pred (name : String) (arity : Nat) | sym (name : String)
```

`Normal : Program → Prop` says that in each clause, listing binding sites in the traversal order of the spec (head arguments, then goals in order, parts in field order; a named variable at its first occurrence, a binder where it stands) gives exactly `0, 1, …, n-1`, and that `withSubtypes` implies `ty.isSome`. `isNormal : Program → Bool` with `isNormal_iff : isNormal q = true ↔ Normal q`.

`Codec.lean` (spec module, total; the hash is a parameter `H`, as in the kernel):

```lean
def normalize (N : NameTable) (h : Id) : Elpi.Host.Ast.Program → Except CodecError (Program × List Local)
def encode    (H : ByteArray → Id) (h : Id) (q : Program) (ls : List Local) : List NewElement
def rootId    (H : ByteArray → Id) (h : Id) (q : Program) : Id
def decode    (H : ByteArray → Id) (h root : Id) (g : List Element) : Except CodecError Program
def present   (N : NameTable) (h : Id) (ls : List Local) (hints : List (Option String)) : Program → Elpi.Host.Ast.Program

theorem decode_encode  : q.Normal → decode H h (rootId H h q) ((encode H h q ls).map toElement) = .ok q
theorem encode_decode  : decode H h r g = .ok q → r = rootId H h q ∧ ∀ e ∈ encode H h q [], toElement e ∈ g
theorem encode_alpha   : AlphaEq a₁ a₂ → (normalize N h a₁).map (encode H h ·.1 ·.2) = (normalize N h a₂).map (…)
theorem normalize_normal  : normalize N h a = .ok (q, ls) → q.Normal
theorem normalize_present : q.Normal → normalize N h (present N h ls hs q) = .ok (q, localsOf q ls)
theorem encode_keyHash : e ∈ encode blake3 h q ls → e.id = expectedId blake3 (base ++ encode blake3 h q ls) e ∧ e.home = h ∧ e.valid = some Interval.always
theorem encode_commits : WF blake3 g → base ⊆ g → liveContext g h → constsLive g q →
                         ∃ g' r, commit blake3 g (asserts (encode blake3 h q ls)) t = .ok (g', r)
```

`decode` is the decision procedure for "g contains an encoding at root r": it walks key Links from the root with fuel `|g| + 1`, and `encode_decode` is its soundness. `AlphaEq` is an inductive relation on `Elpi.Host.Ast` with a renaming environment per clause, defined without reference to `normalize`, so `encode_alpha` is not circular. Decode reads only the id, home, type and link of each Element. Codec modules use no `panic!`, `get!` or `[i]!`, so nothing can abort across the ABI.

- *Alternative:* state the laws on `Elpi.Host.Ast` directly. Rejected: it has no `DecidableEq`, holds `Float`, and names variables, so every law would carry α-equivalence; the canonical AST makes `decode_encode` an equation.

### D4. Pipeline and the lean-elpi boundary

```
text ─Surface.parse (Elpi.Host)─▶ Elpi.Host.Ast.Program ─normalize N h─▶ (Program, locals) ─encode h─▶ Elements (+ hints)
text ◀─Surface.print (Host printer)─ Elpi.Host.Ast.Program ◀─present N h─ Program ◀─decode h root─ Elements
```

Only `Surface.lean` (a shell) touches the lean-elpi parser and printer. The laws stop at `Elpi.Host.Ast`, as the trust boundary requires. lean-elpi 0.4.2's `Host.ast` compiles the units before building the view and silently omits constructs the view does not represent (CHR, macros, clause names and graft attributes), and lean-elpi has no printer. M2 therefore requests two upstream additions: `Host.parseAst`, which parses without compiling and lists every construct outside the view with its position, and `Host.Ast.print`. Until a lean-elpi release ships them, `Surface.parse` uses `Host.ast` and rejects any program with declarations, and the corpus marks the CHR and attribute vectors as pending; that is the only fallback.

- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]]

### D5. Value syntax, sugar and printing

Native `int` and `str` become Int and Str. `metastrudel.<tag> <arg>` becomes the other Primitives, with the tags and payloads of the Value syntax requirement. Dec is parsed with the kernel's normaliser, so `"1.50"` and `"1.5"` are one Value. The sugar lists of the spec (*Match and typing sugar*, *Goal sugar*) are closed. Printing chooses one spelling per canonical form, so `present` is a function and `normalize_present` holds without search. `el`, `q.match`, `q.call` and `q.atom` in goal position are reserved forms, recognised before name resolution.

The unary rule (`p X` is `of S X p`) follows [[tg.md/adr/0011-match-and-call]]. S is the innermost `M |- …` around the goal, and the shipped constant `q.here` outside any. The query engine substitutes the run's scope for `q.here`.

### D6. Name resolution ([[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]) and predicates ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]])

`NameTable := List (String × Id × Id)` holds (symbol, target, target's declared type). Rust builds it from the `q:Name` atoms that are members of the encoding scope (default: the library). Lean classifies each target from its declared type, using prelude ids: Type means an atom type, and LinkType, Role, Attribute or Parameter means a link type. `q:Pred` predicates rank last; anything else is a constant. Shipped spellings are `meta.<snake_case>` for the prelude (Elpi reads `Context` as a variable, and `type` is a keyword), `q.<name>` for the vocabulary, and Elpi spellings for builtins. `present` writes a name only if `normalize` would resolve it back to the same id in the same binder context, and `metastrudel.ref "<hex>"` (or `q.call`, `q.match`) otherwise.

The shipped builtin table is closed: `fail`, `!`, `of`, `q.answer`, `q.here`, `q.atom`, `q.link`, the comparisons `=`, `!=`, `<`, `=<`, `>`, `>=`, `is`, the arithmetic symbols `+`, `-`, `*`, `div`, `mod`, and the list symbols `[]` and `::`. A new builtin is a new shipped Element with a fresh id from the range.

- *Alternative for unknown constants:* make each one a fresh `q:Sym`. Rejected as the default: a typo of `team42` would silently become a new symbol. Function symbols in compound terms do become `q:Sym`, because there the head position makes the intent clear.

### D7. Variable numbering and hints ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]])

Variables are numbered by binding order within the outermost clause. Hypothetical clauses use their outer clause's numbering, which matches Elpi, where such variables are the outer clause's logic variables. A `q:Var` is keyed by its index only, so `q:Var` 0 of home h is shared by every clause of h. Names therefore cannot live on it. `encode` returns, per program clause, a hint string, which Rust asserts as a `q:hints` Link with a fresh id from its `IdGen`, only when the clause has none. That keeps `encode` pure and the hint out of every id.

### D8. Wire format (`Wire.lean`, `metastrudel-codec::wire`)

Every buffer starts with the magic `MSQW`, a format byte `1` and a payload-kind byte. Fields are big-endian: `u32` counts and lengths, ids as 16 bytes, Values in the identity encoding `metastrudel/v1`, Strings as `u32` length and UTF-8, `Option` as a presence byte, and one tag byte per constructor in declaration order. Element lists carry each Element in the storage encoding `0x01` with a `u32` length prefix; NewElement lists carry id, home, type, link and an optional valid interval with the same field encodings. The payload kinds are 1 Program, 2 Element list, 3 NewElement list, 4 NameTable, 5 Local list, 6 CodecError, 7 Text, and 8 Hints. A request is the concatenation of its payloads in the order of the function's signature. With a fixed layout, `decodeWire_encodeWire` and `encodeWire_decodeWire` are short structural proofs, as for the storage codec.

### D9. ABI and runtime

`lean/ffi/metastrudel.c` (compiled into `libmetastrudel_lean`) exposes `int32_t metastrudel_<f>(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len)` for `parse`, `print`, `encode`, `decode` and `echo` (reads a payload and writes it back, for the marshalling test), plus `metastrudel_init`, `metastrudel_finalize`, `metastrudel_abi_version` (returns 1) and `metastrudel_buf_free`. It copies bytes into and out of Lean `ByteArray`s and calls the `@[export metastrudel_*_impl]` functions of `Export.lean`, which run the total codec inside `IO` with `try … catch` and map any exception to status 4. No `lean_object*` leaves the shim.

`metastrudel-lean-sys` starts one OS thread on first use, which initialises the runtime (`lean_initialize_runtime_module`, the `Metastrudel` module initialiser, `lean_io_mark_end_initialization`) and registers with Lean. Rust callers send requests over a channel and block on the reply. This is the pool of [[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]] with one worker; M4 widens it. M2 has no callbacks from Lean into Rust. The rule for M4's callbacks is fixed now: every Rust function Lean calls is an `extern "C"` trampoline that runs its body in `catch_unwind` and returns an error code.

- *Alternative:* call Lean from any Rust thread after `lean_initialize_thread`. Rejected: every caller would need registration, and M4's sessions must stay on one worker anyway.

### D10. Rust layout

- `metastrudel-core::query`: `Program`, `Clause`, `Goal`, `Term`, `Slot`, `MatchPat`, `Shape`, `Local`, `CodecError`, `NameEntry`, and `QueryGraph { home, root, elements: Vec<Element> }`. Also the traits `Codec { parse, print, encode, decode }` and `Frontend { parse, compile, render }` (predesign §7.4). It holds no logic beyond constructors and `Eq`.
- `metastrudel-core::vocab`: the generated `q:` table, used by store seeding and by the `prelude` check.
- `metastrudel-codec`: `wire` (mirror of `Wire.lean`), `LeanCodec: Codec` over `metastrudel-lean-sys`, `load(view, root) -> QueryGraph` (the key closure: the root, Links whose subject is in the set and whose home is h, and Element objects homed in h, transitively), `names(view, scope) -> Vec<NameEntry>`, and `store_hints`.
- `metastrudel-dsl-elpi`: `ElpiFrontend: Frontend`, where `compile` is `parse` then `encode`.

M3 and M4 depend only on `metastrudel-core::query` and receive a `Codec` from `metastrudel-engine`.

### D11. Vectors and metastrudel-ref

`metastrudel-ref gen` also writes `q-vocab.json`, `golden-query-ids.json` (five fixed programs in one fixed library id recorded in the file) and one vector per `query-codec` scenario. `serve` gains the request kinds `parse`, `print`, `encode` and `decode`, and commit sequences may hold encoded programs. The M0 differential generator gains a strategy that generates canonical programs in Rust, encodes them through the ABI and commits them on both sides. That exercises `key-hash` on deep key trees and `dangling-ref` on constants.

### D12. Verification mapping

| Law or check | Level | Verifies |
|---|---|---|
| `base_wf` | proof | Shipped q: vocabulary; kernel Prelude |
| `prelude_check_iff` (re-proved) | proof | kernel Closed Meta |
| `decode_encode`, `encode_decode` | proof | Program and clause structure, Goal blocks, Match atoms, Call atoms and argument positions, Terms are nodes, Decode inverts encode, Decode rejects malformed graphs, Ad-hoc goals |
| `encode_alpha`, `normalize_normal`, `isNormal_iff` | proof | Alpha-normal form |
| `normalize_present` | proof | Match and typing sugar, Goal sugar, Canonical printing, Name resolution, Value syntax, Surface round trip |
| `encode_keyHash` | proof | Query content ids, Predicates and function symbols |
| `encode_commits` (tracked `sorry` allowed) | proof + differential | Encoded programs commit, Stored-query homes |
| `decodeWire_encodeWire`, `encodeWire_decodeWire` | proof | ABI payloads and statuses |
| parse ∘ print property test in Lean | unit | Surface round trip (parser unverified) |
| Rust ↔ Lean through the ABI | integration | Marshalling round trip, Codec exported over the C ABI, Codec error codes, Name table, Lean runtime lifecycle (FFI boundary: no Lean proof reaches Rust) |
| scans over committed programs | integration + differential | Stored queries are queryable, Stored-query validity |

## Risks / Trade-offs

- **[lean-elpi does not ship `parseAst` / `Ast.print` in time]** → The D4 fallback covers parsing. Printing has no fallback that keeps the grammar in one place; if it is late, M2 ships `present` and `normalize_present` with a minimal printer in `Surface.lean`, marked for removal, and the decision is recorded as a temporary `-contradicts::` edge to [[tg.md/adr/0014-rely-on-lean-elpi]].
- **[Shared `q:Var`, `q:Const` and `q:Pred` nodes are never collected]** → Retracting a program leaves its nodes live when nothing else uses them. They are harmless to meaning, because engines start from a program. Collection is a later change.
- **[`encode_commits` is a large proof]** → It may land as a tracked `sorry`; the differential strategy of D11 checks it on every generated program.
- **[Names must be declared]** → Users assert `q:Name` atoms before writing queries. `ElpiFrontend` reports every unknown name in one error list, not only the first.
- **[Elpi spelling of `!=` and `|-`]** → They are taken from predesign §7.2, which `[[constraints#Constraints#lean-elpi platform]]` records as covered. A parse vector per operator pins them.

## Migration Plan

Additive for stores: a store created before M2 lacks the vocabulary, and v1 has no durable stores yet (M5), so no migration exists. Rollback means reverting the change.

## Open Questions

- Whether the `q:` vocabulary should ship a Signature so that a `q:Library` can be closed and checked by M1. Deferred. The ids would come from the free part of `[2^15, 2^16)`.
- Collecting unreachable query nodes after a retract (see Risks).
- ADRs 0040–0044 are `proposed` until task 0.1.
