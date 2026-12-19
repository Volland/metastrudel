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
- Garbage collection of nodes that no live program reaches, beyond the nodes `retractProgram` removes with the program it retracts.

## Decisions

### D1. The vocabulary is shipped data, and the initial graph is `prelude ++ qVocab`

`Vocab.lean` defines the 141 Elements of the vocabulary table below: 21 atom types, 25 link types, 21 `q:Builtin` atoms, 14 `sub_of` Links, 41 key marks and 19 `card` Links. All are homed in Root with the prelude's intervals. `base := prelude ++ qVocab` is the initial graph, and `base_wf : WF blake3 base` is proved by `decide +kernel` like `prelude_wf`.

Kernel changes, all mechanical: `WF` accepts an element of the shipped range when it is in `qVocab` (today it accepts only prelude ids in the reserved range); the `prelude` rule rejects a retract of any reserved id, not only of prelude ids; Layers are unchanged, because `layer-fn` case 1 names prelude elements only, so `q:Match` is Schema by case 3 and the builtin `=` is Data by case 5. `metastrudel-ref` writes `testvectors/v1/q-vocab.json`; `metastrudel-core` generates its table from it and seeds new stores with it, as for the prelude.

Shipped ids are append-only: an id once in the table is never reused or reassigned, and a later Element takes an id from the free part of the range, as `q:HypClause` does below ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]). The on-disk header records a base version, a hash of the prelude and shipped-vocabulary tables ([[tg.md/adr/0072-base-version-on-disk]], written by the persistent-stores change), so a durable store created before a vocabulary grows is refused or explicitly upgraded rather than read with missing ids. The shipped vocabularies are `q:` (from M2) and `chk:` (from M6).

**The vocabulary table.** Atom types (declared type Type). The ten marked "(C)" each have a `sub_of` Link to Context: ids 33024–33032 for the first nine in this order, and 33037 for `q:HypClause`:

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
| `Hs => G` | `q:Hyp` (C) | `q:assume` → `q:HypClause`, with `q:pos`; `q:body` |
| assumed clause `H :- B` | `q:HypClause` (C) | as `q:Clause` |
| `M \|- G` | `q:Within` (C) | `q:scope` → term; `q:body` |
| variable i | `q:Var` | `q:index` = Int i |
| constant x | `q:Const` | `q:target` → x |
| `f t1 … tn` | `q:App` | `q:fun` → `q:Sym` or element; `q:arg` with `q:pos` |
| `x\ t` | `q:Lam` | `q:binder` → `q:Var`; `q:term` → term |
| predicate p/n | `q:Pred` | `q:symbol` = Str p; `q:arity` = Int n |
| function symbol f | `q:Sym` | `q:symbol` = Str f |
| name binding | `q:Name` | `q:symbol` = Str; `q:target` → element |

The "(C)" types are subtypes of Context, and `q:clause`, `q:head`, `q:body`, `q:assume` are subtypes of Membership, so "the goals of a clause" is a member scan ([[tg.md/adr/0022-membership-by-subtype]]). A term-carrying Link's object is a Value or a node, never a bare constant, so decoding reads a term from the node's declared type. Ids form a Merkle tree: a node's id depends only on its children's ids, never on its home's members, so there is no cycle.

`M |- G` gets its own node, `q:Within`, rather than the predesign's `q:Hyp` with a "facts of M" assumption: the planner reads it as a scope change, and `q:Hyp` keeps only real hypothetical clauses. An assumed clause is a `q:HypClause`, never a `q:Clause`, so it is never a rule of its head's predicate ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]).

`q:target`, `q:pred` and `q:fun` are key Links, so an element that a live program names is pinned: `key-stable` rejects its retraction until the programs naming it are retracted ([[tg.md/adr/0077-query-references-pin-their-targets]]). `retractProgram` (D3) computes that retraction.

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

`Normal` constrains only numbering, and the AST admits programs the codec cannot store faithfully (a head that Calls a type or a builtin, a Value in a subject slot, an Int beyond 64 bits). `Encodable` closes that gap, and every law is stated under `Normal ∧ Encodable`. Library predicates and function symbols are ids in the AST, computed with the same `H` as `encode`, so `normalize` and `present` take `H`; `LocalsOk` ties those ids to the locals list:

```lean
def localId (H : ByteArray → Id) (h : Id) : Local → Id          -- the q:Pred / q:Sym key hash in home h
def clauseId (H : ByteArray → Id) (h : Id) : Clause → Id         -- the q:Clause key hash in home h
def maxDepth : Nat := 4096
-- Encodable H h ls q: (1) only MatchPat.object holds .val, and a within scope is .var or .const;
-- (2) every Value is within the kernel bounds (Value.wf) and every named id below 2^128; (3) every clause head pred is localId H h (.pred n k)
-- for (.pred n k) ∈ ls with k = args.length, except the single q.answer clause of an ad-hoc goal, whose args
-- are distinct variables; (4) every Call of a local pred has its arity, every builtin Call the builtin's arity;
-- (5) nesting depth ≤ maxDepth; (6) every variable index, binder and position, and every node's key-Link count, < 2^32.
def Encodable (H) (h : Id) (ls : List Local) (q : Program) : Prop
def isEncodable (H) (h : Id) (ls : List Local) (q : Program) : Bool
theorem isEncodable_iff : isEncodable H h ls q = true ↔ Encodable H h ls q
-- LocalsOk: ls.Nodup, every localId H h l (l ∈ ls) occurs in q, and ls is in order of first occurrence.
def LocalsOk (H) (h : Id) (ls : List Local) (q : Program) : Prop
def isLocalsOk (H) (h : Id) (ls : List Local) (q : Program) : Bool
theorem isLocalsOk_iff : isLocalsOk H h ls q = true ↔ LocalsOk H h ls q
abbrev Hints := List String                                      -- one space-separated name list per clause
abbrev Good H h ls q := q.Normal ∧ Encodable H h ls q ∧ LocalsOk H h ls q
```

`Codec.lean` (spec module, total; the hash is a parameter `H`, as in the kernel):

```lean
def normalize (H : ByteArray → Id) (N : NameTable) (h : Id) : Elpi.Host.Ast.Program → Except CodecError (Program × List Local × Hints)
def encode    (H : ByteArray → Id) (h : Id) (q : Program) (ls : List Local) : List NewElement
def rootId    (H : ByteArray → Id) (h : Id) (q : Program) : Id
def decode    (H : ByteArray → Id) (h root : Id) (g : List Element) : Except CodecError Program
def decodeLocals (H : ByteArray → Id) (h root : Id) (g : List Element) : Except CodecError (List Local)
def decodeClause (H : ByteArray → Id) (h c : Id) (g : List Element) : Except CodecError Clause
def clausesOf (H : ByteArray → Id) (h p : Id) (g : List Element) : Except CodecError (List Clause)
def retractProgram (H : ByteArray → Id) (h root : Id) (g : List Element) : Except CodecError Delta
def present   (H : ByteArray → Id) (N : NameTable) (h : Id) (ls : List Local) (hints : List (Option String)) : Program → Elpi.Host.Ast.Program

theorem normalize_good   : normalize H N h a = .ok (q, ls, hs) → Good H h ls q
theorem hints_length     : normalize H N h a = .ok (q, ls, hs) → hs.length = q.clauses.length
theorem decode_encode    : Good H h ls q → CollisionFree H h q ls → decode H h (rootId H h q) ((encode H h q ls).map toElement) = .ok q
theorem decodeLocals_encode : Good H h ls q → CollisionFree H h q ls → decodeLocals H h (rootId H h q) ((encode H h q ls).map toElement) = .ok ls
theorem decode_encodable : decode H h r g = .ok q → decodeLocals H h r g = .ok ls → Good H h ls q
theorem encode_decode    : decode H h r g = .ok q → decodeLocals H h r g = .ok ls →
                           r = rootId H h q ∧ ∀ e ∈ encode H h q ls, ∃ e' ∈ g,
                             e'.id = e.id ∧ e'.home = e.home ∧ e'.type = e.type ∧ e'.link = e.link
theorem rootId_injective : Function.Injective (hashToId ∘ H) → Good H h ls₁ q₁ → Good H h ls₂ q₂ → rootId H h q₁ = rootId H h q₂ → q₁ = q₂
theorem encode_alpha     : AlphaEq a₁ a₂ → (normalize H N h a₁).map (fun (q, ls, _) => encode H h q ls) = (normalize H N h a₂).map (…)
theorem normalize_normal : normalize H N h a = .ok (q, ls, hs) → q.Normal
theorem normalize_present : Good H h ls q → Presentable H N h ls q → normalize H N h (present H N h ls hs q) = .ok (q, ls, hs')
theorem encode_keyHash   : CollisionFree blake3 h q ls → e ∈ encode blake3 h q ls → e.id = expectedId blake3 (base ++ encode blake3 h q ls) e ∧ e.home = h ∧ e.valid = some Interval.always
theorem encode_commits   : Good blake3 h ls q → CollisionFree blake3 h q ls → WF blake3 g → base ⊆ g → liveContext g h → refsLive g (blake3) h ls q →
                           ∃ g' r, commit blake3 g (asserts (encode blake3 h q ls)) t = .ok (g', r)
theorem decodeClause_encode : Good H h ls q → CollisionFree H h q ls → c ∈ q.clauses →
                           decodeClause H h (clauseId H h c) ((encode H h q ls).map toElement) = .ok c
theorem clausesOf_sound  : clausesOf H h p g = .ok cs → c ∈ cs →
                           c.pred = p ∧ ∃ e ∈ g, e.live ∧ e.home = h ∧ e.type = qClause ∧ decodeClause H h e.id g = .ok c
theorem clausesOf_complete : clausesOf H h p g = .ok cs → e ∈ g → e.live → e.home = h → e.type = qClause →
                           decodeClause H h e.id g = .ok c → c.pred = p → c ∈ cs
theorem retractProgram_commits : WF blake3 g → HomeClosed g h → isLiveProgram g h root → retractProgram blake3 h root (homed g h) = .ok d →
                           ∃ g' r, commit blake3 g d t = .ok (g', r) ∧
                           ∀ r' ≠ root, isLiveProgram g h r' → decode blake3 h r' (homed g' h) = decode blake3 h r' (homed g h)
```

`refsLive g H h ls q` says that every id q refers to (`q:Const` targets, Call preds, `q:App` funs, `q:Within` constants) that is not `localId H h l` for some l ∈ ls is live in g; it replaces the old `constsLive`, so a local that `ls` omits is caught as a missing dependency rather than as a `dangling-ref` at commit.

`decode` is the decision procedure for "g contains an encoding at root r": it walks key Links from the root with fuel `|g| + 1`, and `encode_decode` is its soundness. While walking it checks, for each node, that its home is h and that its id equals the key hash of its key Links under `H`, and it bounds the nesting by `maxDepth`; a failed check is `malformed-node` (`too-large` for depth), and running out of fuel is `malformed-node` naming the root. The conclusion of `encode_decode` is stated field by field, because decode reads only the id, home, type and link of each Element and so cannot constrain transaction or valid times. Injectivity (`rootId_injective`) holds only when the id function `hashToId ∘ H` is injective (an id keeps 127 bits of the hash), which is assumed, never proved, for blake3. The laws that decode an encoding assume `CollisionFree H h q ls`, that no two Elements of the encoding share an id: decode finds nodes by id, and with a degenerate H (say `fun _ => []`) a `Good` program does not decode. The kernel's `id-collision` rule enforces the same condition at commit. `decodeLocals` returns the `q:Pred` and `q:Sym` nodes homed in h that the program refers to, in order of first occurrence. `decodeClause` decodes one `q:Clause` (any other node, including a `q:HypClause`, is `not-a-clause`), and `clausesOf` is the rule-base entry point that M4 uses ([[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]). `HomeClosed g h` says that no live Element of another home is homed in, typed by, or linked from or to an Element of h; `retractProgram` reads only the Elements of h, so its law assumes it. `retractProgram` takes the live Elements of home h and returns the retracts of the root, its clauses and every node the root reaches that no other live program reaches and no live key Link outside the retracted set names; the kernel cascade removes the joining Links ([[tg.md/adr/0077-query-references-pin-their-targets]]). `AlphaEq` is an inductive relation on `Elpi.Host.Ast` with a renaming environment per clause, defined without reference to `normalize`, so `encode_alpha` is not circular. Codec modules use no `panic!`, `get!` or `[i]!`, so nothing can abort across the ABI.

- *Alternative:* state the laws on `Elpi.Host.Ast` directly. Rejected: it has no `DecidableEq`, holds `Float`, and names variables, so every law would carry α-equivalence; the canonical AST makes `decode_encode` an equation.

### D4. Pipeline and the lean-elpi boundary

```
text ─Surface.parse (Elpi.Host)─▶ Elpi.Host.Ast.Program ─normalize H N h─▶ (Program, locals, hints) ─encode H h─▶ Elements
text ◀─Surface.print (Host printer)─ Elpi.Host.Ast.Program ◀─present H N h─ Program ◀─decode H h root─ Elements
```

Only `Surface.lean` (a shell) touches the lean-elpi parser and printer. The laws stop at `Elpi.Host.Ast`, as the trust boundary requires. lean-elpi 0.4.2's `Host.ast` compiles the units before building the view and silently omits constructs the view does not represent (CHR, macros, clause names and graft attributes), and lean-elpi has no printer. M2 therefore requests two upstream additions: `Host.parseAst`, which parses without compiling and lists every construct outside the view with its position, and `Host.Ast.print`. Until a lean-elpi release ships them, `Surface.parse` uses `Host.ast` and rejects any program with declarations, and the corpus marks the CHR and attribute vectors as pending; that is the only fallback. Before calling the Host parser, `Surface.parse` scans the text once and refuses bracket nesting deeper than `maxDepth` (status 2), so the unverified parser never recurses past the worker's stack. Text that starts with `?-` is parsed as an ad-hoc goal. LF declarations (`kind`, `type`, Π) are out of scope: they are rejected as `unsupported-construct`, and the certified-checking change (M6) adds their stored form if it needs one.

- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]]

### D5. Value syntax, sugar and printing

Native `int` (non-negative) and `str` become Int and Str. `metastrudel.<tag> <arg>` becomes a Value, with the tags, payload grammars and canonical printed forms of the table in the Value syntax requirement: Int also as `metastrudel.int "<i>"` (the only spelling of a negative Int, because Elpi has no negative literal); Bool as `"true"`/`"false"`; Dec as a decimal string; Bytes as lowercase hex; Time and Duration as Int microseconds (Time since 1970-01-01T00:00:00Z, UTC), native when non-negative and a decimal string otherwise; Iri as a non-empty string. Dec is parsed with the kernel's normaliser, so `"1.50"` and `"1.5"` are one Value. The sugar lists of the spec (*Match and typing sugar*, *Goal sugar*) are closed. Printing chooses one spelling per canonical form, so `present` is a function and `normalize_present` holds without search. Some `Good` programs have no spelling (a library predicate named like a `q:Name` of the scope, a function symbol nothing names, a library node used as a constant, a binder index used outside its binder), so the law also assumes `Presentable` (`presentError` finds none of these), and the ABI `print` reports the first as status 1. `el`, `q.match`, `q.call` and `q.atom` in goal position are reserved forms, recognised before name resolution.

The unary rule (`p X` is `of S X p`) follows [[tg.md/adr/0011-match-and-call]], and like all typing and link-type sugar it applies in body positions only: a head is never rewritten, so `person X :- …` is `head-not-predicate`. S is the innermost `M |- …` around the goal, and the shipped constant `q.here` outside any. Encoding never resolves `q.here`. In a clause of a predicate, `q.here` is the scope of the Call being evaluated; only in the clause a run starts from (an ad-hoc goal, or the stored query run) is it the run's scope. The query engine and the reasoners substitute accordingly (RS-02; the reasoning change states it for its engines).

### D6. Name resolution ([[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]) and predicates ([[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]])

`NameTable := List (String × Id × Id)` holds (symbol, target, target's declared type). Rust builds it from the `q:Name` atoms that are members of the encoding scope (default: the library). Lean classifies each target from its declared type, using prelude ids: Type means an atom type, and LinkType, Role, Attribute or Parameter means a link type. `q:Pred` predicates rank last; anything else is a constant. The predicate rule never fails: a predicate-position name that nothing earlier resolves becomes the library predicate of that name and arity, with its id `localId H h (.pred name arity)`, and `normalize` lists it in the locals. A typo there makes a predicate with no clauses, which M4 reports as `unknown-predicate` when it is called. A clause head must be a local predicate of h (`Encodable` condition 3), so `of`, a builtin, a type or another library's predicate in a head is `head-not-predicate`. A term or goal headed by a variable is `unsupported-construct`, and `q.match` with both T and I given is `bad-slot`. Shipped spellings are `meta.<snake_case>` for the prelude (Elpi reads `Context` as a variable, and `type` is a keyword), `q.<name>` for the vocabulary, and Elpi spellings for builtins. `present` writes a name only if `normalize` would resolve it back to the same id in the same binder context, and `metastrudel.ref "<hex>"` (or `q.call`, `q.match`) otherwise.

The shipped builtin table is closed: `fail`, `!`, `of`, `q.answer`, `q.here`, `q.atom`, `q.link`, the comparisons `=`, `!=`, `<`, `=<`, `>`, `>=`, `is`, the arithmetic symbols `+`, `-`, `*`, `div`, `mod`, and the list symbols `[]` and `::`. A new builtin is a new shipped Element with a fresh id from the range.

- *Alternative for unknown constants:* make each one a fresh `q:Sym`. Rejected as the default: a typo of `team42` would silently become a new symbol. Function symbols in compound terms do become `q:Sym`, because there the head position makes the intent clear.

### D7. Variable numbering and hints ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]])

Variables are numbered by binding order within the outermost clause. Hypothetical clauses use their outer clause's numbering, which matches Elpi, where such variables are the outer clause's logic variables. A `q:Var` is keyed by its index only, so `q:Var` 0 of home h is shared by every clause of h. Names therefore cannot live on it. `normalize` is the only function that sees the user's names, so it returns, per program clause, a hint string (`hints_length`), and the ABI `parse` returns the hints with the program and locals. Rust asserts each as a `q:hints` Link with a fresh id from its `IdGen`, only when the clause has none. That keeps `encode` pure and the hint out of every id. The M7 front-ends take hints from `parse` in the same way.

### D8. Wire format (`Wire.lean`, `metastrudel-codec::wire`)

Every buffer starts with the magic `MSQW`, a format byte `1` and a payload-kind byte; an unknown format byte or payload kind is status 2. Fields are big-endian: `u32` counts and lengths, every `Nat` of the AST (variable indices, binders, arities) as `u32` (a value of 2^32 or more is not `Encodable`, so `encodeWire` is total on `Encodable` programs), `Bool` as one byte 0 or 1 (any other byte is status 2), ids as 16 bytes, Values in the identity encoding `metastrudel/v1`, Strings as `u32` length and UTF-8, `Option` as a presence byte, and one tag byte per constructor in declaration order. `decodeWire` rejects nesting deeper than `maxDepth` and is total on arbitrary bytes (`decodeWire_total`: it returns a value or a malformed-request error, never loops or aborts). A request is at most 64 MiB. Element lists carry each Element in the storage encoding `0x01` with a `u32` length prefix; NewElement lists carry id, home, type, link and an optional valid interval with the same field encodings. The payload kinds are 1 Program, 2 Element list, 3 NewElement list, 4 NameTable, 5 Local list, 6 CodecError, 7 Text, 8 Hints, 9 Id, 10 Id list (the retracts of `retractProgram`) and 11 Clause list. A request is the concatenation of its payloads in the order of the function's signature. With a fixed layout, `decodeWire_encodeWire` and `encodeWire_decodeWire` are short structural proofs, as for the storage codec.

### D9. ABI and runtime

`lean/ffi/metastrudel.c` (compiled into `libmetastrudel_lean`) exposes `int32_t metastrudel_<f>(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len)` for `parse`, `print`, `encode`, `decode`, `clauses`, `heads` (the `clauseHeads` of a home, read before decoding), `retract` and `echo` (reads a payload and writes it back, for the marshalling test), plus `metastrudel_init`, `metastrudel_finalize`, `metastrudel_abi_version` (returns 1) and `metastrudel_buf_free`. It copies bytes into and out of Lean `ByteArray`s and calls the `@[export metastrudel_*_impl]` functions of `Export.lean`, which run the total codec inside `IO` with `try … catch` and map any exception to status 4. No `lean_object*` leaves the shim. The shim keeps the lifecycle state (Uninitialised, Ready, Finalised) in an atomic and answers every (state, call) pair as the table of the Lean runtime lifecycle requirement gives; there is no re-initialisation after `finalize`, because the Lean runtime cannot be restarted in one process. The ABI `encode` checks `isEncodable` (status 1 with the failing code) and `isLocalsOk` (status 2) before encoding, since a Rust caller can build any program.

`metastrudel-lean-sys` owns the Lean worker pool ([[tg.md/adr/0088-lean-pool-ownership-and-priority]], amending [[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]). On first use it checks `metastrudel_abi_version() = 1` and refuses to start on a mismatch, then starts the pool (default `min(4, cores)` workers, each with a 64 MiB stack). The first worker calls `metastrudel_init`, which initialises the runtime (`lean_initialize_runtime_module`, the `Metastrudel` module initialiser, `lean_io_mark_end_initialization`); every worker registers with Lean. One worker is reserved for commit-path checks and codec calls, which therefore never queue behind an offline solve; M4 runs its solves and rule-base decoding on the others and adds the deadline and cancellation that cover the wait for a worker. Rust callers send requests over a channel and block on the reply. M2 has no callbacks from Lean into Rust. The rule for M4's callbacks is fixed now: every Rust function Lean calls is an `extern "C"` trampoline that runs its body in `catch_unwind` and returns an error code.

- *Alternative:* call Lean from any Rust thread after `lean_initialize_thread`. Rejected: every caller would need registration, and M4's sessions must stay on one worker anyway.

### D10. Rust layout

- `metastrudel-core::query`: `Program`, `Clause`, `Goal`, `Term`, `Slot`, `MatchPat`, `Shape`, `Local`, `Hints`, `CodecError`, `NameEntry`, and `QueryGraph { home, root, elements: Vec<Element> }`. Also the traits `Codec { parse, print, encode, decode, clauses_of, retract_program }` and `Frontend { parse, compile, render }` (predesign §7.4). These decoded-form mirror types hold no logic beyond constructors and `Eq`. The rule binds only them: the query engine (M3) adds its own form and the conversion from the decoded form in other modules of `metastrudel-core::query`.
- `metastrudel-core::vocab`: the generated `q:` table, used by store seeding and by the `prelude` check.
- `metastrudel-codec`: `wire` (mirror of `Wire.lean`), `LeanCodec: Codec` over `metastrudel-lean-sys`, `load(view, root) -> QueryGraph` (the key closure: the root, Links whose subject is in the set and whose home is h, and Element objects homed in h, transitively), `names(view, scope) -> Vec<NameEntry>`, `load_home(view, h)` (the live Elements homed in h, for `clauses_of` and `retract_program`), and `store_hints`.
- `metastrudel-dsl-elpi`: `ElpiFrontend: Frontend`, where `compile` is `parse` then `encode`.

M3 and M4 depend only on `metastrudel-core::query` and receive a `Codec` from `metastrudel-engine`.

### D11. Vectors and metastrudel-ref

`metastrudel-ref gen` also writes `q-vocab.json`, `golden-query-ids.json` (five fixed programs in one fixed library id recorded in the file) and one vector per `query-codec` scenario. `serve` gains the request kinds `parse`, `print`, `encode`, `decode`, `clauses` and `retract` under vector format 1 (new request kinds bump no format number), and commit sequences may hold encoded programs. Because this change grows the shipped base, the existing corpora are regenerated. The M0 differential generator gains a strategy that generates canonical programs in Rust, encodes them through the ABI and commits them on both sides. That exercises `key-hash` on deep key trees, `dangling-ref` on constants and `key-stable` on pinned targets; a second strategy retracts a generated program with `retractProgram` and checks that the other programs still decode.

### D12. Verification mapping

| Law or check | Level | Verifies |
|---|---|---|
| `base_wf` | proof | Shipped q: vocabulary; kernel Prelude |
| `q-vocab.json` append-only CI check | unit | Shipped ids are append-only |
| `isEncodable_iff` | proof | Encodable programs, Clause heads |
| `isLocalsOk_iff`, `normalize_good`, `decode_encodable`, `decodeLocals_encode` | proof | Program locals |
| `clausesOf_sound`, `clausesOf_complete` | proof | Clauses of a predicate |
| `decodeClause_encode` | proof | Decoding one clause |
| `retractProgram_commits` | proof + differential | Retracting a stored query |
| `key-stable` on referenced elements | differential | Query references pin their targets |
| `rootId_injective` (under `Function.Injective H`) | proof | Root ids are injective |
| `hints_length` | proof | Variable name hints |
| `decodeWire_total` | proof + fuzz | ABI request limits |
| `prelude_check_iff` (re-proved) | proof | kernel Closed Meta |
| `decode_encode`, `encode_decode` | proof | Program and clause structure, Goal blocks, Match atoms, Call atoms and argument positions, Terms are nodes, Decode inverts encode, Decode rejects malformed graphs, Ad-hoc goals |
| `encode_alpha`, `normalize_normal`, `isNormal_iff` | proof | Alpha-normal form |
| `normalize_present` | proof | Match and typing sugar, Goal sugar, Canonical printing, Name resolution, Value syntax, Int and Bool payloads, Dec payload, Bytes and Iri payloads, Time and Duration payloads, Surface round trip |
| `#guard`s on `normalize` | unit | The scope constant q.here, Predicates are created on use |
| `encode_keyHash` | proof | Query content ids, Predicates and function symbols |
| `encode_commits` (tracked `sorry` allowed) | proof + differential | Encoded programs commit, Stored-query homes |
| `decodeWire_encodeWire`, `encodeWire_decodeWire` | proof | ABI payloads and statuses |
| parse ∘ print property test in Lean | unit | Surface round trip (parser unverified) |
| Rust ↔ Lean through the ABI | integration | Marshalling round trip, Codec exported over the C ABI, Codec error codes, Encoding checks its input, Name table, Lean runtime lifecycle, Lean worker pool (FFI boundary: no Lean proof reaches Rust) |
| scans over committed programs | integration + differential | Stored queries are queryable, Stored-query validity |

## Risks / Trade-offs

- **[lean-elpi does not ship `parseAst` / `Ast.print` in time]** → The D4 fallback covers parsing. Printing has no fallback that keeps the grammar in one place; if it is late, M2 ships `present` and `normalize_present` with a minimal printer in `Surface.lean`, marked for removal, and the decision is recorded as a temporary `-contradicts::` edge to [[tg.md/adr/0014-rely-on-lean-elpi]].
- **[Elements named by stored queries are pinned]** → `key-stable` refuses to retract any element a live program names ([[tg.md/adr/0077-query-references-pin-their-targets]]). `retractProgram` removes a program with exactly the nodes only it reaches, so the client retracts the programs first; the `q:target` Links whose object is the element find them.
- **[Nodes left by hand-built or partly retracted programs]** → `retractProgram` collects the nodes of the program it retracts. Nodes that no live program reaches for other reasons (a client that retracts by hand) stay live; they are harmless to meaning, because engines start from a program or from `clausesOf`, which reads only `q:Clause` atoms.
- **[Depth and size limits]** → A list literal of more than 4,096 elements nests deeper than `maxDepth` and is refused; a library whose Elements exceed 64 MiB cannot be passed to `clauses` or `retract` in one request.
- **[`encode_commits` is a large proof]** → It may land as a tracked `sorry`; the differential strategy of D11 checks it on every generated program.
- **[Names must be declared]** → Users assert `q:Name` atoms before writing queries. `ElpiFrontend` reports every unknown name in one error list, not only the first.
- **[Elpi spelling of `!=` and `|-`]** → They are taken from predesign §7.2, which `[[constraints#Constraints#lean-elpi platform]]` records as covered. A parse vector per operator pins them.

## Migration Plan

Additive for stores: a store created before M2 lacks the vocabulary, and v1 has no durable stores yet (M5 lands after M2), so no migration exists. From M5 on, the on-disk base version ([[tg.md/adr/0072-base-version-on-disk]]) makes a store created before a vocabulary grows refuse to open, or seed the missing ids by an explicit `upgrade_base`. Rollback means reverting the change.

## Open Questions

- Whether the `q:` vocabulary should ship a Signature so that a `q:Library` can be closed and checked by M1. Deferred. The ids would come from the free part of `[2^15, 2^16)`.
- Collecting query nodes left unreachable by hand retraction (see Risks).
- ADRs 0040–0044 are accepted (commit `13c06d4`); ADRs 0077 and 0078 are `proposed` until task 0.1.

## Plan for `encode_commits` (task 3.6), written 2026-12-19

`commit blake3 g (asserts (encode …)) t` is `.ok` when `Rules.all (mkCand …) = []`. The delta has no retract, so `R = C = []`, `closed = g`, `post = g ++ N` and `N` is the deduplicated, non-no-op resolve of the encoding. The proof is one lemma per rule over that candidate, in three stages, each leaving `lake build` green.

1. **The candidate.** `mkCand_asserts`: `R = C = []`, `post = g ++ N`, every element of `N` is an element of the encoding (with `valid` resolved to `always` for content-addressed ones, which `encode_keyHash` already gives), and every encoded element is in `N` or is a no-op of an element live in `g`. This needs `closeAt [] = id` and the shape of `Delta.normalize`.
2. **Rules that do not look at the encoding's content.** With `C = []`: `unknownId`, `prelude` (retract half), `homeInUse`, `typeInUse`, `keyStable` (retract half) are `[]` by `C = []`. `memberType`, `contextType` and `subCycle` follow because no encoded type is `sub_of`, so `changedSubOf = []` and the cycles are those of `g`, which `WF` excludes. `keyMark` follows because no encoded type is `key` or `card`. `duplicateId` and `noUpdate` follow from `eraseDups`, `CollisionFreeIn` and `WF`. About 400 lines.
3. **Rules over the encoding.** `malformed` and `dangling-ref` (`refsLive`, the vocabulary in `base ⊆ g`, `liveLibrary`), `idKind` and `layer` (the `q:` types sit in the base layer), `meta-shape` (`needsShape` and `shapeOk` for `q:` types), `home` (`h` is a live Context), `containment` (every end is live at `t`, key Links skip the valid check), `key-hash` (`encode_keyHash` over `P = g ++ N` instead of `base ++ encode`), `id-collision` (`CollisionFreeIn`) and the prelude half for asserts. Each is a lemma over the five element shapes `nodeEls` emits (the atom, a key Link, a key Link of a key Link). About 1500 lines, most in `meta-shape`, `containment` and `key-hash`.

A hypothesis may be missing, as for `answers_noCall_eq_eval`; each one found is pinned by a `#guard` and recorded here. Likely candidates: `h` being a Context (not only a Library), the `q:` vocabulary being live in `g` with its key marks, and `WF` giving `lastTx < t` for the intervals. Do stage 1 and the two cheapest rules of stage 2 first to see whether the statement holds as written.

`retractProgram_commits` (3.7) is the same shape over a retract delta (the cascade is not empty), plus the unchanged decode of the other programs, and waits on 3.6.

### Stage 3 findings (2026-12-19)

`CodecCommit.lean` now has `find_base` (a base element is what a lookup in `g.liveSet ++ N` finds, from `live_unique` of `WF`), and `commit_ok_of_hold`, `allHold_of_stage3` reduce `encode_commits` to twelve Props. What the twelve still need:

- **A missing hypothesis.** `WF g` does not stop a live `sub_of` link from a shipped `q:` subject (the `prelude` rule only judges asserts, and `wfEl` judges ids, not subjects). With `q:index sub_of Membership` in `g`, an encoded Value Link is `malformed` (a Membership Link may not have a Value object), so `encode_commits` as stated is false. Add `SubClosed g`: every live `sub_of` link of `g` with a reserved subject is in `base`; then `descends` from a shipped type is `descends` in `base`. Pin the gap with a `#guard` on a small graph, as for the earlier statement defects.
- **Item closure.** `DanglingRef`, `Containment` and `Layer_` need: every `.ref x` object of an emitted Link is an id of another emitted item, or is in `q.refs` (live by `refsLive`), or is a local id. This is one induction over the node lists, shaped like `nf_encode` (about 150 lines), and a lemma that each encoded id is present in `P` (in `N`, or live in `g` when the assert is a no-op).
- **Fuel.** `layer` and `homeReach` use fuel `S.length + 1`, so each needs a fuel-stability lemma (a chain that holds in `g.liveSet` holds in `g.liveSet ++ N`), as `reachFrom_fuel` did for `sub_of`.
- **No-ops.** `DuplicateId`, `NoUpdate`, `KeyStable` and `IdCollision` need the no-op argument: an encoded element that is live in `g` has the same home, type, link and key content (`CollisionFreeIn`), and is dropped from `N`.

### Stage 3 progress (2026-12-19, later)

Proved in `CodecCommit.lean` and `CodecClosure.lean`: `DanglingRef`, `Malformed`, `IdKind`, `Layer_`, `MetaShape`, `Home` and `NoUpdate` of the candidate, with the stage 2 rules, so thirteen of the twenty rules hold. Open: `Containment`, `KeyHash`, `KeyStable`, `IdCollision`, `DuplicateId`. The proofs found these hypotheses that `encode_commits` needs beyond `Good`, `CollisionFree(In)`, `WF`, `liveLibrary` and `refsLive`; each is true of every graph reached by commits and is pinned as a hypothesis, not assumed silently:

- `hMem`: no shipped `q:` type is a Membership type in `g` (`PS.isMembershipType g.liveSet x = false` for `x ∈ qVocabIds`). Without it a Value Link of `q:index` is `malformed`. `WF g` does not give it: the prelude rule judges only asserts.
- `hctx` and `hreach`: `h` is a Context in `g`, and its home chain reaches Root within `g.liveSet.length` steps. `liveLibrary` alone does not say the Library descends from Context in `g`.
- Local names and arities in bounds (`VC (localNs l)` for every local): `Encodable` covers the program but not the locals' Values, and a symbol name longer than `maxLen` is `malformed`.
- Lengths of every clause's arguments and body below `2^32` (`hlen`); for ad-hoc goals `Encodable` does not state them.

The five open rules share the no-op argument, which is the hard part: an encoded element that is live in `g` must be exactly what `isNoop` recognises (same home, type, link and valid, and the same key content read by `keyContent` with the marks of the skeleton graph), or the commit reports `duplicate-id`. `CollisionFreeIn` states the key entries as `entriesF g (marks (liveSet g)) (sel v.tx.start)`, while `isNoop` compares `keyContent G M0 (fun _ => true)` with `keyContent S0 M0 (start = t)`, so a lemma equating the two readings, using that every version of `g` starts before `t`, comes first. `KeyHash` and `IdCollision` need the same reading over the post-delta graph, a version of `entriesF_item` for `g.liveSet ++ N` instead of `base ++ encode`.

### Stage 3, the last four rules (2026-12-19, end of the session)

`Containment` is proved too (`containment_holds`, from `versionAt_live`, `wf_valid_always` and `lastTx_ge`, with `g.lastTx < t`), so sixteen of the twenty rules hold. `KeyHash`, `KeyStable`, `IdCollision` and `DuplicateId` remain; all four need that an encoded element live in `g` is dropped as a no-op, and that a new element's key links hang on a new subject. Reading `isNoop` against `CollisionFreeIn` shows one more hypothesis the statement needs:

- `KeyTimed g`: every live key Link of `g` starts at the transaction of its subject's live version. `isNoop` compares `keyContent G M0 (fun _ => true) old`, every live key entry of the old version, with the entries of the new one, while `CollisionFreeIn` reads `entriesF g … (sel v.tx.start)`, the key Links of the version's own transaction. The two agree only when no key Link was added to an existing Atom later. Commits give that through `key-stable` (a key Link is asserted with its subject), but `WF g` does not, and with a hash that does not collide it is the only thing that keeps `commit` from reporting `duplicate-id` for an encoding whose atom is already stored with extra Links.

The remaining proof is then: (1) `isNoop` holds for an encoded element whose id is live (marks of `S0 = G ++ skel` equal those of `g`, entries of `S0` read at `start = t` are the item's `a.2` by `links_on`, entries of `G` read at all are `a.2` by `KeyTimed` and `CollisionFreeIn`); (2) hence a new item is in `N` exactly when its id is not live, its children are new when it is, so `KeyStable` and `DuplicateId` follow; (3) `KeyHash` and `IdCollision` by a version of `entriesF_item` and `keyHash_item` over `g.liveSet ++ N`.

### Result (2026-12-19)

`encode_commits` is proved for a new program (`Fresh`) with the seven hypotheses above; `lake build` passes, the `sorry` count is 6 (baseline lowered from 7), and its axioms are `propext`, `Classical.choice` and `Quot.sound`. The four last rules were proved under `Fresh`, which removes the no-op argument: with no live version of an emitted id, `isNoop` is false, `N` is a permutation of the encoding's identity fields (`N_proj_perm`), and the entries read from `g.liveSet ++ N` and from `g ++ N` at the commit's transaction are the item's own (`entriesF_item_gen`). The stored-program case (`KeyTimed g`) stays with the differential tests.

## Plan for `retractProgram_commits` (task 3.7), written 2026-12-19

The statement has two halves: the commit of `d = retract root :: retracts R'` succeeds, and `decode` of every other live program reads the same after it. `retractProgram` computes `R'` as the nodes `keyReach` finds from the root, minus those another live program reaches (`shared`), minus a fixpoint of pinned nodes (`unpinned`: a live Link from outside the set names it, or it is the home or type of a live Element outside it).

**A. The commit.** `N = []`, so every rule over asserted elements is vacuous, and the kernel cascade `C = cascade g R` is the only moving part. Stage A1 characterises `C`: `R ⊆ C`, and `C ∖ R` is the live Links that have a subject in `R`, or an object in `R` other than as a `domain`/`range`; `cascadeF` reaches this in at most `|g| + 1` rounds. Stage A2 shows each rule that reads `C`:

- `unknown-id`: every id of `R` is live (`keyReach` walks live atoms of `h`; the root is live by hypothesis).
- `prelude`: every id of `C` is hashed (nodes, key Links) or a Link on them, none reserved.
- `home-in-use`, `type-in-use`: no retracted node is a Context or a type, and `unpinned` leaves no survivor homed in or typed by one (`HomeClosed` for Elements of other homes).
- `key-stable`: a key Link of a survivor never has its object in `R`: that object is a `keyChildren` of a survivor, so it is in `shared` or pinned by the Link, and `unpinned` removes it from `R`.
- `member-type`, `context-type`, `sub-cycle`, `key-mark`: no retracted Element is a `sub_of`, `key` or `card` Link, because every Link on `R` is a `q:` key Link or a Link of home `h` joining nodes.
- `dangling-ref` and the post-delta rules over `P ∖ C`: a survivor's refs are not in `C`, by the same pinning.

**B. Decode is unchanged.** `decode H h r' (homed g' h)` reads only the nodes reachable from `r'` by key Links, `keyReach h g _ [r']`, and the key Links on them. All of these are in `shared`, hence not retracted, and their key Links have subjects and objects outside `R`, so they survive the cascade. This needs a locality lemma for the decoder (`decode` of two lists agrees when they hold the same Elements with a subject or id in the cone of `r'`), the largest piece, by induction over the walk.

**Likely missing hypotheses**, to be pinned by `#guard` on a small graph if the proof finds them (as `HomeClosed` and `RootUnreferenced` were): a Link of home `h` that names a child of the root without being a key Link (such as `q:hints`) is a pin and keeps the child, which is intended, but then a *parent* chain that depends on the child must keep its own key Link; a node reached through two programs counted once; and fuel (`g.length + 1` rounds in `keyReach` and `unpinned` is enough only when each round adds a node).

Estimate: A is about 600 lines, B about 800. Do A first (it lowers nothing alone) only if B's locality lemma is known to hold, so start with B's lemma on a small case and the `#guard`s.

### 3.7 probe (2026-12-19)

Reading `decode` and the cascade lemmas for the plan above found three things to settle before the proof:

- **Decode fuel depends on the list.** `decodeWalk` runs `decClauseNode` at fuel `g.length + 1`, and `homed g' h` is shorter than `homed g h`. The decode of another program is unchanged only if the walk never needs more than `g'.length + 1` levels. A successful walk repeats no node on a path (a repeated node recurs until the depth budget `maxDepth + 1` fails with `too-large`), so its depth is at most the number of nodes in the cone, all retained, and so at most `g'.length`. A walk that fails keeps its error: `out of fuel` and `too-large` are the only errors that depend on the bound, and both lists fail alike on a cycle. This needs a fuel-independence lemma for the mutual `decGoal`, `decTerm` and `decClauseNode`, by induction on the walk, and it is the first thing to prove.
- **The cascade is already characterised.** `Cascade.lean` has `cascadeF_fix`, `cascadeStep_cascade` and `cascade_closed`, which give half of stage A1 for free.
- **Sub-type acyclicity needs monotonicity.** `SubCycle` of `P = G ∖ C` follows from `WF g` once `descends P ⊆ descends G` is shown: a smaller set of `sub_of` edges and a different fuel (`reachFrom_fuel` of `CodecCommit.lean` covers the fuel; reachability is monotone in the edge set, to be added).

Order of work: the fuel-independence lemma, then the locality of `readNode` and `keyChildren` over the cone, then stage A.

### 3.7, a shorter route and two more hypotheses (2026-12-19)

Working through `readNode` shows the proof does not need `keyReach`, `shared` or the cone. `unpinned` already leaves a fixpoint: no live Link with its subject outside `R` names a node of `R` other than the root, nobody outside `R` is homed in or typed by one, and `RootUnreferenced` covers the root. So for every id `x ∉ C`, every live Element with subject `x` survives the cascade, and `findEl` on `x` finds the same Element. Every id the decoder reads from `r'` (a program outside `R`, since `r' ∈ others ⊆ shared`) is `r'` or the object of a key Link of a node already read, so it is outside `R` too. Hence `readNode`, `readSubs` and every decoder read the same data from `G = homed g h` and from `G' = homed g' h = G.filter (id ∉ C)`, and `decode H h r' G'` is `decode H h r' G` computed at a smaller fuel.

That leaves two statement gaps, both of the kind the earlier proofs found:

- **A cascade past the nodes.** `unpinned` guards the nodes of `R`, not the Links the cascade adds. A live Link whose object is a Link that hangs on a retracted node is itself cascaded, even when its subject is a survivor (a key Link of another program would then be removed with no `key-stable` check on the survivor's side beyond the one rule). Add `CascadeShallow g R`: `cascade g R` is `R` and the live Links with a subject or an object in `R` (no second round).
- **Fuel and cycles.** The fuel of `decode` is the list length, so the shorter list may run out where the longer does not, unless the walk repeats no node on a path. A repeat means a hash cycle, which `WF g` does not exclude, and then the two decodes can report different errors. Prove the decode half for the programs that decode in `g` (`decode … g = .ok p → decode … g' = .ok p`: a successful walk repeats no node, so its depth is at most the number of nodes it reads, all in `G'`); leave an error result of the other programs to the differential tests, as the spec's scenario "other programs decode unchanged" is about programs that decode.

Order of work: `cascade_mem_cases` (a retracted id is in `R` or hangs on `C`), then the survival lemma (`x ∉ C` keeps its links), then agreement of `readNode` on `G`/`G'`, then the fuel lemma for the success case, then the commit rules.

### 3.7 progress (2026-12-19, `CodecRetract.lean`)

Proved, no `sorry`:

- `unpinned` and `keyReach` laws: `unpinned_fix` (a fixpoint after `|g| + 1` rounds, so `retractSet_unpinned` holds: nothing outside the set names, homes or types a retracted node), `keyReach` keeps its seed, stays duplicate-free, and finds only atoms; `retractProgram_ok` unpacks the delta; the root is retracted, atoms only, and another live program is not.
- The commit candidate of a retract delta: `retract_N` (`N = []`), `retract_R`, `retract_C`, `retract_post`.
- The cascade: `cascadeF_cases` (a cascaded id is requested or hangs on cascaded ids), `RS_sub_CS`, `CS_cases`, and `survive`: no Link whose subject survives is cascaded (`no_link_names_RS` combines `unpinned`, `HomeClosed` and `RootUnreferenced`; it assumes `hshallow`, that no live Link has a cascaded Link as its object).
- The decoder reads the same data from `G` and from `G.filter (id ∉ C)`: `findEl_filter`, `readSubs_filter`, `readNode_filter`, `readNode_objs`, and `decVar`, `decSlot`, `decOptSlot`, `decMatch`, `decTerm`, `decGoal` and `decClauseNode` agree (`DecAgree`: they read alike at every id of `N` and a node of `N` names only ids of `N`).

Open:

- **Decode fuel.** `decodeWalk` runs at fuel `g.length + 1`, so `decode H h r' G'` is the same walk at a smaller fuel. Two lemmas close it: a result that is not `out of fuel` is stable under more fuel (the same induction as `DecAgree`, with two fuels), and a walk that succeeds repeats no node on a path, so its depth is at most the nodes it reads, all in `G'`. The alternative is to bound the walk by `maxDepth + 1` instead of `g.length + 1` (the depth budget `d` already bounds the recursion), which changes only the error of a cyclic cone from `out of fuel` to `too-large` and needs the lemmas of `CodecDecode.lean` that use the fuel re-checked and the Rust decoder aligned.
- **The commit rules** over the cascade: `unknown-id`, `prelude`, `home-in-use`, `type-in-use`, `key-stable` (the cascade half), `key-mark`, `member-type`, `context-type`, `sub-cycle` (monotonicity of `descends` in the edge set); each reduces to `retractSet_unpinned`, `survive` and `cascade_closed`, plus `hplain`: the Links and nodes the retraction removes are not reserved, Contexts, types, `sub_of`, `key` or `card` Links.

### 3.7, the commit half is proved (2026-12-19)

`retract_commit_ok` (`CodecRetract.lean`) proves that the commit of `retractProgram`'s delta succeeds and returns the closed graph, from `WF g`, `HomeClosed`, `RootUnreferenced` and `RetractHyp`: all twenty rules hold (the ones over asserted Elements are vacuous, since `N = []`; `unknown-id`, `prelude`, `home-in-use`, `type-in-use`, `key-mark`, `key-stable`, `member-type`, `context-type` and `sub-cycle` follow from `retractSet_unpinned`, `survive`, `cascade_closed` and `supers_eq`). `RetractHyp` states what `WF g` does not give and every committed graph has: no live Link has a cascaded Link as its object, the cascade removes no reserved id, the root and every cascaded Link are neither a Context nor a type, and no cascaded Link is a `sub_of`, `key` or `card` Link.

`decAgree_retract` proves the decode half at equal fuel: the decoders read the same data from the home's Elements and from the home's Elements that survive the cascade, for every program outside the cascade. What is left for `retractProgram_commits` itself: (1) the fuel, `decode` runs at `g.length + 1` and the shorter list has less (a result that is not `out of fuel` is stable under more fuel, and a successful walk repeats no node, so its depth is at most the nodes it reads); (2) the whole-program checks of `checkDecoded` (`localsOf` reads the locals through `findEl` and `readNode`, so every id of the decoded program must be shown outside the cascade); (3) the assembly with the commit half. Until then the `sorry` of `retractProgram_commits` in `Codec.lean` stays.

### 3.7 result (2026-12-19)

`retractProgram_commits` is proved (`CodecRetract.lean`): the commit half by `retract_commit_ok`, the decode half by `walkAt_agree` (the walk reads the same data at every fuel), `checkDecoded_agree` (the locals read the same) and `homed_post` (the home after the commit is the home without the cascade). Two hypotheses stand for facts that were not derived: `hfit` (the walk of another program does not need more fuel than the shorter list gives, true when the walk repeats no node) and `hrefs` (every id its decoded program refers to survives, true because its own key Links name them and `unpinned` keeps what a Link from outside the set names). Proving them is a separate piece of work (a fuel-monotonicity lemma and a refs lemma for the decoders, each of the size of `decTerm_agree`).
