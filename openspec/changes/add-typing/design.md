# Design

## Context

M0 built the kernel twice, in Lean and in Rust, with a `Checker` slot in `metastrudel-core::kernel::commit` that only a no-op checker fills (`NoopChecker`). M1 fills it. The concept model is fixed by ADRs 0004 (Signatures are Contexts), 0005 (Parameters and Bindings), 0007 (one declared type), 0010 (closed and open describe typing only), 0013 (rules scoped by home), 0022 (membership through subtypes), 0031 (Meta link shapes) and 0033 (violation model). This change adds ADRs 0035–0039 for the choices those leave open. Motivation: see proposal.md (Why). Requirements: see `specs/typing`, and the deltas in `specs/kernel` and `specs/store`.

Constraints that bind every decision below, each a `Constraint` for `tg.md/constraints.md` or an existing section:

- **lean-elpi platform** (`[[constraints#Constraints#lean-elpi platform]]`): Lean 4.35.0 and no Mathlib. Binds D1, D6: every structure is a `List`, every recursion structural or on fuel.
- **Crate dependency rule** (`docs/predesign.md` §4): store, query and reasoning crates depend only on `metastrudel-core`. Binds D7: `metastrudel-types` depends on `metastrudel-core` only, and the store conformance suite cannot call the FastChecker.
- **Decidable write-time checking** (`openspec/config.yaml`, fixed constraints): every check at commit is a terminating Bool function. Binds D3, D6, and ADR 0039.
- **Proof-first verification** ([[tg.md/adr/0027-proof-first-and-source-precedence]]): Lean statement, then definition, then proof, then Rust, then a differential test. Binds the task order and D11.

## Goals / Non-Goals

**Goals:**

- One Lean model of typing (`Typed`, `Conforms`, `fastCheck`) that is the specification and the executable reference, with every typing rule in the agreement form `check = true ↔ Prop`.
- A law that makes incremental checking safe: `affected_complete`, and with it `fastcheck_preserves_typedwf`.
- A Rust FastChecker in the existing `Checker` slot whose violation set equals the Lean one on every reachable graph.

**Non-Goals:**

- External predicates, the ElpiChecker and `metastrudel-tx` (M6). M1 fixes only how the semantics treats an External predicate (ADR 0039).
- Refinement of atom types or link types (M6, through External predicates). In M1 a refinement ends at a Primitive.
- Bindings on `extends` Links, and Signature-level re-declaration of an extended Signature's Parameters (open question 2).
- Membership fan-in statistics (predesign §6.3) and time-range scans for cache invalidation (M3).
- The query-side use of `Typed` (`M |- x : T`, the `of` predicate of M4). `Typed` is defined over any present set, so M3 and M4 can evaluate it over a view.

## Decisions

### D1. Lean: four modules, each judgment a Prop, a Bool function and an agreement theorem

New spec modules, all total (no `partial`, no `IO`):

- `Metastrudel/Pattern.lean`: the pattern syntax, `parse`, the core terms `Re`, `Matches`, Antimirov `pd`, `matchB` (D6).
- `Metastrudel/Sig.lean`: `Sig`, `decodeSig`, `closure`, `params`, `conformances`, `bindingOf`, `Table` and `table` (D2).
- `Metastrudel/Typing.lean`: `Typed`, `typedB`, the refinement predicates, one violation function, Prop and `check_iff` per typing rule, `Conforms`, `SigConsistent`, `RefinementsOk` (D3, D4).
- `Metastrudel/FastCheck.lean`: `affected`, `fastCheck`, `commitChecked`, and the laws (D5, D8).

The judgment, stated before anything is computed:

```lean
/-- How External predicates are judged (M6). M1's FastChecker passes `holdsAll`. -/
abbrev ExtJudge := String → ExtMode → Value → Bool

inductive Typed (ext : ExtJudge) (S : List Element) (M : Id) : Term → Id → Prop
  | declared : PS.find S x = some e → Typed ext S M (.ref x) e.type
  | sub      : Typed ext S M t a → (a, b) ∈ PS.subOfEdges S → Typed ext S M t b
  | bound    : Typed ext S M t a → Binds S M p a → Typed ext S M t p
  | prim     : Typed ext S M (.val v) (primType v)
  | refined  : bases S r ≠ [] → (∀ b ∈ bases S r, Typed ext S M (.val v) b) →
               predsHold ext S r v → Typed ext S M (.val v) r

def typedB (ext) (S) (M) (t : Term) (T : Id) : Bool   -- fixpoint of the type set of t, fuel |S| + 1
theorem typed_check_iff : typedB ext S M t T = true ↔ Typed ext S M t T
```

`S` is any present set: the live set after a delta (`Cand.P`) for checking, or a view for queries. `Binds S M p a` holds when a live `conforms_to` Link from M carries a live Binding of type p with object a. Each typing rule `R` has `R.violations : List Element → Id → List Violation`, `R.P S M := R.violations S M = []` restated as a quantified Prop, and `R.check_iff`, exactly as the kernel rules do.

- *Alternative:* `Typed` over `Cand` only. Rejected: M3 and M4 need the same judgment over views, and a second definition would need its own agreement proof.

### D2. Signature view, extension and Parameters

`decodeSig S s : Sig` reads, from the live set:

- `types`: the Members of s (kernel `memberB`) whose declared type is Type, LinkType, Role, Attribute or Parameter; `params` is the subset whose declared type is Parameter.
- `rules`: every live `domain`, `range` or `card` Link with home s whose subject is a link type, as `(rule link id, kind, link type, object)`; a `card` object is parsed with the kernel's `parseCard`.
- `memberCards`: every live `card` Link with home s whose subject is a live Membership Link with subject s, as `(card link id, type = the Membership Link's object, interval)`.

`closure S s` is the reachability set of live `extends` Links from s (fuel |S| + 1), so cycles terminate and yield one set. For a closed Context M, `conformances S M` lists `(c, s)` for each live `conforms_to` Link c from M to s, and the parameters of c are the `params` of every Signature in `closure S s`. `bindingOf S c p` is `some a` exactly when c carries one live Binding of type p, with object a.

`table S M : Table` is the union over `conformances` of each closure's rules and member cardinalities, each paired with its resolved type: the rule object if it is not a Parameter, `bindingOf S c p` if it is, and dropped if that is `none` (the `binding` rule reports why). `allowed S M c` is the closure's `types` together with c's Binding objects.

Choices the ADRs left open:

- **Rule Links bind by home only.** A rule Link homed in a Context that is not a Signature binds nothing; it is not an error. (`motivated_by` [[tg.md/adr/0013-rules-scoped-by-home]].)
- **Parameters are inherited through `extends`**, and a Context that conforms to S binds all of them on its `conforms_to` Link to S. The predesign's "the extender must bind the extended Signature's Parameters, or re-declare them" is not adopted: `meta-shape` allows Bindings only on `conforms_to` Links, and binding on `extends` would change a kernel rule. (`motivated_by` [[tg.md/adr/0005-parameterised-signatures]], [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]].)
- **A Context binds a Parameter to one type.** Two `conforms_to` Links of M that bind one Parameter differently are a `binding` violation, so `Binds S M p` is a partial function and `M ⊢ x : P` has one meaning in M.
- **Closing and binding are one delta.** A `conforms_to` Link with a missing Binding is a `binding` violation in the commit that asserts it.

<option id="params-on-conforms-to" outcome="chosen">

Bindings only on `conforms_to` Links; Parameters inherited through extension.

</option>

<option id="params-on-extends" outcome="rejected">

Bindings also on `extends` Links. It needs a `meta-shape` change and a second resolution path, for a case no M1 requirement needs.

</option>

### D3. Refinement predicates in the prelude ([[tg.md/adr/0037-value-refinement-link-types]])

The prelude gains five Atoms of declared type LinkType, home Root: 29 `min_value`, 30 `max_value`, 31 `one_of`, 32 `length`, 33 `pattern`. Id 34 stays free for M6. Rows for `[[kernel-invariants#^meta-shape]]` (task 1.2 adds them):

| Declared type | Subject | Object |
|---|---|---|
| `min_value`, `max_value`, `one_of` | an atom type | a Value |
| `length` | an atom type | a Str `min..max` in the `card` syntax |
| `pattern` | an atom type | a Str that parses as a pattern (D6) |

`predsHold ext S r v` is the conjunction over the predicate Links on r: `m ≤ v` for each `min_value` m, `v ≤ m` for each `max_value` m (same Primitive required, in the kernel's Value order), `v ∈` the `one_of` objects when there is at least one, `lo ≤ len v ≤ hi` for each `length` (scalar values for Str and Iri, bytes for Bytes, false otherwise), `matchB` for each `pattern` (Str and Iri only), and `ext rule mode v` for each External predicate of a hand-built view (D8). `bases S r` is the objects of the live `refines` Links from r.

Making the kernel parse `pattern` objects follows the `card` precedent: an unparsable predicate never enters the store. The kernel module that checks `meta-shape` therefore imports `Pattern.lean` (Lean) and the Rust kernel calls the same parser, which lives in `metastrudel-core::pattern` so that `metastrudel-types` and the kernel share it.

### D4. Typing rules (draft of `tg.md/typing-rules.md`)

Task 1.1 creates `tg.md/typing-rules.md` (`type: Requirement`, `openspec: [typing]`) with one `<rule id>` per typing rule below and this granularity table, and then replaces the backticked rule names in `specs/typing` with `[[typing-rules#^<id>]]` links. Conditions, judged over the live set S after the delta:

- `binding` (closed Context M): for each `(c, s)` in `conformances S M`, each Parameter of `closure S s` has exactly one Binding on c; every Binding on c has a type that is such a Parameter and an object that is not a Parameter; and no two `conforms_to` Links of M bind one Parameter to different objects.
- `foreign-parameter` (Signature s): every `domain` or `range` rule, and every member cardinality, of `decodeSig S s` that names a Parameter names one of `closure S s`.
- `rule-conflict` (Signature s, and closed Context M): for every live link type L with at least one applicable rule (L's own or those of a type L descends from by `sub_of`), the applicable `domain` types have a common lower type, the applicable `range` types have one, and the applicable `card` intervals intersect; for every type T, the member cardinalities on T intersect. A lower type of a set is a live type at or below each member in the order `≤` (reflexive, transitive closure of live `sub_of` and `refines` Links). At Signature level, the table is the closure's own rules, and a set that names a Parameter is skipped.
- `allowed-type` (closed Context M): every Member x of M whose declared type t is neither a prelude Element nor an element of declared type Parameter has, for each `(c, s)` in `conformances S M`, some `A ∈ allowed S M c` with `t ≤ A`.
- `domain`, `range` (closed Context M): for each Member Link l and each `(d, D)` in `table S M` of kind `domain` (`range`) applicable to l's declared type, `typedB ext S M (.ref subject) D` (`typedB ext S M object D`).
- `card` (closed Context M): for each `(k, L, [lo, hi])` of kind `card`, and each x in the checked set (the subjects of Member Links of M whose type is at or below L, plus, if L has an applicable `domain`, every Member typed by all of them), the number of Member Links of M at or below L with subject x is in `[lo, hi]`.
- `member-card` (closed Context M): for each member cardinality `(k, T, [lo, hi])` of the table, the number of Members x of M with `typedB ext S M (.ref x) T` is in `[lo, hi]`.
- `refinement` (no Context): every type r that is the subject of a live `refines` Link or predicate Link has at least one `refines` Link; does not reach itself through `refines`; every type reached from r through `refines` that refines nothing is the same Primitive p; every `min_value`, `max_value` and `one_of` object on r is a Value of p; r has `length` Links only if p ∈ {Str, Iri, Bytes} and `pattern` Links only if p ∈ {Str, Iri}.

Granularity ([[tg.md/adr/0035-typing-violations-and-rule-ids]]): source `checker("fast")`; the primary Element first, then the related Elements sorted by id; one violation per row instance.

| Rule | Primary element | Related elements | Context |
|---|---|---|---|
| `binding` | the `conforms_to` Link, when a Parameter lacks exactly one Binding on it | the Parameter and its Bindings on that Link | M |
| `binding` | the Binding, when its type is not a Parameter of the closure or its object is a Parameter | its object | M |
| `binding` | the Parameter, when two `conforms_to` Links of M bind it differently | its Bindings on M's `conforms_to` Links | M |
| `foreign-parameter` | the rule Link | the Parameter it names | the Signature |
| `rule-conflict` | the link type L (or the type T of member cardinalities) | the applicable rule Links of the conflicting kind | the Signature or M |
| `allowed-type` | the Member | its declared type | M |
| `domain`, `range` | the Member Link | the rule Link it fails | M |
| `card` | the subject | the `card` rule Link | M |
| `member-card` | the `card` Link of the member cardinality | — | M |
| `refinement` | the type | — | — |

`Conforms S M` is the conjunction of the Props of `binding`, `rule-conflict`, `allowed-type`, `domain`, `range`, `card` and `member-card` for M; `SigConsistent S s` of `rule-conflict` and `foreign-parameter` for s; `RefinementsOk S` of `refinement`. `TypedWF S` holds when every closed Context conforms, every Signature is consistent and `RefinementsOk S`.

- *Alternative:* one violation per Member naming all rule Links it fails. Rejected in ADR 0035.

### D5. Affected contexts and `fastCheck`

For a candidate `c : Cand` (kernel-clean), let `Tch` be the touched Elements: `c.N` and the versions of `c.C`. Read each clause in both `c.G` (before) and `c.P` (after):

1. every M with `memberB _ M x` for some touched x;
2. the subject of every touched Link whose declared type descends from Membership;
3. the subject of every touched `conforms_to` Link, and the subject of the `conforms_to` Link that every touched Binding hangs on;
4. let `Sig0` be the Signatures among 1–3 plus the subjects of touched `extends` Links; add every Signature s' whose `closure` contains a member of `Sig0`, and every Context that conforms to such an s';
5. let `Δ` be both endpoints of every touched `sub_of` or `refines` Link and the subject of every touched predicate Link, and `U` every type at or above a member of `Δ` (order `≤`); add every closed Context and Signature whose rule-table types, rule subjects, allowed types or Binding objects meet `U`.

`affected c` is the sorted, duplicate-free union. `refTouched c` holds when a touched Element's declared type is `refines` or a predicate Link type.

```lean
def fastCheck (c : Cand) : List Violation :=
  sortViolations ((affected c).flatMap (fun m =>
      (if closedB c.P m then contextViolations holdsAll c.P m else []) ++
      (if isSignatureB c.P m then sigViolations c.P m else [])) ++
    (if refTouched c then refinementViolations c.P else []))

theorem affected_complete (hk : Rules.all c = []) (hwf : WF c.g) (h : m ∉ affected c) :
    judged c.G m = judged c.P m
theorem refinement_untouched (h : ¬ refTouched c) : refinementViolations c.G = refinementViolations c.P
theorem fastcheck_sound : fastCheck c = [] → (∀ m ∈ affected c, Judged c.P m) ∧ (refTouched c → RefinementsOk c.P)
theorem fastcheck_exact : (∀ m ∈ affected c, Judged c.P m) ∧ (refTouched c → RefinementsOk c.P) → fastCheck c = []
theorem fastcheck_preserves_typedwf (hk) (hwf) : TypedWF c.G → (fastCheck c = [] ↔ TypedWF c.P)
theorem fastcheck_open_silent : v ∈ fastCheck c → v.context = none ∨ ∃ m, v.context = some m ∧ (closedB c.P m ∨ isSignatureB c.P m)
```

`judged S m` is the concatenation of m's context and Signature violations. The kernel hypotheses matter: `member-type` keeps the Membership family of used link types fixed, so membership of untouched Elements cannot change without a touched Link.

- *Alternative:* re-judge every closed Context on every commit. Rejected: correct, but the cost grows with the store, not the delta.
- *Alternative:* re-judge only the rules that mention touched types (predesign §6.3). Kept as an allowed Rust optimisation inside an affected Context (D7), not as the specification, because its completeness proof would follow every rule's dependencies.

### D6. The pattern dialect ([[tg.md/adr/0038-one-pattern-dialect]])

Grammar (the whole Str must be consumed; at most 4,096 bytes):

```
alt   := cat ('|' cat)*
cat   := rep*                       -- empty cat is ε
rep   := atom quant?                -- at most one quantifier
quant := '*' | '+' | '?' | '{' n '}' | '{' n ',}' | '{' n ',' m '}'
atom  := lit | '.' | set | '(' alt ')' | esc
set   := '[' '^'? item+ ']'
item  := c ('-' c)? | '\d' | '\w' | '\s'
lit   := any scalar value except  \ . | * + ? ( ) [ ] { }
c     := any scalar value except  \ [ ] -   | '\' one of  \ . | * + ? ( ) [ ] { } - ^ | '\n' | '\t' | '\r'
esc   := '\' one of  \ . | * + ? ( ) [ ] { } - ^  | '\n' | '\t' | '\r' | '\d' | '\w' | '\s'
n, m  := decimal naturals without leading zeros, ≤ 1000, n ≤ m
```

`\d` is `0-9`, `\w` is `A-Za-z0-9_`, `\s` is space, tab, line feed and carriage return; a range's first bound is at most its second. `^` is literal inside a set except in first position. Size: 1 for a literal, `.`, a set or a shorthand; sums for `|` and concatenation; `*`, `+`, `?` keep it; `{n}` multiplies by n, `{n,}` by max(n, 1), `{n,m}` by m. A pattern parses only if its size is at most 256.

`parse` produces the core `Re := empty | eps | chars (neg : Bool) (ranges : List (Char × Char)) | alt Re Re | cat Re Re | star Re`, expanding `r+ = r r*`, `r? = r | ε`, `r{n} = rⁿ`, `r{n,} = rⁿ r*`, `r{n,m} = rⁿ (r?)^(m−n)`. `Matches : Re → List Char → Prop` is the usual inductive language. `pd c r : List Re` is Antimirov's partial derivative (`pd c (cat r s) = (pd c r).map (cat · s) ++ (if nullable r then pd c s else [])`, `pd c (star r) = (pd c r).map (cat · (star r))`), and `matchB r s = ((s.foldl (fun D c => dedup (D.flatMap (pd c))) [r]).any nullable)`. Values are matched over `String.toList` of their UTF-8 (Lean `Char` is a Unicode scalar value; Rust `char` is the same).

```lean
theorem match_iff : matchB r s = true ↔ Matches r s
theorem pderiv_bound : ∀ s, (pdWord s r).length ≤ positions r + 1   -- Antimirov's bound
theorem parse_size : parse p = some r → positions r ≤ 256
```

Cost: each step handles at most 257 terms, each of size at most 256, so a match costs O(n · s²) for n scalar values. The Rust matcher implements the same construction with hash-consed terms and MAY cache transitions between term sets (at most 4,096 cached sets per pattern), since caching does not change answers. Integration bound: a 1 MiB input against a size-256 pattern completes within 2 s in a release build.

### D7. Rust: `metastrudel-types` and the FastChecker

`crates/metastrudel-types` depends only on `metastrudel-core`. Modules mirror the Lean ones, name for name: `sig.rs` (`decode_sig`, `closure`, `table`), `typed.rs` (`typed`), `rules.rs` (one `*_violations` per typing rule), `affected.rs` (`affected`, `ref_touched`), `fast.rs` (`FastChecker`, `fast_check`), `cache.rs` (D9). The pattern parser and matcher live in `metastrudel-core::pattern`, because the kernel's `meta-shape` check needs the parser (D3).

`FastChecker` implements `Checker` with `name() = "fast"` and returns `fast_check` over the `PostDeltaView` and the normalised delta with its cascade. M1 judges each affected Context in full, as Lean does; the specification allows judging only the rule instances a delta can change inside an affected Context, and that optimisation is left until a benchmark needs it.

`metastrudel-tx` is not created in M1. With one checker there is nothing to compose; the engine hands the `FastChecker` to `kernel::commit` directly. M6 creates `metastrudel-tx` to compose the FastChecker and the ElpiChecker. This departs from predesign §8.4 ("from M1").

### D8. Violations, `commitChecked` and External predicates in Lean

`Violation.rule : RuleRef` with `RuleRef := kernel (r : RuleId) | typing (r : TypingRuleId)`, `TypingRuleId := allowedType | domain | range | card | memberCard | binding | ruleConflict | foreignParameter | refinement`. `kv` builds kernel violations as before; `tv` builds `⟨.checker "fast", .typing r, primary :: sortIds related, ctx⟩`. A `#guard` (and `decide`) shows the two name lists are disjoint, and `fastcheck_source` shows every violation of `fastCheck` has source `checker "fast"` and a typing rule. JSON keeps rule names as strings, which stay unambiguous.

```lean
def commitChecked (chk : Cand → List Violation) (H) (g) (d) (clock) : Except (List Violation) (Graph × CommitResult)
  -- kernel violations first; then `chk c`; then apply as `commit` does
theorem commitChecked_kernel_first : Rules.all c ≠ [] → commitChecked chk H g d clock = .error (Rules.all c)
theorem commitChecked_nil : commitChecked (fun _ => []) = commit
theorem commitChecked_typedwf : Reachable (commitChecked fastCheck H) g → WF g ∧ TypedWF g.liveSet
```

External predicates exist in the Lean `Pred` type as `external (rule : String) (mode : ExtMode)` but `decodeSig` never produces one in M1. `fastCheck` evaluates with `holdsAll` (every External predicate holds) and `deferred c : List (Id × String × ExtMode)` lists the Links whose typing used one; both are pinned by `#guard`s on a hand-built `Sig`. M6 turns `deferred` into its obligations (ADR 0039).

### D9. Rule-table cache

`FastChecker` holds, behind a `Mutex`, a cache tagged with the transaction time `t` of the last commit it was notified of: decoded `Sig`s by Signature, `Table`s by closed Context, and the `≤` closure. On `check_delta`, if `view.last_commit() ≠ t`, the cache is cleared (a commit it was not told about happened: another checker, a race between notification and the next writer, or a restart). Entries for Signatures and Contexts in `affected` are computed from the post-delta view and not stored. On `committed(result)` (the new store requirement "Checker sees the commits it builds on"), the FastChecker evicts the entries of the commit's affected set, clears the `≤` closure if a `sub_of` or `refines` Link was touched, and sets `t = result.tx`. This needs two additions to `metastrudel-core`: `PostDeltaView::last_commit()` and `Checker::committed(&self, &CommitResult)` with a default no-op.

<option id="notify-and-tag" outcome="chosen">

Notification after apply, with the last-commit tag as a fallback that empties the cache.

</option>

<option id="no-cache" outcome="rejected">

Decode every affected Signature on every commit. Simple, but a Signature with many conforming Contexts is decoded once per Context per commit.

</option>

<option id="tx-range-scan" outcome="deferred">

Ask the store what changed since `t` through a transaction-time range scan. That index arrives at M3; revisit then.

</option>

### D10. metastrudel-ref, format 2 and the test vectors

- **Format 2** is format 1 with optional entries. A request may name `"checker": "none" | "fast"` (default `none`) and, per commit, `"typed"` queries (`name`, `context`, `term`, `type`) and `"matches"` queries (`name`, `pattern`, `input`), and ask for `"affected"`. A reply adds, per commit, the query answers (`true`/`false`; `match`/`nomatch`/`invalid`) and the affected set of the commit's candidate (when the kernel accepted it). The harness reads formats 1 and 2. `add-query-engine` also defines format 2 entries; both changes add optional entries, so they merge into one format 2 (open question 3).
- **Corpus.** `testvectors/v1/` is regenerated for the M1 prelude (format 1, checker `none`), because scans over Root or LinkType now return ids 29–33. Typing vectors go to `testvectors/v2/typing/<requirement>/<scenario>.json`, plus `testvectors/v2/typing/coverage/` for mutation survivors.
- **Replay.** The store conformance suite replays only checker-`none` vectors (it cannot depend on `metastrudel-types`). `metastrudel-types` replays the `fast` vectors against `metastrudel-store-mem`, a dev-dependency.
- **Generators.** Proptest sequences of ≤ 10 commits of ≤ 20 ops from the prelude, over a fixed vocabulary of ≤ 3 Signatures, ≤ 2 Parameters, ≤ 6 types, ≤ 4 link types and ≤ 3 Contexts, that cover every typing rule, extension cycles, rebinding, conflicting and resolving `sub_of` changes, refinements of every predicate form, and Membership in and out. Patterns are generated from the grammar with near-miss mutations. The run reports the share of accepted commits (≥ 30%) and the hits per typing rule id (each ≥ 1).
- **Model check.** `metastrudel-ref check-small --typing` enumerates every graph reachable with ≤ 6 client Elements over that vocabulary and every delta of ≤ 2 ops, and checks `affected_complete` and `fastcheck_preserves_typedwf` by evaluation, before their proofs land. `--disable-affected <clause>` must make it fail, for each clause of D5.

### D11. Verification mapping

| Theorem or test | Verifies |
|---|---|
| `fastcheck_open_silent` | Closed contexts are the only typed contexts |
| `decodeSig_sound` | Signature view |
| `conforms_antitone`, `closure_mono` | Signature extension |
| `binding_check_iff` | Parameters and bindings |
| `typed_check_iff`, `typed_sub` | Derived typing |
| `ruleTable_union` | Rule applicability |
| `ruleConflict_check_iff`, `foreignParameter_check_iff` | Rule conflicts, Foreign parameters |
| `allowedType_check_iff`, `domain_check_iff`, `range_check_iff`, `card_check_iff`, `memberCard_check_iff` | the requirement of the same name |
| `prelude_wf`, `metaShape_check_iff` | Refinement predicates, kernel Prelude and Meta link shapes |
| `typed_check_iff`, `refined_sub` | Value refinement semantics |
| `refinement_check_iff` | Refinement well-formedness |
| `parse_size`, `match_iff`, `pderiv_bound` | Pattern syntax, Pattern matching |
| `conforms_check_iff`, `sigConsistent_check_iff`, `refinementsOk_check_iff` | Conformance |
| `affected_complete`, `refinement_untouched` | Affected contexts |
| `fastcheck_sound`, `fastcheck_exact`, `fastcheck_preserves_typedwf` | FastChecker verdict |
| `prelude_typedwf`, `commitChecked_typedwf` | Reachable graphs are typed-well-formed |
| `fastcheck_source`, `commitChecked_kernel_first` | Typing violations |

Below proof level, and why: External predicates without an ElpiChecker (unit `#guard`s, since M1 has no stored form); FastChecker in Rust, Rule table cache, Typing reference and differential testing, Closing and opening a context, Rebinding a parameter (differential, because they are about the Rust implementation or follow from the proved laws); the pattern cost bound and the cache's handling of unseen commits (integration, because they are about time and concurrency); Checker sees the commits it builds on (integration, about the Rust commit driver).

## Risks / Trade-offs

- **[`affected_complete` is a long proof]** → It touches every rule's dependencies. It may land as a tracked `sorry` (task 6.3), with `lean/.sorry-baseline` raised by one and the reason recorded; `check-small --typing` and the differential tests check it on every commit meanwhile. `pderiv_bound` may do the same (task 2.3). No other `sorry` is allowed.
- **[A `sub_of` change re-judges many Contexts]** → Clause 5 of D5 is wide by design. Accepted for M1; the Rust optimisation of D7 and fan-in statistics can narrow the work later without changing the specification.
- **[The prelude grows]** → `prelude.json`, `prelude_wf`, the Rust prelude table and every scan vector over Root change. Regenerated in task 3.2; the M0 differential suite re-runs on the new corpus.
- **[Format 2 is defined by two changes]** → `add-query-engine` defines format 2 history and query entries. Both are additive; the second change to land merges its entries into the same format and runs both corpora (open question 3).
- **[Rule conflicts judge the type order, not instances]** → Two types with no common subtype conflict even when a client means to add one later (ADR 0036). Documented in `tg.md/typing-rules.md`.
- **[The list-based reference is slow on typing]** → Proptest sizes are bounded (D10); large Signatures and fan-in are covered by Rust-only integration tests.

## Migration Plan

- `metastrudel-core`: `Violation.rule` becomes `Rule::{Kernel(RuleId), Typing(TypingRuleId)}`; `Checker` gains `committed` (default no-op) and `PostDeltaView` gains `last_commit()`; the prelude table and `meta-shape` gain the predicate Link types; `pattern` is a new module. Every caller is in this workspace (conformance suite, store-mem, ref-bridge, xtask) and is updated in task 8.1.
- `NoopChecker` stays, for stores that do not type-check and for the store conformance suite.
- There is no persisted data before M5, so no existing store needs a typing check. A durable store (M5) that turns the FastChecker on over existing data must run a full `TypedWF` check first; M5 owns that.
- Rollback means reverting the change and regenerating the corpus.

## Open Questions

1. Membership fan-in statistics (predesign §6.3) for planning the D7 optimisation: needed only if benchmarks show the per-Context judgment is too slow.
2. Whether a Signature should re-declare or bind an extended Signature's Parameters on its `extends` Link (predesign §5.3). M1 inherits them; a later change can add Bindings on `extends` with a `meta-shape` row.
3. One format 2 with `add-query-engine`: whichever change lands second merges its optional entries into the other's definition.
4. ADRs 0035–0039 are `proposed` until task 0.1.

## Cross-change note: vector format 2

`add-typing` (M1) and `add-query-engine` (M3) both add entries to the vector format. Both only add optional entries, so they share one **format 2** in `testvectors/v2/`: whichever change lands first introduces format 2, and the second adds its optional entries to it without a new version. `add-persistent-stores` (M5) uses format 3.
