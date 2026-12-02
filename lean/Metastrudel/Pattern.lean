/-!
# Patterns

The one pattern dialect of design D6 ([[tg.md/adr/0038-one-pattern-dialect]]):
the core terms `Re`, their language `Matches`, Antimirov partial derivatives
`pd`, and the matcher `matchB`.
-/
namespace Metastrudel
namespace Pattern

/-! ## Core terms and their language -/

/-- The expanded core of a pattern. `chars neg ranges` is one position: a
literal, `.` (`chars true []`), a set or a shorthand. -/
inductive Re where
  | empty
  | eps
  | chars (neg : Bool) (ranges : List (Char × Char))
  | alt (r s : Re)
  | cat (r s : Re)
  | star (r : Re)
  deriving DecidableEq, Repr, Inhabited

/-- Whether `c` lies in one of the ranges, flipped by `neg`. -/
def inSet (neg : Bool) (ranges : List (Char × Char)) (c : Char) : Bool :=
  (ranges.any fun (lo, hi) => decide (lo ≤ c) && decide (c ≤ hi)) != neg

/-- The usual inductive language of a core term, over Unicode scalar values. -/
inductive Matches : Re → List Char → Prop
  | eps : Matches .eps []
  | chars {neg ranges c} : inSet neg ranges c = true → Matches (.chars neg ranges) [c]
  | altL {r s w} : Matches r w → Matches (.alt r s) w
  | altR {r s w} : Matches s w → Matches (.alt r s) w
  | cat {r s u v} : Matches r u → Matches s v → Matches (.cat r s) (u ++ v)
  | starNil {r} : Matches (.star r) []
  | starCons {r u v} : Matches r u → Matches (.star r) v → Matches (.star r) (u ++ v)

/-- Positions of a core term: its `chars` occurrences. -/
def positions : Re → Nat
  | .empty | .eps => 0
  | .chars .. => 1
  | .alt r s | .cat r s => positions r + positions s
  | .star r => positions r

def nullable : Re → Bool
  | .empty | .chars .. => false
  | .eps | .star _ => true
  | .alt r s => nullable r || nullable s
  | .cat r s => nullable r && nullable s

/-- Antimirov's partial derivative of a term by one scalar value. -/
def pd (c : Char) : Re → List Re
  | .empty | .eps => []
  | .chars neg ranges => if inSet neg ranges c then [.eps] else []
  | .alt r s => pd c r ++ pd c s
  | .cat r s => (pd c r).map (.cat · s) ++ (if nullable r then pd c s else [])
  | .star r => (pd c r).map (.cat · (.star r))

/-- Duplicate removal on a list of terms (keeps the last occurrence). -/
def dedup : List Re → List Re
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- One matcher step: the partial derivatives of every held term, without duplicates. -/
def step (D : List Re) (c : Char) : List Re := dedup (D.flatMap (pd c))

/-- The set of partial derivatives held after reading a word. -/
def pdWord (s : List Char) (r : Re) : List Re := s.foldl step [r]

/-- The matcher: some held derivative is nullable once the whole value is read. -/
def matchB (r : Re) (s : List Char) : Bool := (pdWord s r).any nullable

/-! ## Surface syntax and the parser -/

/-- A parsed pattern before expansion. `one` is a literal, `.`, a set or a
shorthand; `between a n k` is `a{n,n+k}`. -/
inductive Pat where
  | one (neg : Bool) (ranges : List (Char × Char))
  | eps
  | alt (a b : Pat)
  | cat (a b : Pat)
  | star (a : Pat)
  | plus (a : Pat)
  | opt (a : Pat)
  | exactly (a : Pat) (n : Nat)
  | atLeast (a : Pat) (n : Nat)
  | between (a : Pat) (n k : Nat)
  deriving Repr, Inhabited

/-- The syntax count of design D6: 1 per literal, `.`, set or shorthand; sums
for `|` and concatenation; `*` and `?` keep it; `+` doubles it; `{n}` times n,
`{n,}` times n + 1, `{n,m}` times m. -/
def Pat.count : Pat → Nat
  | .one .. => 1
  | .eps => 0
  | .alt a b | .cat a b => a.count + b.count
  | .star a | .opt a => a.count
  | .plus a => 2 * a.count
  | .exactly a n => n * a.count
  | .atLeast a n => (n + 1) * a.count
  | .between a n k => (n + k) * a.count

/-- `power r n` is rⁿ (`eps` for n = 0). -/
def power (r : Re) : Nat → Re
  | 0 => .eps
  | n + 1 => .cat r (power r n)

/-- Expansion into the core: `r+ = r r*`, `r? = r | ε`, `r{n} = rⁿ`,
`r{n,} = rⁿ r*`, `r{n,m} = rⁿ (r?)^(m−n)`. -/
def Pat.expand : Pat → Re
  | .one neg rs => .chars neg rs
  | .eps => .eps
  | .alt a b => .alt a.expand b.expand
  | .cat a b => .cat a.expand b.expand
  | .star a => .star a.expand
  | .plus a => .cat a.expand (.star a.expand)
  | .opt a => .alt a.expand .eps
  | .exactly a n => power a.expand n
  | .atLeast a n => .cat (power a.expand n) (.star a.expand)
  | .between a n k => .cat (power a.expand n) (power (.alt a.expand .eps) k)

/-- Characters that are not literals outside a set. -/
def isMeta (c : Char) : Bool :=
  c == '\\' || c == '.' || c == '|' || c == '*' || c == '+' || c == '?' || c == '(' ||
  c == ')' || c == '[' || c == ']' || c == '{' || c == '}' || c == '^' || c == '$'

/-- The character an escape `\e` stands for, if `e` is an escapable character. -/
def escLit (e : Char) : Option Char :=
  if e == 'n' then some '\n' else if e == 't' then some '\t' else if e == 'r' then some '\r'
  else if isMeta e || e == '-' then some e else none

/-- The ranges of the shorthands `\d`, `\w` and `\s`. -/
def shorthand (e : Char) : Option (List (Char × Char)) :=
  if e == 'd' then some [('0', '9')]
  else if e == 'w' then some [('A', 'Z'), ('a', 'z'), ('0', '9'), ('_', '_')]
  else if e == 's' then some [(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')]
  else none

/-- A decimal natural without leading zeros, at most 1,000. -/
def parseNum (cs : List Char) : Option (Nat × List Char) :=
  let (ds, rest) := cs.span Char.isDigit
  match ds with
  | [] => none
  | ['0'] => some (0, rest)
  | '0' :: _ => none
  | _ =>
    if ds.length > 4 then none
    else
      let n := ds.foldl (fun a d => 10 * a + (d.toNat - '0'.toNat)) 0
      if n ≤ 1000 then some (n, rest) else none

/-- An optional quantifier after an atom (at most one). -/
def quant (a : Pat) : List Char → Option (Pat × List Char)
  | '*' :: cs => some (.star a, cs)
  | '+' :: cs => some (.plus a, cs)
  | '?' :: cs => some (.opt a, cs)
  | '{' :: cs =>
    match parseNum cs with
    | some (n, '}' :: cs) => some (.exactly a n, cs)
    | some (n, ',' :: '}' :: cs) => some (.atLeast a n, cs)
    | some (n, ',' :: cs) =>
      match parseNum cs with
      | some (m, '}' :: cs) => if n ≤ m then some (.between a n (m - n), cs) else none
      | _ => none
    | _ => none
  | cs => some (a, cs)

/-- One set character `c`: anything but `\ [ ] -`, or an escape. -/
def setChar : List Char → Option (Char × List Char)
  | '\\' :: e :: cs => (escLit e).map (·, cs)
  | c :: cs => if c == '\\' || c == '[' || c == ']' || c == '-' then none else some (c, cs)
  | [] => none

/-- The items of a set up to its `]`, at least one; fuel bounds the loop. -/
def setItems : Nat → List Char → List (Char × Char) → Option (List (Char × Char) × List Char)
  | 0, _, _ => none
  | _ + 1, ']' :: cs, acc => if acc.isEmpty then none else some (acc, cs)
  | f + 1, cs, acc =>
    match cs with
    | '\\' :: e :: rest =>
      match shorthand e with
      | some rs => setItems f rest (acc ++ rs)
      | none => range f cs acc
    | _ => range f cs acc
where
  range (f : Nat) (cs : List Char) (acc : List (Char × Char)) :
      Option (List (Char × Char) × List Char) :=
    match setChar cs with
    | none => none
    | some (lo, '-' :: r) =>
      match setChar r with
      | some (hi, r') => if lo ≤ hi then setItems f r' (acc ++ [(lo, hi)]) else none
      | none => none
    | some (lo, r) => setItems f r (acc ++ [(lo, lo)])

/-- A set `[...]` or `[^...]`, after its `[`. -/
def parseSet (cs : List Char) : Option (Pat × List Char) :=
  match cs with
  | '^' :: rest => (setItems (rest.length + 1) rest []).map fun (rs, r) => (.one true rs, r)
  | _ => (setItems (cs.length + 1) cs []).map fun (rs, r) => (.one false rs, r)

/-- Concatenation of a list of factors (`eps` when empty). -/
def mkCat : List Pat → Pat
  | [] => .eps
  | [a] => a
  | a :: as => .cat a (mkCat as)

mutual
/-- `alt := cat ('|' cat)*`. -/
def pAlt : Nat → List Char → Option (Pat × List Char)
  | 0, _ => none
  | f + 1, cs =>
    match pCat f cs [] with
    | some (a, rest) => pAltTail f a rest
    | none => none

def pAltTail : Nat → Pat → List Char → Option (Pat × List Char)
  | 0, _, _ => none
  | f + 1, acc, '|' :: cs =>
    match pCat f cs [] with
    | some (b, rest) => pAltTail f (.alt acc b) rest
    | none => none
  | _ + 1, acc, cs => some (acc, cs)

/-- `cat := rep*`, stopping before `|`, `)` or the end. -/
def pCat : Nat → List Char → List Pat → Option (Pat × List Char)
  | 0, _, _ => none
  | _ + 1, [], acc => some (mkCat acc.reverse, [])
  | _ + 1, '|' :: cs, acc => some (mkCat acc.reverse, '|' :: cs)
  | _ + 1, ')' :: cs, acc => some (mkCat acc.reverse, ')' :: cs)
  | f + 1, cs, acc =>
    match pAtom f cs with
    | some (a, rest) =>
      match quant a rest with
      | some (q, rest) => pCat f rest (q :: acc)
      | none => none
    | none => none

/-- `atom := lit | '.' | set | '(' alt ')' | esc`. -/
def pAtom : Nat → List Char → Option (Pat × List Char)
  | 0, _ => none
  | f + 1, '(' :: cs =>
    match pAlt f cs with
    | some (a, ')' :: rest) => some (a, rest)
    | _ => none
  | _ + 1, '.' :: cs => some (.one true [], cs)
  | _ + 1, '[' :: cs => parseSet cs
  | _ + 1, '\\' :: e :: cs =>
    match shorthand e with
    | some rs => some (.one false rs, cs)
    | none => (escLit e).map fun c => (.one false [(c, c)], cs)
  | _ + 1, c :: cs => if isMeta c then none else some (.one false [(c, c)], cs)
  | _ + 1, [] => none
end

/-- The surface parse of a pattern of at most 4,096 bytes, before the position
limit. The fuel, 4 · (length + 1), bounds the call depth: every call either
consumes a character or is one of at most three calls between two that do. -/
def parsePat (p : String) : Option Pat :=
  if p.utf8ByteSize > 4096 then none
  else
    let cs := p.toList
    match pAlt (4 * (cs.length + 1)) cs with
    | some (a, []) => some a
    | _ => none

/-- `parse p` is the expanded core of `p`, if `p` parses with at most 256 positions. -/
def parse (p : String) : Option Re :=
  match parsePat p with
  | some a => if a.count ≤ 256 then some a.expand else none
  | none => none

/-- Whether a value matches a pattern; `none` if the pattern does not parse. -/
def matchStr (p v : String) : Option Bool := (parse p).map (matchB · v.toList)

/-! ## Checks

One `#guard` per scenario of [[openspec:typing#Pattern syntax]] and
[[openspec:typing#Pattern matching]], one per grammar production, the
rejections and acceptances of task 2.2, and `positions` agreeing with the
syntax count on every pattern named here.
-/

/-- Whether a pattern parses. -/
def parses (p : String) : Bool := (parse p).isSome

/-- `positions` of the expansion equals the syntax count (true if `p` has no
surface parse at all). -/
def countAgrees (p : String) : Bool :=
  match parsePat p with
  | some a => positions a.expand == a.count
  | none => true

/-- The syntax count of a pattern, before the 256-position limit. -/
def syntaxCount (p : String) : Option Nat := (parsePat p).map Pat.count

/-- Matcher statistics: the answer, the number of steps (one `pd c` applied to
one held term) and the largest number of terms held. -/
def matchStats (r : Re) (s : List Char) : Bool × Nat × Nat :=
  let (D, n, m) := s.foldl (fun (D, n, m) c => let D' := step D c; (D', n + D.length, max m D'.length))
    ([r], 0, 1)
  (D.any nullable, n, m)

/-- Every pattern named in the checks below. -/
def guardPatterns : List String :=
  [ "[A-Z][a-z0-9_]{2,8}(\\.[a-z]+)*|-?\\d+", "^[a-z]+$", "^", "$", "\\^a\\$",
    "(abc){100}", "(a{200})+", "(a{100})+", "b", ".b.", ".", "..", "a.b", "a|", "a",
    "(a|a)*(a|a)*c", "\\1", "*?", "a*?", "a**", "a{2,1}", "a{1001}", "a{01}", "a{0}",
    "a{3}", "a{3,}", "a{2,5}", "a{1000}", "a*", "a+", "a?", "ab", "a|b", "(a)", "()", "",
    "[abc]", "[^abc]", "[a-z]", "[\\d\\w\\s]", "[\\]\\-]", "[^^]", "[$]", "[a-]", "[]", "[^]",
    "[z-a]", "\\d", "\\w", "\\s", "\\n\\t\\r", "\\.", "\\-", "-", "a)", "(a", "a{", "}", "]",
    "((((a))))", "a{2}{3}", "a^", "a$", "[a^]", "a{256}", "a{257}", "a{}", "a{,2}", "a{1,3}",
    String.ofList (List.replicate 4096 'a') ]

#guard guardPatterns.all countAgrees

/-! ### Pattern syntax -/

-- @tg: verifies:: [[openspec:typing#Pattern syntax#Supported constructs parse]] {level: unit}
#guard parses "[A-Z][a-z0-9_]{2,8}(\\.[a-z]+)*|-?\\d+"

-- @tg: verifies:: [[openspec:typing#Pattern syntax#Anchors are rejected]] {level: unit}
#guard !parses "^[a-z]+$" && !parses "^" && !parses "$" && !parses "a^" && !parses "a$"

-- @tg: verifies:: [[openspec:typing#Pattern syntax#Escaped anchors are literals]] {level: unit}
#guard matchStr "\\^a\\$" "^a$" == some true

-- @tg: verifies:: [[openspec:typing#Pattern syntax#Oversized repetition is rejected]] {level: unit}
#guard syntaxCount "(abc){100}" == some 300 && !parses "(abc){100}"

-- @tg: verifies:: [[openspec:typing#Pattern syntax#Repetition counts expanded positions]] {level: unit}
#guard syntaxCount "(a{200})+" == some 400 && !parses "(a{200})+" &&
  syntaxCount "(a{100})+" == some 200 && parses "(a{100})+" &&
  (parse "(a{100})+").map positions == some 200

/-! ### Rejections and acceptances -/

#guard !parses "\\1" && !parses "*?" && !parses "a*?" && !parses "a**" && !parses "a{2}{3}"
#guard !parses "a{2,1}" && !parses "a{1001}" && !parses "a{01}" && !parses "a{" && !parses "}"
#guard !parses "a)" && !parses "(a" && !parses "]" && !parses "[]" && !parses "[^]"
#guard !parses "[a-]" && !parses "[z-a]"
-- a bound needs a number on its left
#guard !parses "a{}" && !parses "a{,2}"
#guard parses "a{1000}" == false  -- 1,000 positions
#guard syntaxCount "a{1000}" == some 1000 && parses "a{256}" && !parses "a{257}"
#guard parses "(a{100})+" && parses "\\^a\\$"
#guard !parses (String.ofList (List.replicate 4097 'a'))  -- over 4,096 bytes
#guard (parsePat (String.ofList (List.replicate 4096 'a'))).isSome

/-! ### Grammar productions -/

-- lit, cat
#guard matchStr "ab" "ab" == some true && matchStr "ab" "a" == some false
-- '-' is a literal outside a set
#guard matchStr "-" "-" == some true
-- alt
#guard matchStr "a|b" "b" == some true && matchStr "a|b" "c" == some false
-- empty cat, empty group
#guard matchStr "" "" == some true && matchStr "()" "" == some true && matchStr "" "a" == some false
-- group
#guard matchStr "((((a))))" "a" == some true
-- quantifiers
#guard matchStr "a*" "" == some true && matchStr "a*" "aaa" == some true
#guard matchStr "a+" "" == some false && matchStr "a+" "aa" == some true
#guard matchStr "a?" "" == some true && matchStr "a?" "aa" == some false
#guard matchStr "a{0}" "" == some true && matchStr "a{3}" "aaa" == some true &&
  matchStr "a{3}" "aa" == some false
#guard matchStr "a{3,}" "aa" == some false && matchStr "a{3,}" "aaaaa" == some true
#guard matchStr "a{2,5}" "a" == some false && matchStr "a{2,5}" "aaaa" == some true &&
  matchStr "a{2,5}" "aaaaaa" == some false
-- the upper bound is `m`, not the `m - n` extra copies alone
#guard matchStr "a{2,5}" "aaaaa" == some true && matchStr "a{1,3}" "aaa" == some true &&
  matchStr "a{1,3}" "aaaa" == some false
-- sets: items, ranges, negation, shorthands and escapes inside, literal `^` not first, `$`
#guard matchStr "[abc]" "b" == some true && matchStr "[abc]" "d" == some false
#guard matchStr "[^abc]" "d" == some true && matchStr "[^abc]" "a" == some false
#guard matchStr "[a-z]" "q" == some true && matchStr "[a-z]" "Q" == some false
#guard matchStr "[\\d\\w\\s]" "_" == some true && matchStr "[\\d\\w\\s]" "\t" == some true &&
  matchStr "[\\d\\w\\s]" "-" == some false
#guard matchStr "[\\]\\-]" "]" == some true && matchStr "[\\]\\-]" "-" == some true
#guard matchStr "[^^]" "^" == some false && matchStr "[^^]" "a" == some true
#guard matchStr "[a^]" "^" == some true && matchStr "[$]" "$" == some true
-- shorthands and escapes outside a set
#guard matchStr "\\d" "7" == some true && matchStr "\\d" "a" == some false
#guard matchStr "\\w" "Z" == some true && matchStr "\\w" "-" == some false
#guard matchStr "\\s" " " == some true && matchStr "\\s" "\r" == some true
#guard matchStr "\\n\\t\\r" "\n\t\r" == some true
#guard matchStr "\\." "." == some true && matchStr "\\." "a" == some false
#guard matchStr "\\-" "-" == some true

/-! ### Pattern matching -/

-- @tg: verifies:: [[openspec:typing#Pattern matching#Whole-value match]] {level: unit}
#guard matchStr "b" "abc" == some false && matchStr ".b." "abc" == some true

-- @tg: verifies:: [[openspec:typing#Pattern matching#Unicode scalar values]] {level: unit}
#guard "é".utf8ByteSize == 2 &&
  matchStr "." "é" == some true && matchStr ".." "é" == some false

-- @tg: verifies:: [[openspec:typing#Pattern matching#Dot matches line feed]] {level: unit}
#guard matchStr "a.b" "a\nb" == some true && matchStr "." "\r" == some true

-- @tg: verifies:: [[openspec:typing#Pattern matching#Empty alternative]] {level: unit}
#guard matchStr "a|" "" == some true && matchStr "a" "" == some false

-- @tg: verifies:: [[openspec:typing#Pattern matching#Pathological pattern stays linear]] {level: unit}
#guard
  match parse "(a|a)*(a|a)*c" with
  | some r =>
    let s := List.replicate 100000 'a' ++ ['b']
    let (b, steps, held) := matchStats r s
    b == false && b == matchB r s && held ≤ positions r + 1 &&
      steps ≤ 100001 * (positions r + 1)
  | none => false

/-! ## Matching agrees with the language -/

theorem nullable_sound (r : Re) (h : nullable r = true) : Matches r [] := by
  induction r with
  | empty => simp [nullable] at h
  | eps => exact .eps
  | chars => simp [nullable] at h
  | alt r s ihr ihs =>
    simp only [nullable, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .altL (ihr h)
    · exact .altR (ihs h)
  | cat r s ihr ihs =>
    simp only [nullable, Bool.and_eq_true] at h
    exact Matches.cat (u := []) (v := []) (ihr h.1) (ihs h.2)
  | star r _ => exact .starNil

theorem nullable_complete {r : Re} {w : List Char} (h : Matches r w) : w = [] → nullable r = true := by
  induction h with
  | eps => intro; rfl
  | chars => intro h; cases h
  | altL _ ih => intro hw; simp [nullable, ih hw]
  | altR _ ih => intro hw; simp [nullable, ih hw]
  | cat _ _ ihu ihv =>
    intro hw
    rw [List.append_eq_nil_iff] at hw
    simp [nullable, ihu hw.1, ihv hw.2]
  | starNil => intro; rfl
  | starCons => intro; rfl

theorem nullable_iff (r : Re) : nullable r = true ↔ Matches r [] :=
  ⟨nullable_sound r, fun h => nullable_complete h rfl⟩

/-- A derivation of `c :: w` passes through some partial derivative by `c`. -/
theorem pd_complete {r : Re} {v : List Char} (h : Matches r v) :
    ∀ c w, v = c :: w → ∃ t ∈ pd c r, Matches t w := by
  induction h with
  | eps => intro c w hv; cases hv
  | @chars neg rs c' hin =>
    intro c w hv
    simp only [List.cons.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨.eps, by simp [pd, hin], .eps⟩
  | altL _ ih =>
    intro c w hv
    obtain ⟨t, ht, hm⟩ := ih c w hv
    exact ⟨t, by simp [pd, ht], hm⟩
  | altR _ ih =>
    intro c w hv
    obtain ⟨t, ht, hm⟩ := ih c w hv
    exact ⟨t, by simp [pd, ht], hm⟩
  | @cat r s u v hu hv ihu ihv =>
    intro c w huv
    cases u with
    | nil =>
      obtain ⟨t, ht, hm⟩ := ihv c w huv
      exact ⟨t, by simp [pd, nullable_complete hu rfl, ht], hm⟩
    | cons c' u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      obtain ⟨x, hx, hm⟩ := ihu c' u' rfl
      exact ⟨.cat x s, by simp only [pd, List.mem_append, List.mem_map]; exact .inl ⟨x, hx, rfl⟩,
        .cat hm hv⟩
  | starNil => intro c w hv; cases hv
  | @starCons r u v hu hv ihu ihv =>
    intro c w huv
    cases u with
    | nil => exact ihv c w huv
    | cons c' u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      obtain ⟨x, hx, hm⟩ := ihu c' u' rfl
      exact ⟨.cat x (.star r), by simp only [pd, List.mem_map]; exact ⟨x, hx, rfl⟩, .cat hm hv⟩

/-- A word matched by a partial derivative by `c`, prefixed by `c`, is matched by the term. -/
theorem pd_sound (r : Re) : ∀ c t w, t ∈ pd c r → Matches t w → Matches r (c :: w) := by
  induction r with
  | empty => intro c t w ht; simp [pd] at ht
  | eps => intro c t w ht; simp [pd] at ht
  | chars neg rs =>
    intro c t w ht hm
    simp only [pd] at ht
    split at ht
    · next hin =>
      simp only [List.mem_singleton] at ht
      subst ht
      cases hm
      exact .chars hin
    · simp at ht
  | alt r s ihr ihs =>
    intro c t w ht hm
    simp only [pd, List.mem_append] at ht
    rcases ht with ht | ht
    · exact .altL (ihr c t w ht hm)
    · exact .altR (ihs c t w ht hm)
  | cat r s ihr ihs =>
    intro c t w ht hm
    simp only [pd, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨x, hx, rfl⟩ | ht
    · cases hm with
      | cat hu hv => exact Matches.cat (ihr c x _ hx hu) hv
    · split at ht
      · next hn => exact Matches.cat (u := []) (nullable_sound r hn) (ihs c t w ht hm)
      · simp at ht
  | star r ihr =>
    intro c t w ht hm
    simp only [pd, List.mem_map] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    cases hm with
    | cat hu hv => exact Matches.starCons (ihr c x _ hx hu) hv

theorem mem_dedup {x : Re} {l : List Re} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split
    · next hy => rw [ih]; constructor
                 · exact List.mem_cons_of_mem y
                 · intro h; rcases List.mem_cons.1 h with rfl | h
                   · exact hy
                   · exact h
    · simp [ih]

theorem nodup_dedup (l : List Re) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split
    · exact ih
    · next hy => exact List.nodup_cons.2 ⟨fun h => hy (mem_dedup.1 h), ih⟩

theorem exists_step (D : List Re) (c : Char) (w : List Char) :
    (∃ t ∈ step D c, Matches t w) ↔ ∃ t ∈ D, Matches t (c :: w) := by
  simp only [step, mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨t, ⟨u, hu, ht⟩, hm⟩
    exact ⟨u, hu, pd_sound u c t w ht hm⟩
  · rintro ⟨u, hu, hm⟩
    obtain ⟨t, ht, hm'⟩ := pd_complete hm c w rfl
    exact ⟨t, ⟨u, hu, ht⟩, hm'⟩

theorem exists_fold (s : List Char) :
    ∀ D : List Re, (∃ t ∈ s.foldl step D, Matches t []) ↔ ∃ t ∈ D, Matches t s := by
  induction s with
  | nil => intro D; simp
  | cons c s ih => intro D; rw [List.foldl_cons, ih, exists_step]

-- @tg: verifies:: [[openspec:typing#Pattern matching]] {level: proof}
/-- The Antimirov matcher decides the inductive language. -/
theorem match_iff (r : Re) (s : List Char) : matchB r s = true ↔ Matches r s := by
  unfold matchB pdWord
  rw [List.any_eq_true]
  simp only [nullable_iff]
  rw [exists_fold]
  simp

/-! ## Antimirov's bound -/

/-- Antimirov's set of partial derivatives by nonempty words, as a list with
one entry per position (`cat` terms are kept as built, so no canonicalisation
such as ε·r = r is needed). -/
def pdPlus : Re → List Re
  | .empty | .eps => []
  | .chars .. => [.eps]
  | .alt r s => pdPlus r ++ pdPlus s
  | .cat r s => (pdPlus r).map (.cat · s) ++ pdPlus s
  | .star r => (pdPlus r).map (.cat · (.star r))

theorem length_pdPlus (r : Re) : (pdPlus r).length = positions r := by
  induction r <;> simp [pdPlus, positions, *]

theorem pd_sub (c : Char) (r : Re) : ∀ t ∈ pd c r, t ∈ pdPlus r := by
  induction r with
  | empty | eps => simp [pd]
  | chars neg rs => intro t ht; simp only [pd] at ht; split at ht <;> simp_all [pdPlus]
  | alt r s ihr ihs =>
    intro t ht
    simp only [pd, List.mem_append] at ht
    simp only [pdPlus, List.mem_append]
    rcases ht with ht | ht
    · exact .inl (ihr t ht)
    · exact .inr (ihs t ht)
  | cat r s ihr ihs =>
    intro t ht
    simp only [pd, List.mem_append, List.mem_map] at ht
    simp only [pdPlus, List.mem_append, List.mem_map]
    rcases ht with ⟨x, hx, rfl⟩ | ht
    · exact .inl ⟨x, ihr x hx, rfl⟩
    · split at ht
      · exact .inr (ihs t ht)
      · simp at ht
  | star r ihr =>
    intro t ht
    simp only [pd, List.mem_map] at ht
    simp only [pdPlus, List.mem_map]
    obtain ⟨x, hx, rfl⟩ := ht
    exact ⟨x, ihr x hx, rfl⟩

/-- Antimirov's closure: a partial derivative of a member of `pdPlus r` is a member. -/
theorem pdPlus_closed (r : Re) : ∀ t ∈ pdPlus r, ∀ c, ∀ u ∈ pd c t, u ∈ pdPlus r := by
  induction r with
  | empty | eps => simp [pdPlus]
  | chars neg rs => intro t ht c u hu; simp only [pdPlus, List.mem_singleton] at ht; subst ht; simp [pd] at hu
  | alt r s ihr ihs =>
    intro t ht c u hu
    simp only [pdPlus, List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact .inl (ihr t ht c u hu)
    · exact .inr (ihs t ht c u hu)
  | cat r s ihr ihs =>
    intro t ht c u hu
    simp only [pdPlus, List.mem_append, List.mem_map] at ht ⊢
    rcases ht with ⟨x, hx, rfl⟩ | ht
    · simp only [pd, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨y, hy, rfl⟩ | hu
      · exact .inl ⟨y, ihr x hx c y hy, rfl⟩
      · split at hu
        · exact .inr (pd_sub c s u hu)
        · simp at hu
    · exact .inr (ihs t ht c u hu)
  | star r ihr =>
    intro t ht c u hu
    simp only [pdPlus, List.mem_map] at ht ⊢
    obtain ⟨x, hx, rfl⟩ := ht
    simp only [pd, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨y, hy, rfl⟩ | hu
    · exact ⟨y, ihr x hx c y hy, rfl⟩
    · split at hu
      · simp only [List.mem_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        exact ⟨y, pd_sub c r y hy, rfl⟩
      · simp at hu

theorem step_inv (r : Re) (D : List Re) (hD : ∀ t ∈ D, t ∈ pdPlus r) (c : Char) :
    (step D c).Nodup ∧ ∀ u ∈ step D c, u ∈ pdPlus r := by
  refine ⟨nodup_dedup _, fun u hu => ?_⟩
  simp only [step, mem_dedup, List.mem_flatMap] at hu
  obtain ⟨t, ht, hu⟩ := hu
  exact pdPlus_closed r t (hD t ht) c u hu

theorem fold_inv (r : Re) (s : List Char) :
    ∀ D : List Re, D.Nodup → (∀ t ∈ D, t ∈ pdPlus r) →
      (s.foldl step D).Nodup ∧ ∀ u ∈ s.foldl step D, u ∈ pdPlus r := by
  induction s with
  | nil => intro D hn hD; exact ⟨hn, hD⟩
  | cons c s ih =>
    intro D _ hD
    obtain ⟨hn', hD'⟩ := step_inv r D hD c
    exact ih _ hn' hD'

-- @tg: verifies:: [[openspec:typing#Pattern matching]] {level: proof}
/-- Antimirov's bound: the matcher never holds more than positions + 1 terms. -/
theorem pderiv_bound (r : Re) : ∀ s, (pdWord s r).length ≤ positions r + 1 := by
  intro s
  cases s with
  | nil => simp [pdWord]
  | cons c s =>
    have h1 : ∀ u ∈ step [r] c, u ∈ pdPlus r := by
      intro u hu
      simp only [step, mem_dedup, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
      exact pd_sub c r u hu
    obtain ⟨hn, hsub⟩ := fold_inv r s (step [r] c) (nodup_dedup _) h1
    have := List.Nodup.length_le_of_subset hn hsub
    simp only [pdWord, List.foldl_cons]
    rw [length_pdPlus] at this
    omega

/-! ## Positions of a parsed pattern -/

theorem positions_power (r : Re) (n : Nat) : positions (power r n) = n * positions r := by
  induction n with
  | zero => simp [power, positions]
  | succ n ih => simp only [power, positions, ih, Nat.succ_mul]; omega

/-- `positions` of the expanded core equals the syntax count of design D6. -/
theorem positions_expand (a : Pat) : positions a.expand = a.count := by
  induction a with
  | one => rfl
  | eps => rfl
  | alt a b iha ihb => simp [Pat.expand, Pat.count, positions, iha, ihb]
  | cat a b iha ihb => simp [Pat.expand, Pat.count, positions, iha, ihb]
  | star a ih => simp [Pat.expand, Pat.count, positions, ih]
  | plus a ih => simp only [Pat.expand, Pat.count, positions, ih]; omega
  | opt a ih => simp [Pat.expand, Pat.count, positions, ih]
  | exactly a n ih => simp [Pat.expand, Pat.count, positions_power, ih]
  | atLeast a n ih =>
    simp only [Pat.expand, Pat.count, positions, positions_power, ih, Nat.succ_mul]
  | between a n k ih =>
    simp only [Pat.expand, Pat.count, positions, positions_power, ih, Nat.add_mul, Nat.add_zero]

-- @tg: verifies:: [[openspec:typing#Pattern syntax]] {level: proof}
/-- A parsed pattern has at most 256 positions in its expanded core. -/
theorem parse_size (p : String) (r : Re) : parse p = some r → positions r ≤ 256 := by
  unfold parse
  split
  · next a _ =>
    split
    · next h => intro hr; cases hr; rw [positions_expand]; exact h
    · intro hr; cases hr
  · intro hr; cases hr

end Pattern
end Metastrudel
