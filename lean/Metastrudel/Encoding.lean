import Metastrudel.Kernel

/-!
# Encodings

Two encodings (ADR 0025, design D5):

* the **identity encoding `metastrudel/v1`**: the bytes that are hashed into
  content ids (ids, Values, Terms, key entries). It never changes.
* the **storage encoding `0x01`**: the canonical bytes of a stored version.

Every encoder has a parser, and each pair satisfies two laws, which compose:

* round trip: `dec (enc x ++ r) = some (x, r)` for an in-bounds `x`;
* canonicity: `dec b = some (x, r) → enc x ++ r = b ∧ ok x`.

Together they make the encodings prefix-free, which gives
`identityBytes_injective`.
-/
namespace Metastrudel

abbrev Bytes := List UInt8

/-- A parser over a byte list. -/
abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

/-- Round trip of a parser against an encoder, for inputs satisfying `ok`. -/
def RoundTrip {α} (enc : α → Bytes) (dec : Parser α) (ok : α → Prop) : Prop :=
  ∀ x r, ok x → dec (enc x ++ r) = some (x, r)

/-- Canonicity: whatever a parser accepts is exactly the encoding of what it returns. -/
def Canon {α} (enc : α → Bytes) (dec : Parser α) (ok : α → Prop) : Prop :=
  ∀ b x r, dec b = some (x, r) → enc x ++ r = b ∧ ok x

theorem prefixFree_of {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (rt : RoundTrip enc dec ok) {a b : α} {r₁ r₂ : Bytes} (ha : ok a) (hb : ok b)
    (h : enc a ++ r₁ = enc b ++ r₂) : a = b ∧ r₁ = r₂ := by
  have h1 := rt a r₁ ha
  rw [h, rt b r₂ hb] at h1
  cases h1; exact ⟨rfl, rfl⟩

/-! ## Fixed-width big-endian naturals -/

def natBE : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k) :: natBE k (n % 256 ^ k)

/-- The compiled form of `natBE`: one shift per byte instead of a power of
256 at every step (`natBE_eq_fast`, a `csimp` lemma). -/
def natBEFast : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n >>> (8 * k)) :: natBEFast k n

theorem natBEFast_mod : ∀ (k n : Nat), natBEFast k (n % 256 ^ k) = natBEFast k n := by
  intro k
  suffices h : ∀ j, j ≤ k → ∀ n, natBEFast j (n % 256 ^ k) = natBEFast j n from fun n => h k (Nat.le_refl _) n
  intro j
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro hj n
    simp only [natBEFast, ih (by omega)]
    congr 1
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    have h256 : (2:Nat) ^ (8 * j) = 256 ^ j := by rw [Nat.pow_mul]
    rw [h256]
    have hk : 256 ^ k = 256 ^ j * (256 * 256 ^ (k - j - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [hk, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- `natBE` runs as `natBEFast`. -/
@[csimp] theorem natBE_eq_fast : @natBE = @natBEFast := by
  funext k n
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [natBE, natBEFast, ih, natBEFast_mod]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

def readNat : Nat → Parser Nat
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => match readNat k bs with
    | some (n, r) => some (b.toNat * 256 ^ k + n, r)
    | none => none

theorem readNat_natBE : ∀ (k n : Nat) (r : Bytes), n < 256 ^ k →
    readNat k (natBE k n ++ r) = some (n, r)
  | 0, n, r, h => by simp [Nat.pow_zero] at h; subst h; rfl
  | k + 1, n, r, h => by
    have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hq : n / 256 ^ k < 256 := by
      rw [Nat.div_lt_iff_lt_mul hp]; rw [Nat.pow_succ] at h; rw [Nat.mul_comm]; exact h
    simp only [natBE, List.cons_append, readNat]
    rw [readNat_natBE k _ r (Nat.mod_lt _ hp)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    have : (UInt8.ofNat (n / 256 ^ k)).toNat = n / 256 ^ k := by
      simp; omega
    rw [this, Nat.mul_comm]; exact Nat.div_add_mod n (256 ^ k)

theorem natBE_readNat : ∀ (k : Nat) (b : Bytes) (n : Nat) (r : Bytes),
    readNat k b = some (n, r) → natBE k n ++ r = b ∧ n < 256 ^ k
  | 0, b, n, r, h => by simp [readNat] at h; obtain ⟨rfl, rfl⟩ := h; simp [natBE]
  | k + 1, [], n, r, h => by simp [readNat] at h
  | k + 1, x :: b, n, r, h => by
    simp only [readNat] at h
    split at h
    · rename_i m r' hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨he, hlt⟩ := natBE_readNat k b m _ hm
      have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
      have hx : x.toNat < 256 := x.toNat_lt
      have hdiv : (x.toNat * 256 ^ k + m) / 256 ^ k = x.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hmod : (x.toNat * 256 ^ k + m) % 256 ^ k = m := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      refine ⟨?_, ?_⟩
      · simp only [natBE, hdiv, hmod, List.cons_append, he, UInt8.ofNat_toNat]
      · have : x.toNat * 256 ^ k ≤ 255 * 256 ^ k := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.pow_succ]; omega
    · simp at h

theorem natBE_length : ∀ k n, (natBE k n).length = k
  | 0, _ => rfl
  | k + 1, _ => by simp [natBE, natBE_length k]

/-! ## Signed integers in two's complement

Widths are 64 (`Int`, `Time`, `Duration`, timestamps) and 128 (the Dec
mantissa). `half w = 2^(w-1)` and `full w = 2^w`, as naturals. -/

def half (w : Nat) : Nat := 2 ^ (w - 1)
def full (w : Nat) : Nat := 2 ^ w

def intToNat (w : Nat) (i : Int) : Nat := if i < 0 then (i + (full w : Int)).toNat else i.toNat
def natToInt (w : Nat) (n : Nat) : Int := if n < half w then (n : Int) else (n : Int) - (full w : Int)

def intOk (w : Nat) (i : Int) : Prop := -(half w : Int) ≤ i ∧ i < (half w : Int)

def encInt (w : Nat) (i : Int) : Bytes := natBE (w / 8) (intToNat w i)
def decInt (w : Nat) : Parser Int := fun b =>
  match readNat (w / 8) b with
  | some (n, r) => some (natToInt w n, r)
  | none => none

theorem width_facts (w : Nat) (hw : w = 64 ∨ w = 128) :
    256 ^ (w / 8) = full w ∧ full w = 2 * half w := by
  rcases hw with rfl | rfl <;> decide

theorem int_roundTrip (w : Nat) (hw : w = 64 ∨ w = 128) :
    RoundTrip (encInt w) (decInt w) (intOk w) := by
  intro i r ⟨h1, h2⟩
  obtain ⟨h256, hfh⟩ := width_facts w hw
  have hlt : intToNat w i < 256 ^ (w / 8) := by
    rw [h256]; unfold intToNat; split <;> omega
  simp only [encInt, decInt, readNat_natBE _ _ r hlt, Option.some.injEq, Prod.mk.injEq, and_true]
  unfold natToInt intToNat
  split <;> split <;> omega

theorem int_canon (w : Nat) (hw : w = 64 ∨ w = 128) :
    Canon (encInt w) (decInt w) (intOk w) := by
  intro b i r h
  simp only [decInt] at h
  split at h
  · rename_i n r' hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hlt⟩ := natBE_readNat _ _ _ _ hn
    obtain ⟨h256, hfh⟩ := width_facts w hw
    rw [h256] at hlt
    refine ⟨?_, ?_⟩
    · have : intToNat w (natToInt w n) = n := by
        unfold intToNat natToInt; split <;> split <;> omega
      simp only [encInt, this, he]
    · unfold intOk natToInt; split <;> omega
  · simp at h

/-! ## Single bytes and length-prefixed byte strings -/

def decByte : Parser UInt8
  | [] => none
  | b :: r => some (b, r)

/-- `u32` big-endian length, then the bytes. -/
def encLen (b : Bytes) : Bytes := natBE 4 b.length ++ b

def decLen : Parser Bytes := fun b =>
  match readNat 4 b with
  | some (n, r) => if n ≤ r.length then some (r.take n, r.drop n) else none
  | none => none

theorem len_roundTrip : RoundTrip encLen decLen (fun b => b.length < 2 ^ 32) := by
  intro x r h
  simp only [encLen, List.append_assoc, decLen]
  rw [readNat_natBE 4 _ _ (by simpa using h)]
  simp

theorem len_canon : Canon encLen decLen (fun b => b.length < 2 ^ 32) := by
  intro b x r h
  simp only [decLen] at h
  split at h
  · rename_i n r' hn
    obtain ⟨he, hlt⟩ := natBE_readNat _ _ _ _ hn
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl : (r'.take n).length = n := by simp; omega
      refine ⟨?_, ?_⟩
      · simp only [encLen, hl, List.append_assoc, List.take_append_drop, he]
      · simp only [hl]; simpa using hlt
    · simp at h
  · simp at h

/-! ## Ids -/

def encId (i : Id) : Bytes := natBE 16 i.raw
def decId : Parser Id := fun b =>
  match readNat 16 b with
  | some (n, r) => some (⟨n⟩, r)
  | none => none

def idOk (i : Id) : Prop := i.raw < 2 ^ 128

theorem id_roundTrip : RoundTrip encId decId idOk := by
  intro i r h
  simp only [encId, decId]
  rw [readNat_natBE 16 _ _ (by simpa [idOk] using h)]

theorem id_canon : Canon encId decId idOk := by
  intro b i r h
  simp only [decId] at h
  split at h
  · rename_i n r' hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hlt⟩ := natBE_readNat _ _ _ _ hn
    exact ⟨he, by simpa [idOk] using hlt⟩
  · simp at h

/-! ## Values

A Value is a primitive tag (0–7 in rank order) followed by its payload. The
parser rejects anything out of bounds, so a parsed Value is always
`inBounds`, and a non-normalised Dec, invalid UTF-8 or an empty Iri never
parses. -/

def encValue : Value → Bytes
  | .bool b => [0, if b then 1 else 0]
  | .int i => 1 :: encInt 64 i
  | .dec m s => 2 :: (encInt 128 m ++ [UInt8.ofNat s])
  | .str b => 3 :: encLen b
  | .bytes b => 4 :: encLen b
  | .time t => 5 :: encInt 64 t
  | .duration d => 6 :: encInt 64 d
  | .iri b => 7 :: encLen b

/-- Parse a payload, before the bounds check. -/
def decValueRaw : Parser Value
  | [] => none
  | t :: r =>
    if t = 0 then match r with
      | [] => none
      | x :: r' => if x = 0 then some (.bool false, r')
        else if x = 1 then some (.bool true, r') else none
    else if t = 1 then (decInt 64 r).map fun (i, r') => (.int i, r')
    else if t = 2 then match decInt 128 r with
      | some (m, s :: r') => some (.dec m s.toNat, r')
      | _ => none
    else if t = 3 then (decLen r).map fun (b, r') => (.str b, r')
    else if t = 4 then (decLen r).map fun (b, r') => (.bytes b, r')
    else if t = 5 then (decInt 64 r).map fun (i, r') => (.time i, r')
    else if t = 6 then (decInt 64 r).map fun (i, r') => (.duration i, r')
    else if t = 7 then (decLen r).map fun (b, r') => (.iri b, r')
    else none

def decValue : Parser Value := fun b =>
  match decValueRaw b with
  | some (v, r) => if v.inBounds then some (v, r) else none
  | none => none

def valueOk (v : Value) : Prop := v.inBounds = true

theorem i64_of_ok {i : Int} (h : Value.i64Ok i = true) : intOk 64 i := by
  simp [Value.i64Ok] at h; simp [intOk, half]; omega

theorem len_of_le {b : Bytes} (h : b.length ≤ Value.maxLen) : b.length < 2 ^ 32 := by
  simp [Value.maxLen] at h; omega

theorem value_roundTrip : RoundTrip encValue decValue valueOk := by
  intro v r h
  unfold valueOk at h
  simp only [decValue]
  suffices hr : decValueRaw (encValue v ++ r) = some (v, r) by rw [hr]; simp [h]
  cases v with
  | bool b => cases b <;> rfl
  | int i =>
    simp only [encValue, List.cons_append, decValueRaw]
    simp [int_roundTrip 64 (by simp) i r (i64_of_ok (by simpa [Value.inBounds] using h))]
  | time i =>
    simp only [encValue, List.cons_append, decValueRaw]
    simp [int_roundTrip 64 (by simp) i r (i64_of_ok (by simpa [Value.inBounds] using h))]
  | duration i =>
    simp only [encValue, List.cons_append, decValueRaw]
    simp [int_roundTrip 64 (by simp) i r (i64_of_ok (by simpa [Value.inBounds] using h))]
  | dec m s =>
    simp [Value.inBounds, Value.decOk] at h
    have hm : intOk 128 m := by
      simp [intOk, half]; omega
    simp only [encValue, List.cons_append, decValueRaw]
    simp only [show (2 : UInt8) = 0 ↔ False by decide, show (2 : UInt8) = 1 ↔ False by decide,
      ite_false, ite_true]
    rw [List.append_assoc, int_roundTrip 128 (by simp) m _ hm]
    simp; omega
  | str b =>
    simp [Value.inBounds] at h
    simp only [encValue, List.cons_append, decValueRaw]
    simp [len_roundTrip b r (len_of_le h.1)]
  | bytes b =>
    simp [Value.inBounds] at h
    simp only [encValue, List.cons_append, decValueRaw]
    simp [len_roundTrip b r (len_of_le h)]
  | iri b =>
    simp [Value.inBounds] at h
    simp only [encValue, List.cons_append, decValueRaw]
    simp [len_roundTrip b r (len_of_le h.1.1)]

theorem value_canon : Canon encValue decValue valueOk := by
  intro b v r h
  simp only [decValue] at h
  split at h
  · rename_i v' r' hv
    split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hb⟩
      rcases b with _ | ⟨t, rest⟩
      · simp [decValueRaw] at hv
      · simp only [decValueRaw] at hv
        by_cases h0 : t = 0
        · subst h0; simp at hv
          rcases rest with _ | ⟨x, rest⟩
          · simp at hv
          · simp at hv
            by_cases hx0 : x = 0
            · subst hx0; simp at hv; obtain ⟨rfl, rfl⟩ := hv; rfl
            by_cases hx1 : x = 1
            · subst hx1; simp at hv; obtain ⟨rfl, rfl⟩ := hv; rfl
            simp [hx0, hx1] at hv
        by_cases h1 : t = 1
        · subst h1; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (int_canon 64 (by simp) _ _ _ hi).1]
        by_cases h2 : t = 2
        · subst h2; simp at hv
          split at hv
          · rename_i m s r'' hm
            simp at hv; obtain ⟨rfl, rfl⟩ := hv
            have := (int_canon 128 (by simp) _ _ _ hm).1
            simp [encValue, ← this]
          · simp at hv
        by_cases h3 : t = 3
        · subst h3; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (len_canon _ _ _ hi).1]
        by_cases h4 : t = 4
        · subst h4; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (len_canon _ _ _ hi).1]
        by_cases h5 : t = 5
        · subst h5; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (int_canon 64 (by simp) _ _ _ hi).1]
        by_cases h6 : t = 6
        · subst h6; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (int_canon 64 (by simp) _ _ _ hi).1]
        by_cases h7 : t = 7
        · subst h7; simp at hv
          obtain ⟨i, hi, rfl, rfl⟩ := hv
          simp [encValue, (len_canon _ _ _ hi).1]
        simp [h0, h1, h2, h3, h4, h5, h6, h7] at hv
    · simp at h
  · simp at h

/-! ## Terms -/

def encTerm : Term → Bytes
  | .ref i => 0 :: encId i
  | .val v => 1 :: encValue v

def decTerm : Parser Term
  | [] => none
  | t :: r =>
    if t = 0 then (decId r).map fun (i, r') => (.ref i, r')
    else if t = 1 then (decValue r).map fun (v, r') => (.val v, r')
    else none

def termOk : Term → Prop
  | .ref i => idOk i
  | .val v => valueOk v

theorem term_roundTrip : RoundTrip encTerm decTerm termOk := by
  intro t r h
  cases t with
  | ref i => simp [encTerm, decTerm, id_roundTrip i r h]
  | val v => simp [encTerm, decTerm, value_roundTrip v r h]

theorem term_canon : Canon encTerm decTerm termOk := by
  intro b t r h
  rcases b with _ | ⟨tg, rest⟩
  · simp [decTerm] at h
  by_cases h0 : tg = 0
  · subst h0; simp [decTerm] at h; obtain ⟨i, hi, rfl, rfl⟩ := h
    have := id_canon _ _ _ hi; exact ⟨by simp [encTerm, this.1], this.2⟩
  by_cases h1 : tg = 1
  · subst h1; simp [decTerm] at h; obtain ⟨v, hv, rfl, rfl⟩ := h
    have := value_canon _ _ _ hv; exact ⟨by simp [encTerm, this.1], this.2⟩
  simp [decTerm, h0, h1] at h

/-! ## Intervals: `i64` start, then a presence byte and, if present, the `i64` end -/

def encInterval (i : Interval) : Bytes :=
  encInt 64 i.start ++ match i.stop with
    | none => [0]
    | some e => 1 :: encInt 64 e

def decInterval : Parser Interval := fun b =>
  match decInt 64 b with
  | some (s, p :: r) =>
    if p = 0 then some (⟨s, none⟩, r)
    else if p = 1 then (decInt 64 r).map fun (e, r') => (⟨s, some e⟩, r')
    else none
  | _ => none

def intervalOk (i : Interval) : Prop := i.inBounds = true

theorem intervalOk_iff (i : Interval) :
    intervalOk i ↔ intOk 64 i.start ∧ ∀ e, i.stop = some e → intOk 64 e := by
  obtain ⟨s, e⟩ := i
  have k : ∀ x : Int, Timestamp.inBounds x = true ↔ intOk 64 x := by
    intro x
    simp only [Timestamp.inBounds, intOk, half, Bool.and_eq_true]
    have hmin : Timestamp.min = -(2 ^ 63) := rfl
    have hmax : Timestamp.max = 2 ^ 63 - 1 := rfl
    constructor
    · rintro ⟨h1, h2⟩
      have a := of_decide_eq_true h1; have b := of_decide_eq_true h2
      simp only [Nat.reduceSub, Nat.reducePow] at *; omega
    · rintro ⟨h1, h2⟩
      simp only [Nat.reduceSub, Nat.reducePow] at *
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  cases e <;> simp [intervalOk, Interval.inBounds, k]

theorem interval_roundTrip : RoundTrip encInterval decInterval intervalOk := by
  intro ⟨s, e⟩ r h
  rw [intervalOk_iff] at h
  cases e with
  | none =>
    simp [encInterval, decInterval, List.append_assoc, int_roundTrip 64 (by simp) s _ h.1]
  | some e =>
    simp [encInterval, decInterval, List.append_assoc, int_roundTrip 64 (by simp) s _ h.1,
      int_roundTrip 64 (by simp) e _ (h.2 e rfl)]

theorem interval_canon : Canon encInterval decInterval intervalOk := by
  intro b i r h
  simp only [decInterval] at h
  split at h
  · rename_i s p r' hs
    have h1 := int_canon 64 (by simp) _ _ _ hs
    by_cases hp0 : p = 0
    · subst hp0; simp at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [encInterval, ← h1.1], ?_⟩
      rw [intervalOk_iff]; exact ⟨h1.2, by simp⟩
    by_cases hp1 : p = 1
    · subst hp1; simp at h; obtain ⟨e, he, rfl, rfl⟩ := h
      have h2 := int_canon 64 (by simp) _ _ _ he
      refine ⟨by simp [encInterval, ← h1.1, ← h2.1], ?_⟩
      rw [intervalOk_iff]; exact ⟨h1.2, by simp; exact h2.2⟩
    simp [hp0, hp1] at h
  · simp at h

/-! ## Identity encoding `metastrudel/v1`: key entries

A key entry is `(type, object, sub-entries)`: the type and object of a key
Link, and the key entries of the key Links on it, recursively (ADR 0019).
The identity encoding of an entry is its type id, its object Term, a `u32`
count and the sub-entries in the order given; `Identity.lean` sorts them. -/

structure KeyEntry where
  type : Id
  object : Term
  subs : List KeyEntry
  deriving Repr, Inhabited

mutual
def encKE : KeyEntry → Bytes
  | ⟨t, o, subs⟩ => encId t ++ encTerm o ++ natBE 4 subs.length ++ encKEs subs
def encKEs : List KeyEntry → Bytes
  | [] => []
  | k :: ks => encKE k ++ encKEs ks
end

mutual
/-- A key entry within the bounds of the identity encoding. -/
def KeyEntry.Ok : KeyEntry → Prop
  | ⟨t, o, subs⟩ => idOk t ∧ termOk o ∧ subs.length < 2 ^ 32 ∧ KeyEntry.OkL subs
def KeyEntry.OkL : List KeyEntry → Prop
  | [] => True
  | k :: ks => KeyEntry.Ok k ∧ KeyEntry.OkL ks
end

theorem natBE4_pf {m n : Nat} {r₁ r₂ : Bytes} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32)
    (h : natBE 4 m ++ r₁ = natBE 4 n ++ r₂) : m = n ∧ r₁ = r₂ := by
  have a := readNat_natBE 4 m r₁ (by simpa using hm)
  rw [h, readNat_natBE 4 n r₂ (by simpa using hn)] at a
  cases a; exact ⟨rfl, rfl⟩

mutual
/-- The identity encoding of key entries is prefix-free. -/
theorem encKE_pf : ∀ (a b : KeyEntry) (r₁ r₂ : Bytes), a.Ok → b.Ok →
    encKE a ++ r₁ = encKE b ++ r₂ → a = b ∧ r₁ = r₂
  | ⟨t, o, subs⟩, ⟨t', o', subs'⟩, r₁, r₂, ha, hb, h => by
    simp only [KeyEntry.Ok] at ha hb
    simp only [encKE, List.append_assoc] at h
    obtain ⟨e1, h1⟩ := prefixFree_of id_roundTrip ha.1 hb.1 h
    obtain ⟨e2, h2⟩ := prefixFree_of term_roundTrip ha.2.1 hb.2.1 h1
    obtain ⟨hl, h3⟩ := natBE4_pf ha.2.2.1 hb.2.2.1 h2
    obtain ⟨rfl, rfl⟩ := encKEs_pf subs subs' r₁ r₂ hl ha.2.2.2 hb.2.2.2 h3
    subst e1 e2
    exact ⟨rfl, rfl⟩
theorem encKEs_pf : ∀ (as bs : List KeyEntry) (r₁ r₂ : Bytes), as.length = bs.length →
    KeyEntry.OkL as → KeyEntry.OkL bs → encKEs as ++ r₁ = encKEs bs ++ r₂ → as = bs ∧ r₁ = r₂
  | [], [], _, _, _, _, _, h => by simpa [encKEs] using h
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: as, b :: bs, r₁, r₂, hl, ha, hb, h => by
    simp only [KeyEntry.OkL] at ha hb
    simp only [encKEs, List.append_assoc] at h
    obtain ⟨e1, h1⟩ := encKE_pf a b _ _ ha.1 hb.1 h
    obtain ⟨rfl, rfl⟩ := encKEs_pf as bs r₁ r₂ (by simpa using hl) ha.2 hb.2 h1
    subst e1
    exact ⟨rfl, rfl⟩
end

/-- Domain tags of the two hashed forms. -/
def domainEl : Bytes := "metastrudel/v1/el".toUTF8.toList
def domainKl : Bytes := "metastrudel/v1/kl".toUTF8.toList

/-- The hashed bytes of a content-addressed Atom: home, type, key entries. -/
def elIdentityBytes (home type : Id) (entries : List KeyEntry) : Bytes :=
  domainEl ++ encId home ++ encId type ++ natBE 4 entries.length ++ encKEs entries

/-- The hashed bytes of a key Link: subject and key entry. -/
def klIdentityBytes (subject : Id) (entry : KeyEntry) : Bytes :=
  domainKl ++ encId subject ++ encKE entry

/-! ## Storage encoding `0x01` -/

def storageVersion : UInt8 := 0x01

/-- Canonical storage bytes of a stored version: version byte, shape tag,
id, home, type, valid and tx intervals, then subject and object for a Link. -/
def encElement (e : Element) : Bytes :=
  storageVersion :: (match e.link with | none => 0 | some _ => 1) ::
    (encId e.id ++ encId e.home ++ encId e.type ++ encInterval e.valid ++ encInterval e.tx ++
      match e.link with
      | none => []
      | some (s, o) => encId s ++ encTerm o)

def decElement : Parser Element
  | v :: shape :: r =>
    if v ≠ storageVersion then none else
    match decId r with
    | none => none
    | some (id, r) => match decId r with
    | none => none
    | some (home, r) => match decId r with
    | none => none
    | some (ty, r) => match decInterval r with
    | none => none
    | some (valid, r) => match decInterval r with
    | none => none
    | some (tx, r) =>
      if shape = 0 then some (⟨id, home, ty, none, valid, tx⟩, r)
      else if shape = 1 then
        match decId r with
        | none => none
        | some (s, r) => match decTerm r with
          | none => none
          | some (o, r) => some (⟨id, home, ty, some (s, o), valid, tx⟩, r)
      else none
  | _ => none

/-- An Element within the bounds of the encodings. -/
def Element.Ok (e : Element) : Prop :=
  idOk e.id ∧ idOk e.home ∧ idOk e.type ∧ intervalOk e.valid ∧ intervalOk e.tx ∧
    ∀ s o, e.link = some (s, o) → idOk s ∧ termOk o

theorem element_roundTrip : RoundTrip encElement decElement Element.Ok := by
  intro ⟨id, home, ty, link, valid, tx⟩ r ⟨hi, hh, ht, hv, hx, hl⟩
  cases link with
  | none =>
    simp only [encElement, List.append_assoc, List.cons_append, List.append_nil, storageVersion]
    simp [decElement, storageVersion, id_roundTrip _ _ hi, id_roundTrip _ _ hh, id_roundTrip _ _ ht,
      interval_roundTrip _ _ hv, interval_roundTrip _ _ hx]
  | some p =>
    obtain ⟨s, o⟩ := p
    obtain ⟨hs, ho⟩ := hl s o rfl
    simp only [encElement, List.append_assoc, List.cons_append, storageVersion]
    simp [decElement, storageVersion, id_roundTrip _ _ hi, id_roundTrip _ _ hh, id_roundTrip _ _ ht,
      interval_roundTrip _ _ hv, interval_roundTrip _ _ hx, id_roundTrip _ _ hs,
      term_roundTrip _ _ ho]

theorem element_canon : Canon encElement decElement Element.Ok := by
  intro b e r h
  rcases b with _ | ⟨v, _ | ⟨shape, rest⟩⟩
  · simp [decElement] at h
  · simp [decElement] at h
  · simp only [decElement] at h
    split at h; · simp at h
    rename_i hv; simp only [Decidable.not_not] at hv; subst hv
    split at h; · simp at h
    rename_i id r1 h1
    split at h; · simp at h
    rename_i home r2 h2
    split at h; · simp at h
    rename_i ty r3 h3
    split at h; · simp at h
    rename_i valid r4 h4
    split at h; · simp at h
    rename_i tx r5 h5
    have c1 := id_canon _ _ _ h1
    have c2 := id_canon _ _ _ h2
    have c3 := id_canon _ _ _ h3
    have c4 := interval_canon _ _ _ h4
    have c5 := interval_canon _ _ _ h5
    split at h
    · rename_i hs; subst hs
      simp at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, c1.2, c2.2, c3.2, c4.2, c5.2, by simp⟩
      simp [encElement, storageVersion, ← c1.1, ← c2.1, ← c3.1, ← c4.1, ← c5.1]
    split at h
    · rename_i _ hs; subst hs
      split at h; · simp at h
      rename_i s r6 h6
      split at h; · simp at h
      rename_i o r7 h7
      simp at h; obtain ⟨rfl, rfl⟩ := h
      have c6 := id_canon _ _ _ h6
      have c7 := term_canon _ _ _ h7
      refine ⟨?_, c1.2, c2.2, c3.2, c4.2, c5.2, by simp; exact ⟨c6.2, c7.2⟩⟩
      simp [encElement, storageVersion, ← c1.1, ← c2.1, ← c3.1, ← c4.1, ← c5.1, ← c6.1, ← c7.1]
    · simp at h

/-- The storage bytes of a version. -/
def encodeBytes (e : Element) : Bytes := encElement e

/-- Decode storage bytes; trailing bytes are rejected. -/
def decodeBytes (b : Bytes) : Option Element :=
  match decElement b with
  | some (e, []) => some e
  | _ => none

-- @tg: verifies:: [[openspec:kernel#Canonical byte encoding]] {level: proof}
/-- Decoding the encoding of an in-bounds Element returns that Element. -/
theorem decode_encode_bytes (e : Element) (h : e.Ok) : decodeBytes (encodeBytes e) = some e := by
  have := element_roundTrip e [] h
  simp only [List.append_nil] at this
  simp [decodeBytes, encodeBytes, this]

-- @tg: verifies:: [[openspec:kernel#Canonical byte encoding]] {level: proof}
/-- Canonicity: whatever decodes is exactly the encoding of the result, so
every Element has one byte encoding and non-canonical bytes are rejected. -/
theorem encode_decode_bytes (b : Bytes) (e : Element) (h : decodeBytes b = some e) :
    encodeBytes e = b ∧ e.Ok := by
  simp only [decodeBytes] at h
  split at h
  · rename_i e' hd
    simp at h; subst h
    have := element_canon _ _ _ hd
    simpa [encodeBytes] using this
  · simp at h

/-! ## Examples -/

def hex (b : Bytes) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length < 2 then '0' :: d else d))

#guard decodeBytes (encodeBytes exAtom) == some exAtom
#guard decodeBytes (encodeBytes exLink) == some exLink
-- An open and a closed interval.
#guard let e := { exAtom with tx := ⟨5, some 9⟩ }; decodeBytes (encodeBytes e) == some e
-- Dec at its bounds; empty Str.
#guard let e := { exLink with link := some (⟨70000⟩, .val (.dec (2 ^ 96 - 1) 28)) };
  decodeBytes (encodeBytes e) == some e
#guard let e := { exLink with link := some (⟨70000⟩, .val (.dec (-(2 ^ 96 - 1)) 0)) };
  decodeBytes (encodeBytes e) == some e
#guard let e := { exLink with link := some (⟨70000⟩, .val (.str [])) };
  decodeBytes (encodeBytes e) == some e
-- Trailing byte rejected.
#guard decodeBytes (encodeBytes exAtom ++ [0]) == none
-- Invalid UTF-8 in a Str rejected.
#guard decodeBytes (encodeBytes { exLink with link := some (⟨70000⟩, .val (.str [0xff])) }) == none
-- Non-normalised Dec (1.50) rejected.
#guard decodeBytes (encodeBytes { exLink with link := some (⟨70000⟩, .val (.dec 150 2)) }) == none
-- Subject with no object: shape tag 1 but nothing after the intervals.
#guard decodeBytes ((encodeBytes exAtom).set 1 1 ++ encId ⟨70000⟩) == none

end Metastrudel
