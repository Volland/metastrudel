import Metastrudel.Encoding
import Metastrudel.Codec

/-!
# The codec wire format (design D8 of the query codec)

Every payload crosses the C ABI as bytes in this format, never as a
`lean_object*` ([[openspec:query-codec#ABI payloads and statuses]]). A buffer
is the magic `MSQW`, the format byte `1` and a payload-kind byte, then the
payload. Fields are big-endian: `u32` counts and lengths, every `Nat` of the
AST as `u32`, `Bool` as one byte 0 or 1, ids as 16 bytes, Values in the
identity encoding, Strings as `u32` length and UTF-8, `Option` as a presence
byte, and Elements in the storage encoding `0x01` with a `u32` length prefix.

Each field has a `RoundTrip` and a `Canon` law (`Encoding.lean`), from which
the payload laws follow structurally: `decodeWire_encodeWire` and
`encodeWire_decodeWire` for the eleven payload kinds, and `decodeWire_total`
for the request limits ([[openspec:query-codec#ABI request limits]]). The
recursive AST decoders take fuel, so nesting deeper than `maxDepth` is refused
before any unbounded recursion.
-/
namespace Metastrudel
namespace Wire
open Query (Slot MatchPat Goal Clause Program Local CodecError CodecErrorCode ErrorAt NameTable)

/-! ## Header and payload kinds -/

def magic : Bytes := [0x4D, 0x53, 0x51, 0x57]  -- "MSQW"
def formatByte : UInt8 := 1

/-- The payload kinds of design D8, with their wire byte. -/
inductive Kind
  | program | elements | newElements | nameTable | locals | codecError | text | hints | id | ids
  | clauses
  deriving DecidableEq, Repr, Inhabited

def Kind.byte : Kind → UInt8
  | .program => 1 | .elements => 2 | .newElements => 3 | .nameTable => 4 | .locals => 5
  | .codecError => 6 | .text => 7 | .hints => 8 | .id => 9 | .ids => 10 | .clauses => 11

def Kind.all : List Kind :=
  [.program, .elements, .newElements, .nameTable, .locals, .codecError, .text, .hints, .id, .ids,
   .clauses]

def Kind.ofByte (b : UInt8) : Option Kind := Kind.all.find? (·.byte == b)

#guard Kind.all.map Kind.byte == (List.range 11).map (fun i => UInt8.ofNat (i + 1))
#guard Kind.all.all fun k => Kind.ofByte k.byte == some k
#guard Kind.ofByte 0 == none && Kind.ofByte 12 == none && Kind.ofByte 200 == none

theorem Kind.ofByte_byte (k : Kind) : Kind.ofByte k.byte = some k := by
  cases k <;> decide

def encHeader (k : Kind) : Bytes := magic ++ [formatByte, k.byte]

/-- Read a header and return its payload kind; an unknown format byte or kind is `none`. -/
def decHeader : Parser Kind
  | m0 :: m1 :: m2 :: m3 :: f :: k :: r =>
    if [m0, m1, m2, m3] = magic ∧ f = formatByte then (Kind.ofByte k).map (·, r) else none
  | _ => none

theorem header_roundTrip (k : Kind) (r : Bytes) : decHeader (encHeader k ++ r) = some (k, r) := by
  cases k <;> rfl

theorem header_canon {b : Bytes} {k : Kind} {r : Bytes} (h : decHeader b = some (k, r)) :
    encHeader k ++ r = b := by
  match b, h with
  | m0 :: m1 :: m2 :: m3 :: f :: kb :: r', h =>
    simp only [decHeader] at h
    split at h
    · rename_i hm
      obtain ⟨hm, hf⟩ := hm
      simp only [magic, List.cons.injEq, and_true] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      subst hf
      cases hk : Kind.ofByte kb with
      | none => simp [hk] at h
      | some k' =>
        simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : k'.byte = kb := by
          have := List.find?_some hk
          simpa using this
        simp [encHeader, magic, formatByte, this]
    · simp at h

/-! ## `u32` naturals -/

def encU32 (n : Nat) : Bytes := natBE 4 n
def decU32 : Parser Nat := readNat 4

theorem u32_roundTrip : RoundTrip encU32 decU32 (· < 2 ^ 32) := by
  intro n r h; exact readNat_natBE 4 n r (by simpa using h)

theorem u32_canon : Canon encU32 decU32 (· < 2 ^ 32) := by
  intro b n r h
  obtain ⟨he, hlt⟩ := natBE_readNat 4 b n r h
  exact ⟨he, by simpa using hlt⟩

/-! ## Bool: one byte, 0 or 1; any other byte is rejected -/

def encBool (b : Bool) : Bytes := [if b then 1 else 0]
def decBool : Parser Bool
  | x :: r => if x = 0 then some (false, r) else if x = 1 then some (true, r) else none
  | [] => none

theorem bool_roundTrip : RoundTrip encBool decBool (fun _ => True) := by
  intro b r _; cases b <;> rfl

theorem bool_canon : Canon encBool decBool (fun _ => True) := by
  intro b x r h
  match b, h with
  | y :: r', h =>
    simp only [decBool] at h
    by_cases h0 : y = 0
    · simp [h0] at h; obtain ⟨rfl, rfl⟩ := h; simp [encBool, h0]
    · by_cases h1 : y = 1
      · simp [h1] at h; obtain ⟨rfl, rfl⟩ := h; simp [encBool, h1]
      · simp [h0, h1] at h

/-! ## Option: a presence byte, 0 or 1 -/

def encOpt {α} (enc : α → Bytes) : Option α → Bytes
  | none => [0]
  | some x => 1 :: enc x

def decOpt {α} (dec : Parser α) : Parser (Option α)
  | 0 :: r => some (none, r)
  | 1 :: r => (dec r).map fun (x, r') => (some x, r')
  | _ => none

def optOk {α} (ok : α → Prop) : Option α → Prop
  | none => True
  | some x => ok x

theorem opt_roundTrip {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : RoundTrip enc dec ok) : RoundTrip (encOpt enc) (decOpt dec) (optOk ok) := by
  intro x r hx
  cases x with
  | none => rfl
  | some x => simp [encOpt, decOpt, h x r hx]

theorem opt_canon {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : Canon enc dec ok) : Canon (encOpt enc) (decOpt dec) (optOk ok) := by
  intro b x r hd
  simp only [decOpt] at hd
  split at hd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨rfl, trivial⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hd
    obtain ⟨a, r', hda, rfl, rfl⟩ := hd
    obtain ⟨he, hok⟩ := h _ _ _ hda
    exact ⟨by simp [encOpt, he], hok⟩
  · simp at hd

/-! ## Lists: a `u32` count, then the items

The decoder reads exactly the count it was given, so it is total; a count
larger than the input simply fails when the bytes run out. -/

def encList {α} (enc : α → Bytes) (xs : List α) : Bytes :=
  encU32 xs.length ++ (xs.map enc).flatten

def decItems {α} (dec : Parser α) : Nat → Parser (List α)
  | 0, b => some ([], b)
  | n + 1, b => match dec b with
    | some (x, r) => (decItems dec n r).map fun (xs, r') => (x :: xs, r')
    | none => none

def decList {α} (dec : Parser α) : Parser (List α) := fun b =>
  match decU32 b with
  | some (n, r) => decItems dec n r
  | none => none

def listOk {α} (ok : α → Prop) (xs : List α) : Prop := xs.length < 2 ^ 32 ∧ ∀ x ∈ xs, ok x

theorem items_roundTrip {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : RoundTrip enc dec ok) :
    ∀ (xs : List α) (r : Bytes), (∀ x ∈ xs, ok x) →
      decItems dec xs.length ((xs.map enc).flatten ++ r) = some (xs, r)
  | [], r, _ => rfl
  | x :: xs, r, hx => by
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, decItems]
    rw [h x _ (hx x (List.mem_cons_self ..))]
    simp only
    rw [items_roundTrip h xs r (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    rfl

theorem items_canon {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : Canon enc dec ok) :
    ∀ (n : Nat) (b : Bytes) (xs : List α) (r : Bytes), decItems dec n b = some (xs, r) →
      (xs.map enc).flatten ++ r = b ∧ xs.length = n ∧ ∀ x ∈ xs, ok x
  | 0, b, xs, r, hd => by
    simp [decItems] at hd; obtain ⟨rfl, rfl⟩ := hd; simp
  | n + 1, b, xs, r, hd => by
    simp only [decItems] at hd
    cases hx : dec b with
    | none => simp [hx] at hd
    | some p =>
      obtain ⟨x, r₁⟩ := p
      simp only [hx] at hd
      cases hr : decItems dec n r₁ with
      | none => simp [hr] at hd
      | some q =>
        obtain ⟨ys, r₂⟩ := q
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        obtain ⟨he₁, hok₁⟩ := h _ _ _ hx
        obtain ⟨he₂, hlen, hok₂⟩ := items_canon h n r₁ ys r₂ hr
        refine ⟨?_, by simp [hlen], ?_⟩
        · rw [List.map_cons, List.flatten_cons, List.append_assoc, he₂, he₁]
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hok₁
          · exact hok₂ y hy

theorem list_roundTrip {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : RoundTrip enc dec ok) : RoundTrip (encList enc) (decList dec) (listOk ok) := by
  intro xs r ⟨hlen, hx⟩
  simp only [encList, List.append_assoc, decList]
  rw [u32_roundTrip _ _ hlen]
  exact items_roundTrip h xs r hx

theorem list_canon {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : Canon enc dec ok) : Canon (encList enc) (decList dec) (listOk ok) := by
  intro b xs r hd
  simp only [decList] at hd
  cases hu : decU32 b with
  | none => simp [hu] at hd
  | some p =>
    obtain ⟨n, r₁⟩ := p
    simp only [hu] at hd
    obtain ⟨he₁, hlt⟩ := u32_canon _ _ _ hu
    obtain ⟨he₂, hlen, hok⟩ := items_canon h n r₁ xs r hd
    refine ⟨?_, ⟨by rw [hlen]; exact hlt, hok⟩⟩
    simp only [encList, List.append_assoc, he₂, hlen, he₁]

/-! ## Strings: `u32` length, then the UTF-8 bytes -/

def encStr (s : String) : Bytes := encLen s.toByteArray.data.toList

/-- The bytes as a String when they are valid UTF-8. -/
def utf8 (bs : Bytes) : Option String := String.fromUTF8? (ByteArray.mk bs.toArray)

def decStr : Parser String := fun b =>
  (decLen b).bind fun (bs, r) => (utf8 bs).map (·, r)

def strOk (s : String) : Prop := s.toByteArray.data.toList.length < 2 ^ 32

theorem utf8_toByteArray (s : String) : utf8 s.toByteArray.data.toList = some s := by
  obtain ⟨⟨d⟩, hv⟩ := s
  simp only [utf8, Array.toArray_toList, String.fromUTF8?, hv, dite_true]
  rfl

theorem toByteArray_of_utf8 {bs : Bytes} {s : String} (h : utf8 bs = some s) :
    s.toByteArray.data.toList = bs := by
  simp only [utf8, String.fromUTF8?] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp at h

theorem str_roundTrip : RoundTrip encStr decStr strOk := by
  intro s r h
  have h2 : decLen (encStr s ++ r) = some (s.toByteArray.data.toList, r) := len_roundTrip _ r h
  show (decLen (encStr s ++ r)).bind _ = _
  rw [h2, Option.bind_some]
  show (utf8 _).map _ = _
  rw [utf8_toByteArray]
  rfl

theorem str_canon : Canon encStr decStr strOk := by
  intro b s r hd
  cases hl : decLen b with
  | none =>
    have : (decLen b).bind (fun (bs, r) => (utf8 bs).map (·, r)) = some (s, r) := hd
    rw [hl] at this; cases this
  | some p =>
    obtain ⟨bs, r'⟩ := p
    have : (decLen b).bind (fun (bs, r) => (utf8 bs).map (·, r)) = some (s, r) := hd
    rw [hl, Option.bind_some] at this
    dsimp only at this
    cases hu : utf8 bs with
    | none => rw [hu] at this; cases this
    | some s' =>
      rw [hu] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨he, hok⟩ := len_canon _ _ _ hl
      have hb := toByteArray_of_utf8 hu
      refine ⟨?_, ?_⟩
      · show encLen _ ++ _ = _; rw [hb]; exact he
      · show _ < _; rw [hb]; exact hok

/-! ## Elements: the storage encoding with a `u32` length prefix -/

def encEl (e : Element) : Bytes := encLen (encElement e)

/-- Accept a decoded Element only when it used up every prefixed byte. -/
def whole (r : Bytes) : Option (Element × Bytes) → Option (Element × Bytes)
  | some (e, []) => some (e, r)
  | _ => none

/-- The prefixed bytes must be exactly one storage-encoded Element. -/
def decEl : Parser Element := fun b =>
  (decLen b).bind fun (bs, r) => whole r (decElement bs)

def elOk (e : Element) : Prop := e.Ok ∧ (encElement e).length < 2 ^ 32

theorem el_roundTrip : RoundTrip encEl decEl elOk := by
  intro e r ⟨hok, hlen⟩
  have h1 := element_roundTrip e [] hok
  rw [List.append_nil] at h1
  have h2 : decLen (encEl e ++ r) = some (encElement e, r) := len_roundTrip _ r hlen
  show (decLen (encEl e ++ r)).bind _ = _
  rw [h2, Option.bind_some]
  show whole r (decElement (encElement e)) = _
  rw [h1]; rfl

theorem el_canon : Canon encEl decEl elOk := by
  intro b e r hd
  have : (decLen b).bind (fun (bs, r) => whole r (decElement bs)) = some (e, r) := hd
  cases hl : decLen b with
  | none => rw [hl] at this; cases this
  | some p =>
    obtain ⟨bs, r'⟩ := p
    rw [hl, Option.bind_some] at this
    dsimp only at this
    cases hx : decElement bs with
    | none => rw [hx] at this; cases this
    | some q =>
      obtain ⟨e', rest⟩ := q
      rw [hx] at this
      cases rest with
      | cons _ _ => cases this
      | nil =>
        simp only [whole, Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨hb, hok⟩ := element_canon _ _ _ hx
        rw [List.append_nil] at hb
        obtain ⟨hlb, hlen⟩ := len_canon _ _ _ hl
        subst hb
        exact ⟨hlb, hok, hlen⟩

/-! ## NewElements: id, home, type, link and an optional valid interval -/

def encLink : Option (Id × Term) → Bytes :=
  encOpt fun (s, o) => encId s ++ encTerm o

def decLink : Parser (Option (Id × Term)) :=
  decOpt fun b => match decId b with
    | some (s, r) => (decTerm r).map fun (o, r') => ((s, o), r')
    | none => none

def encNew (n : NewElement) : Bytes :=
  encId n.id ++ encId n.home ++ encId n.type ++ encLink n.link ++ encOpt encInterval n.valid

def decNew : Parser NewElement := fun b =>
  (decId b).bind fun (i, b) => (decId b).bind fun (h, b) => (decId b).bind fun (t, b) =>
    (decLink b).bind fun (l, b) => (decOpt decInterval b).map fun (v, b) => (⟨i, h, t, l, v⟩, b)

theorem link_roundTrip :
    RoundTrip encLink decLink (optOk fun (p : Id × Term) => idOk p.1 ∧ termOk p.2) := by
  apply opt_roundTrip
  intro ⟨s, o⟩ r ⟨hs, ho⟩
  simp [id_roundTrip s _ hs, term_roundTrip o r ho]

def newOk (n : NewElement) : Prop :=
  idOk n.id ∧ idOk n.home ∧ idOk n.type ∧
  optOk (fun (p : Id × Term) => idOk p.1 ∧ termOk p.2) n.link ∧ optOk intervalOk n.valid

theorem link_canon :
    Canon encLink decLink (optOk fun (p : Id × Term) => idOk p.1 ∧ termOk p.2) := by
  apply opt_canon
  intro b ⟨s, o⟩ r hd
  simp only at hd
  split at hd
  · rename_i s' r₁ hs
    cases ho : decTerm r₁ with
    | none => simp [ho] at hd
    | some q =>
      obtain ⟨o', r₂⟩ := q
      simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
      obtain ⟨he₁, hok₁⟩ := id_canon _ _ _ hs
      obtain ⟨he₂, hok₂⟩ := term_canon _ _ _ ho
      exact ⟨by rw [List.append_assoc, he₂, he₁], hok₁, hok₂⟩
  · simp at hd

theorem new_roundTrip : RoundTrip encNew decNew newOk := by
  intro n r ⟨hi, hh, ht, hl, hv⟩
  have e : encNew n ++ r = encId n.id ++ (encId n.home ++ (encId n.type ++ (encLink n.link ++
      (encOpt encInterval n.valid ++ r)))) := by simp [encNew]
  rw [e]
  show (decId _).bind _ = _
  rw [id_roundTrip _ _ hi, Option.bind_some]; dsimp only
  rw [id_roundTrip _ _ hh, Option.bind_some]; dsimp only
  rw [id_roundTrip _ _ ht, Option.bind_some]; dsimp only
  rw [link_roundTrip _ _ hl, Option.bind_some]; dsimp only
  rw [opt_roundTrip interval_roundTrip _ _ hv]
  rfl

/-- Peel one `bind` step of a canonical parser. -/
private theorem bind_some_inv {α β} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem new_canon : Canon encNew decNew newOk := by
  intro b n r hd
  obtain ⟨⟨i, b₁⟩, h₁, hd⟩ := bind_some_inv hd
  obtain ⟨⟨hm, b₂⟩, h₂, hd⟩ := bind_some_inv hd
  obtain ⟨⟨t, b₃⟩, h₃, hd⟩ := bind_some_inv hd
  obtain ⟨⟨l, b₄⟩, h₄, hd⟩ := bind_some_inv hd
  cases h₅ : decOpt decInterval b₄ with
  | none => simp [h₅] at hd
  | some q =>
    obtain ⟨v, b₅⟩ := q
    simp only [h₅, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨e₁, k₁⟩ := id_canon _ _ _ h₁
    obtain ⟨e₂, k₂⟩ := id_canon _ _ _ h₂
    obtain ⟨e₃, k₃⟩ := id_canon _ _ _ h₃
    obtain ⟨e₄, k₄⟩ := link_canon _ _ _ h₄
    obtain ⟨e₅, k₅⟩ := opt_canon interval_canon _ _ _ h₅
    refine ⟨?_, k₁, k₂, k₃, k₄, k₅⟩
    simp only [encNew, List.append_assoc]
    rw [e₅, e₄, e₃, e₂, e₁]

/-! ## Query AST fields

Each recursive decoder takes fuel, one unit per nesting level, so it is
structurally recursive and stops after at most `maxDepth` levels; the `Ok`
predicates carry the same fuel and so bound the nesting of what they accept. A
Program's clauses get `maxDepth + 1`, as in `Query.isEncodable`. -/

/-- Peel one `bind` step. -/
theorem bind_inv {α β} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem map_inv {α β} {o : Option α} {f : α → β} {y : β}
    (h : o.map f = some y) : ∃ x, o = some x ∧ f x = y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, Option.some.inj h⟩

def encT : Query.Term → Bytes
  | .var i => 0 :: encU32 i
  | .const x => 1 :: encId x
  | .val v => 2 :: encValue v
  | .app f args => 3 :: (encId f ++ (encU32 args.length ++ (args.map encT).flatten))
  | .lam b t => 4 :: (encU32 b ++ encT t)

theorem encT_app (f : Id) (args : List Query.Term) :
    encT (.app f args) = 3 :: (encId f ++ encList encT args) := by
  simp [encT, encList]

def tStep (dec : Parser Query.Term) (t : Nat) : Parser Query.Term := fun r =>
  match t with
  | 0 => (decU32 r).map fun (i, r) => (.var i, r)
  | 1 => (decId r).map fun (x, r) => (.const x, r)
  | 2 => (decValue r).map fun (v, r) => (.val v, r)
  | 3 => (decId r).bind fun (f, r) => (decList dec r).map fun (a, r) => (.app f a, r)
  | 4 => (decU32 r).bind fun (b, r) => (dec r).map fun (t, r) => (.lam b t, r)
  | _ => none

def decT : Nat → Parser Query.Term
  | 0 => fun _ => none
  | d + 1 => fun
    | [] => none
    | t :: r => tStep (decT d) t.toNat r

theorem decT_cons (d : Nat) (t : UInt8) (r : Bytes) :
    decT (d + 1) (t :: r) = tStep (decT d) t.toNat r := rfl

theorem tag_eq {t : UInt8} {n : Nat} (h : t.toNat = n) : t = UInt8.ofNat n := by
  subst h; simp

def tOk : Nat → Query.Term → Prop
  | 0, _ => False
  | _ + 1, .var i => i < 2 ^ 32
  | _ + 1, .const x => idOk x
  | _ + 1, .val v => valueOk v
  | d + 1, .app f args => idOk f ∧ listOk (tOk d) args
  | d + 1, .lam b t => b < 2 ^ 32 ∧ tOk d t

theorem t_roundTrip : ∀ d, RoundTrip encT (decT d) (tOk d)
  | 0 => fun _ _ h => h.elim
  | d + 1 => by
    intro t r h
    cases t with
    | var i => simp only [encT, List.cons_append, decT_cons, tStep];  rw [u32_roundTrip _ _ h]; rfl
    | const x => simp only [encT, List.cons_append, decT_cons, tStep];  rw [id_roundTrip _ _ h]; rfl
    | val v => simp only [encT, List.cons_append, decT_cons, tStep];  rw [value_roundTrip _ _ h]; rfl
    | app f args =>
      simp only [encT_app, List.cons_append, decT_cons, tStep]
      rw [List.append_assoc, id_roundTrip _ _ h.1, Option.bind_some]
      dsimp only
      rw [list_roundTrip (t_roundTrip d) _ _ h.2]; rfl
    | lam b t =>
      simp only [encT, List.cons_append, decT_cons, tStep]
      rw [List.append_assoc, u32_roundTrip _ _ h.1, Option.bind_some]
      dsimp only
      rw [t_roundTrip d _ _ h.2]; rfl

theorem t_canon : ∀ d, Canon encT (decT d) (tOk d)
  | 0 => fun _ _ _ h => by cases h
  | d + 1 => by
    intro b t r hd
    match b, hd with
    | [], hd => cases hd
    | tg :: b, hd =>
      rw [decT_cons] at hd
      simp only [tStep] at hd
      split at hd
      · rename_i ht; cases tag_eq ht
        obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
        cases h2
        obtain ⟨e, k⟩ := u32_canon _ _ _ h1
        exact ⟨by simp [encT, e], k⟩
      · rename_i ht; cases tag_eq ht
        obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
        cases h2
        obtain ⟨e, k⟩ := id_canon _ _ _ h1
        exact ⟨by simp [encT, e], k⟩
      · rename_i ht; cases tag_eq ht
        obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
        cases h2
        obtain ⟨e, k⟩ := value_canon _ _ _ h1
        exact ⟨by simp [encT, e], k⟩
      · rename_i ht; cases tag_eq ht
        obtain ⟨⟨f, r₁⟩, h1, hd⟩ := bind_inv hd
        obtain ⟨⟨a, r₂⟩, h2, h3⟩ := map_inv hd
        cases h3
        obtain ⟨e₁, k₁⟩ := id_canon _ _ _ h1
        obtain ⟨e₂, k₂⟩ := list_canon (t_canon d) _ _ _ h2
        refine ⟨?_, k₁, k₂⟩
        rw [encT_app, List.cons_append, List.append_assoc, e₂, e₁]; rfl
      · rename_i ht; cases tag_eq ht
        obtain ⟨⟨x, r₁⟩, h1, hd⟩ := bind_inv hd
        obtain ⟨⟨a, r₂⟩, h2, h3⟩ := map_inv hd
        cases h3
        obtain ⟨e₁, k₁⟩ := u32_canon _ _ _ h1
        obtain ⟨e₂, k₂⟩ := t_canon d _ _ _ h2
        exact ⟨by simp only [encT, List.cons_append, List.append_assoc, e₂, e₁]; rfl, k₁, k₂⟩
      · cases hd

/-! ## Pairs and isomorphic types -/

def encPair {α β} (ea : α → Bytes) (eb : β → Bytes) : α × β → Bytes := fun p => ea p.1 ++ eb p.2

def decPair {α β} (da : Parser α) (db : Parser β) : Parser (α × β) := fun b =>
  (da b).bind fun (x, r) => (db r).map fun (y, r) => ((x, y), r)

def pairOk {α β} (oa : α → Prop) (ob : β → Prop) : α × β → Prop := fun p => oa p.1 ∧ ob p.2

theorem pair_roundTrip {α β} {ea : α → Bytes} {da : Parser α} {oa : α → Prop}
    {eb : β → Bytes} {db : Parser β} {ob : β → Prop}
    (ha : RoundTrip ea da oa) (hb : RoundTrip eb db ob) :
    RoundTrip (encPair ea eb) (decPair da db) (pairOk oa ob) := by
  intro ⟨x, y⟩ r ⟨hx, hy⟩
  simp only [encPair, decPair, List.append_assoc]
  rw [ha _ _ hx, Option.bind_some]; dsimp only
  rw [hb _ _ hy]; rfl

theorem pair_canon {α β} {ea : α → Bytes} {da : Parser α} {oa : α → Prop}
    {eb : β → Bytes} {db : Parser β} {ob : β → Prop}
    (ha : Canon ea da oa) (hb : Canon eb db ob) :
    Canon (encPair ea eb) (decPair da db) (pairOk oa ob) := by
  intro b p r hd
  obtain ⟨⟨x, r₁⟩, h1, hd⟩ := bind_inv hd
  obtain ⟨⟨y, r₂⟩, h2, h3⟩ := map_inv hd
  cases h3
  obtain ⟨e₁, k₁⟩ := ha _ _ _ h1
  obtain ⟨e₂, k₂⟩ := hb _ _ _ h2
  exact ⟨by simp only [encPair, List.append_assoc, e₂, e₁], k₁, k₂⟩

theorem pair_rt {α β} {ea : α → Bytes} {da : Parser α} {oa : α → Prop}
    {eb : β → Bytes} {db : Parser β} {ob : β → Prop}
    (ha : RoundTrip ea da oa) (hb : RoundTrip eb db ob) (x : α) (y : β) (r : Bytes)
    (h : pairOk oa ob (x, y)) : decPair da db (ea x ++ eb y ++ r) = some ((x, y), r) :=
  pair_roundTrip ha hb (x, y) r h

/-- Decode through a representation `α` of `β`. -/
def decVia {α β} (g : α → β) (d : Parser α) : Parser β := fun b =>
  (d b).map fun (x, r) => (g x, r)

theorem via_roundTrip {α β} {ea : α → Bytes} {da : Parser α} {oa : α → Prop}
    (f : β → α) (g : α → β) {ob : β → Prop} (h : RoundTrip ea da oa)
    (hgf : ∀ y, g (f y) = y) (hok : ∀ y, ob y → oa (f y)) :
    RoundTrip (fun y => ea (f y)) (decVia g da) ob := by
  intro y r hy
  simp only [decVia]
  rw [h _ _ (hok y hy)]
  simp [hgf]

theorem via_canon {α β} {ea : α → Bytes} {da : Parser α} {oa : α → Prop}
    (f : β → α) (g : α → β) {ob : β → Prop} (h : Canon ea da oa)
    (hfg : ∀ x, f (g x) = x) (hok : ∀ x, oa x → ob (g x)) :
    Canon (fun y => ea (f y)) (decVia g da) ob := by
  intro b y r hd
  obtain ⟨⟨x, r'⟩, h1, h2⟩ := map_inv hd
  cases h2
  obtain ⟨e, k⟩ := h _ _ _ h1
  exact ⟨by simp only [hfg, e], hok _ k⟩

/-! ## Slots and shapes -/

def encSlot : Slot → Bytes
  | .var i => 0 :: encU32 i
  | .const x => 1 :: encId x
  | .val v => 2 :: encValue v

def decSlot : Parser Slot
  | [] => none
  | t :: r => match t.toNat with
    | 0 => (decU32 r).map fun (i, r) => (.var i, r)
    | 1 => (decId r).map fun (x, r) => (.const x, r)
    | 2 => (decValue r).map fun (v, r) => (.val v, r)
    | _ => none

def slotOk : Slot → Prop
  | .var i => i < 2 ^ 32
  | .const x => idOk x
  | .val v => valueOk v

theorem slot_roundTrip : RoundTrip encSlot decSlot slotOk := by
  intro s r h
  cases s with
  | var i => simp only [encSlot, List.cons_append, decSlot]; rw [u32_roundTrip _ _ h]; rfl
  | const x => simp only [encSlot, List.cons_append, decSlot]; rw [id_roundTrip _ _ h]; rfl
  | val v => simp only [encSlot, List.cons_append, decSlot]; rw [value_roundTrip _ _ h]; rfl

theorem slot_canon : Canon encSlot decSlot slotOk := by
  intro b s r hd
  match b, hd with
  | [], hd => cases hd
  | tg :: b, hd =>
    simp only [decSlot] at hd
    split at hd
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
      cases h2
      obtain ⟨e, k⟩ := u32_canon _ _ _ h1
      exact ⟨by simp [encSlot, e], k⟩
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
      cases h2
      obtain ⟨e, k⟩ := id_canon _ _ _ h1
      exact ⟨by simp [encSlot, e], k⟩
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨i, r'⟩, h1, h2⟩ := map_inv hd
      cases h2
      obtain ⟨e, k⟩ := value_canon _ _ _ h1
      exact ⟨by simp [encSlot, e], k⟩
    · cases hd

def encShape : Query.Shape → Bytes
  | .atom => [0]
  | .link => [1]

def decShape : Parser Query.Shape
  | [] => none
  | t :: r => match t.toNat with
    | 0 => some (.atom, r)
    | 1 => some (.link, r)
    | _ => none

theorem shape_roundTrip : RoundTrip encShape decShape (fun _ => True) := by
  intro s r _; cases s <;> rfl

theorem shape_canon : Canon encShape decShape (fun _ => True) := by
  intro b s r hd
  match b, hd with
  | [], hd => cases hd
  | tg :: b, hd =>
    simp only [decShape] at hd
    split at hd
    · rename_i ht; cases tag_eq ht; cases hd; exact ⟨rfl, trivial⟩
    · rename_i ht; cases tag_eq ht; cases hd; exact ⟨rfl, trivial⟩
    · cases hd

/-! ## Match patterns: five optional slots, the subtype flag, an optional shape -/

abbrev MRep := Option Slot × Option Slot × Option Slot × Option Slot × Option Slot × Bool ×
  Option Query.Shape

def mRep (m : MatchPat) : MRep :=
  (m.id, m.home, m.ty, m.subject, m.object, m.withSubtypes, m.shape)

def mOfRep : MRep → MatchPat
  | (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩

def encMRep : MRep → Bytes :=
  let s := encOpt encSlot
  encPair s (encPair s (encPair s (encPair s (encPair s (encPair encBool (encOpt encShape))))))

def decMRep : Parser MRep :=
  let s := decOpt decSlot
  decPair s (decPair s (decPair s (decPair s (decPair s (decPair decBool (decOpt decShape))))))

def mRepOk : MRep → Prop :=
  let s := optOk slotOk
  pairOk s (pairOk s (pairOk s (pairOk s (pairOk s (pairOk (fun _ => True)
    (optOk (fun _ => True)))))))

theorem mRep_roundTrip : RoundTrip encMRep decMRep mRepOk := by
  have s := opt_roundTrip slot_roundTrip
  exact pair_roundTrip s (pair_roundTrip s (pair_roundTrip s (pair_roundTrip s
    (pair_roundTrip s (pair_roundTrip bool_roundTrip (opt_roundTrip shape_roundTrip))))))

theorem mRep_canon : Canon encMRep decMRep mRepOk := by
  have s := opt_canon slot_canon
  exact pair_canon s (pair_canon s (pair_canon s (pair_canon s
    (pair_canon s (pair_canon bool_canon (opt_canon shape_canon))))))

def encM (m : MatchPat) : Bytes := encMRep (mRep m)
def decM : Parser MatchPat := decVia mOfRep decMRep
def mOk (m : MatchPat) : Prop := mRepOk (mRep m)

theorem m_roundTrip : RoundTrip encM decM mOk :=
  via_roundTrip mRep mOfRep mRep_roundTrip (fun _ => rfl) (fun _ h => h)

theorem m_canon : Canon encM decM mOk :=
  via_canon mRep mOfRep mRep_canon (fun ⟨_, _, _, _, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _, _, _, _⟩ h => h)

/-! ## Goals and clauses -/

mutual
def encG : Goal → Bytes
  | .match_ m => 0 :: encM m
  | .call p args => 1 :: (encId p ++ encList encT args)
  | .or l r => 2 :: (encU32 l.length ++ (l.map encG).flatten ++
      (encU32 r.length ++ (r.map encG).flatten))
  | .not b => 3 :: (encU32 b.length ++ (b.map encG).flatten)
  | .pi x b => 4 :: (encU32 x ++ (encU32 b.length ++ (b.map encG).flatten))
  | .sigma x b => 5 :: (encU32 x ++ (encU32 b.length ++ (b.map encG).flatten))
  | .hyp a b => 6 :: (encU32 a.length ++ (a.map encC).flatten ++
      (encU32 b.length ++ (b.map encG).flatten))
  | .within s b => 7 :: (encSlot s ++ (encU32 b.length ++ (b.map encG).flatten))
def encC : Clause → Bytes
  | .mk p args body => encId p ++ encList encT args ++ (encU32 body.length ++ (body.map encG).flatten)
end

section
variable (m : MatchPat) (p x : Id) (args : List Query.Term) (l r b : List Goal) (a : List Clause)
  (n : Nat) (s : Slot)
theorem encG_match : encG (.match_ m) = 0 :: encM m := by simp [encG]
theorem encG_call : encG (.call p args) = 1 :: (encId p ++ encList encT args) := by simp [encG]
theorem encG_or : encG (.or l r) = 2 :: (encList encG l ++ encList encG r) := by
  simp [encG, encList]
theorem encG_not : encG (.not b) = 3 :: encList encG b := by simp [encG, encList]
theorem encG_pi : encG (.pi n b) = 4 :: (encU32 n ++ encList encG b) := by simp [encG, encList]
theorem encG_sigma : encG (.sigma n b) = 5 :: (encU32 n ++ encList encG b) := by
  simp [encG, encList]
theorem encG_hyp : encG (.hyp a b) = 6 :: (encList encC a ++ encList encG b) := by
  simp [encG, encList]
theorem encG_within : encG (.within s b) = 7 :: (encSlot s ++ encList encG b) := by
  simp [encG, encList]
theorem encC_mk : encC (.mk p args b) = encId p ++ (encList encT args ++ encList encG b) := by
  simp [encC, encList]
end

def gStep (dt : Parser Query.Term) (dg : Parser Goal) (dc : Parser Clause) (t : Nat) :
    Parser Goal := fun r =>
  match t with
  | 0 => (decM r).map fun (m, r) => (.match_ m, r)
  | 1 => (decPair decId (decList dt) r).map fun ((p, a), r) => (.call p a, r)
  | 2 => (decPair (decList dg) (decList dg) r).map fun ((l, k), r) => (.or l k, r)
  | 3 => (decList dg r).map fun (b, r) => (.not b, r)
  | 4 => (decPair decU32 (decList dg) r).map fun ((x, b), r) => (.pi x b, r)
  | 5 => (decPair decU32 (decList dg) r).map fun ((x, b), r) => (.sigma x b, r)
  | 6 => (decPair (decList dc) (decList dg) r).map fun ((a, b), r) => (.hyp a b, r)
  | 7 => (decPair decSlot (decList dg) r).map fun ((s, b), r) => (.within s b, r)
  | _ => none

def cStep (dt : Parser Query.Term) (dg : Parser Goal) : Parser Clause := fun r =>
  (decPair decId (decPair (decList dt) (decList dg)) r).map fun ((p, a, b), r) => (.mk p a b, r)

def decGC : Nat → Parser Goal × Parser Clause
  | 0 => (fun _ => none, fun _ => none)
  | d + 1 =>
    let (dg, dc) := decGC d
    (fun | [] => none | t :: r => gStep (decT d) dg dc t.toNat r, cStep (decT d) dg)

def decG (d : Nat) : Parser Goal := (decGC d).1
def decC (d : Nat) : Parser Clause := (decGC d).2

theorem decG_cons (d : Nat) (t : UInt8) (r : Bytes) :
    decG (d + 1) (t :: r) = gStep (decT d) (decG d) (decC d) t.toNat r := rfl
theorem decC_succ (d : Nat) : decC (d + 1) = cStep (decT d) (decG d) := rfl

def gcOk : Nat → (Goal → Prop) × (Clause → Prop)
  | 0 => (fun _ => False, fun _ => False)
  | d + 1 =>
    let (g, c) := gcOk d
    (fun
      | .match_ m => mOk m
      | .call p a => pairOk idOk (listOk (tOk d)) (p, a)
      | .or l k => pairOk (listOk g) (listOk g) (l, k)
      | .not b => listOk g b
      | .pi x b | .sigma x b => pairOk (· < 2 ^ 32) (listOk g) (x, b)
      | .hyp a b => pairOk (listOk c) (listOk g) (a, b)
      | .within s b => pairOk slotOk (listOk g) (s, b),
     fun | .mk p a b => pairOk idOk (pairOk (listOk (tOk d)) (listOk g)) (p, a, b))

def gOk (d : Nat) : Goal → Prop := (gcOk d).1
def cOk (d : Nat) : Clause → Prop := (gcOk d).2

theorem gc_roundTrip : ∀ d, RoundTrip encG (decG d) (gOk d) ∧ RoundTrip encC (decC d) (cOk d)
  | 0 => ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  | d + 1 => by
    obtain ⟨hg, hc⟩ := gc_roundTrip d
    have ht := t_roundTrip d
    have lg := list_roundTrip hg
    have lc := list_roundTrip hc
    have lt := list_roundTrip ht
    constructor
    · intro g r h
      cases g with
      | match_ m =>
        simp only [encG_match, List.cons_append, decG_cons, gStep]
        rw [m_roundTrip _ _ h]; rfl
      | call p a =>
        simp only [encG_call, List.cons_append, decG_cons, gStep]
        rw [pair_rt id_roundTrip lt p a r h]; rfl
      | or l k =>
        simp only [encG_or, List.cons_append, decG_cons, gStep]
        rw [pair_rt lg lg l k r h]; rfl
      | not b =>
        simp only [encG_not, List.cons_append, decG_cons, gStep]
        rw [lg b r h]; rfl
      | pi x b =>
        simp only [encG_pi, List.cons_append, decG_cons, gStep]
        rw [pair_rt u32_roundTrip lg x b r h]; rfl
      | sigma x b =>
        simp only [encG_sigma, List.cons_append, decG_cons, gStep]
        rw [pair_rt u32_roundTrip lg x b r h]; rfl
      | hyp a b =>
        simp only [encG_hyp, List.cons_append, decG_cons, gStep]
        rw [pair_rt lc lg a b r h]; rfl
      | within s b =>
        simp only [encG_within, List.cons_append, decG_cons, gStep]
        rw [pair_rt slot_roundTrip lg s b r h]; rfl
    · intro c r h
      cases c with
      | mk p a b =>
        rw [encC_mk, decC_succ]
        simp only [cStep]
        have e := pair_rt id_roundTrip (pair_roundTrip lt lg) p (a, b) r h
        simp only [encPair] at e
        rw [e]; rfl

theorem gc_canon : ∀ d, Canon encG (decG d) (gOk d) ∧ Canon encC (decC d) (cOk d)
  | 0 => ⟨fun _ _ _ h => by simp [decG, decGC] at h, fun _ _ _ h => by simp [decC, decGC] at h⟩
  | d + 1 => by
    obtain ⟨hg, hc⟩ := gc_canon d
    have ht := t_canon d
    have lg := list_canon hg
    have lc := list_canon hc
    have lt := list_canon ht
    constructor
    · intro b g r hd
      match b, hd with
      | [], hd => cases hd
      | tg :: b, hd =>
        rw [decG_cons] at hd
        simp only [gStep] at hd
        split at hd
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨x, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := m_canon _ _ _ h1
          exact ⟨by rw [encG_match, List.cons_append, e]; rfl, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon id_canon lt _ _ _ h1
          exact ⟨by rw [encG_call, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon lg lg _ _ _ h1
          exact ⟨by rw [encG_or, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨x, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := lg _ _ _ h1
          exact ⟨by rw [encG_not, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon u32_canon lg _ _ _ h1
          exact ⟨by rw [encG_pi, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon u32_canon lg _ _ _ h1
          exact ⟨by rw [encG_sigma, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon lc lg _ _ _ h1
          exact ⟨by rw [encG_hyp, List.cons_append]; exact congrArg _ e, k⟩
        · rename_i ht; cases tag_eq ht
          obtain ⟨⟨⟨x, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
          obtain ⟨e, k⟩ := pair_canon slot_canon lg _ _ _ h1
          exact ⟨by rw [encG_within, List.cons_append]; exact congrArg _ e, k⟩
        · cases hd
    · intro b c r hd
      rw [decC_succ] at hd
      simp only [cStep] at hd
      obtain ⟨⟨⟨p, a, y⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
      obtain ⟨e, k⟩ := pair_canon id_canon (pair_canon lt lg) _ _ _ h1
      exact ⟨by rw [encC_mk]; simpa [encPair] using e, k⟩

/-! ## Programs: the clause list, nested at most `maxDepth` -/

def encProg (q : Program) : Bytes := encList encC q.clauses
def decProg : Parser Program := decVia Program.mk (decList (decC (Query.maxDepth + 1)))
def progOk (q : Program) : Prop := listOk (cOk (Query.maxDepth + 1)) q.clauses

theorem prog_roundTrip : RoundTrip encProg decProg progOk :=
  via_roundTrip Program.clauses Program.mk (list_roundTrip (gc_roundTrip _).2) (fun _ => rfl)
    (fun _ h => h)

theorem prog_canon : Canon encProg decProg progOk :=
  via_canon Program.clauses Program.mk (list_canon (gc_canon _).2) (fun _ => rfl) (fun _ h => h)

/-! ## Locals -/

def encLocal : Local → Bytes
  | .pred n k => 0 :: (encStr n ++ encU32 k)
  | .sym n => 1 :: encStr n

def decLocal : Parser Local
  | [] => none
  | t :: r => match t.toNat with
    | 0 => (decPair decStr decU32 r).map fun ((n, k), r) => (.pred n k, r)
    | 1 => (decStr r).map fun (n, r) => (.sym n, r)
    | _ => none

def localOk : Local → Prop
  | .pred n k => pairOk strOk (· < 2 ^ 32) (n, k)
  | .sym n => strOk n

theorem local_roundTrip : RoundTrip encLocal decLocal localOk := by
  intro l r h
  cases l with
  | pred n k =>
    simp only [encLocal, List.cons_append, decLocal]
    rw [pair_rt str_roundTrip u32_roundTrip n k r h]; rfl
  | sym n => simp only [encLocal, List.cons_append, decLocal]; rw [str_roundTrip _ _ h]; rfl

theorem local_canon : Canon encLocal decLocal localOk := by
  intro b l r hd
  match b, hd with
  | [], hd => cases hd
  | tg :: b, hd =>
    simp only [decLocal] at hd
    split at hd
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨⟨n, k⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
      obtain ⟨e, k⟩ := pair_canon str_canon u32_canon _ _ _ h1
      exact ⟨by simpa [encLocal, encPair] using e, k⟩
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨n, r'⟩, h1, h2⟩ := map_inv hd; cases h2
      obtain ⟨e, k⟩ := str_canon _ _ _ h1
      exact ⟨by simp [encLocal, e], k⟩
    · cases hd

/-! ## Name tables and hints -/

def encName : String × Id × Id → Bytes := encPair encStr (encPair encId encId)
def decName : Parser (String × Id × Id) := decPair decStr (decPair decId decId)
def nameOk : String × Id × Id → Prop := pairOk strOk (pairOk idOk idOk)

theorem name_roundTrip : RoundTrip encName decName nameOk :=
  pair_roundTrip str_roundTrip (pair_roundTrip id_roundTrip id_roundTrip)
theorem name_canon : Canon encName decName nameOk :=
  pair_canon str_canon (pair_canon id_canon id_canon)

/-! ## Codec errors: the code as its wire number (1–16), where, and a detail -/

def encCode (c : CodecErrorCode) : Bytes := [UInt8.ofNat c.num]
def decCode : Parser CodecErrorCode
  | [] => none
  | t :: r => (CodecErrorCode.all.find? (fun c => c.num == t.toNat)).map (·, r)

theorem code_num_lt (c : CodecErrorCode) : c.num < 256 := by cases c <;> decide

theorem code_roundTrip : RoundTrip encCode decCode (fun _ => True) := by
  intro c r _; cases c <;> rfl

theorem code_canon : Canon encCode decCode (fun _ => True) := by
  intro b c r hd
  match b, hd with
  | [], hd => cases hd
  | t :: b, hd =>
    obtain ⟨c', h1, h2⟩ := map_inv hd
    cases h2
    have hn : c.num = t.toNat := by simpa using List.find?_some h1
    refine ⟨?_, trivial⟩
    simp only [encCode, hn, UInt8.ofNat_toNat, List.cons_append, List.nil_append]

def encAt : ErrorAt → Bytes
  | .id x => 0 :: encId x
  | .pos l c => 1 :: (encU32 l ++ encU32 c)
  | .none => [2]

def decAt : Parser ErrorAt
  | [] => none
  | t :: r => match t.toNat with
    | 0 => (decId r).map fun (x, r) => (.id x, r)
    | 1 => (decPair decU32 decU32 r).map fun ((l, c), r) => (.pos l c, r)
    | 2 => some (.none, r)
    | _ => none

def atOk : ErrorAt → Prop
  | .id x => idOk x
  | .pos l c => pairOk (· < 2 ^ 32) (· < 2 ^ 32) (l, c)
  | .none => True

theorem at_roundTrip : RoundTrip encAt decAt atOk := by
  intro a r h
  cases a with
  | id x => simp only [encAt, List.cons_append, decAt]; rw [id_roundTrip _ _ h]; rfl
  | pos l c =>
    simp only [encAt, List.cons_append, decAt]
    rw [pair_rt u32_roundTrip u32_roundTrip l c r h]; rfl
  | none => rfl

theorem at_canon : Canon encAt decAt atOk := by
  intro b a r hd
  match b, hd with
  | [], hd => cases hd
  | tg :: b, hd =>
    simp only [decAt] at hd
    split at hd
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨x, r'⟩, h1, h2⟩ := map_inv hd; cases h2
      obtain ⟨e, k⟩ := id_canon _ _ _ h1
      exact ⟨by simp [encAt, e], k⟩
    · rename_i ht; cases tag_eq ht
      obtain ⟨⟨⟨l, c⟩, r'⟩, h1, h2⟩ := map_inv hd; cases h2
      obtain ⟨e, k⟩ := pair_canon u32_canon u32_canon _ _ _ h1
      exact ⟨by simpa [encAt, encPair] using e, k⟩
    · rename_i ht; cases tag_eq ht
      cases hd; exact ⟨rfl, trivial⟩
    · cases hd

abbrev ERep := CodecErrorCode × ErrorAt × String

def eRep (e : CodecError) : ERep := (e.code, e.at_, e.detail)
def eOfRep : ERep → CodecError
  | (c, a, d) => ⟨c, a, d⟩

def encErr (e : CodecError) : Bytes := encPair encCode (encPair encAt encStr) (eRep e)
def decErr : Parser CodecError := decVia eOfRep (decPair decCode (decPair decAt decStr))
def errOk (e : CodecError) : Prop := pairOk (fun _ => True) (pairOk atOk strOk) (eRep e)

theorem err_roundTrip : RoundTrip encErr decErr errOk :=
  via_roundTrip eRep eOfRep (pair_roundTrip code_roundTrip (pair_roundTrip at_roundTrip
    str_roundTrip)) (fun _ => rfl) (fun _ h => h)

theorem err_canon : Canon encErr decErr errOk :=
  via_canon eRep eOfRep (pair_canon code_canon (pair_canon at_canon str_canon))
    (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ h => h)

/-! ## Payloads -/

inductive Payload
  | program (q : Program)
  | elements (es : List Element)
  | newElements (ns : List NewElement)
  | nameTable (t : NameTable)
  | locals (ls : List Local)
  | codecError (e : CodecError)
  | text (s : String)
  | hints (h : Query.Hints)
  | id (i : Id)
  | ids (is : List Id)
  | clauses (cs : List Clause)

def Payload.kind : Payload → Kind
  | .program _ => .program | .elements _ => .elements | .newElements _ => .newElements
  | .nameTable _ => .nameTable | .locals _ => .locals | .codecError _ => .codecError
  | .text _ => .text | .hints _ => .hints | .id _ => .id | .ids _ => .ids
  | .clauses _ => .clauses

def Payload.body : Payload → Bytes
  | .program q => encProg q
  | .elements es => encList encEl es
  | .newElements ns => encList encNew ns
  | .nameTable t => encList encName t
  | .locals ls => encList encLocal ls
  | .codecError e => encErr e
  | .text s => encStr s
  | .hints h => encList encStr h
  | .id i => encId i
  | .ids is => encList encId is
  | .clauses cs => encList encC cs

/-- What a payload must satisfy to be encoded faithfully: every number and
length below `2^32`, every id and Value in bounds, nesting at most `maxDepth`. -/
def Payload.Ok : Payload → Prop
  | .program q => progOk q
  | .elements es => listOk elOk es
  | .newElements ns => listOk newOk ns
  | .nameTable t => listOk nameOk t
  | .locals ls => listOk localOk ls
  | .codecError e => errOk e
  | .text s => strOk s
  | .hints h => listOk strOk h
  | .id i => idOk i
  | .ids is => listOk idOk is
  | .clauses cs => listOk (cOk (Query.maxDepth + 1)) cs

def decBody : Kind → Parser Payload
  | .program => decVia .program decProg
  | .elements => decVia .elements (decList decEl)
  | .newElements => decVia .newElements (decList decNew)
  | .nameTable => decVia .nameTable (decList decName)
  | .locals => decVia .locals (decList decLocal)
  | .codecError => decVia .codecError decErr
  | .text => decVia .text decStr
  | .hints => decVia .hints (decList decStr)
  | .id => decVia .id decId
  | .ids => decVia .ids (decList decId)
  | .clauses => decVia .clauses (decList (decC (Query.maxDepth + 1)))

def encPayload (p : Payload) : Bytes := encHeader p.kind ++ p.body

def decPayload : Parser Payload := fun b =>
  (decHeader b).bind fun (k, r) => decBody k r

private theorem map_rt {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : RoundTrip enc dec ok) (c : α → Payload) (x : α) (r : Bytes) (hx : ok x) :
    decVia c dec (enc x ++ r) = some (c x, r) := by
  simp only [decVia]; rw [h x r hx]; rfl

theorem payload_roundTrip : RoundTrip encPayload decPayload Payload.Ok := by
  intro p r hp
  show (decHeader (encHeader p.kind ++ p.body ++ r)).bind _ = _
  rw [List.append_assoc, header_roundTrip, Option.bind_some]
  cases p with
  | program q => exact map_rt prog_roundTrip _ q r hp
  | elements es => exact map_rt (list_roundTrip el_roundTrip) _ es r hp
  | newElements ns => exact map_rt (list_roundTrip new_roundTrip) _ ns r hp
  | nameTable t => exact map_rt (list_roundTrip name_roundTrip) _ t r hp
  | locals ls => exact map_rt (list_roundTrip local_roundTrip) _ ls r hp
  | codecError e => exact map_rt err_roundTrip _ e r hp
  | text s => exact map_rt str_roundTrip _ s r hp
  | hints h => exact map_rt (list_roundTrip str_roundTrip) _ h r hp
  | id i => exact map_rt id_roundTrip _ i r hp
  | ids is => exact map_rt (list_roundTrip id_roundTrip) _ is r hp
  | clauses cs => exact map_rt (list_roundTrip (gc_roundTrip _).2) _ cs r hp

private theorem map_canon {α} {enc : α → Bytes} {dec : Parser α} {ok : α → Prop}
    (h : Canon enc dec ok) (c : α → Payload) {b r : Bytes} {p : Payload}
    (hd : decVia c dec b = some (p, r)) : ∃ x, p = c x ∧ enc x ++ r = b ∧ ok x := by
  obtain ⟨⟨x, r'⟩, h1, h2⟩ := map_inv hd
  cases h2
  exact ⟨x, rfl, h _ _ _ h1⟩

theorem payload_canon : Canon encPayload decPayload Payload.Ok := by
  intro b p r hd
  obtain ⟨⟨k, b₁⟩, hh, hb⟩ := bind_inv hd
  have e₀ := header_canon hh
  subst e₀
  have hd : decBody k b₁ = some (p, r) := hb
  simp only [encPayload, List.append_assoc]
  cases k with
  | program =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon prog_canon _ hd; exact ⟨by rw [← he]; rfl, hok⟩
  | elements =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon el_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | newElements =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon new_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | nameTable =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon name_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | locals =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon local_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | codecError =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon err_canon _ hd; exact ⟨by rw [← he]; rfl, hok⟩
  | text =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon str_canon _ hd; exact ⟨by rw [← he]; rfl, hok⟩
  | hints =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon str_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | id =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon id_canon _ hd; exact ⟨by rw [← he]; rfl, hok⟩
  | ids =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon id_canon) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩
  | clauses =>
    obtain ⟨x, rfl, he, hok⟩ := map_canon (list_canon (gc_canon _).2) _ hd
    exact ⟨by rw [← he]; rfl, hok⟩

/-! ## Whole buffers and the request bound -/

/-- A request is at most 64 MiB; a longer one is refused before any decoding. -/
def maxRequest : Nat := 64 * 1024 * 1024

def encodeWire (p : Payload) : Bytes := encPayload p

/-- One payload filling the whole buffer, within the request bound. -/
def decodeWire (b : Bytes) : Option Payload :=
  if b.length ≤ maxRequest then
    match decPayload b with
    | some (p, []) => some p
    | _ => none
  else none

-- @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses]] {level: proof}
theorem decodeWire_encodeWire (p : Payload) (hp : p.Ok)
    (hs : (encodeWire p).length ≤ maxRequest) : decodeWire (encodeWire p) = some p := by
  have h := payload_roundTrip p [] hp
  rw [List.append_nil] at h
  simp only [encodeWire] at hs ⊢
  simp only [decodeWire, hs, ite_true, h]

-- @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses]] {level: proof}
theorem encodeWire_decodeWire {b : Bytes} {p : Payload} (h : decodeWire b = some p) :
    encodeWire p = b ∧ p.Ok := by
  simp only [decodeWire] at h
  split at h
  · split at h
    · rename_i p' hd
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨he, hok⟩ := payload_canon _ _ _ hd
      rw [List.append_nil] at he
      exact ⟨he, hok⟩
    · cases h
  · cases h

/-- A buffer longer than the request bound never decodes. -/
theorem decodeWire_size {b : Bytes} {p : Payload} (h : decodeWire b = some p) :
    b.length ≤ maxRequest := by
  simp only [decodeWire] at h
  split at h
  · assumption
  · cases h

-- @tg: verifies:: [[openspec:query-codec#ABI request limits]] {level: proof}
/-- `decodeWire` is total on arbitrary bytes: it refuses the buffer, or returns a
payload that re-encodes to exactly those bytes, satisfies `Payload.Ok` (so its
nesting is at most `maxDepth`) and came from at most 64 MiB. -/
theorem decodeWire_total (b : Bytes) :
    decodeWire b = none ∨
      ∃ p, decodeWire b = some p ∧ encodeWire p = b ∧ p.Ok ∧ b.length ≤ maxRequest := by
  cases h : decodeWire b with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨he, hok⟩ := encodeWire_decodeWire h
    exact .inr ⟨p, rfl, he, hok, decodeWire_size h⟩

/-! ## Examples -/

#guard decU32 (encU32 70000) == some (70000, [])
#guard decBool [2] == none && decBool [1, 9] == some (true, [9])
#guard decOpt decU32 [3] == none
#guard decList decU32 (encList encU32 [1, 2, 3]) == some ([1, 2, 3], [])
-- a count larger than the input fails instead of looping
#guard decList decU32 (encU32 1000000) == none
#guard decStr (encStr "héllo") == some ("héllo", [])
-- invalid UTF-8 is rejected
#guard decStr (encLen [0xC3]) == none
#guard decHeader (encHeader .ids ++ [7]) == some (.ids, [7])
-- unknown payload kind 200, unknown format byte 2, bad magic
#guard decHeader (magic ++ [1, 200]) == none
#guard decHeader (magic ++ [2, 1]) == none
#guard decHeader ([0x4D, 0x53, 0x51, 0x58, 1, 1]) == none
#guard (decodeWire (encodeWire (.ids [⟨1⟩, ⟨2⟩]))).isSome
#guard (decodeWire (encodeWire (.text "?- p(X)."))).isSome
-- truncated buffer, trailing byte
#guard (decodeWire ((encodeWire (.ids [⟨1⟩, ⟨2⟩])).dropLast)).isNone
#guard (decodeWire (encodeWire (.id ⟨7⟩) ++ [0])).isNone
-- every payload kind round-trips through the buffer bytes
def roundTrips (p : Payload) : Bool := (decodeWire (encodeWire p)).map encodeWire == some (encodeWire p)
#guard roundTrips (.program ⟨[]⟩)  -- an empty program is a wire value; the codec rejects it
#guard roundTrips (.program ⟨[.mk 7 [.var 0, .app 9 [.val (.str [120]), .lam 1 (.var 1)]]
  [.match_ ⟨some (.var 0), none, some (.const 3), none, some (.val (.int 5)), true, some .link⟩,
   .or [.call 8 [.var 0]] [.not [.pi 2 [.sigma 3 [.within (.var 0) []]]]],
   .hyp [.mk 8 [.const 4] []] [.call 8 [.const 4]]]]⟩)
#guard roundTrips (.nameTable [("owner", ⟨1⟩, ⟨2⟩)])
#guard roundTrips (.locals [.pred "owner" 2, .sym "f"])
#guard roundTrips (.codecError ⟨.notAClause, .pos 3 14, "q:HypClause"⟩)
#guard roundTrips (.hints ["X Y", ""])
#guard roundTrips (.clauses [.mk 1 [] []])
#guard encCode .parseError == [1] && encCode .notAClause == [16]
-- a 1 MiB Str
#guard roundTrips (.text (String.ofList (List.replicate (1024 * 1024) 'a')))
-- a Bool byte 2 in a Match is rejected
#guard encM ⟨none, none, none, none, none, false, none⟩ == [0, 0, 0, 0, 0, 0, 0]
#guard (decM [0, 0, 0, 0, 0, 2, 0]).isNone
-- an unknown payload kind and an unknown error code are rejected
#guard (decodeWire (magic ++ [1, 12])).isNone
#guard (decCode [0]).isNone && (decCode [17]).isNone
-- nesting: 4,096 levels decode, 4,097 are rejected
def nest : Nat → Query.Term
  | 0 => .var 0
  | n + 1 => .lam 0 (nest n)
#guard roundTrips (.program ⟨[.mk 1 [nest 4095] []]⟩)
#guard (decodeWire (encodeWire (.program ⟨[.mk 1 [nest 4096] []]⟩))).isNone

end Wire
end Metastrudel
