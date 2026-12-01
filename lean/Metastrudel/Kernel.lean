/-!
# Kernel types

Elements in two shapes, the eight closed primitive Values, ids and time.
The shape lives in the type: `link : Option (Id × Term)`, so a subject
without an object cannot be built ([[openspec:kernel#Element shapes]]).

Representation choices: ids, timestamps and value payloads are `Nat`/`Int`
with explicit bounds (`Id.inBounds`, `Timestamp.inBounds`, `Value.inBounds`),
because `omega` and `simp` reason about them directly. An element outside
the bounds is `malformed` ([[kernel-invariants#^malformed]]); the storage
codec only produces and accepts bounded elements.
-/
namespace Metastrudel

/-! ## Ids and time -/

/-- An element id: a 128-bit unsigned integer. Bit 127 tags hash-derived ids
(ADR 0030); `[0, 2^16)` is reserved (ADR 0020, ADR 0032). -/
structure Id where
  raw : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

instance : Ord Id := ⟨fun a b => compare a.raw b.raw⟩
instance : LT Id := ⟨fun a b => a.raw < b.raw⟩
instance : LE Id := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : Id) : Decidable (a < b) := inferInstanceAs (Decidable (a.raw < b.raw))
instance (a b : Id) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.raw ≤ b.raw))
instance {n : Nat} : OfNat Id n := ⟨⟨n⟩⟩

def Id.bound : Nat := 2 ^ 128
def Id.kindBit : Nat := 2 ^ 127
def Id.reservedEnd : Nat := 2 ^ 16
def Id.inBounds (i : Id) : Bool := i.raw < Id.bound
/-- Bit 127 is set: a content id or a key-link id. -/
def Id.isHashed (i : Id) : Bool := i.raw / Id.kindBit % 2 == 1
def Id.isReserved (i : Id) : Bool := i.raw < Id.reservedEnd

/-- Microseconds since 1970-01-01T00:00:00Z (UTC), an `i64`. -/
notation "Timestamp" => Int

def Timestamp.min : Int := -(2 ^ 63)
def Timestamp.max : Int := 2 ^ 63 - 1
def Timestamp.inBounds (t : Int) : Bool := Timestamp.min ≤ t && t ≤ Timestamp.max

/-- A half-open interval `[start, stop)`; `stop = none` is open (∞). -/
structure Interval where
  start : Timestamp
  stop : Option Timestamp
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Interval

/-- The interval `[t, ∞)`. -/
def from_ (t : Timestamp) : Interval := ⟨t, none⟩
/-- `[min Timestamp, ∞)`: the interval of the prelude and of timeless elements. -/
def always : Interval := ⟨Timestamp.min, none⟩

def isOpen (i : Interval) : Bool := i.stop.isNone
def contains (i : Interval) (t : Timestamp) : Bool :=
  i.start ≤ t && match i.stop with | none => true | some e => t < e
/-- Non-empty and not reversed. -/
def nonempty (i : Interval) : Bool :=
  match i.stop with | none => true | some e => i.start < e
def inBounds (i : Interval) : Bool :=
  Timestamp.inBounds i.start && match i.stop with | none => true | some e => Timestamp.inBounds e
/-- `i ⊆ j`. -/
def sub (i j : Interval) : Bool :=
  j.start ≤ i.start &&
    match i.stop, j.stop with
    | _, none => true
    | none, some _ => false
    | some a, some b => a ≤ b

end Interval

/-- Valid and transaction interval of a version. -/
structure TimeIv where
  valid : Interval
  tx : Interval
  deriving DecidableEq, Repr, Hashable, Inhabited

/-! ## Values -/

/-- The eight primitives, in rank order (ADR 0009). -/
inductive Prim
  | bool | int | dec | str | bytes | time | duration | iri
  deriving DecidableEq, Repr, Hashable, Inhabited

def Prim.rank : Prim → Nat
  | .bool => 0 | .int => 1 | .dec => 2 | .str => 3
  | .bytes => 4 | .time => 5 | .duration => 6 | .iri => 7

theorem Prim.rank_injective : ∀ {p q : Prim}, p.rank = q.rank → p = q := by
  intro p q h; cases p <;> cases q <;> simp_all [Prim.rank]

/-- A Value. `Str` and `Iri` hold their UTF-8 bytes: equality is bytewise and
nothing is normalised ([[kernel-invariants#^malformed]]). A `Dec` is
`mantissa / 10^scale`. -/
inductive Value
  | bool (b : Bool)
  | int (i : Int)
  | dec (mantissa : Int) (scale : Nat)
  | str (utf8 : List UInt8)
  | bytes (b : List UInt8)
  | time (t : Int)
  | duration (d : Int)
  | iri (utf8 : List UInt8)
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Value

def prim : Value → Prim
  | .bool _ => .bool | .int _ => .int | .dec _ _ => .dec | .str _ => .str
  | .bytes _ => .bytes | .time _ => .time | .duration _ => .duration | .iri _ => .iri

def maxLen : Nat := 1048576
def i64Ok (i : Int) : Bool := -(2 ^ 63) ≤ i && i < 2 ^ 63
def utf8Ok (b : List UInt8) : Bool := ByteArray.validateUTF8 ⟨b.toArray⟩

/-- Dec bounds: `|m| < 2^96`, `scale ≤ 28`, and normalised: no trailing
decimal zero in the mantissa while the scale is positive (so zero is `(0,0)`). -/
def decOk (m : Int) (s : Nat) : Bool :=
  m.natAbs < 2 ^ 96 && s ≤ 28 && (s == 0 || m % 10 != 0)

/-- The bounds of [[kernel-invariants#^malformed]]. -/
def inBounds : Value → Bool
  | .bool _ => true
  | .int i | .time i | .duration i => i64Ok i
  | .dec m s => decOk m s
  | .str b => b.length ≤ maxLen && utf8Ok b
  | .iri b => b.length ≤ maxLen && utf8Ok b && !b.isEmpty
  | .bytes b => b.length ≤ maxLen

/-- Normalise a decimal: strip trailing zeros while the scale is positive. -/
def normDec (m : Int) : Nat → Int × Nat
  | 0 => (m, 0)
  | s + 1 => if m % 10 == 0 then normDec (m / 10) s else (m, s + 1)

/-- The one Dec form of `m / 10^s`. -/
def mkDec (m : Int) (s : Nat) : Value := let p := normDec m s; .dec p.1 p.2

def ofString (s : String) : Value := .str s.toUTF8.toList
def iriOf (s : String) : Value := .iri s.toUTF8.toList

/-- Lexicographic comparison of byte strings. -/
def cmpBytes : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match compare a.toNat b.toNat with
    | .eq => cmpBytes as bs
    | o => o

/-- Order within one primitive. -/
def cmpSame : Value → Value → Ordering
  | .bool a, .bool b => compare a.toNat b.toNat
  | .int a, .int b | .time a, .time b | .duration a, .duration b => compare a b
  | .dec m s, .dec n t => compare (m * 10 ^ t) (n * 10 ^ s)
  | .str a, .str b | .bytes a, .bytes b | .iri a, .iri b => cmpBytes a b
  | a, b => compare a.prim.rank b.prim.rank

/-- The total order on Values: by primitive rank, then by value. -/
def cmp (a b : Value) : Ordering :=
  match compare a.prim.rank b.prim.rank with
  | .eq => cmpSame a b
  | o => o

instance : Ord Value := ⟨cmp⟩
instance : LT Value := ⟨fun a b => cmp a b = .lt⟩
instance (a b : Value) : Decidable (a < b) := inferInstanceAs (Decidable (cmp a b = .lt))

-- @tg: verifies:: [[openspec:kernel#Primitive values]] {level: proof}
/-- Values order by primitive first. -/
theorem lt_of_prim_lt {a b : Value} (h : a.prim.rank < b.prim.rank) : a < b := by
  show cmp a b = .lt
  simp [cmp, compare, compareOfLessAndEq, h]

-- @tg: verifies:: [[openspec:kernel#Primitive values]] {level: proof}
/-- Values of different primitives are never equal. -/
theorem ne_of_prim_ne {a b : Value} (h : a.prim ≠ b.prim) : a ≠ b := by
  intro hab; exact h (hab ▸ rfl)

end Value

/-! ## Terms and Elements -/

/-- The object of a Link: an Element id or a Value. -/
inductive Term
  | ref (id : Id)
  | val (v : Value)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- What a client asserts: no transaction interval, optional valid interval. -/
structure NewElement where
  id : Id
  home : Id
  type : Id
  link : Option (Id × Term)
  valid : Option Interval
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- One stored version of an Element. `link = none` is an Atom;
`link = some (subject, object)` is a Link (ADR 0002). -/
structure Element where
  id : Id
  home : Id
  type : Id
  link : Option (Id × Term)
  valid : Interval
  tx : Interval
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Element

def isAtom (e : Element) : Bool := e.link.isNone
def isLink (e : Element) : Bool := e.link.isSome
def subject? (e : Element) : Option Id := e.link.map (·.1)
def object? (e : Element) : Option Term := e.link.map (·.2)
def time (e : Element) : TimeIv := ⟨e.valid, e.tx⟩
def live (e : Element) : Bool := e.tx.isOpen

-- @tg: verifies:: [[openspec:kernel#Element shapes]] {level: proof}
/-- The shape is enforced by the type: an Element is a Link exactly when it
has both a subject and an object, and an Atom exactly when it has neither. -/
theorem isLink_iff (e : Element) : e.isLink ↔ ∃ s o, e.link = some (s, o) := by
  cases h : e.link with
  | none => simp [isLink, h]
  | some p => exact ⟨fun _ => ⟨p.1, p.2, rfl⟩, fun _ => by simp [isLink, h]⟩

-- @tg: verifies:: [[openspec:kernel#Element shapes]] {level: proof}
theorem isAtom_iff (e : Element) : e.isAtom ↔ e.subject? = none ∧ e.object? = none := by
  cases h : e.link <;> simp [isAtom, subject?, object?, h]

theorem isAtom_xor_isLink (e : Element) : e.isAtom = !e.isLink := by
  cases h : e.link <;> simp [isAtom, isLink, h]

end Element

/-! ## Examples -/

def exAtom : Element := ⟨⟨70000⟩, ⟨1⟩, ⟨10⟩, none, .from_ 5, .from_ 5⟩
def exLink : Element := ⟨⟨70001⟩, ⟨1⟩, ⟨12⟩, some (⟨70000⟩, .val (.ofString "x")), .from_ 5, .from_ 5⟩

#guard exAtom.isAtom && !exAtom.isLink
#guard exLink.isLink && !exLink.isAtom
#guard exLink.subject? == some ⟨70000⟩
-- Dec has one form; zero is (0, 0).
#guard Value.mkDec 150 2 == Value.mkDec 15 1
#guard Value.mkDec 0 2 == Value.dec 0 0
#guard (Value.mkDec 0 2).inBounds
#guard !(Value.dec 150 2).inBounds
#guard !(Value.dec 0 1).inBounds
#guard !(Value.dec 1 29).inBounds
#guard (Value.dec 1 28).inBounds
#guard !(Value.dec (2 ^ 96) 0).inBounds
#guard (Value.dec (2 ^ 96 - 1) 0).inBounds
-- Str bound: 1,048,576 bytes accepted, 1,048,577 rejected.
#guard (Value.str (List.replicate 1048576 65)).inBounds
#guard !(Value.str (List.replicate 1048577 65)).inBounds
#guard !(Value.str [0xff]).inBounds
#guard !(Value.iri []).inBounds
#guard !(Value.int (2 ^ 63)).inBounds
#guard (Value.int (-(2 ^ 63))).inBounds
-- No cross-primitive equality; Int 1 sorts before Dec 1.0.
#guard Value.int 1 != Value.mkDec 10 1
#guard decide (Value.int 1 < Value.mkDec 10 1)
#guard decide (Value.bool true < Value.int (-5))
#guard decide (Value.mkDec 15 1 < Value.mkDec 2 0)

end Metastrudel
