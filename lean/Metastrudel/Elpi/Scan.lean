import Metastrudel.Encoding
import Metastrudel.Graph

/-!
# The scan request of the host predicate `metastrudel.scan`

Design D7 of `add-reasoning`: a scan request crosses to Rust as bytes, never
as a Lean object ([[openspec:reasoning#Host predicate payloads are bytes]]):
the version byte `0x01`, a presence bitmap for the six `ScanPattern` fields
(bit 0 shape, 1 home, 2 type, 3 subject, 4 object, 5 member_of), then each
present field in that order: the shape as one byte (0 atom, 1 link), ids in
the identity encoding (`encId`), the type filter as one byte (0 exact,
1 with subtypes) and an id, the object as an identity-encoded Term.

A spec module: total, no partial accessor.
-/
namespace Metastrudel.Elpi

def scanVersion : UInt8 := 1

def bitOf (b : Bool) (k : Nat) : Nat := if b then 2 ^ k else 0

def encShape : Shape → Bytes
  | .atom => [0]
  | .link => [1]

def decShape : Parser Shape
  | 0 :: r => some (.atom, r)
  | 1 :: r => some (.link, r)
  | _ => none

def encTyFilter : TyFilter → Bytes
  | .exact t => 0 :: encId t
  | .withSubtypes t => 1 :: encId t

def decTyFilter : Parser TyFilter
  | 0 :: r => (decId r).map fun (t, r') => (.exact t, r')
  | 1 :: r => (decId r).map fun (t, r') => (.withSubtypes t, r')
  | _ => none

def encOptField {α} (enc : α → Bytes) : Option α → Bytes
  | some x => enc x
  | none => []

/-- A field that the bitmap marks present is read; an absent one is `none`. -/
def decField {α} (present : Bool) (dec : Parser α) : Parser (Option α) := fun b =>
  if present then (dec b).map fun (x, r) => (some x, r) else some (none, b)

-- @tg: implements:: [[openspec:reasoning#Host predicate payloads are bytes]]
def encodeScan (p : ScanPattern) : Bytes :=
  let bm := bitOf p.shape.isSome 0 + bitOf p.home.isSome 1 + bitOf p.type.isSome 2 +
    bitOf p.subject.isSome 3 + bitOf p.object.isSome 4 + bitOf p.memberOf.isSome 5
  [scanVersion, bm.toUInt8] ++ encOptField encShape p.shape ++ encOptField encId p.home ++
    encOptField encTyFilter p.type ++ encOptField encId p.subject ++ encOptField encTerm p.object ++
    encOptField encId p.memberOf

def decodeScan : Bytes → Option ScanPattern
  | v :: bm :: r =>
    if v ≠ scanVersion ∨ 64 ≤ bm.toNat then none else
    let has (k : Nat) : Bool := bm.toNat / 2 ^ k % 2 == 1
    do
      let (shape, r) ← decField (has 0) decShape r
      let (home, r) ← decField (has 1) decId r
      let (type, r) ← decField (has 2) decTyFilter r
      let (subject, r) ← decField (has 3) decId r
      let (object, r) ← decField (has 4) decTerm r
      let (memberOf, r) ← decField (has 5) decId r
      if r.isEmpty then some { shape, home, type, subject, object, memberOf } else none
  | _ => none

def tyFilterOk : TyFilter → Prop
  | .exact t | .withSubtypes t => idOk t

/-- Every id fits 128 bits and the object is a well-formed Term. -/
def ScanOk (p : ScanPattern) : Prop :=
  (∀ i, p.home = some i → idOk i) ∧ (∀ f, p.type = some f → tyFilterOk f) ∧
  (∀ i, p.subject = some i → idOk i) ∧ (∀ t, p.object = some t → termOk t) ∧
  (∀ i, p.memberOf = some i → idOk i)

theorem decShape_encShape (s : Shape) (r : Bytes) : decShape (encShape s ++ r) = some (s, r) := by
  cases s <;> rfl

theorem decTyFilter_encTyFilter (f : TyFilter) (r : Bytes) (h : tyFilterOk f) :
    decTyFilter (encTyFilter f ++ r) = some (f, r) := by
  cases f with
  | exact t =>
    simp only [encTyFilter, List.cons_append, decTyFilter]
    rw [id_roundTrip t r h]; rfl
  | withSubtypes t =>
    simp only [encTyFilter, List.cons_append, decTyFilter]
    rw [id_roundTrip t r h]; rfl

/-- A field the bitmap marks present is read back; an absent one reads as `none`. -/
theorem decField_enc {α : Type} (enc : α → Bytes) (dec : Parser α) (ok : α → Prop)
    (hrt : ∀ x r, ok x → dec (enc x ++ r) = some (x, r)) (o : Option α)
    (hok : ∀ x, o = some x → ok x) (r : Bytes) :
    decField o.isSome dec (encOptField enc o ++ r) = some (o, r) := by
  cases o with
  | none => simp [decField, encOptField]
  | some x => simp [decField, encOptField, hrt x r (hok x rfl)]

theorem bitmap_facts (b0 b1 b2 b3 b4 b5 : Bool) :
    let bm := bitOf b0 0 + bitOf b1 1 + bitOf b2 2 + bitOf b3 3 + bitOf b4 4 + bitOf b5 5
    bm < 64 ∧ (bm / 2 ^ 0 % 2 == 1) = b0 ∧ (bm / 2 ^ 1 % 2 == 1) = b1 ∧ (bm / 2 ^ 2 % 2 == 1) = b2 ∧
      (bm / 2 ^ 3 % 2 == 1) = b3 ∧ (bm / 2 ^ 4 % 2 == 1) = b4 ∧ (bm / 2 ^ 5 % 2 == 1) = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

-- @tg: verifies:: [[openspec:reasoning#Host predicate payloads are bytes]] {level: proof}
/-- The scan-request encoding round-trips. -/
theorem decodeScan_encodeScan (p : ScanPattern) : ScanOk p → decodeScan (encodeScan p) = some p := by
  intro hok
  obtain ⟨shape, home, type, subject, object, memberOf⟩ := p
  obtain ⟨hh, ht, hs, ho, hm⟩ := hok
  simp only at hh ht hs ho hm
  obtain ⟨hlt, h0, h1, h2, h3, h4, h5⟩ := bitmap_facts shape.isSome home.isSome type.isSome
    subject.isSome object.isSome memberOf.isSome
  generalize hbm : bitOf shape.isSome 0 + bitOf home.isSome 1 + bitOf type.isSome 2 +
    bitOf subject.isSome 3 + bitOf object.isSome 4 + bitOf memberOf.isSome 5 = bm at hlt h0 h1 h2 h3 h4 h5
  have hbyte : (bm.toUInt8).toNat = bm := by
    show (UInt8.ofNat bm).toNat = bm
    rw [UInt8.toNat_ofNat']
    omega
  have hf0 := decField_enc encShape decShape (fun _ => True) (fun x r _ => decShape_encShape x r) shape
    (fun _ _ => trivial)
  have hf1 := decField_enc encId decId idOk (fun x r h => id_roundTrip x r h) home hh
  have hf2 := decField_enc encTyFilter decTyFilter tyFilterOk
    (fun x r h => decTyFilter_encTyFilter x r h) type ht
  have hf3 := decField_enc encId decId idOk (fun x r h => id_roundTrip x r h) subject hs
  have hf4 := decField_enc encTerm decTerm termOk (fun x r h => term_roundTrip x r h) object ho
  have hf5 := decField_enc encId decId idOk (fun x r h => id_roundTrip x r h) memberOf hm
  unfold encodeScan
  rw [hbm]
  simp only [List.cons_append, List.nil_append, decodeScan]
  rw [hbyte]
  have hv : ¬ (scanVersion ≠ scanVersion ∨ 64 ≤ bm) := by simp [hlt]
  simp only [hv, if_false]
  simp only [List.append_assoc]
  have hf5' : decField memberOf.isSome decId (encOptField encId memberOf) = some (memberOf, []) := by
    simpa using hf5 []
  rw [h0, h1, h2, h3, h4, h5]
  simp only [hf0, hf1, hf2, hf3, hf4, hf5', bind, Option.bind, List.isEmpty_nil, if_true]


end Metastrudel.Elpi
