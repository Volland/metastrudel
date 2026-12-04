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

/-- The scan-request encoding round-trips. -/
theorem decodeScan_encodeScan (p : ScanPattern) : ScanOk p → decodeScan (encodeScan p) = some p := sorry

end Metastrudel.Elpi
