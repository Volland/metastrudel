import Metastrudel.PresentProof
import Metastrudel.Frontend.Common

/-!
# Names of auxiliary predicates

Design D8 of `add-query-frontends` and
[[tg.md/adr/0089-front-end-queries-run-unstored]]. The entry predicate and
every auxiliary predicate of a translation is named by the identity hash of the
canonical encoding of its own clauses, with the names of the predicates they
call already substituted (the program is not recursive, so names are computed
bottom-up). Two Compiled queries therefore share a predicate name only when
they define it by the same clauses, and compiling, storing or running one
never changes the rows of another.

A definition (`AuxDef`) is the list of its clauses without the predicate:
head arguments and body per clause. Its bytes are the codec wire encoding
(`Wire.encProg`) of those clauses with the head predicate replaced by the
placeholder `auxSelf`, so a clause never hashes its own name. The name is
`aux.` and the 32 lowercase hex digits of the id `hashToId (H (domain ++ bytes))`,
and the predicate's id in a home is the M2 `localId` of that name and arity.

`auxName_private` holds under the collision-freeness hypothesis of the M2
content-id laws, stated for the two definitions compared (`hashToId ∘ H` is
not injective, `Query.not_injective_hashToId`), and for definitions the wire
encoding can carry (`AuxOk`, the codec's `progOk`).
-/
namespace Metastrudel.Frontend

open Metastrudel.Query (Clause Program)

/-- An auxiliary predicate's clauses without its name: head arguments and body. -/
abbrev AuxDef := List (List Query.Term × List Query.Goal)

/-- The placeholder for the predicate itself in the hashed encoding. -/
def auxSelf : Id := 0

/-- The clauses of a definition, headed by `p`. -/
def AuxDef.clauses (p : Id) (d : AuxDef) : List Clause := d.map fun c => .mk p c.1 c.2

/-- The domain separator of auxiliary names. -/
def auxDomain : Bytes := "metastrudel.frontend.aux".toUTF8.toList

/-- The canonical encoding of a definition. -/
def auxBytes (d : AuxDef) : Bytes := Wire.encProg ⟨d.clauses auxSelf⟩

def auxHash (H : Bytes → Bytes) (d : AuxDef) : Id := hashToId (H (auxDomain ++ auxBytes d))

-- @tg: implements:: [[openspec:frontends#Auxiliary predicates are private to their query]]
/-- The name of the predicate a definition defines. -/
def auxName (H : Bytes → Bytes) (d : AuxDef) : String := "aux." ++ Query.idHex (auxHash H d)

/-- Its id in home `h` with arity `k`: the M2 `localId` of the name. -/
def auxPred (H : Bytes → Bytes) (h : Id) (d : AuxDef) (k : Nat) : Id :=
  Query.localId H h (.pred (auxName H d) k)

/-- The definition, as program clauses of its own predicate. -/
def auxClauses (H : Bytes → Bytes) (h : Id) (d : AuxDef) (k : Nat) : List Clause :=
  d.clauses (auxPred H h d k)

/-- The wire encoding carries the definition (the codec's bounds). -/
def AuxOk (d : AuxDef) : Prop := Wire.progOk ⟨d.clauses auxSelf⟩

/-- No hash collision between the encodings of two definitions: the
collision-freeness hypothesis of the M2 content-id laws, for these two. -/
def AuxCollisionFree (H : Bytes → Bytes) (d₁ d₂ : AuxDef) : Prop :=
  auxHash H d₁ = auxHash H d₂ → auxBytes d₁ = auxBytes d₂

theorem hashToId_lt (b : Bytes) : (hashToId b).raw < 2 ^ 128 := by
  simp only [hashToId, Id.kindBit]
  have := Nat.mod_lt ((readNat 16 (b ++ List.replicate 16 0)).elim 0 (·.1)) (show 0 < 2 ^ 127 by decide)
  omega

theorem clauses_inj (p : Id) : ∀ {d₁ d₂ : AuxDef}, d₁.clauses p = d₂.clauses p → d₁ = d₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [AuxDef.clauses] at h
  | _ :: _, [], h => by simp [AuxDef.clauses] at h
  | c₁ :: d₁, c₂ :: d₂, h => by
    simp only [AuxDef.clauses, List.map_cons, List.cons.injEq, Clause.mk.injEq] at h
    obtain ⟨⟨-, ha, hb⟩, hr⟩ := h
    have : d₁ = d₂ := clauses_inj p (by simpa [AuxDef.clauses] using hr)
    rw [Prod.ext ha hb, this]

-- @tg: verifies:: [[openspec:frontends#Auxiliary predicates are private to their query]] {level: proof}
/-- Two definitions get one name only when they are the same clauses. -/
theorem auxName_private (H : Bytes → Bytes) {d₁ d₂ : AuxDef} (h₁ : AuxOk d₁) (h₂ : AuxOk d₂)
    (hcf : AuxCollisionFree H d₁ d₂) (h : auxName H d₁ = auxName H d₂) : d₁ = d₂ := by
  simp only [auxName] at h
  have hx : Query.idHex (auxHash H d₁) = Query.idHex (auxHash H d₂) := (String.append_right_inj _).mp h
  have hid : auxHash H d₁ = auxHash H d₂ := by
    have e1 := Query.PresentProof.parseRefText_idHex _ (hashToId_lt (H (auxDomain ++ auxBytes d₁)))
    have e2 := Query.PresentProof.parseRefText_idHex _ (hashToId_lt (H (auxDomain ++ auxBytes d₂)))
    simp only [auxHash] at hx e1 e2 ⊢
    rw [hx, e2] at e1
    exact (Option.some.inj e1).symm
  have hb := hcf hid
  simp only [auxBytes] at hb
  have hp := (prefixFree_of Wire.prog_roundTrip h₁ h₂ (r₁ := []) (r₂ := []) (by simpa using hb)).1
  exact clauses_inj auxSelf (Program.mk.inj hp)

/-- Two definitions share a name exactly when they are equal (under
`auxName_private`'s hypotheses), so the clauses one Compiled query adds never
join another query's predicate. -/
theorem auxName_eq_iff (H : Bytes → Bytes) {d₁ d₂ : AuxDef} (h₁ : AuxOk d₁) (h₂ : AuxOk d₂) (hcf : AuxCollisionFree H d₁ d₂) :
    auxName H d₁ = auxName H d₂ ↔ d₁ = d₂ :=
  ⟨auxName_private H h₁ h₂ hcf, fun e => e ▸ rfl⟩

/-! ## Examples -/

namespace AuxExamples

-- `ex(A) :- age alice A.` and `ex(A) :- name alice A.`
def age : Id := ⟨70010⟩
def name' : Id := ⟨70011⟩
def alice : Id := ⟨70001⟩
def body (p : Id) : List Query.Goal :=
  [.match_ ⟨none, none, some (.const p), some (.const alice), some (.var 0), true, some .link⟩]
def d₁ : AuxDef := [([.var 0], body age)]
def d₂ : AuxDef := [([.var 0], body name')]

#guard auxName blake3 d₁ != auxName blake3 d₂
#guard auxName blake3 d₁ == auxName blake3 [([.var 0], body age)]
#guard (auxName blake3 d₁).length == 36
#guard auxPred blake3 ⟨5000⟩ d₁ 1 != auxPred blake3 ⟨5000⟩ d₂ 1
-- The head predicate does not enter the name: the clauses headed by the name are the same definition.
#guard (auxClauses blake3 ⟨5000⟩ d₁ 1).map Clause.pred == [auxPred blake3 ⟨5000⟩ d₁ 1]

end AuxExamples

end Metastrudel.Frontend
