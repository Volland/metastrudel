import Metastrudel.Encoding
import Metastrudel.Blake3

/-!
# Content-addressed identity

Content ids and key-link ids (design D3, ADR 0019, ADR 0020, ADR 0030).
Every function takes the hash `H : Bytes → Bytes` as a parameter, so a test
can inject a weak hash and exercise the collision path; `blake3` is the hash
of `metastrudel/v1`.

* A **key entry** is `(type, object, sub-entries)`; sub-entries are sorted by
  their identity bytes, recursively (`KeyEntry.canon`).
* A **content id** is the first 16 bytes of
  `H("metastrudel/v1/el" ‖ home ‖ type ‖ sorted key entries)` with bit 127 set.
* A **key-link id** is the first 16 bytes of
  `H("metastrudel/v1/kl" ‖ subject ‖ key entry)` with bit 127 set.
-/
namespace Metastrudel

/-- Byte strings ordered lexicographically. -/
def bytesLe (a b : Bytes) : Bool := decide (a ≤ b)

def keLe (a b : KeyEntry) : Bool := bytesLe (encKE a) (encKE b)

/-- Sort key entries by their identity bytes. -/
def sortKE (l : List KeyEntry) : List KeyEntry := l.mergeSort keLe

mutual
/-- The canonical form of a key entry: sub-entries canonical and sorted. -/
def KeyEntry.canon : KeyEntry → KeyEntry
  | ⟨t, o, subs⟩ => ⟨t, o, sortKE (canonL subs)⟩
def canonL : List KeyEntry → List KeyEntry
  | [] => []
  | k :: ks => k.canon :: canonL ks
end

theorem canonL_eq_map : ∀ l : List KeyEntry, canonL l = l.map KeyEntry.canon
  | [] => rfl
  | k :: ks => by simp [canonL, canonL_eq_map ks]

theorem OkL_iff : ∀ l : List KeyEntry, KeyEntry.OkL l ↔ ∀ x ∈ l, x.Ok
  | [] => by simp [KeyEntry.OkL]
  | k :: ks => by simp [KeyEntry.OkL, OkL_iff ks]

mutual
theorem canon_ok : ∀ k : KeyEntry, k.Ok → k.canon.Ok
  | ⟨t, o, subs⟩, h => by
    simp only [KeyEntry.Ok] at h
    simp only [KeyEntry.canon, KeyEntry.Ok]
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · rw [sortKE, List.length_mergeSort, canonL_eq_map, List.length_map]; exact h.2.2.1
    · rw [OkL_iff]; intro x hx
      rw [sortKE, List.mem_mergeSort] at hx
      exact (OkL_iff _).1 (canonL_ok subs h.2.2.2) x hx
theorem canonL_ok : ∀ l : List KeyEntry, KeyEntry.OkL l → KeyEntry.OkL (canonL l)
  | [], _ => trivial
  | k :: ks, h => ⟨canon_ok k h.1, canonL_ok ks h.2⟩
end

theorem bytesLe_trans : ∀ a b c : Bytes, bytesLe a b = true → bytesLe b c = true → bytesLe a c = true := by
  intro a b c h1 h2; simp only [bytesLe, decide_eq_true_eq] at *; exact List.le_trans h1 h2

theorem bytesLe_total : ∀ a b : Bytes, (bytesLe a b || bytesLe b a) = true := by
  intro a b; simp only [bytesLe, Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total a b

/-- On in-bounds entries, the byte order is antisymmetric, because the
identity encoding is injective. -/
theorem keLe_antisymm {a b : KeyEntry} (ha : a.Ok) (hb : b.Ok)
    (h1 : keLe a b = true) (h2 : keLe b a = true) : a = b := by
  simp only [keLe, bytesLe, decide_eq_true_eq] at h1 h2
  have he : encKE a = encKE b := List.le_antisymm h1 h2
  exact (encKE_pf a b [] [] ha hb (by simp [he])).1

theorem sortKE_perm {l₁ l₂ : List KeyEntry} (hp : l₁.Perm l₂) (h₁ : ∀ x ∈ l₁, x.Ok) :
    sortKE l₁ = sortKE l₂ := by
  have h₂ : ∀ x ∈ l₂, x.Ok := fun x hx => h₁ x (hp.mem_iff.2 hx)
  apply List.Perm.eq_of_pairwise (le := fun a b => keLe a b = true)
  · intro a b ha hb hab hba
    rw [sortKE, List.mem_mergeSort] at ha hb
    exact keLe_antisymm (h₁ a ha) (h₂ b hb) hab hba
  · exact List.pairwise_mergeSort (le := keLe) (fun a b c => bytesLe_trans (encKE a) (encKE b) (encKE c))
      (fun a b => bytesLe_total (encKE a) (encKE b)) l₁
  · exact List.pairwise_mergeSort (le := keLe) (fun a b c => bytesLe_trans (encKE a) (encKE b) (encKE c))
      (fun a b => bytesLe_total (encKE a) (encKE b)) l₂
  · exact (List.mergeSort_perm l₁ keLe).trans (hp.trans (List.mergeSort_perm l₂ keLe).symm)

/-- The canonical, sorted list of key entries of an Atom. -/
def canonEntries (es : List KeyEntry) : List KeyEntry := sortKE (canonL es)

/-- 16 bytes of a hash as an id, with bit 127 set (ADR 0030). -/
def hashToId (h : Bytes) : Id :=
  let n := (readNat 16 (h ++ List.replicate 16 0)).elim 0 (·.1)
  ⟨n % Id.kindBit + Id.kindBit⟩

/-- The content id of an Atom of a content-addressed type. -/
def contentId (H : Bytes → Bytes) (home type : Id) (es : List KeyEntry) : Id :=
  hashToId (H (elIdentityBytes home type (canonEntries es)))

/-- The id of a key Link with subject `subject` and key entry `e`. -/
def keyLinkId (H : Bytes → Bytes) (subject : Id) (e : KeyEntry) : Id :=
  hashToId (H (klIdentityBytes subject e.canon))

/-- The hash of `metastrudel/v1`. -/
def blake3 : Bytes → Bytes := Blake3.hash

theorem hashToId_isHashed (h : Bytes) : (hashToId h).isHashed = true := by
  simp only [hashToId, Id.isHashed, Id.kindBit, beq_iff_eq]
  generalize (readNat 16 (h ++ List.replicate 16 0)).elim 0 (·.1) = n
  have : (n % 2 ^ 127 + 2 ^ 127) / 2 ^ 127 = 1 := by
    rw [Nat.add_div_right _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [this]

-- @tg: verifies:: [[openspec:kernel#Content-addressed identity]] {level: proof}
/-- A content id does not depend on the order of the key links. -/
theorem contentId_perm (H : Bytes → Bytes) (home type : Id) {es es' : List KeyEntry}
    (hp : es.Perm es') (hok : ∀ x ∈ es, x.Ok) : contentId H home type es = contentId H home type es' := by
  simp only [contentId, canonEntries]
  rw [sortKE_perm (l₁ := canonL es) (l₂ := canonL es') ?_ ?_]
  · rw [canonL_eq_map, canonL_eq_map]; exact hp.map _
  · intro x hx
    rw [canonL_eq_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact canon_ok y (hok y hy)

theorem domain_pf {d r₁ r₂ : Bytes} (h : d ++ r₁ = d ++ r₂) : r₁ = r₂ := List.append_cancel_left h

-- @tg: verifies:: [[openspec:kernel#Content id collisions are detected]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Identity encoding is versioned apart from storage]] {level: proof}
/-- The identity encoding of (home, type, key entries) is injective on
in-bounds inputs, because it is prefix-free: equal hashed bytes mean equal
content, so equal content ids of different content are true hash collisions. -/
theorem identityBytes_injective {h h' t t' : Id} {es es' : List KeyEntry}
    (hh : idOk h) (hh' : idOk h') (ht : idOk t) (ht' : idOk t')
    (hes : KeyEntry.OkL es) (hes' : KeyEntry.OkL es')
    (hl : es.length < 2 ^ 32) (hl' : es'.length < 2 ^ 32)
    (e : elIdentityBytes h t es = elIdentityBytes h' t' es') : h = h' ∧ t = t' ∧ es = es' := by
  simp only [elIdentityBytes, List.append_assoc] at e
  have e0 := domain_pf e
  obtain ⟨rfl, e1⟩ := prefixFree_of id_roundTrip hh hh' e0
  obtain ⟨rfl, e2⟩ := prefixFree_of id_roundTrip ht ht' e1
  obtain ⟨hn, e3⟩ := natBE4_pf hl hl' e2
  obtain ⟨rfl, -⟩ := encKEs_pf es es' [] [] hn hes hes' (by simpa using e3)
  exact ⟨rfl, rfl, rfl⟩

-- @tg: verifies:: [[openspec:kernel#Content id collisions are detected]] {level: proof}
/-- The identity encoding of (subject, key entry) is injective on in-bounds inputs. -/
theorem klIdentityBytes_injective {s s' : Id} {k k' : KeyEntry}
    (hs : idOk s) (hs' : idOk s') (hk : k.Ok) (hk' : k'.Ok)
    (e : klIdentityBytes s k = klIdentityBytes s' k') : s = s' ∧ k = k' := by
  simp only [klIdentityBytes, List.append_assoc] at e
  obtain ⟨rfl, e1⟩ := prefixFree_of id_roundTrip hs hs' (domain_pf e)
  exact ⟨rfl, (encKE_pf k k' [] [] hk hk' (by simpa using e1)).1⟩

/-! ## Examples: the scenarios of Content-addressed identity -/

namespace IdentityExamples

def shop : Id := 70001
def shop2 : Id := 70002
def money : Id := 70010
def amount : Id := 70011
def currency : Id := 70012
def eur : Id := 70013
def call : Id := 70020
def arg : Id := 70021
def pos : Id := 70022
def x : Id := 70030
def y : Id := 70031

def eAmount : KeyEntry := ⟨amount, .val (.dec 5 0), []⟩
def eCurrency : KeyEntry := ⟨currency, .ref eur, []⟩
def fiveEuro (home : Id) (es : List KeyEntry) : Id := contentId blake3 home money es

-- Key-link order does not matter.
#guard fiveEuro shop [eAmount, eCurrency] == fiveEuro shop [eCurrency, eAmount]
-- Same content in another home is another element.
#guard fiveEuro shop [eAmount, eCurrency] != fiveEuro shop2 [eAmount, eCurrency]
-- Content ids carry bit 127.
#guard (fiveEuro shop [eAmount, eCurrency]).isHashed

-- A key link on a key link changes the id: arg x pos 1, arg y pos 2 vs arg x pos 2, arg y pos 1.
def argE (o : Id) (p : Int) : KeyEntry := ⟨arg, .ref o, [⟨pos, .val (.int p), []⟩]⟩
def callA : List KeyEntry := [argE x 1, argE y 2]
def callB : List KeyEntry := [argE x 2, argE y 1]
#guard contentId blake3 shop call callA != contentId blake3 shop call callB
#guard keyLinkId blake3 (contentId blake3 shop call callA) (argE x 1) !=
  keyLinkId blake3 (contentId blake3 shop call callB) (argE x 2)
#guard keyLinkId blake3 (contentId blake3 shop call callA) (argE x 1) !=
  keyLinkId blake3 (contentId blake3 shop call callB) (argE x 1)

/-! Golden ids of `metastrudel/v1`, pinned (Identity encoding is versioned apart from storage). -/
def golden : List (String × Id) :=
  [("money-5eur-shop", fiveEuro shop [eAmount, eCurrency]),
   ("money-5eur-shop2", fiveEuro shop2 [eAmount, eCurrency]),
   ("call-a", contentId blake3 shop call callA),
   ("call-b", contentId blake3 shop call callB),
   ("kl-amount-5eur-shop", keyLinkId blake3 (fiveEuro shop [eAmount, eCurrency]) eAmount)]

#guard golden.map (fun (n, i) => (n, hex (natBE 16 i.raw))) ==
  [("money-5eur-shop", "b164cbf9bc5a341cacd618348265e52e"),
   ("money-5eur-shop2", "b535202c412f8e63c09e092b4059a2ec"),
   ("call-a", "f4fc496c68f1ca0942ad213f9c8176ad"),
   ("call-b", "da9427cb9d465d5c507596addcc9953a"),
   ("kl-amount-5eur-shop", "cd15e8519b343c4c0280332b486841e6")]

end IdentityExamples

end Metastrudel
