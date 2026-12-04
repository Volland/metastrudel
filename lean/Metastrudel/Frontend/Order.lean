import Metastrudel.Frontend.Common
import Metastrudel.Frontend.ValueOrder

/-!
# The result order

Design D6 of `add-query-frontends` and the spec requirement Result order
([[tg.md/adr/0067-front-end-answers-are-sets]]). Rows are sorted by the sort
keys, then by every column in order. A cell is unbound, an Element reference
or a Value: SPARQL puts unbound first (`none < ref < value`), Cypher puts null
last (`ref < value < none`). References compare by id as unsigned 128-bit
integers, Values by the kernel order `Value.cmp`, and `DESC` reverses one key.

`resultOrder_total` proves the order is a strict total order on rows whose
Values are within the bounds of [[kernel-invariants#^malformed]] (every stored
Value is), so a sorted slice is unique.
-/
namespace Metastrudel.Frontend

open Metastrudel.Value (cmp_swap cmp_trans cmp_eq cmp_refl)

/-! ## Cells -/

/-- The rank of a cell's kind. -/
def cellRank : Lang → Option Term → Nat
  | .sparql, none => 0
  | .sparql, some (.ref _) => 1
  | .sparql, some (.val _) => 2
  | .cypher, some (.ref _) => 0
  | .cypher, some (.val _) => 1
  | .cypher, none => 2

/-- Two cells of one kind. -/
def cmpSameCell : Option Term → Option Term → Ordering
  | some (.ref x), some (.ref y) => compare x.raw y.raw
  | some (.val u), some (.val v) => Value.cmp u v
  | _, _ => .eq

def cmpCell (lang : Lang) (a b : Option Term) : Ordering :=
  match compare (cellRank lang a) (cellRank lang b) with
  | .eq => cmpSameCell a b
  | o => o

def Dir.apply : Dir → Ordering → Ordering
  | .asc, o => o
  | .desc, o => o.swap

/-- Lexicographic comparison of two cell lists, the `i`-th position in the
direction `ds[i]` (ascending past the end of `ds`). -/
def lexD (lang : Lang) : List Dir → ResultRow → ResultRow → Ordering
  | _, [], [] => .eq
  | _, [], _ :: _ => .lt
  | _, _ :: _, [] => .gt
  | ds, a :: as, b :: bs =>
    match (ds.headD .asc).apply (cmpCell lang a b) with
    | .eq => lexD lang ds.tail as bs
    | o => o

/-- The sort-key cells of a row, followed by the whole row. -/
def sortCells (keys : List (Nat × Dir)) (r : ResultRow) : ResultRow :=
  keys.map (fun kd => r.cell kd.1) ++ r

-- @tg: implements:: [[openspec:frontends#Result order]]
/-- Compare two rows: the sort keys, each in its direction, then every column
ascending. -/
def cmpRow (lang : Lang) (keys : List (Nat × Dir)) (r s : ResultRow) : Ordering :=
  lexD lang (keys.map (·.2)) (sortCells keys r) (sortCells keys s)

/-- `r` sorts strictly before `s`. -/
def resultOrder (lang : Lang) (keys : List (Nat × Dir)) (r s : ResultRow) : Prop :=
  cmpRow lang keys r s = .lt

instance (lang : Lang) (keys : List (Nat × Dir)) (r s : ResultRow) :
    Decidable (resultOrder lang keys r s) := inferInstanceAs (Decidable (_ = _))

/-! ## Laws of the cell order -/

/-- A cell is well-formed when it holds no Value outside the kernel bounds. -/
def CellOk : Option Term → Prop
  | some (.val v) => v.inBounds = true
  | _ => True

def RowOk (r : ResultRow) : Prop := ∀ c ∈ r, CellOk c

theorem cellRank_inj {lang : Lang} {a b : Option Term} (h : cellRank lang a = cellRank lang b) :
    (a = none ↔ b = none) ∧ ((∃ x, a = some (.ref x)) ↔ ∃ y, b = some (.ref y)) := by
  rcases a with _ | ⟨x⟩ | ⟨u⟩ <;> rcases b with _ | ⟨y⟩ | ⟨v⟩ <;> cases lang <;>
    simp_all [cellRank]

theorem cmpSameCell_swap {lang : Lang} (a b : Option Term) (h : cellRank lang a = cellRank lang b) :
    (cmpSameCell a b).swap = cmpSameCell b a := by
  rcases a with _ | ⟨x⟩ | ⟨u⟩ <;> rcases b with _ | ⟨y⟩ | ⟨v⟩ <;> cases lang <;>
    simp_all [cellRank, cmpSameCell, Nat.compare_swap, cmp_swap]

theorem cmpCell_swap (lang : Lang) (a b : Option Term) : (cmpCell lang a b).swap = cmpCell lang b a := by
  simp only [cmpCell]
  rw [← Nat.compare_swap (cellRank lang a) (cellRank lang b)]
  cases hc : compare (cellRank lang a) (cellRank lang b)
  · rfl
  · exact cmpSameCell_swap a b (Nat.compare_eq_eq.mp hc)
  · rfl

theorem cmpCell_lt_iff {lang : Lang} {a b : Option Term} :
    cmpCell lang a b = .lt ↔ cellRank lang a < cellRank lang b ∨
      (cellRank lang a = cellRank lang b ∧ cmpSameCell a b = .lt) := by
  simp only [cmpCell]
  cases hc : compare (cellRank lang a) (cellRank lang b)
  · simp [Nat.compare_eq_lt.mp hc]
  · have e := Nat.compare_eq_eq.mp hc
    simp [e]
  · have : cellRank lang b < cellRank lang a := by
      have := Nat.compare_swap (cellRank lang a) (cellRank lang b)
      rw [hc] at this
      exact Nat.compare_eq_lt.mp this.symm
    have h1 : ¬ cellRank lang a < cellRank lang b := by omega
    have h2 : cellRank lang a ≠ cellRank lang b := by omega
    simp [h1, h2]

theorem cmpSameCell_trans {lang : Lang} {a b c : Option Term}
    (e1 : cellRank lang a = cellRank lang b) (e2 : cellRank lang b = cellRank lang c)
    (h1 : cmpSameCell a b = .lt) (h2 : cmpSameCell b c = .lt) : cmpSameCell a c = .lt := by
  rcases a with _ | ⟨x⟩ | ⟨u⟩ <;> rcases b with _ | ⟨y⟩ | ⟨v⟩ <;> rcases c with _ | ⟨z⟩ | ⟨w⟩ <;>
    cases lang <;> simp_all [cellRank, cmpSameCell]
  all_goals first
    | exact Nat.compare_eq_lt.mpr (Nat.lt_trans (Nat.compare_eq_lt.mp h1) (Nat.compare_eq_lt.mp h2))
    | exact cmp_trans h1 h2

theorem cmpCell_trans {lang : Lang} {a b c : Option Term}
    (h1 : cmpCell lang a b = .lt) (h2 : cmpCell lang b c = .lt) : cmpCell lang a c = .lt := by
  rw [cmpCell_lt_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨e1.trans e2, cmpSameCell_trans e1 e2 h1 h2⟩

theorem cmpCell_eq {lang : Lang} {a b : Option Term} (ha : CellOk a) (hb : CellOk b)
    (h : cmpCell lang a b = .eq) : a = b := by
  simp only [cmpCell] at h
  cases hc : compare (cellRank lang a) (cellRank lang b) <;> rw [hc] at h <;> try simp at h
  have e := Nat.compare_eq_eq.mp hc
  rcases a with _ | ⟨x⟩ | ⟨u⟩ <;> rcases b with _ | ⟨y⟩ | ⟨v⟩ <;> cases lang <;>
    simp_all [cellRank, cmpSameCell, CellOk]
  all_goals first
    | exact cmp_eq (by assumption) (by assumption) (by assumption)
    | (cases x; cases y; simp_all)

theorem cmpCell_refl (lang : Lang) (a : Option Term) : cmpCell lang a a = .eq := by
  rcases a with _ | ⟨x⟩ | ⟨u⟩ <;> cases lang <;> simp [cmpCell, cmpSameCell, cmp_refl]

/-! ## Laws of the lexicographic order -/

theorem apply_swap (d : Dir) (o : Ordering) : (d.apply o).swap = d.apply o.swap := by
  cases d <;> rfl

theorem apply_eq_iff (d : Dir) (o : Ordering) : d.apply o = .eq ↔ o = .eq := by
  cases d <;> cases o <;> decide

theorem apply_trans {lang : Lang} (d : Dir) {a b c : Option Term}
    (h1 : d.apply (cmpCell lang a b) = .lt) (h2 : d.apply (cmpCell lang b c) = .lt) :
    d.apply (cmpCell lang a c) = .lt := by
  cases d
  · exact cmpCell_trans h1 h2
  · simp only [Dir.apply] at h1 h2 ⊢
    rw [cmpCell_swap] at h1 h2 ⊢
    exact cmpCell_trans h2 h1

theorem lexD_swap (lang : Lang) : ∀ (ds : List Dir) (xs ys : ResultRow),
    (lexD lang ds xs ys).swap = lexD lang ds ys xs
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | ds, a :: as, b :: bs => by
    simp only [lexD]
    rw [← cmpCell_swap lang a b, ← apply_swap]
    cases (ds.headD .asc).apply (cmpCell lang a b) <;> simp [lexD_swap lang ds.tail as bs]

theorem lexD_trans (lang : Lang) : ∀ (ds : List Dir) (xs ys zs : ResultRow),
    RowOk xs → RowOk ys → RowOk zs →
    lexD lang ds xs ys = .lt → lexD lang ds ys zs = .lt → lexD lang ds xs zs = .lt
  | _, [], [], _, _, _, _, h, _ => by simp [lexD] at h
  | _, [], _ :: _, [], _, _, _, _, h => by simp [lexD] at h
  | _, [], _ :: _, _ :: _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _, h, _ => by simp [lexD] at h
  | _, _ :: _, _ :: _, [], _, _, _, _, h => by simp [lexD] at h
  | ds, a :: as, b :: bs, c :: cs, ox, oy, oz, h1, h2 => by
    have oa : CellOk a := ox a (by simp)
    have ob : CellOk b := oy b (by simp)
    have oc : CellOk c := oz c (by simp)
    have ox' : RowOk as := fun x hx => ox x (by simp [hx])
    have oy' : RowOk bs := fun x hx => oy x (by simp [hx])
    have oz' : RowOk cs := fun x hx => oz x (by simp [hx])
    simp only [lexD] at h1 h2 ⊢
    generalize hd : ds.headD .asc = d at h1 h2 ⊢
    cases hab : d.apply (cmpCell lang a b) <;> rw [hab] at h1 <;> try simp at h1
    · -- a < b
      cases hbc : d.apply (cmpCell lang b c) <;> rw [hbc] at h2 <;> try simp at h2
      · rw [apply_trans d hab hbc]
      · rw [cmpCell_eq ob oc ((apply_eq_iff d _).mp hbc)] at hab
        rw [hab]
    · -- a = b
      rw [cmpCell_eq oa ob ((apply_eq_iff d _).mp hab)]
      cases hbc : d.apply (cmpCell lang b c) <;> rw [hbc] at h2 <;> try simp at h2
      all_goals first | rfl | (simp only; exact lexD_trans lang ds.tail as bs cs ox' oy' oz' h1 h2)

theorem lexD_eq (lang : Lang) : ∀ (ds : List Dir) (xs ys : ResultRow),
    RowOk xs → RowOk ys → lexD lang ds xs ys = .eq → xs = ys
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, h => by simp [lexD] at h
  | _, _ :: _, [], _, _, h => by simp [lexD] at h
  | ds, a :: as, b :: bs, ox, oy, h => by
    simp only [lexD] at h
    cases hab : (ds.headD .asc).apply (cmpCell lang a b) <;> rw [hab] at h <;> try simp at h
    rw [cmpCell_eq (ox a (by simp)) (oy b (by simp)) ((apply_eq_iff _ _).mp hab),
      lexD_eq lang ds.tail as bs (fun x hx => ox x (by simp [hx])) (fun x hx => oy x (by simp [hx])) h]

theorem lexD_refl (lang : Lang) : ∀ (ds : List Dir) (xs : ResultRow), lexD lang ds xs xs = .eq
  | _, [] => rfl
  | ds, a :: as => by
    simp only [lexD, cmpCell_refl]
    cases ds.headD .asc <;> simp [Dir.apply, Ordering.swap, lexD_refl lang ds.tail as]

/-! ## The result order is a strict total order -/

theorem cell_ok {r : ResultRow} (hr : RowOk r) (i : Nat) : CellOk (r.cell i) := by
  simp only [ResultRow.cell]
  cases h : r[i]? with
  | none => simp [CellOk]
  | some c => exact hr c (List.mem_of_getElem? h)

theorem sortCells_ok {keys : List (Nat × Dir)} {r : ResultRow} (hr : RowOk r) :
    RowOk (sortCells keys r) := by
  intro c hc
  simp only [sortCells, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨kd, -, rfl⟩ | hc
  · exact cell_ok hr kd.1
  · exact hr c hc

-- @tg: verifies:: [[openspec:frontends#Result order]] {level: proof}
/-- `resultOrder` is a strict total order on well-formed rows: irreflexive,
transitive, and any two different rows are ordered one way. So sorting is
deterministic, and so is the slice `OFFSET`/`LIMIT` takes after it. -/
theorem resultOrder_total (lang : Lang) (keys : List (Nat × Dir)) :
    (∀ r, ¬ resultOrder lang keys r r) ∧
    (∀ r s t, RowOk r → RowOk s → RowOk t →
      resultOrder lang keys r s → resultOrder lang keys s t → resultOrder lang keys r t) ∧
    (∀ r s, RowOk r → RowOk s → r ≠ s → resultOrder lang keys r s ∨ resultOrder lang keys s r) := by
  refine ⟨fun r h => ?_, fun r s t hr hs ht h1 h2 => ?_, fun r s hr hs hne => ?_⟩
  · simp [resultOrder, cmpRow, lexD_refl] at h
  · exact lexD_trans lang _ _ _ _ (sortCells_ok hr) (sortCells_ok hs) (sortCells_ok ht) h1 h2
  · simp only [resultOrder, cmpRow]
    rw [← lexD_swap lang _ (sortCells keys r) (sortCells keys s)]
    cases h : lexD lang (keys.map (·.2)) (sortCells keys r) (sortCells keys s)
    · exact .inl rfl
    · exfalso
      have := lexD_eq lang _ _ _ (sortCells_ok hr) (sortCells_ok hs) h
      simp only [sortCells] at this
      exact hne (List.append_inj this (by simp)).2
    · exact .inr rfl

/-- Sort rows by `resultOrder` (a merge sort; stable, and with a strict total
order the result is unique). -/
def sortRows (lang : Lang) (keys : List (Nat × Dir)) (rows : List ResultRow) : List ResultRow :=
  rows.mergeSort fun r s => cmpRow lang keys r s != .gt

/-! ## Examples (spec scenarios) -/

namespace OrderExamples

def alice : Term := .ref ⟨0x0186b3d2⟩
def bob : Term := .ref ⟨0x0286b3d2⟩
def age30 : Term := .val (.int 30)

-- Deterministic LIMIT with ties: `RETURN p, p.age ORDER BY p.age LIMIT 1`, both aged 30:
-- the row of the smaller id comes first, whatever the input order.
def tieRows : List ResultRow := [[some bob, some age30], [some alice, some age30]]
#guard (sortRows .cypher [(1, .asc)] tieRows).take 1 == [[some alice, some age30]]
#guard (sortRows .cypher [(1, .asc)] tieRows.reverse).take 1 == [[some alice, some age30]]

-- Null placement: alice has no age, bob is 30. `ORDER BY ?a`: alice first in SPARQL, last in Cypher.
def nullRows : List ResultRow := [[some bob, some age30], [some alice, none]]
#guard (sortRows .sparql [(1, .asc)] nullRows).map (·.head?) == [some (some alice), some (some bob)]
#guard (sortRows .cypher [(1, .asc)] nullRows).map (·.head?) == [some (some bob), some (some alice)]
-- DESC reverses one key only; the whole-row tiebreak stays ascending.
#guard (sortRows .cypher [(1, .desc)] nullRows).map (·.head?) == [some (some alice), some (some bob)]
-- References before Values in both languages; Values by kernel order (Int before Dec).
#guard cmpCell .sparql (some alice) (some age30) == .lt
#guard cmpCell .cypher (some alice) (some age30) == .lt
#guard cmpCell .sparql (some (.val (.int 7))) (some (.val (.mkDec 15 1))) == .lt

end OrderExamples

end Metastrudel.Frontend
