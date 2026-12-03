import Metastrudel.Graph

/-!
# History scans

Design D9 of the query engine ([[tg.md/adr/0049-history-scans-on-a-transaction-time-index]]).
A history scan lists the assert and retract events of a transaction-time range
`[lo, hi)` whose Element matches a pattern, in event order (time, kind with
retract first, id, transaction start), and resumes after a cursor.

The design names an event's time `at`; it is `time` here, as `at` is a Lean
keyword.
-/
namespace Metastrudel.History

inductive EventKind
  | retract
  | assert
  deriving DecidableEq, Repr, Inhabited

/-- Retract sorts first. -/
def EventKind.rank : EventKind → Nat
  | .retract => 0
  | .assert => 1

structure Event where
  time : Timestamp
  kind : EventKind
  e : Element
  deriving DecidableEq, Repr, Inhabited

/-- A history pattern: no member-of and no closure, so the scan needs no view. -/
structure HistoryPattern where
  shape : Option Shape := none
  home : Option Id := none
  type : Option Id := none
  subject : Option Id := none
  object : Option Term := none
  deriving DecidableEq, Repr, Inhabited

def HistoryPattern.matches (p : HistoryPattern) (e : Element) : Bool :=
  (match p.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) &&
  (match p.home with | none => true | some h => e.home == h) &&
  (match p.type with | none => true | some t => e.type == t) &&
  (match p.subject with | none => true | some s => e.subject? == some s) &&
  (match p.object with | none => true | some o => e.object? == some o)

/-- The events of one version: its assert, and its retract once its
transaction end is set. -/
def eventsOf (e : Element) : List Event :=
  ⟨e.tx.start, .assert, e⟩ :: match e.tx.stop with
    | some t => [⟨t, .retract, e⟩]
    | none => []

/-- Where an event sits in a history: (time, kind, id, transaction start). -/
structure Cursor where
  time : Timestamp
  kind : EventKind
  id : Id
  start : Timestamp
  deriving DecidableEq, Repr, Inhabited

def cursorOf (ev : Event) : Cursor := ⟨ev.time, ev.kind, ev.e.id, ev.e.tx.start⟩

def Cursor.key (c : Cursor) : List Int := [c.time, c.kind.rank, c.id.raw, c.start]

def Event.key (ev : Event) : List Int := (cursorOf ev).key

def Event.le (a b : Event) : Bool := decide (a.key ≤ b.key)

/-- The events of `[lo, hi)` whose Element matches `p`, sorted by key. -/
def history (g : Graph) (lo hi : Timestamp) (p : HistoryPattern) : List Event :=
  ((g.flatMap eventsOf).filter fun ev => p.matches ev.e && lo ≤ ev.time && ev.time < hi).mergeSort Event.le

/-- The events of `history g c.time hi p` after the cursor `c`, in order. -/
def historyAfter (g : Graph) (c : Cursor) (hi : Timestamp) (p : HistoryPattern) : List Event :=
  (history g c.time hi p).filter fun ev => decide (c.key < ev.key)

/-! ## Laws -/

-- @tg: verifies:: [[openspec:store#History scans]] {level: proof}
theorem mem_history_iff {g : Graph} {lo hi : Timestamp} {p : HistoryPattern} {ev : Event} :
    ev ∈ history g lo hi p ↔ ev.e ∈ g ∧ p.matches ev.e = true ∧ lo ≤ ev.time ∧ ev.time < hi ∧
      (ev.kind = .assert ∧ ev.time = ev.e.tx.start ∨ ev.kind = .retract ∧ ev.e.tx.stop = some ev.time) := by
  have hev : ∀ e, ev ∈ eventsOf e ↔ ev.e = e ∧
      (ev.kind = .assert ∧ ev.time = e.tx.start ∨ ev.kind = .retract ∧ e.tx.stop = some ev.time) := by
    intro e
    obtain ⟨t, k, x⟩ := ev
    unfold eventsOf
    cases hs : e.tx.stop with
    | none => cases k <;> simp [eq_comm, and_comm]
    | some u => cases k <;> simp [eq_comm, and_comm]
  simp only [history, List.mem_mergeSort, List.mem_filter, List.mem_flatMap, hev, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, he, rfl, hk⟩, ⟨hp, hlo⟩, hhi⟩
    exact ⟨he, hp, hlo, hhi, hk⟩
  · rintro ⟨he, hp, hlo, hhi, hk⟩
    exact ⟨⟨ev.e, he, rfl, hk⟩, ⟨hp, hlo⟩, hhi⟩

/-! ### Helpers for `history_resume` -/

theorem key_lt_of_le_of_ne {a b : List Int} (h₁ : a ≤ b) (h₂ : a ≠ b) : a < b := by
  apply Classical.byContradiction
  intro hn
  exact h₂ (List.le_antisymm h₁ (List.not_lt.mp hn))

/-- Two members of a list whose image under `f` has no duplicates are equal
when their images are. -/
theorem eq_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, hd, x, y, hx, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨ha, hl⟩ := hd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy') ha
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') ha
    · exact eq_of_nodup_map f hl hx' hy' hxy

theorem mem_eventsOf {ev : Event} {e : Element} (h : ev ∈ eventsOf e) : ev.e = e := by
  unfold eventsOf at h
  cases hs : e.tx.stop with
  | none => simp [hs] at h; subst h; rfl
  | some t => simp [hs] at h; rcases h with rfl | rfl <;> rfl

/-- With no two versions sharing `(id, tx.start)`, the events of a graph are distinct. -/
theorem nodup_events : ∀ {g : Graph}, (g.map fun e => (e.id, e.tx.start)).Nodup → (g.flatMap eventsOf).Nodup
  | [], _ => by simp
  | e :: g, hd => by
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨he, hg⟩ := hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, nodup_events hg, ?_⟩
    · unfold eventsOf
      cases e.tx.stop with
      | none => simp
      | some t => simp
    · intro x hx y hy hxy
      subst hxy
      have h1 := mem_eventsOf hx
      obtain ⟨e', he', hx'⟩ := List.mem_flatMap.mp hy
      have h2 := mem_eventsOf hx'
      exact he (by rw [← h1, h2]; exact List.mem_map_of_mem he')

theorem nodup_history {g : Graph} {lo hi : Timestamp} {p : HistoryPattern}
    (hd : (g.map fun e => (e.id, e.tx.start)).Nodup) : (history g lo hi p).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff).mpr ((nodup_events hd).filter _)

/-- Distinct events of a history have distinct keys. -/
theorem eq_of_key_eq {g : Graph} {lo hi : Timestamp} {p : HistoryPattern}
    (hd : (g.map fun e => (e.id, e.tx.start)).Nodup) {a b : Event}
    (ha : a ∈ history g lo hi p) (hb : b ∈ history g lo hi p) (hk : a.key = b.key) : a = b := by
  obtain ⟨ta, ka, ea⟩ := a
  obtain ⟨tb, kb, eb⟩ := b
  simp only [Event.key, Cursor.key, cursorOf, List.cons.injEq] at hk
  obtain ⟨rfl, hr, hid, hs, -⟩ := hk
  have hkind : ka = kb := by
    cases ka <;> cases kb <;> simp_all [EventKind.rank]
  subst hkind
  have he : ea = eb := by
    have ha' := (mem_history_iff.mp ha).1
    have hb' := (mem_history_iff.mp hb).1
    refine eq_of_nodup_map (fun e : Element => (e.id, e.tx.start)) hd ha' hb' ?_
    have : ea.id = eb.id := by
      cases hea : ea.id; cases heb : eb.id
      simp only [hea, heb] at hid
      simp only [Id.mk.injEq]; omega
    simp [this, hs]
  subst he
  rfl

theorem le_trans_event (a b c : Event) : Event.le a b = true → Event.le b c = true → Event.le a c = true := by
  simp only [Event.le, decide_eq_true_eq]
  exact List.le_trans

theorem le_total_event (a b : Event) : (Event.le a b || Event.le b a) = true := by
  simp only [Event.le, Bool.or_eq_true, decide_eq_true_eq]
  exact List.le_total _ _

/-- A history is strictly increasing by key. -/
theorem history_strict {g : Graph} {lo hi : Timestamp} {p : HistoryPattern}
    (hd : (g.map fun e => (e.id, e.tx.start)).Nodup) :
    (history g lo hi p).Pairwise (fun a b => a.key < b.key) := by
  have hle : (history g lo hi p).Pairwise (fun a b => Event.le a b = true) :=
    List.pairwise_mergeSort le_trans_event le_total_event _
  refine (hle.and (nodup_history hd)).imp_of_mem ?_
  intro a b ha hb ⟨hab, hne⟩
  simp only [Event.le, decide_eq_true_eq] at hab
  exact key_lt_of_le_of_ne hab fun hk => hne (eq_of_key_eq hd ha hb hk)

/-- In a list strictly increasing by `key`, the members with key above the
`i`-th member's are exactly those after index `i`. -/
theorem filter_gt_eq_drop {α : Type} (key : α → List Int) :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l.Pairwise (fun a b => key a < key b) →
      l.filter (fun x => decide (key l[i] < key x)) = l.drop (i + 1)
  | [], _, h, _ => by simp at h
  | a :: l, 0, _, hs => by
    rw [List.pairwise_cons] at hs
    simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, List.filter_cons,
      List.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hs.1 x hx)
  | a :: l, i + 1, h, hs => by
    rw [List.pairwise_cons] at hs
    have hi : i < l.length := by simpa using h
    simp only [List.getElem_cons_succ, List.drop_succ_cons, List.filter_cons]
    have : ¬ key l[i] < key a := List.lt_asymm (hs.1 _ (List.getElem_mem hi))
    simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [filter_gt_eq_drop key l i hi hs.2]

/-- Two lists strictly increasing by `key` with the same members are equal. -/
theorem eq_of_strict_of_mem_iff {α : Type} (key : α → List Int) :
    ∀ (l₁ l₂ : List α), l₁.Pairwise (fun a b => key a < key b) → l₂.Pairwise (fun a b => key a < key b) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => by simpa using (hm b).mpr (List.mem_cons_self ..)
  | a :: _, [], _, _, hm => by simpa using (hm a).mp (List.mem_cons_self ..)
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..)) with h | h
      · exact h
      rcases List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..)) with h' | h'
      · exact h'.symm
      exact absurd (List.lt_trans (h₁.1 _ h') (h₂.1 _ h)) (List.lt_irrefl _)
    subst hab
    congr 1
    refine eq_of_strict_of_mem_iff key l₁ l₂ h₁.2 h₂.2 fun x => ?_
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with rfl | h
      · exact absurd (h₁.1 _ hx) (List.lt_irrefl _)
      · exact h
    · intro hx
      rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with rfl | h
      · exact absurd (h₂.1 _ hx) (List.lt_irrefl _)
      · exact h

theorem time_le_of_key_lt {c : Cursor} {ev : Event} (h : c.key < ev.key) : c.time ≤ ev.time := by
  simp only [Cursor.key, Event.key, cursorOf, List.cons_lt_cons_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact Int.le_of_lt h
  · exact Int.le_of_eq h

-- @tg: verifies:: [[openspec:store#History scans are streamed]] {level: proof}
theorem history_resume {g : Graph} {lo hi : Timestamp} {p : HistoryPattern} {i : Nat}
    (hd : (g.map fun e => (e.id, e.tx.start)).Nodup) (h : i < (history g lo hi p).length) :
    historyAfter g (cursorOf (history g lo hi p)[i]) hi p = (history g lo hi p).drop (i + 1) := by
  have hc : (cursorOf (history g lo hi p)[i]).key = (history g lo hi p)[i].key := rfl
  have hlo : lo ≤ (history g lo hi p)[i].time := (mem_history_iff.mp (List.getElem_mem h)).2.2.1
  rw [← filter_gt_eq_drop Event.key _ i h (history_strict hd), historyAfter, hc]
  refine eq_of_strict_of_mem_iff Event.key _ _ ((history_strict hd).filter _)
    ((history_strict hd).filter _) fun ev => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hk⟩
    have ht := time_le_of_key_lt (c := cursorOf (history g lo hi p)[i]) hk
    obtain ⟨h1, h2, -, h4, h5⟩ := mem_history_iff.mp hm
    exact ⟨mem_history_iff.mpr ⟨h1, h2, Int.le_trans hlo ht, h4, h5⟩, hk⟩
  · rintro ⟨hm, hk⟩
    have ht := time_le_of_key_lt (c := cursorOf (history g lo hi p)[i]) hk
    obtain ⟨h1, h2, -, h4, h5⟩ := mem_history_iff.mp hm
    exact ⟨mem_history_iff.mpr ⟨h1, h2, ht, h4, h5⟩, hk⟩

end Metastrudel.History
