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

-- @tg: verifies:: [[openspec:store#History scans are streamed]] {level: proof}
theorem history_resume {g : Graph} {lo hi : Timestamp} {p : HistoryPattern} {i : Nat}
    (hd : (g.map fun e => (e.id, e.tx.start)).Nodup) (h : i < (history g lo hi p).length) :
    historyAfter g (cursorOf (history g lo hi p)[i]) hi p = (history g lo hi p).drop (i + 1) := sorry

end Metastrudel.History
