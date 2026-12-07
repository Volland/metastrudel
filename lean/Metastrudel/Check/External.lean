import Metastrudel.FastCheck

/-!
# External predicates: the mode and its shape

Task 1.1 of `add-certified-checking` (design D1, D2;
[[tg.md/adr/0064-external-predicates-are-prelude-links]]). An External predicate is a prelude
`external` Link (id 34) from a refined type to a checking predicate, with exactly one
`chk:mode` Link whose object is the Str `commit N` or `offline N`. This module holds the mode
grammar, the `Outcome` of judging one Obligation, and the shape check the transaction guard
runs (`external-shape`).

M1's `Typing.ExtMode`, `Obligation` and `ExtJudge` are used unchanged. M1's own
`Typing.parseMode` is the loose reading its FastChecker needs; the grammar here is the exact
one a commit must satisfy, so a Link that passes the check parses the same way in both.
-/
namespace Metastrudel.Check

open Metastrudel Metastrudel.Typing

/-! ## The mode grammar (design D1) -/

/-- The fuel bound of a commit-mode Obligation. -/
def maxCommitFuel : Nat := 10000000

/-- The fuel bound of an offline Obligation. -/
def maxOfflineFuel : Nat := 1000000000

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `N := [1-9][0-9]*`: decimal, no sign, no leading zero. -/
def parseFuel (s : String) : Option Nat :=
  match s.toList with
  | c :: cs =>
    if '1' ≤ c && c ≤ '9' && cs.all isDigitC then
      some ((c :: cs).foldl (fun n d => 10 * n + (d.toNat - 48)) 0)
    else none
  | [] => none

-- @tg: implements:: [[openspec:certified-checking#External predicate mode]]
/-- `mode := kind " " N`, one ASCII space, no leading or trailing whitespace;
`kind := "commit" | "offline"`, case-sensitive; `commit` takes `1 ≤ N ≤ 10,000,000` and
`offline` `1 ≤ N ≤ 1,000,000,000`. No other spelling parses. -/
def parseMode (s : String) : Option ExtMode :=
  match s.splitOn " " with
  | [k, n] =>
    match parseFuel n with
    | some v =>
      if k == "commit" then (if 1 ≤ v && v ≤ maxCommitFuel then some (.commit v) else none)
      else if k == "offline" then (if 1 ≤ v && v ≤ maxOfflineFuel then some (.offline v) else none)
      else none
    | none => none
  | _ => none

/-- What the FastChecker records in an Obligation for a Link whose mode text is `s`: a missing or
unparsable mode is `commit 0`, which the ElpiChecker reports as `external-budget` without solving
(ADR 0064: a store written without `metastrudel-tx`). -/
def modeOf (s : Option String) : ExtMode := (s.bind parseMode).getD (.commit 0)

theorem parseMode_commit {s : String} {n : Nat} (h : parseMode s = some (.commit n)) :
    1 ≤ n ∧ n ≤ maxCommitFuel := by
  unfold parseMode at h
  split at h
  · rename_i k m hs
    split at h
    · rename_i v hv
      by_cases hk : (k == "commit") = true
      · simp only [hk, if_true] at h
        by_cases hb : (1 ≤ v && v ≤ maxCommitFuel) = true
        · simp only [hb, if_true, Option.some.injEq, ExtMode.commit.injEq] at h
          subst h
          simpa using hb
        · simp [hb] at h
      · simp only [hk, Bool.false_eq_true, if_false] at h
        by_cases hk2 : (k == "offline") = true
        · simp only [hk2, if_true] at h
          split at h <;> simp at h
        · simp [hk2] at h
    · simp at h
  · simp at h

theorem parseMode_offline {s : String} {n : Nat} (h : parseMode s = some (.offline n)) :
    1 ≤ n ∧ n ≤ maxOfflineFuel := by
  unfold parseMode at h
  split at h
  · rename_i k m hs
    split at h
    · rename_i v hv
      by_cases hk : (k == "commit") = true
      · simp only [hk, if_true] at h
        split at h <;> simp at h
      · simp only [hk, Bool.false_eq_true, if_false] at h
        by_cases hk2 : (k == "offline") = true
        · simp only [hk2, if_true] at h
          by_cases hb : (1 ≤ v && v ≤ maxOfflineFuel) = true
          · simp only [hb, if_true, Option.some.injEq, ExtMode.offline.injEq] at h
            subst h
            simpa using hb
          · simp [hb] at h
        · simp [hk2] at h
    · simp at h
  · simp at h

/-! ## The outcome of one judgment (design D2) -/

/-- What judging one Obligation gives. -/
inductive Outcome
  | holds
  | fails
  | budget
  | error
  deriving DecidableEq, Repr, Hashable

/-- A judge of Obligations over a judging view (a `Frame`, task 1.4), a function of that view
only. The frame type is a parameter until `Check/Frame.lean` defines it. -/
abbrev Judge (Frame : Type) := Frame → Obligation → Outcome

/-! ## The shape check (design D1) -/

/-- The text of a Str Term. -/
def modeText : Term → Option String
  | .val (.str b) => String.fromUTF8? ⟨b.toArray⟩
  | _ => none

/-- The `chk:mode` Links on a Link `l`, among `S`: their objects. -/
def modeObjs (mode : Id) (S : List Element) (l : Id) : List Term :=
  (S.filter fun e => e.type == mode && e.subject? == some l).filterMap (·.object?)

/-- Exactly one mode object, and it parses. -/
def shapeOk (objs : List Term) : Bool :=
  match objs with
  | [t] => ((modeText t).bind parseMode).isSome
  | _ => false

/-- Every live `external` Link the delta touches: the Link or one of its `chk:mode` Links is
asserted by the delta. -/
def externalsTouched (mode : Id) (c : Cand) : List Element :=
  c.P.filter fun e =>
    e.type == extLinkType && e.isLink &&
      (c.nIds.contains e.id ||
        c.P.any fun m => m.type == mode && m.subject? == some e.id && c.nIds.contains m.id)

/-- A commit leaves every `external` Link it touches with exactly one `chk:mode` Link that
parses (`external-shape` otherwise). -/
def ExternalShape (mode : Id) (c : Cand) : Prop :=
  ∀ l ∈ externalsTouched mode c, ∃ t, modeObjs mode c.P l.id = [t] ∧ ∃ m, (modeText t).bind parseMode = some m

def externalShape.check (mode : Id) (c : Cand) : Bool :=
  (externalsTouched mode c).all fun l => shapeOk (modeObjs mode c.P l.id)

theorem shapeOk_iff (objs : List Term) :
    shapeOk objs = true ↔ ∃ t, objs = [t] ∧ ∃ m, (modeText t).bind parseMode = some m := by
  unfold shapeOk
  split
  · rename_i t
    constructor
    · intro h
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
      exact ⟨t, rfl, m, hm⟩
    · rintro ⟨t', ht, m, hm⟩
      cases ht
      exact Option.isSome_iff_exists.mpr ⟨m, hm⟩
  · rename_i hne
    constructor
    · intro h; simp at h
    · rintro ⟨t, ht, _⟩
      exact absurd ht (hne t)

-- @tg: verifies:: [[openspec:certified-checking#External predicate mode]] {level: proof}
theorem externalShape_check_iff (mode : Id) (c : Cand) :
    externalShape.check mode c = true ↔ ExternalShape mode c := by
  unfold externalShape.check ExternalShape
  rw [List.all_eq_true]
  exact forall_congr' fun l => imp_congr_right fun _ => shapeOk_iff _

/-! ## Examples: the scenarios of External predicate mode -/

-- a valid mode, in each kind
#guard parseMode "commit 1000" == some (.commit 1000)
#guard parseMode "offline 1000000" == some (.offline 1000000)
-- the bounds
#guard parseMode "commit 10000000" == some (.commit 10000000)
#guard parseMode "commit 10000001" == none
#guard parseMode "offline 1000000000" == some (.offline 1000000000)
#guard parseMode "offline 1000000001" == none
#guard parseMode "commit 0" == none
-- a bare kind, a leading zero, the wrong case, two spaces, other whitespace, a sign
#guard parseMode "offline" == none
#guard parseMode "commit 01000" == none
#guard parseMode "Commit 1000" == none
#guard parseMode "commit  1000" == none
#guard parseMode " commit 1000" == none
#guard parseMode "commit 1000 " == none
#guard parseMode "commit\t1000" == none
#guard parseMode "commit +1000" == none
#guard parseMode "commit -1" == none
#guard parseMode "fast 10" == none
-- `modeOf`: a missing and an unparsable mode are `commit 0`
#guard modeOf none == .commit 0
#guard modeOf (some "fast") == .commit 0
#guard modeOf (some "commit 0") == .commit 0
#guard modeOf (some "offline 5") == .offline 5

/-- A mode Link's object as the Term a Link carries. -/
def strT (s : String) : Term := .val (.str s.toUTF8.toList)

-- a missing mode, two modes, and one valid mode
#guard shapeOk [] == false
#guard shapeOk [strT "commit 1000", strT "commit 1000"] == false
#guard shapeOk [strT "commit 1000"] == true
#guard shapeOk [strT "commit 10000001"] == false
#guard shapeOk [strT "offline"] == false
#guard shapeOk [strT "offline 1000000"] == true
#guard shapeOk [.ref ⟨7⟩] == false

end Metastrudel.Check
