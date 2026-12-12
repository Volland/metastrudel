import Metastrudel.Typing
import Metastrudel.FastCheck

/-!
# External predicates: the mode, its shape rule, and the judge interface

Design D1 and D2 of `add-certified-checking` (task 1.1). Everything is total.

An External predicate is a prelude Link `R ─external→ p` (id 34) with exactly one
`chk:mode` Link whose object is the Str `commit N` or `offline N`. M1's `Typing.parseMode`
accepts any decimal after the keyword; `Check.parseMode` is the grammar of design D1: one
ASCII space, no sign, no leading zero, `N` inside the bounds of its kind. `externalShape.check`
is the rule `metastrudel-tx` runs on a commit (the kernel does not interpret `chk:`).

The `chk:mode` link type's id is assigned with the `chk:` table (task 2.2), so the shape rule
takes it as a parameter.
-/
namespace Metastrudel
namespace Check

open Typing

/-- The largest fuel budget of a commit-mode External predicate. -/
def maxCommitFuel : Nat := 10000000

/-- The largest fuel budget of an offline-mode External predicate. -/
def maxOfflineFuel : Nat := 1000000000

/-- `N := [1-9][0-9]*`: decimal digits, no sign, no leading zero (so `N ≥ 1`). -/
def parseFuel? (b : List UInt8) : Option Nat :=
  match b with
  | [] => none
  | c :: _ => if c == 48 then none else parseNat? b

/-- The mode grammar of design D1: `commit N` with `1 ≤ N ≤ 10,000,000`, or `offline N` with
`1 ≤ N ≤ 1,000,000,000`; one ASCII space, case-sensitive keyword, nothing else. -/
def parseMode (v : Value) : Option ExtMode :=
  match v with
  | .str b =>
    if b.take 7 == "commit ".toUTF8.toList then
      (parseFuel? (b.drop 7)).bind fun n => if n ≤ maxCommitFuel then some (.commit n) else none
    else if b.take 8 == "offline ".toUTF8.toList then
      (parseFuel? (b.drop 8)).bind fun n => if n ≤ maxOfflineFuel then some (.offline n) else none
    else none
  | _ => none

/-- The mode the FastChecker records in an Obligation: a missing or unparsable mode (a store
written without `metastrudel-tx`, ADR 0064) is `commit 0`, which the ElpiChecker reports as
`external-budget` without solving. -/
def modeOf (v : Option Value) : ExtMode :=
  (v.bind parseMode).getD (.commit 0)

/-- What a judge answers for one Obligation (design D2). -/
inductive Outcome
  | holds
  | fails
  | budget
  | error
  deriving DecidableEq, Repr, BEq, Hashable

/-- A judge answers from the judging view of an Obligation alone (design D3); `F` is the
type of Frames (task 1.4), so this module does not depend on it. -/
abbrev Judge (F : Type) := F → Obligation → Outcome

/-! ## The shape rule -/

/-- The live `chk:mode` Links on the External Link `l` (`modeTy` is the id of `chk:mode`). -/
def modeLinks (S : List Element) (modeTy : Id) (l : Element) : List Element :=
  S.filter fun m => m.type == modeTy && m.subject? == some l.id

/-- A `chk:mode` Link whose object is a Str that parses as a mode. -/
def modeOk (m : Element) : Bool :=
  match m.object? with
  | some (.val v) => (parseMode v).isSome
  | _ => false

/-- The delta touches `l`: it asserts `l` or one of its `chk:mode` Links, or retracts one. -/
def touches (c : Cand) (modeTy : Id) (l : Element) : Bool :=
  c.N.any (fun m => m.id == l.id || (m.type == modeTy && m.subject? == some l.id)) ||
  c.G.any (fun m => c.C.contains m.id && m.type == modeTy && m.subject? == some l.id)

/-- Every live `external` Link the delta touches. -/
def externalsTouched (c : Cand) (modeTy : Id) : List Element :=
  c.P.filter fun l => l.type == extLinkType && l.link.isSome && touches c modeTy l

/-- Each touched `external` Link has exactly one `chk:mode` Link, and its mode parses. -/
def ExternalShape (c : Cand) (modeTy : Id) : Prop :=
  ∀ l ∈ externalsTouched c modeTy, ∃ m, modeLinks c.P modeTy l = [m] ∧ modeOk m = true

/-- The Bool check `metastrudel-tx` mirrors (`externalShape.check`). -/
def externalShape.check (c : Cand) (modeTy : Id) : Bool :=
  (externalsTouched c modeTy).all fun l =>
    match modeLinks c.P modeTy l with
    | [m] => modeOk m
    | _ => false

-- @tg: verifies:: [[openspec:certified-checking#External predicate mode]] {level: proof}
theorem externalShape_check_iff {c : Cand} {modeTy : Id} :
    externalShape.check c modeTy = true ↔ ExternalShape c modeTy := by
  unfold externalShape.check ExternalShape
  rw [List.all_eq_true]
  refine forall_congr' fun l => imp_congr_right fun _ => ?_
  cases h : modeLinks c.P modeTy l with
  | nil => simp
  | cons m rest =>
    cases rest with
    | nil => simp
    | cons m' rest' => simp

/-! ## Scenarios of "External predicate mode" -/

private def str (s : String) : Value := .str s.toUTF8.toList

#guard parseMode (str "commit 1000") == some (.commit 1000)
#guard parseMode (str "offline 1000000") == some (.offline 1000000)
#guard parseMode (str "commit 10000000") == some (.commit 10000000)
#guard parseMode (str "commit 10000001") == none      -- above the commit maximum
#guard parseMode (str "offline 1000000000") == some (.offline 1000000000)
#guard parseMode (str "offline 1000000001") == none
#guard parseMode (str "offline") == none              -- bare, no limit
#guard parseMode (str "commit 01000") == none         -- leading zero
#guard parseMode (str "commit 0") == none
#guard parseMode (str "Commit 1000") == none          -- case-sensitive
#guard parseMode (str "commit  1000") == none         -- exactly one space
#guard parseMode (str "commit 1000 ") == none         -- no trailing space
#guard parseMode (str "commit +5") == none
#guard parseMode (.int 5) == none

#guard modeOf none == .commit 0                       -- missing
#guard modeOf (some (str "fast")) == .commit 0        -- unparsable
#guard modeOf (some (str "commit 0")) == .commit 0
#guard modeOf (some (str "offline 7")) == .offline 7

end Check
end Metastrudel
