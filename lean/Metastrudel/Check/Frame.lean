import Metastrudel.Check.External
import Metastrudel.Datalog.Route
import Metastrudel.Encoding

/-!
# The judging view of an External obligation

Task 1.4 of `add-certified-checking` (design D3,
[[tg.md/adr/0062-external-rules-read-a-judging-view]]). A checking predicate judged in Context
`M` reads a `Frame`: the live Elements of the Meta and Schema Layers, the Members of `M`, the
Links whose subject is `M` or, transitively, such a Link, and the Members of the home of every
predicate the checking predicate's rule base reaches. A Frame keeps each Element's valid
interval but not its transaction interval, so it is the same whether read from a live store or
from a view as of an earlier time, and compaction cannot change it.

A `Judge` takes a `Frame`, so no judge reads more: `judge_frame_congr` is true by definition. That
the Rust `FrameView` lists exactly this Frame is the differential obligation of task 8.1.
-/
namespace Metastrudel.Check

open Metastrudel Metastrudel.Typing

/-- The live Elements of one judging view, sorted by id. -/
abbrev Frame := List Element

/-- A judge of External obligations, a function of the Frame only (design D2). -/
abbrev FJudge := Judge Frame

/-! ## What a Frame holds -/

/-- `linkOnF S m n e`: `e` is a Link whose subject is `m`, or, with `n` more steps, a Link whose
subject is such a Link. -/
def linkOnF (S : List Element) (m : Id) : Nat → Element → Bool
  | 0, _ => false
  | n + 1, e =>
    match e.link with
    | some (s, _) => s == m || S.any fun e' => e'.id == s && linkOnF S m n e'
    | none => false

/-- A Link whose subject is `m` or, transitively, such a Link (a Binding on a `conforms_to`
Link of `m`, for one). The chain is no longer than the set is. -/
def linkOnB (S : List Element) (m : Id) (e : Element) : Bool := linkOnF S m (S.length + 1) e

/-- The homes of the predicates the checking predicate `p` reaches: the homes of the clauses of
its rule base. An undecodable rule base reaches none. -/
def ruleHomes (S : List Element) (p : Id) : List Id :=
  match Datalog.ruleBaseV S ⟨⟨0⟩, [], [.call p []]⟩ with
  | .ok rb => (rb.clauses.map (·.home)).eraseDups
  | .error _ => []

/-- An Element as a Frame keeps it: its valid interval, a canonical transaction interval. -/
def frameEl (e : Element) : Element := { e with tx := default }

/-- The Frame of an Obligation over the live set `S` of a graph at its last commit. -/
def frameS (S : List Element) (o : Obligation) : Frame :=
  let homes := ruleHomes S o.pred
  ((S.filter fun e =>
      (match layer S e with | some .meta_ | some .schema => true | _ => false) ||
      memberB S o.ctx e.id || linkOnB S o.ctx e || homes.any (memberB S · e.id)).map frameEl).mergeSort
    fun a b => decide (a.id.raw ≤ b.id.raw)

-- @tg: implements:: [[openspec:certified-checking#Judging view]]
def frame (g : Graph) (o : Obligation) : Frame := frameS g.liveSet o

/-- Judge an Obligation over a graph: the judge sees the Frame and nothing else. -/
def judgeOn (J : FJudge) (g : Graph) (o : Obligation) : Outcome := J (frame g o) o

-- @tg: verifies:: [[openspec:certified-checking#Judging view]] {level: proof}
/-- Graphs with one Frame get one outcome from every judge. -/
theorem judge_frame_congr {J : FJudge} {g g' : Graph} {o : Obligation}
    (h : frame g o = frame g' o) : judgeOn J g o = judgeOn J g' o := by
  unfold judgeOn
  rw [h]

/-! ## The digest -/

/-- The canonical encoding of a Frame: the storage encodings of its Elements, in order. -/
def encodeFrame (f : Frame) : Bytes := f.flatMap encodeBytes

/-- A frame digest. -/
abbrev Digest := Bytes

/-- The identity hash of the canonical encoding, under a domain of its own. -/
def frameDigest (f : Frame) : Digest :=
  blake3 ("metastrudel.check.frame".toUTF8.toList ++ encodeFrame f)

theorem encodeBytes_ne_nil (e : Element) : encodeBytes e ≠ [] := by
  unfold encodeBytes encElement
  simp

-- @tg: verifies:: [[openspec:certified-checking#Frame digest]] {level: proof}
/-- The encoding of Elements within the encoding bounds determines the Frame. -/
theorem encodeFrame_injective {f f' : Frame} (hf : ∀ e ∈ f, e.Ok) (hf' : ∀ e ∈ f', e.Ok)
    (h : encodeFrame f = encodeFrame f') : f = f' := by
  induction f generalizing f' with
  | nil =>
    cases f' with
    | nil => rfl
    | cons e' es' =>
      exfalso
      simp only [encodeFrame, List.flatMap_nil, List.flatMap_cons] at h
      exact encodeBytes_ne_nil e' (List.append_eq_nil_iff.mp h.symm).1
  | cons e es ih =>
    cases f' with
    | nil =>
      exfalso
      simp only [encodeFrame, List.flatMap_nil, List.flatMap_cons] at h
      exact encodeBytes_ne_nil e (List.append_eq_nil_iff.mp h).1
    | cons e' es' =>
      simp only [encodeFrame, List.flatMap_cons] at h
      have h1 := element_roundTrip e (es.flatMap encodeBytes) (hf e List.mem_cons_self)
      have h2 := element_roundTrip e' (es'.flatMap encodeBytes) (hf' e' List.mem_cons_self)
      simp only [encodeBytes] at h
      rw [h] at h1
      rw [h1] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨he, hr⟩ := h2
      subst he
      have := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (fun x hx => hf' x (List.mem_cons_of_mem _ hx))
        (by simpa [encodeFrame] using hr)
      rw [this]

/-! ## Examples -/

namespace FrameExamples

def el (i h t : Nat) (link : Option (Nat × Term)) : Element :=
  ⟨⟨i⟩, ⟨h⟩, ⟨t⟩, link.map (fun (a, o) => (⟨a⟩, o)), default, default⟩

-- team42 (42) has a `conforms_to` Link (100) to Team (7); a Binding (101) is a Link on that Link;
-- another Context's Link (200) is on nothing of team42's
def team42 : Element := el 42 1 10 none
def conforms : Element := el 100 42 15 (some (42, .ref ⟨7⟩))
def binding : Element := el 101 42 16 (some (100, .ref ⟨8⟩))
def other : Element := el 200 99 15 (some (99, .ref ⟨7⟩))
def S : List Element := [team42, conforms, binding, other]

-- @tg: verifies:: [[openspec:certified-checking#Judging view#Bindings are visible]] {level: unit}
#guard linkOnB S ⟨42⟩ conforms
#guard linkOnB S ⟨42⟩ binding
#guard !linkOnB S ⟨42⟩ other
#guard !linkOnB S ⟨42⟩ team42

-- a Frame keeps the valid interval and drops the transaction interval
#guard (frameEl { team42 with tx := Interval.always }).tx == default
#guard (frameEl { team42 with valid := Interval.always }).valid == Interval.always

end FrameExamples

end Metastrudel.Check
