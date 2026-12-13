import Metastrudel.Check.External
import Metastrudel.Datalog.Route

/-!
# The judging view: Frame, its digest and its encoding

Design D3 of `add-certified-checking` (task 1.4, [[tg.md/adr/0062-external-rules-read-a-judging-view]],
[[tg.md/adr/0070-verdict-currency-by-frame-digest]]).

A `Frame` is the live Elements of one judging view: the Meta and Schema Layers, the Members of the
obligation's Context, the Links on that Context, and the Members of the home of every predicate
its checking predicate's rule base reaches. A `Judge` takes a `Frame` and the obligation and
nothing else, so no judge can read more than the Frame lists.

A `FrameEl` is an Element with its valid interval and without its transaction interval: the Frame
is the same whether it is read from a live store or from a view as of an earlier time, and
compaction cannot change it. Its canonical bytes are M0's storage encoding (`encElement`) with
the transaction interval fixed at `frameTx`.
-/
namespace Metastrudel
namespace Check

open Typing

/-- An Element of a Frame: the stored version without its transaction interval. -/
structure FrameEl where
  id : Id
  home : Id
  type : Id
  link : Option (Id × Term)
  valid : Interval
  deriving DecidableEq, Repr, Inhabited

/-- A Frame: the live Elements of one judging view, sorted by id. -/
abbrev Frame := List FrameEl

/-- The transaction interval every Frame Element is encoded with. -/
def frameTx : Interval := ⟨0, none⟩

def FrameEl.ofElement (e : Element) : FrameEl :=
  ⟨e.id, e.home, e.type, e.link, e.valid⟩

/-- The Element a `FrameEl` is encoded as: its transaction interval is `frameTx`. -/
def FrameEl.toElement (f : FrameEl) : Element :=
  ⟨f.id, f.home, f.type, f.link, f.valid, frameTx⟩

/-- `e` is a Link whose subject is `M` or, transitively, a Link on `M` (present in `S`). -/
def linkOnF (S : List Element) (M : Id) : Nat → Element → Bool
  | 0, _ => false
  | n + 1, e =>
    match e.link with
    | none => false
    | some (s, _) =>
      s == M || (match PS.find S s with
        | some se => linkOnF S M n se
        | none => false)

def linkOnB (S : List Element) (M : Id) (e : Element) : Bool :=
  linkOnF S M (S.length + 1) e

/-- The homes of the predicates the rule base of `p` reaches (M4's collection, through the
codec's `clausesOf`): `p`'s own home and the home of every collected clause. A rule base that
does not decode contributes `p`'s home only; the solve it belongs to then ends `error`. -/
def ruleHomes (g : Graph) (p : Id) : List Id :=
  let L := g.liveSet
  let own := ((PS.find L p).map (·.home)).toList
  let rb := match Datalog.ruleBaseV L (.mk Datalog.supplied [] [.call p []]) with
    | .ok rb => rb.clauses.map (·.home)
    | .error _ => []
  (own ++ rb).eraseDups

/-- The live Elements of the judging view of `o` in `g`, sorted by id. -/
def frame (g : Graph) (o : Obligation) : Frame :=
  let L := g.liveSet
  let homes := ruleHomes g o.pred
  ((L.filter fun e =>
      (match layer L e with | some .meta_ => true | some .schema => true | _ => false)
      || memberB L o.ctx e.id
      || linkOnB L o.ctx e
      || homes.any (memberB L · e.id)).map FrameEl.ofElement).mergeSort
    (fun a b => decide (a.id.raw ≤ b.id.raw))

/-- Judge `o` in `g`: the judge reads the Frame of `o` and nothing else. -/
def judgeOn {F : Type} (J : Judge F) (fr : Graph → Obligation → F) (g : Graph) (o : Obligation) :
    Outcome :=
  J (fr g o) o

-- @tg: verifies:: [[openspec:certified-checking#Judging view]] {level: proof}
/-- Two graphs with the same Frame for `o` get the same outcome from every judge. -/
theorem judge_frame_congr {F : Type} (J : Judge F) (fr : Graph → Obligation → F) {g g' : Graph}
    {o : Obligation} (h : fr g o = fr g' o) : judgeOn J fr g o = judgeOn J fr g' o := by
  simp [judgeOn, h]

/-- The same, for the Frame of this file. -/
theorem judge_frame_congr' (J : Judge Frame) {g g' : Graph} {o : Obligation}
    (h : frame g o = frame g' o) : judgeOn J frame g o = judgeOn J frame g' o :=
  judge_frame_congr J frame h

/-! ## Canonical encoding and digest -/

/-- Canonical bytes of a Frame: M0's storage encoding of each Element, transaction interval
`frameTx`, concatenated in order. -/
def encodeFrame (f : Frame) : Bytes := (f.map fun x => encElement x.toElement).flatten

/-- The frame digest: the identity hash of the canonical encoding. -/
def frameDigest (f : Frame) : Bytes := blake3 (encodeFrame f)

/-- Every Element of the Frame is within the bounds of the encodings. -/
def FrameOk (f : Frame) : Prop := ∀ x ∈ f, x.toElement.Ok

theorem frameTx_ok : intervalOk frameTx := by
  simp [intervalOk, frameTx, Interval.inBounds, Timestamp.inBounds, Timestamp.min, Timestamp.max]

theorem encElement_ne_nil (e : Element) : encElement e ≠ [] := by
  simp [encElement]

theorem toElement_inj {a b : FrameEl} (h : a.toElement = b.toElement) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [FrameEl.toElement, Element.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  subst h1 h2 h3 h4 h5
  rfl

-- @tg: verifies:: [[openspec:certified-checking#Frame digest]] {level: proof}
/-- Two Frames within the bounds of the encodings with the same encoding are equal. -/
theorem encodeFrame_injective : ∀ {f f' : Frame}, FrameOk f → FrameOk f' →
    encodeFrame f = encodeFrame f' → f = f'
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, h => by
    simp only [encodeFrame, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (encElement_ne_nil _)
  | a :: as, [], _, _, h => by
    simp only [encodeFrame, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (encElement_ne_nil _)
  | a :: as, b :: bs, hf, hf', h => by
    simp only [encodeFrame, List.map_cons, List.flatten_cons] at h
    have ha : a.toElement.Ok := hf a (by simp)
    have hb : b.toElement.Ok := hf' b (by simp)
    obtain ⟨h1, h2⟩ := prefixFree_of element_roundTrip ha hb h
    have e1 := toElement_inj h1
    have e2 : as = bs := encodeFrame_injective
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hf' x (List.mem_cons_of_mem _ hx)) (by simpa [encodeFrame] using h2)
    subst e1 e2; rfl

/-! ## Scenario: Bindings are visible -/

/-- A live Element for the scenarios. -/
def mkEl (id home type : Nat) (link : Option (Nat × Term) := none) : Element :=
  ⟨⟨id⟩, ⟨home⟩, ⟨type⟩, link.map fun (s, o) => (⟨s⟩, o), ⟨0, none⟩, ⟨0, none⟩⟩

namespace FrameTests

def team42 := 80001
def teamSig := 80002
def agent := 80003
def person := 80004
def conf := 80005
def bindL := 80006
def outsider := 80007
def pred := 80008

/-- team42 conforms to the Signature Team, with the Binding Agent → Person; a Data Atom of another
Context, and a predicate atom homed in that Context. -/
def g : Graph :=
  prelude ++
  [ mkEl team42 1 P.Context.raw
  , mkEl teamSig 1 P.Signature.raw
  , mkEl agent 1 P.Parameter.raw
  , mkEl person 1 P.Type_.raw
  , mkEl conf 1 P.conforms_to.raw (some (team42, .ref ⟨teamSig⟩))
  , mkEl bindL 1 agent (some (conf, .ref ⟨person⟩))
  , mkEl 80010 1 P.Context.raw
  , mkEl outsider 80010 P.Node.raw ]

def ob : Obligation :=
  ⟨⟨pred⟩, .commit 100, ⟨team42⟩, ⟨team42⟩, .ref ⟨team42⟩, ⟨person⟩⟩

def ids (f : Frame) : List Nat := f.map (·.id.raw)

-- Bindings are visible: the Binding on team42's conforms_to Link is in the Frame, as is the Link
#guard (ids (frame g ob)).contains bindL && (ids (frame g ob)).contains conf
-- A Data Atom homed in another Context is not (a Schema Atom would be: the Schema Layer is in every Frame)
#guard !(ids (frame g ob)).contains outsider
-- The Frame is sorted by id and has no duplicate ids
#guard (ids (frame g ob)).Pairwise (· < ·)
-- The prelude (Meta Layer) is in every Frame
#guard (ids (frame g ob)).contains 1 && (ids (frame g ob)).contains 34
-- The digest does not depend on transaction times
#guard frameDigest (frame g ob) ==
  frameDigest ((g.map fun e => { e with tx := ⟨7, none⟩ }).filter (fun _ => true) |> fun g' => frame g' ob)
-- Distinct Frames have distinct encodings (here: dropping an Element changes the digest)
#guard frameDigest (frame g ob) != frameDigest ((frame g ob).drop 1)

end FrameTests
end Check
end Metastrudel
