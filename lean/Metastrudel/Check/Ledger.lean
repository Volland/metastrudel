import Metastrudel.Check.Frame
import Metastrudel.Compaction
import Metastrudel.FastCheck
import Metastrudel.ScenarioTests

/-!
# Verdicts in the Ledger

Design D6 of `add-certified-checking` (task 3.1, [[tg.md/adr/0061-offline-verdicts-are-data]],
[[tg.md/adr/0070-verdict-currency-by-frame-digest]]). The `chk:` vocabulary itself lives in
`Vocab.lean` (task 2.2), because `base` is defined before the Check modules.

A Verdict is an Atom of type `chk:Verdict` homed in `chk:Ledger`, with one Link per field. It is
*current* when the frame digest of its obligation's judging view at the last commit equals the
digest it stores. Currency reads the live set only, so compaction cannot change it.
-/
namespace Metastrudel
namespace Check

open Typing

/-- The outcome a Verdict records. -/
inductive VOutcome
  | holds | certified | fails | budget | error | certRejected
  deriving DecidableEq, Repr, Inhabited

def VOutcome.name : VOutcome → String
  | .holds => "holds" | .certified => "certified" | .fails => "fails"
  | .budget => "budget" | .error => "error" | .certRejected => "cert-rejected"

def VOutcome.ofName? (s : String) : Option VOutcome :=
  [VOutcome.holds, .certified, .fails, .budget, .error, .certRejected].find? (·.name == s)

theorem VOutcome.ofName_name (o : VOutcome) : VOutcome.ofName? o.name = some o := by
  cases o <;> decide

/-- A Verdict of the offline checker. `ob` carries the offline budget `N` as `steps limit`
(`stepLimit`). -/
structure Verdict where
  id : Id
  ob : Obligation
  judgedAt : Timestamp
  frameDigest : Bytes
  outcome : VOutcome
  steps : Nat
  limit : Nat
  engine : String
  cert : Option Bytes := none
  note : Option String := none
  deriving DecidableEq, Repr

/-! ## The Links of a Verdict -/

def ledger : Id := Chk.Ledger

/-- The id of the Link of type `t` from the Verdict `v`: a hash of the pair, as a counter-kind id
(bit 127 clear, above the reserved range): hashed ids are for content-addressed Elements only. -/
def vlinkId (v t : Id) : Id :=
  ⟨(hashToId (blake3 (encId v ++ encId t))).raw % (Id.kindBit - Id.reservedEnd) + Id.reservedEnd⟩

def strV (s : String) : Term := .val (.str s.toUTF8.toList)

/-- The valid interval of the live version of `x` in `L`; the whole of time if it has none. -/
def liveValid (L : List Element) (x : Id) : Interval :=
  ((L.find? fun e => e.id == x && e.live).map (·.valid)).getD ⟨Timestamp.min, none⟩

/-- The Atom of `v` and its Links (design D6): a Link to an Element has that Element's live valid
interval, every other Link the Verdict's, which is valid from the minimum Timestamp, open. -/
def verdictOps (g : Graph) (v : Verdict) : List Op :=
  let L := g.liveSet
  let whole : Interval := ⟨Timestamp.min, none⟩
  let lk (t : Id) (o : Term) : Op :=
    .assert ⟨vlinkId v.id t, ledger, t, some (v.id, o),
      some (match o with | .ref x => liveValid L x | .val _ => whole)⟩
  [ .assert ⟨v.id, ledger, Chk.Verdict, none, some whole⟩
  , lk Chk.carrier (.ref v.ob.carrier)
  , lk Chk.subject v.ob.subject
  , lk Chk.context (.ref v.ob.ctx)
  , lk Chk.refined (.ref v.ob.refined)
  , lk Chk.predicate (.ref v.ob.pred)
  , lk Chk.judgedAt (.val (.time v.judgedAt))
  , lk Chk.outcome (strV v.outcome.name)
  , lk Chk.steps (.val (.int v.steps))
  , lk Chk.stepLimit (.val (.int v.limit))
  , lk Chk.engine (strV v.engine)
  , lk Chk.frameDigest (.val (.bytes v.frameDigest)) ] ++
  (match v.cert with | some c => [lk Chk.certificate (.val (.bytes c))] | none => []) ++
  (match v.note with | some n => [lk Chk.note (strV n)] | none => [])

/-! ## Reading Verdicts back -/

/-- The object of the live Link of type `t` from `x`. -/
def objOf (L : List Element) (x t : Id) : Option Term :=
  (L.find? fun e => e.live && e.type == t && e.subject? == some x).bind (·.object?)

def refOf? : Option Term → Option Id
  | some (.ref x) => some x
  | _ => none

def natOf? : Option Term → Option Nat
  | some (.val (.int i)) => if 0 ≤ i then some i.toNat else none
  | _ => none

def strOf? : Option Term → Option String
  | some (.val (.str b)) => scalarString b
  | _ => none

/-- The Verdict an Atom of type `chk:Verdict` stands for, if its Links read. -/
def verdictOf? (L : List Element) (e : Element) : Option Verdict := do
  let carrier ← refOf? (objOf L e.id Chk.carrier)
  let subject ← objOf L e.id Chk.subject
  let ctx ← refOf? (objOf L e.id Chk.context)
  let refined ← refOf? (objOf L e.id Chk.refined)
  let pred ← refOf? (objOf L e.id Chk.predicate)
  let judgedAt ← match objOf L e.id Chk.judgedAt with | some (.val (.time t)) => some t | _ => none
  let outcome ← (strOf? (objOf L e.id Chk.outcome)).bind VOutcome.ofName?
  let steps ← natOf? (objOf L e.id Chk.steps)
  let limit ← natOf? (objOf L e.id Chk.stepLimit)
  let engine ← strOf? (objOf L e.id Chk.engine)
  let digest ← match objOf L e.id Chk.frameDigest with | some (.val (.bytes b)) => some b | _ => none
  some { id := e.id, ob := ⟨pred, .offline limit, ctx, carrier, subject, refined⟩, judgedAt,
         frameDigest := digest, outcome, steps, limit, engine,
         cert := match objOf L e.id Chk.certificate with | some (.val (.bytes b)) => some b | _ => none,
         note := strOf? (objOf L e.id Chk.note) }

/-- The live Verdicts of `g`, in storage order. -/
def liveVerdicts (g : Graph) : List Verdict :=
  let L := g.liveSet
  L.filterMap fun e => if e.type == Chk.Verdict && e.home == ledger then verdictOf? L e else none

/-! ## Currency -/

/-- A Verdict is current when the digest of its obligation's judging view at the last commit is
the one it stores ([[tg.md/adr/0070-verdict-currency-by-frame-digest]]). -/
def Current (g : Graph) (v : Verdict) : Prop := frameDigest (frame g v.ob) = v.frameDigest

def current.check (g : Graph) (v : Verdict) : Bool := frameDigest (frame g v.ob) == v.frameDigest

-- @tg: verifies:: [[openspec:certified-checking#Verdict currency]] {level: proof}
theorem current_check_iff {g : Graph} {v : Verdict} : current.check g v = true ↔ Current g v := by
  simp [current.check, Current]

/-- The identity hash does not collide on these two Frames. -/
def NoCollision (f f' : Frame) : Prop := frameDigest f = frameDigest f' → encodeFrame f = encodeFrame f'

/-- Every Element of the live set of a graph whose Elements are within the encoding bounds is
within them when read into a Frame. -/
theorem frame_ok {g : Graph} (hg : ∀ e ∈ g, e.Ok) (o : Obligation) : FrameOk (frame g o) := by
  intro x hx
  simp only [frame] at hx
  have hp := (List.mergeSort_perm _ _).mem_iff.1 hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  have heg : e ∈ g := (List.mem_filter.1 (List.mem_filter.1 he).1).1
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hg e heg
  exact ⟨h1, h2, h3, h4, frameTx_ok, h6⟩

-- @tg: verifies:: [[openspec:certified-checking#Verdict currency]] {level: proof}
/-- A current Verdict whose digest is that of `f₀` has the Frame `f₀`, up to collisions of the
identity hash. -/
theorem current_sound {g : Graph} {v : Verdict} {f₀ : Frame} (hv : v.frameDigest = frameDigest f₀)
    (hc : Current g v) (hnc : NoCollision f₀ (frame g v.ob)) (h0 : FrameOk f₀)
    (hf : FrameOk (frame g v.ob)) : frame g v.ob = f₀ := by
  have h1 : frameDigest f₀ = frameDigest (frame g v.ob) := by rw [← hv]; exact hc.symm
  exact (encodeFrame_injective h0 hf (hnc h1)).symm

/-- A Frame reads the live set only. -/
theorem frame_congr_live {g g' : Graph} (h : g.liveSet = g'.liveSet) (o : Obligation) :
    frame g o = frame g' o := by
  simp only [frame, ruleHomes, h]

theorem liveSet_compact (h : Timestamp) (g : Graph) : (compact h g).liveSet = g.liveSet := by
  simp only [compact, Graph.liveSet, List.filter_filter]
  congr 1
  funext e
  simp only [retained, Element.live, Interval.isOpen]
  cases e.tx.stop <;> simp

-- @tg: verifies:: [[openspec:certified-checking#Verdict currency]] {level: proof}
/-- Compaction cannot change currency: a Frame reads the live set. -/
theorem current_compact {g : Graph} {h : Timestamp} {v : Verdict} :
    Current (compact h g) v ↔ Current g v := by
  simp only [Current, frame_congr_live (liveSet_compact h g)]


/-! ## Complete Verdicts -/

/-- The Link types a Verdict carries exactly once. -/
def requiredLinks : List Id :=
  [Chk.carrier, Chk.subject, Chk.context, Chk.refined, Chk.predicate, Chk.judgedAt, Chk.outcome,
   Chk.steps, Chk.stepLimit, Chk.engine, Chk.frameDigest]

/-- The Link types a Verdict carries at most once. -/
def optionalLinks : List Id := [Chk.certificate, Chk.note]

/-- The live Links of type `t` from `x` homed in the Ledger. -/
def ledgerLinks (L : List Element) (x t : Id) : Nat :=
  (L.filter fun e => e.type == t && e.subject? == some x && e.home == ledger).length

/-- The Link set of "Verdict records": one Link of each required kind and at most one of each
optional kind, all homed in the Ledger. -/
def VerdictComplete (g : Graph) (v : Verdict) : Prop :=
  (∀ t ∈ requiredLinks, ledgerLinks g.liveSet v.id t = 1) ∧
  (∀ t ∈ optionalLinks, ledgerLinks g.liveSet v.id t ≤ 1)

def completeB (g : Graph) (v : Verdict) : Bool :=
  requiredLinks.all (fun t => ledgerLinks g.liveSet v.id t == 1) &&
  optionalLinks.all (fun t => decide (ledgerLinks g.liveSet v.id t ≤ 1))

theorem completeB_iff {g : Graph} {v : Verdict} : completeB g v = true ↔ VerdictComplete g v := by
  simp [completeB, VerdictComplete]

/-! ## Pending obligations -/

/-- The obligations of the live closed Contexts of `g`, without duplicates. -/
def liveObligations (g : Graph) : List Obligation :=
  let L := g.liveSet
  (((L.filterMap (·.subject?)).eraseDups.filter (closedB L)).flatMap (contextObligations L)).eraseDups

def isOffline (o : Obligation) : Bool := match o.mode with | .offline _ => true | .commit _ => false

/-- A live offline obligation with no current, complete Verdict. A current Verdict that is not complete
(two Links of one kind) does not settle its obligation: the drain retracts it, so it must also judge
the obligation again. -/
def pending (g : Graph) : List Obligation :=
  (liveObligations g).filter fun o =>
    isOffline o && !(liveVerdicts g).any fun v => v.ob == o && completeB g v && current.check g v

/-! ## Scenarios -/

namespace LedgerTests

open Typing.Fx

/-- `extView` with the mode of its External predicate `offline 100`. -/
def offGraph : Graph :=
  (extView.getD []).map fun e =>
    if e.id == ⟨73202⟩ then { e with link := some (⟨73201⟩, strV "offline 100") } else e

def ob : Obligation := ⟨⟨validEmail⟩, .offline 100, ⟨team42⟩, ⟨emailLink⟩, .val (.str "x".toUTF8.toList), ⟨emailT⟩⟩

def verdict (g : Graph) : Verdict :=
  { id := ⟨90001⟩, ob, judgedAt := 10, frameDigest := frameDigest (frame g ob), outcome := .holds,
    steps := 5, limit := 100, engine := "test" }

/-- Apply the asserts of `ops` as live Elements (a stand-in for a Ledger commit). -/
def applyOps (g : Graph) (ops : List Op) : Graph :=
  g ++ ops.filterMap fun
    | .assert n => some ⟨n.id, n.home, n.type, n.link, n.valid.getD Interval.always, ⟨0, none⟩⟩
    | .retract _ => none

def withVerdict : Graph := applyOps offGraph (verdictOps offGraph (verdict offGraph))

#guard liveObligations offGraph == [ob]
-- the obligation is pending until a current Verdict exists
#guard pending offGraph == [ob]
-- the Verdict reads back, and recording it leaves nothing pending
#guard liveVerdicts withVerdict == [verdict offGraph]
#guard (liveVerdicts withVerdict).all (current.check withVerdict) && pending withVerdict == []

-- Unrelated commit: a Data Atom homed outside team42 and outside the home of validEmail
#guard (pending (withVerdict ++ [Typing.Fx.mkEl 90100 team7 P.Node.raw none])) == []
-- Member change: a new Member of team42 makes the Verdict stale
#guard pending (withVerdict ++ [Typing.Fx.mkEl 90101 team42 P.Node.raw none]) == [ob]
-- Schema change: a sub_of Link between two types
#guard pending (withVerdict ++ [Typing.Fx.mkEl 90102 lib P.sub_of.raw (some (⟨emailT⟩, .ref ⟨emailT⟩))]) == [ob]
-- New clause (any new Member of the home of validEmail)
#guard pending (withVerdict ++ [Typing.Fx.mkEl 90103 lib P.Node.raw none]) == [ob]
-- Compaction: a Member of team42 judged at 10, retracted at 20, horizon 30
def withMember : Graph := offGraph ++ [Typing.Fx.mkEl 90104 team42 P.Node.raw none]
def v10 : Verdict := verdict withMember
def retracted : Graph :=
  (applyOps withMember (verdictOps withMember v10)).map fun e =>
    if e.id == ⟨90104⟩ then { e with tx := ⟨0, some 20⟩ } else e
#guard !(current.check retracted v10) && !(current.check (compact 30 retracted) v10)
#guard pending (compact 30 retracted) == [ob]


end LedgerTests

namespace LedgerPast

/-! ### Verdict on an element valid in the past -/

section Past
open Sc

def pastSteps : List (Delta × Timestamp) :=
  [(baseDelta, 100),
   ([atom team42 1 10, atom 70900 1 person (some ⟨2020, some 2021⟩)], 200)]

def pastOb : Obligation :=
  ⟨⟨person⟩, .offline 100, ⟨team42⟩, ⟨70900⟩, .val (.str "nope".toUTF8.toList), ⟨person⟩⟩

def pastVerdict (g : Graph) : Verdict :=
  { id := ⟨90300⟩, ob := pastOb, judgedAt := 200, frameDigest := frameDigest (frame g pastOb),
    outcome := .fails, steps := 7, limit := 100, engine := "test" }

-- @tg: verifies:: [[openspec:certified-checking#Verdict valid intervals]] {level: unit}
-- the carrier Link copies the Element's interval, and the Ledger commit passes every kernel rule
#guard
  let g := finalGraph pastSteps
  let ops := verdictOps g (pastVerdict g)
  okAt (pastSteps ++ [(ops, 300)]) &&
    (ops.any fun | .assert n => n.type == Chk.carrier && n.valid == some ⟨2020, some 2021⟩ | _ => false)
end Past


end LedgerPast

end Check
end Metastrudel
