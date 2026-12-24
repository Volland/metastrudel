import Metastrudel.Check.LedgerTyping

/-!
# The offline checker's drain

Design D6 and D7 of `add-certified-checking` (task 3.3). `drain J g t` is the delta of one Ledger
commit at time `t`: it retracts every live Verdict Atom that is not kept (an orphan, an
incomplete or duplicate Verdict, or a stale one) and asserts one Verdict, judged by `J` in the
judging view of `g`, for each pending obligation. Retracting a Verdict Atom cascades to its
Links, which are homed in the Ledger.
-/
namespace Metastrudel
namespace Check

open Typing

/-- The Verdicts the drain keeps: live, complete, current, for a live offline obligation, and the
first such Verdict of that obligation. -/
def keptVerdicts (g : Graph) : List Verdict :=
  let ok := (liveVerdicts g).filter fun v =>
    completeB g v && current.check g v && isOffline v.ob && (liveObligations g).contains v.ob
  ok.filter fun v => (ok.find? (·.ob == v.ob)).map (·.id) == some v.id

/-- The mode of an obligation as bytes: a tag and the budget. -/
def encMode : ExtMode → Bytes
  | .commit n => 0 :: natBE 16 n
  | .offline n => 1 :: natBE 16 n

/-- The id of the Verdict recorded at `t` for `o`: a counter-kind hash of the whole obligation (its
predicate, Context, carrier, refined type, subject and mode) and `t`. The subject and the mode are part
of it: two obligations of one carrier that differ only there (a `domain` and a `range` obligation of one
Link, or two modes of one predicate) must not get one id, or a drain that asserts both is rejected as a
duplicate. -/
def verdictId (o : Obligation) (t : Timestamp) : Id :=
  ⟨(hashToId (blake3 (encId o.pred ++ encId o.ctx ++ encId o.carrier ++ encId o.refined ++
      encTerm o.subject ++ encMode o.mode ++ encInterval ⟨t, none⟩))).raw %
    (Id.kindBit - Id.reservedEnd) + Id.reservedEnd⟩

def toVOutcome : Outcome → VOutcome
  | .holds => .holds | .fails => .fails | .budget => .budget | .error => .error

def budgetOfOffline (o : Obligation) : Nat := match o.mode with | .offline n => n | .commit n => n

/-- The Verdict of `J` for the pending obligation `o`, judged at `t`. -/
def newVerdict (J : Judge Frame) (g : Graph) (t : Timestamp) (o : Obligation) : Verdict :=
  { id := verdictId o t, ob := o, judgedAt := t, frameDigest := frameDigest (frame g o),
    outcome := toVOutcome (J (frame g o) o), steps := 0, limit := budgetOfOffline o,
    engine := "lean-elpi" }

/-- The Ledger delta of a drain: retract each live Verdict Atom that is not kept (every previous
Verdict of a pending obligation, and every orphan), assert a new Verdict for each pending
obligation. -/
def drain (J : Judge Frame) (g : Graph) (t : Timestamp) : Delta :=
  let L := g.liveSet
  let kept := (keptVerdicts g).map (·.id)
  let atoms := L.filter fun e => e.type == Chk.Verdict && e.home == ledger && !kept.contains e.id
  atoms.map (fun e => Op.retract e.id) ++
    (pending g).flatMap fun o => verdictOps g (newVerdict J g t o)

/-! ## Scenarios -/

namespace DrainTests

open LedgerTests Typing.Fx

/-- A stand-in for a Ledger commit on a hand-built graph: drop the retracted Elements and the
Links whose subject is retracted, add the asserts. -/
def applyDelta (g : Graph) (d : Delta) : Graph :=
  let rs := d.filterMap fun | .retract i => some i | _ => none
  (g.filter fun e => !(rs.contains e.id) && !(match e.subject? with | some s => rs.contains s | none => false)) ++
  d.filterMap fun
    | .assert n => some ⟨n.id, n.home, n.type, n.link, n.valid.getD Interval.always, ⟨0, none⟩⟩
    | .retract _ => none

def holdsJ : Judge Frame := fun _ _ => .holds

-- a graph with no Verdict: one drain records one, and nothing is pending
#guard pending offGraph == [ob]
#guard pending (applyDelta offGraph (drain holdsJ offGraph 20)) == []
#guard (liveVerdicts (applyDelta offGraph (drain holdsJ offGraph 20))).map (·.ob) == [ob]

-- a stale Verdict is retracted and replaced by a current one with the judge's outcome
def stale : Graph := withVerdict ++ [Typing.Fx.mkEl 90201 team42 P.Node.raw none]
#guard pending stale == [ob]
def drained : Graph := applyDelta stale (drain (fun _ _ => .fails) stale 30)
#guard pending drained == [] && (liveVerdicts drained).map (·.outcome) == [.fails]
#guard (liveVerdicts drained).all (fun v => completeB drained v && current.check drained v)

-- draining a quiescent Ledger changes nothing
#guard drain holdsJ drained 40 == []

-- a current Verdict with a second `chk:steps` Link: its obligation is pending, and one drain replaces it
def doubled : Graph := drained ++ (liveVerdicts drained).map fun v =>
  ⟨⟨95555⟩, ledger, Chk.steps, some (v.id, .val (.int 0)), ⟨Timestamp.min, none⟩, ⟨0, none⟩⟩
#guard (liveVerdicts doubled).all (current.check doubled) && pending doubled == [ob]
#guard pending (applyDelta doubled (drain holdsJ doubled 40)) == []
#guard (liveVerdicts (applyDelta doubled (drain holdsJ doubled 40))).length == 1

-- an orphan: the Context's conforms_to Link is retracted, so the obligation is no longer live
def orphaned : Graph := withVerdict.filter fun e => e.type != P.conforms_to
#guard (liveVerdicts orphaned).length == 1 && liveObligations orphaned == []
#guard (applyDelta orphaned (drain holdsJ orphaned 50)).filter (·.type == Chk.Verdict) == []

end DrainTests

end Check
end Metastrudel
