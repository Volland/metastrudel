import Metastrudel.Check.Tx
import Metastrudel.Scenarios

/-!
# The commits that made two statements false

Task 1.1 of `prove-checker-invariants`: each counterexample found by running commits, kept as a
check. The kernel accepts these Ledger commits and the Frame of an obligation in another Context
changes; the guard (`ledgerScope`) now rejects each. The last checks pin why
`obligations_affected` assumes an unchanged Frame.
-/
namespace Metastrudel
namespace Check
namespace LedgerCommitTests

open Typing Metastrudel.Sc

def L0 : Nat := Chk.Ledger.raw
def rel := 70005
def email := 70020
def emailT := 70021
def sig := 70022
def extL := 70030
def modeL := 70031
def pred := 70032

def str (s : String) : Term := .val (.ofString s)

/-- team42 conforms to a Signature whose Attribute `email` ranges over `emailT`, a refinement of Str
with the External predicate `pred` in mode `offline 100`; alice has one email. -/
def setup : List (Delta × Timestamp) :=
  [([atom person 1 2, atom rel 1 3, atom team42 1 10, atom alice team42 person], 100),
   ([atom emailT 1 2, link 70023 1 13 emailT (ref 24), atom sig 1 4, atom email sig 7,
     link 70024 sig 15 email (ref emailT), link 70025 1 11 sig (ref person), link 70026 1 18 team42 (ref sig)], 200),
   ([atom pred 1 2, link extL 1 34 emailT (ref pred), link modeL 1 Chk.mode.raw extL (str "offline 100")], 300),
   ([link 70040 team42 email alice (str "x")], 400)]

def g0 : Graph := (run setup).1
def ob : Obligation := ⟨⟨pred⟩, .offline 100, ⟨team42⟩, ⟨70040⟩, .val (.ofString "x"), ⟨emailT⟩⟩

#guard ((run setup).2).all isOk
#guard fullCheckS g0.liveSet == []
#guard liveObligations g0 == [ob]

/-- The kernel accepts `d`, the Frame of `ob` changes, and the guard rejects each asserted Element. -/
def leaks (d : Delta) : Bool :=
  let c := mkCand blake3 g0 d (txTime g0 500)
  Rules.all c == [] && frame c.g ob != frame c.post ob &&
    ledgerScope c == c.N.map (scopeViolation ·.id)

-- a Type homed in the Ledger is in the Schema Layer
#guard leaks [atom 80001 L0 2]
-- @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current#A Ledger commit cannot reach into another Context]] {level: unit}
-- a Membership homed in the Ledger adds a Member to team42 (rel's Atom, which is homed in Root)
#guard leaks [link 80002 L0 11 team42 (ref rel)]
-- a Link homed in the Ledger on the Context itself
#guard leaks [link 80003 L0 rel team42 (ref alice)]
#guard leaks [link 80004 L0 Chk.context.raw team42 (ref team42)]

-- what a drain writes passes the guard and leaves the Frame
def drained : Cand := mkCand blake3 g0 (drainLike) (txTime g0 500)
where drainLike : Delta := [atom 80010 L0 Chk.Verdict.raw, link 80011 L0 Chk.context.raw 80010 (ref team42)]
#guard Rules.all drained == [] && ledgerScope drained == [] && frame drained.g ob == frame drained.post ob

/-- A graph no Checker of this change reaches: a Type is homed in the Ledger. -/
def gT : Graph := (run (setup ++ [([atom 80001 L0 2], 500)])).1
def retractType : Cand := mkCand blake3 gT [retract 80001] (txTime gT 600)
-- a legal Ledger retract of it changes a Frame: why the theorems assume `LedgerShaped`
#guard Rules.all retractType == [] && ledgerScope retractType == [] &&
  frame retractType.g ob != frame retractType.post ob

/-! ## An obligation of a Context that is not affected -/

/-- The mode Link of the `external` Link is replaced: `offline 100` becomes `commit 1000`. -/
def swap : Cand :=
  mkCand blake3 g0 [retract modeL, link 80020 1 Chk.mode.raw extL (str "commit 1000")] (txTime g0 500)
def obC : Obligation := { ob with mode := .commit 1000 }

#guard Rules.all swap == [] && !(affected swap).contains ⟨team42⟩
#guard (liveObligations swap.post).contains obC && !(liveObligations g0).contains obC && !(deferred swap).contains obC
-- its Frame changes, so the ElpiChecker judges it
#guard frame swap.g obC != frame swap.post obC && (commitObligations swap).contains obC

/-! ## Only the `chk:mode` Link states the mode

The mode was once read from the first Link on the `external` Link whose text parses. Then a
`chk:note` with the text "commit 1000" became the mode when the mode Link was retracted and asserted
again unchanged, with an equal Frame, so no judge saw the new commit-mode obligation. -/

def note : Delta := [link 80051 1 Chk.note.raw extL (str "commit 1000")]
def gN : Graph := (run (setup ++ [(note, 500)])).1
def again : Cand := mkCand blake3 gN
  (retract modeL :: (gN.liveSet.filter (·.id.raw == modeL)).map fun e => .assert ⟨e.id, e.home, e.type, e.link, some e.valid⟩)
  (txTime gN 600)

#guard Chk.mode == modeLinkType
-- the note is live and the mode Link is written again, with an equal Frame
#guard gN.liveSet.any (·.id.raw == 80051) && again.N.map (·.id.raw) == [modeL] && Rules.all again == []
#guard frame again.g ob == frame again.post ob
-- @tg: verifies:: [[openspec:certified-checking#The mode Link alone states the mode#A note that reads like a mode]] {level: unit}
#guard liveObligations gN == [ob] && liveObligations again.post == [ob]
-- two mode Links state no mode: `commit 0`, which fails closed
#guard Typing.modeOf (gN.liveSet ++ [⟨⟨80052⟩, ⟨1⟩, Chk.mode, some (⟨extL⟩, str "commit 5"), Interval.always, frameTx⟩]) ⟨extL⟩ == .commit 0

end LedgerCommitTests
end Check
end Metastrudel
