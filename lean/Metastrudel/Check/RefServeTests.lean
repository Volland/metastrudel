import Metastrudel.Check.RefServe
import Metastrudel.ReasonVectors

/-!
# `serve` request kinds: hand-written requests

One request of each kind (task 5.1), answered by `RefServe.serveCheck` as `metastrudel-ref serve`
does. A failed check throws, so the build fails.
-/
namespace Metastrudel.Check.RefServe

open Lean Metastrudel Metastrudel.Js Metastrudel.ReasonVectors Metastrudel.Typing
open Metastrudel.Sc (atom link ref)

def rules : String := "chk M X :- el X _ _.\nloop M X :- loop M X."

def setup : Request :=
  { commits := [(schema, 100), ([atom alice 1 person, link 74150 1 11 team42 (ref alice)], 200), (prog rules, 300)] }

def chk : Id := pred "chk" 2
def loopP : Id := pred "loop" 2

def ob (p : Id) (mode : String) (subj : Nat) : Obligation :=
  ⟨p, (Check.parseMode (.str mode.toUTF8.toList)).getD (.commit 0), ⟨team42⟩, ⟨subj⟩, .ref ⟨subj⟩, ⟨person⟩⟩

def judgeReq (o : Obligation) : Json :=
  Json.mkObj [("kind", Json.str "judge"), ("request", requestJ setup), ("obligations", Json.arr #[obJ o])]

def expect (what : String) (j : Json) (outcome : String) : IO Unit := do
  let r := (j.getObjValD "judged").getArrVal? 0 |>.toOption
  let got := (r.map fun x => (x.getObjValD "outcome").getStr?.toOption.getD "?").getD "no reply"
  unless got == outcome do throw (IO.userError s!"{what}: expected {outcome}, got {j.compress}")

#eval show IO Unit from do
  expect "holds" (← serveCheck (judgeReq (ob chk "commit 1000" alice))) "holds"
  expect "fails" (← serveCheck (judgeReq (ob chk "commit 1000" 74099))) "fails"
  expect "budget" (← serveCheck (judgeReq (ob loopP "commit 50" alice))) "budget"
  expect "commit 0" (← serveCheck (judgeReq { ob chk "commit 1000" alice with mode := .commit 0 })) "budget"
  expect "error" (← serveCheck (judgeReq (ob (pred "nosuch" 2) "commit 1000" alice))) "error"
  -- obligations: no External predicate is declared, so none is live
  let o ← serveCheck (Json.mkObj [("kind", Json.str "obligations"), ("request", requestJ setup)])
  unless (o.getObjValD "obligations") == Json.arr #[] do throw (IO.userError s!"obligations: {o.compress}")
  -- commit-tx: a plain commit passes the composed Checker
  let nextReq : Request := { commits := [([atom 74200 1 person], 400)] }
  let c ← serveCheck (Json.mkObj [("kind", Json.str "commit-tx"), ("request", requestJ setup), ("then", requestJ nextReq)])
  unless (c.getObjValD "ok") == Json.bool true do throw (IO.userError s!"commit-tx: {c.compress}")
  -- drain: an empty Ledger has nothing to write
  let d ← serveCheck (Json.mkObj [("kind", Json.str "drain"), ("request", requestJ setup), ("time", Json.num 500)])
  unless (d.getObjValD "delta") == Json.arr #[] do throw (IO.userError s!"drain: {d.compress}")
  -- cert: a Certificate that does not decode
  let k ← serveCheck (Json.mkObj [("kind", Json.str "cert"), ("op", Json.str "check"), ("request", requestJ setup),
    ("certificate", Json.str "00")])
  unless (k.getObjValD "error") != Json.null do throw (IO.userError s!"cert: {k.compress}")

end Metastrudel.Check.RefServe
