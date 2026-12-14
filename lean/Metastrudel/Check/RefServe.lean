import Metastrudel.Check.RefJudge
import Metastrudel.Check.Drain
import Metastrudel.Cert.Check
import Metastrudel.Json

/-!
# `serve` request kinds of certified checking

Design D9 of `add-certified-checking` (task 5.1). Each request carries a `request` (a format 1
Request whose commits build the graph, kernel-checked) and a kind:

* `obligations`: the live obligations of the graph and its pending ones.
* `judge`: `refJudge` over each live obligation (or those listed in `obligations`), with the steps used
  and the frame digest.
* `commit-tx`: the commit `then` (a Request with one commit) through `chkTx refJudge`; `reasoner`
  false leaves the ElpiChecker unavailable.
* `drain`: the Ledger delta `drain refJudge` computes at `time`.
* `cert`: `op` `check` re-checks the Certificate `certificate` (hex); `op` `build` builds one for the
  obligation `obligation` from the LF source `rules` and the goal `goal`.
-/
namespace Metastrudel.Check.RefServe

open Lean Metastrudel Metastrudel.Js Metastrudel.Typing

def modeStr : ExtMode → String
  | .commit n => s!"commit {n}"
  | .offline n => s!"offline {n}"

def obJ (o : Obligation) : Json :=
  Json.mkObj [("pred", Json.str (idHex o.pred)), ("mode", Json.str (modeStr o.mode)),
    ("ctx", Json.str (idHex o.ctx)), ("carrier", Json.str (idHex o.carrier)),
    ("subject", termJ o.subject), ("refined", Json.str (idHex o.refined))]

def parseObligation (j : Json) : Except String Obligation := do
  let ms ← (← j.getObjVal? "mode").getStr?
  let mode ← match Check.parseMode (.str ms.toUTF8.toList) with
    | some m => pure m
    | none =>
      -- `commit 0` is not a stored mode, but it is the default one and a judge answers it
      if ms == "commit 0" then pure (.commit 0) else throw "bad mode"
  pure ⟨← parseIdJ (← j.getObjVal? "pred"), mode, ← parseIdJ (← j.getObjVal? "ctx"),
    ← parseIdJ (← j.getObjVal? "carrier"), ← parseTerm (← j.getObjVal? "subject"),
    ← parseIdJ (← j.getObjVal? "refined")⟩

def outcomeStr : Outcome → String
  | .holds => "holds" | .fails => "fails" | .budget => "budget" | .error => "error"

def digestHex (f : Frame) : String := Cert.bytesHex (Check.frameDigest f)

def err (m : String) : Json := Json.mkObj [("error", Json.str m)]

def graphOf (j : Json) : Except String Graph := do
  let r ← parseRequest (← j.getObjVal? "request")
  pure (Sc.replay blake3 r.commits).1

def judgeJ (g : Graph) (o : Obligation) : IO Json := do
  let f := Check.frame g o
  let r ← Check.refJudgeIO f o
  pure (Json.mkObj [("obligation", obJ o), ("outcome", Json.str (outcomeStr r.outcome)),
    ("steps", toJson r.steps), ("frameDigest", Json.str (digestHex f))])

/-- Answer one request. -/
def serveCheck (j : Json) : IO Json := do
  let kind := (j.getObjValD "kind").getStr?.toOption.getD ""
  match graphOf j with
  | .error e => return err e
  | .ok g =>
    match kind with
    | "obligations" =>
      return Json.mkObj [("obligations", Json.arr ((Check.liveObligations g).map obJ).toArray),
        ("pending", Json.arr ((Check.pending g).map obJ).toArray)]
    | "judge" =>
      let obs ← match j.getObjVal? "obligations" with
        | .ok (.arr a) => pure (a.toList.mapM parseObligation)
        | _ => pure (.ok (Check.liveObligations g))
      match obs with
      | .error e => return err e
      | .ok os =>
        let mut out := #[]
        for o in os do out := out.push (← judgeJ g o)
        return Json.mkObj [("judged", Json.arr out)]
    | "commit-tx" =>
      match parseRequest (j.getObjValD "then") with
      | .error e => return err e
      | .ok r =>
        match r.commits with
        | [(d, clock)] =>
          let loads : Option (Id → Bool) :=
            if (j.getObjValD "reasoner") == Json.bool false then none else some fun _ => true
          match Typing.commitChecked (Check.chkTx Check.refJudge loads) blake3 g d clock with
          | .ok (_, res) => return Json.mkObj [("ok", Json.bool true), ("lastTx", toJson res.tx)]
          | .error vs => return Json.mkObj [("ok", Json.bool false), ("violations", Json.arr (vs.map violationJ).toArray)]
        | _ => return err "`then` needs exactly one commit"
    | "drain" =>
      let t : Int := ((j.getObjValD "time").getInt?.toOption).getD 0
      let d := Check.drain Check.refJudge g t
      return Json.mkObj [("delta", Json.arr (d.map opJ).toArray)]
    | "cert" =>
      let op := (j.getObjValD "op").getStr?.toOption.getD "check"
      if op == "check" then
        let hex := (j.getObjValD "certificate").getStr?.toOption.getD ""
        let horizon : Int := ((j.getObjValD "horizon").getInt?.toOption).getD 0
        match Cert.hexBytes hex >>= Cert.decodeCert with
        | none => return err "the Certificate does not decode"
        | some c =>
          let r ← Cert.checkCertificate g.liveSet horizon c
          return Json.mkObj [("result", Json.str r.show)]
      else
        match parseObligation (j.getObjValD "obligation") with
        | .error e => return err e
        | .ok o =>
          let rules := (j.getObjValD "rules").getStr?.toOption.getD ""
          let goal := (j.getObjValD "goal").getStr?.toOption.getD ""
          let at_ : Int := ((j.getObjValD "judgedAt").getInt?.toOption).getD 0
          let steps := ((j.getObjValD "steps").getNat?.toOption).getD 100000
          let f := Check.frame g o
          match ← Cert.buildCertificate (Cert.lfPrelude ++ rules) o at_ (Check.frameDigest f) f goal steps with
          | .certificate c _ => return Json.mkObj [("certificate", Json.str (Cert.bytesHex (Cert.encodeCert c)))]
          | .noAnswer => return Json.mkObj [("noAnswer", Json.bool true)]
          | .failed m => return err m
    | k => return err s!"unknown kind {k}"

end Metastrudel.Check.RefServe
