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
* `history`: `steps`, each one of `{"commit": Request, "reasoner": bool}` (a client commit through
  `chkTx refJudge`; a rejected one leaves the graph), `{"drain": t}` (the Ledger commit of
  `drain refJudge` at `t`, applied), `{"obligations": true}`, `{"pending": true}` and
  `{"verdicts": true}` (each live Verdict with its currency). The reply lists one result per step.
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

/-- The word `not` occurs in the LF source: the LF fragment excludes negation, so a derivation
stays valid in any larger fact set (design D8, CC-10). -/
def usesNot (src : String) : Bool :=
  let isW (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
  let words := src.toList.foldr (fun c (acc : List (List Char)) =>
    if isW c then (match acc with | w :: r => (c :: w) :: r | [] => [[c]]) else [] :: acc) [[]]
  words.any (· == ['n', 'o', 't'])

/-- The LF source `chk:lfSource` stores on the checking predicate `p`, if any. -/
def lfSourceOf (L : List Element) (p : Id) : Option String :=
  L.findSome? fun e =>
    if e.type == Chk.lfSource then
      (match e.link with
        | some (s, .val (.str t)) =>
          if s == p then some ((String.fromUTF8? ⟨t.toArray⟩).getD "") else none
        | _ => none)
    else none

/-- The checking predicates that load: those a `q:arity` Link of 2 describes in `L`, and, when the
predicate is declared in an LF signature, whose LF source does not use `not` (the reference runs no
other LF check). -/
def loadsOf (L : List Element) (p : Id) : Bool :=
  (L.any fun e => e.type == Q.arity && (match e.link with | some (s, .val (.int 2)) => s == p | _ => false)) &&
  (match lfSourceOf L p with | some t => !usesNot t | none => true)

/-- The composed Checker of a `commit-tx` request: with or without the reasoner. -/
def checkerOf (reasoner : Bool) : Cand → List Violation :=
  if reasoner then fun c => Check.chkTx Check.refJudge (some (loadsOf c.post.liveSet)) c
  else Check.chkTxNoReasoner

/-- The composed Checker of a `ledger` step: a Ledger commit with the reasoner. -/
def ledgerCheckerOf : Cand → List Violation :=
  fun c => Check.chkTxLedger Check.refJudge (some (loadsOf c.post.liveSet)) c

def frameJ (g : Graph) (o : Obligation) : Json :=
  let f := Check.frame g o
  Json.mkObj [("obligation", obJ o), ("frameDigest", Json.str (digestHex f)),
    ("elements", Json.arr (f.map fun x => elementJ x.toElement).toArray)]

def verdictJ (g : Graph) (v : Verdict) : Json :=
  Json.mkObj ([("obligation", obJ v.ob), ("outcome", Json.str v.outcome.name), ("judgedAt", toJson v.judgedAt),
    ("limit", toJson v.limit), ("engine", Json.str v.engine),
    ("current", Json.bool (Check.current.check g v))] ++
    (match v.cert with | some c => [("certificate", Json.str (Cert.bytesHex c))] | none => []) ++
    (match v.note with | some n => [("note", Json.str n)] | none => []))

/-- One step of a `history` request: the graph after it and its result. -/
def stepOf (g : Graph) (s : Json) : Except String (Graph × Json) :=
  match s.getObjVal? "commit" with
  | .ok c => do
    let r ← parseRequest c
    match r.commits with
    | [(d, clock)] =>
      match Typing.commitChecked (checkerOf ((s.getObjValD "reasoner") != Json.bool false)) blake3 g d clock with
      | .ok (g', res) => pure (g', Json.mkObj [("ok", Json.bool true), ("lastTx", toJson res.tx)])
      | .error vs => pure (g, Json.mkObj [("ok", Json.bool false), ("violations", Json.arr (vs.map violationJ).toArray)])
    | _ => throw "a `commit` step needs exactly one commit"
  | .error _ =>
  match s.getObjVal? "drain" with
  | .ok t =>
    let t : Int := (t.getInt?.toOption).getD 0
    let d := Check.drain Check.refJudge g t
    match commit blake3 g d t with
    | .ok (g', _) => pure (g', Json.mkObj [("ok", Json.bool true), ("delta", Json.arr (d.map opJ).toArray)])
    | .error vs => pure (g, Json.mkObj [("ok", Json.bool false), ("violations", Json.arr (vs.map violationJ).toArray)])
  | .error _ =>
  match s.getObjVal? "ledger" with
  | .ok c => do
    let r ← parseRequest c
    match r.commits with
    | [(d, clock)] =>
      match Typing.commitChecked ledgerCheckerOf blake3 g d clock with
      | .ok (g', res) => pure (g', Json.mkObj [("ok", Json.bool true), ("lastTx", toJson res.tx)])
      | .error vs => pure (g, Json.mkObj [("ok", Json.bool false), ("violations", Json.arr (vs.map violationJ).toArray)])
    | _ => throw "a `ledger` step needs exactly one commit"
  | .error _ =>
  match s.getObjVal? "compact" with
  | .ok h =>
    let h : Int := (h.getInt?.toOption).getD 0
    if h > g.lastTx then pure (g, Json.mkObj [("ok", Json.bool false), ("refused", Json.str "future-horizon")])
    else pure (compact h g, Json.mkObj [("ok", Json.bool true)])
  | .error _ =>
    if s.getObjVal? "obligations" |>.isOk then
      pure (g, Json.mkObj [("obligations", Json.arr ((Check.liveObligations g).map obJ).toArray)])
    else if s.getObjVal? "pending" |>.isOk then
      pure (g, Json.mkObj [("pending", Json.arr ((Check.pending g).map obJ).toArray)])
    else if s.getObjVal? "verdicts" |>.isOk then
      pure (g, Json.mkObj [("verdicts", Json.arr ((Check.liveVerdicts g).map (verdictJ g)).toArray)])
    else throw "unknown history step"

/-- Answer one request. -/
-- @tg: implements:: [[openspec:certified-checking#Lean reference for certified checking]]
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
          match Typing.commitChecked (checkerOf ((j.getObjValD "reasoner") != Json.bool false)) blake3 g d clock with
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
    | "history" =>
      let steps := ((j.getObjValD "steps").getArr?.toOption).getD #[]
      let mut gg := g
      let mut out := #[]
      for st in steps do
        if st.getObjVal? "judge" |>.isOk then
          let mut js := #[]
          for o in Check.liveObligations gg do js := js.push (← judgeJ gg o)
          out := out.push (Json.mkObj [("judged", Json.arr js)])
          continue
        if st.getObjVal? "frames" |>.isOk then
          out := out.push (Json.mkObj [("frames", Json.arr ((Check.liveObligations gg).map (frameJ gg)).toArray)])
          continue
        match stepOf gg st with
        | .error e => return err e
        | .ok (g', r) => gg := g'; out := out.push r
      return Json.mkObj [("steps", Json.arr out)]
    | k => return err s!"unknown kind {k}"

end Metastrudel.Check.RefServe
