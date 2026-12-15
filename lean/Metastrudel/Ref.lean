import Metastrudel.RandomVectors
import Metastrudel.TypingVectors
import Metastrudel.CheckSmallTyping
import Metastrudel.CodecVectors
import Metastrudel.QueryVectors
import Metastrudel.CompactionVectors
import Metastrudel.ReasonVectors
import Metastrudel.CheckSmallReasoning
import Metastrudel.Frontend.EvalRef
import Metastrudel.Cert.Edb
import Metastrudel.Cert.Check
import Metastrudel.Check.RefServe
import Metastrudel.Check.ChkVectors

/-!
# `metastrudel-ref`: the executable Lean reference

* `gen --seed N --count K --out DIR [--out2 DIR] [--out3 DIR]`: write the vector corpus
  (formats 1, 2 and 3).
* `serve`: line-delimited JSON requests on stdin, replies on stdout (with the
  replies of codec calls: `parse`, `print`, `encode`, `decode`, `clauses`,
  `retract`, `echo`, and of `solves`, add-reasoning task 3.1).
* `check-small [--disable RULE] [--depth D] [--no-compact]`: the small-scope model check,
  with one compaction at every reachable horizon after each new state.
* `check-small --reasoning [--neg-reads-current]`: the small-scope check of the
  Datalog semantics (add-reasoning task 3.3).

This is an executable shell (IO, partial loops are allowed here only).
-/
open Lean Metastrudel Metastrudel.Js

def writeJson (path : System.FilePath) (j : Json) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path (j.pretty ++ "\n")

def vectorJ (cap req scen : String) (r : Request) : Json :=
  Json.mkObj [("format", (r.format : Nat)), ("capability", Json.str cap), ("requirement", Json.str req),
    ("scenario", Json.str scen), ("request", requestJ r), ("expected", Datalog.Solve.runAll r)]

def argOf (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

def gen (args : List String) : IO UInt32 := do
  let seed := (argOf args "--seed" >>= String.toNat?).getD 1
  let count := (argOf args "--count" >>= String.toNat?).getD 10
  let out : System.FilePath := (argOf args "--out").getD "testvectors/v1"
  for n in Vectors.all do
    writeJson (out / n.capability / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json"))
      (vectorJ n.capability n.requirement n.scenario n.request)
  for n in Vectors.coverage do
    writeJson (out / "coverage" / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json"))
      (vectorJ n.capability n.requirement n.scenario n.request)
  writeJson (out / "prelude.json") (Json.mkObj [("format", (formatVersion : Nat)),
    ("elements", Json.arr (prelude.map elementJ).toArray),
    ("names", Json.arr (preludeNames.map fun (i, n) => Json.mkObj [("id", Json.str (idHex i)), ("name", Json.str n)]).toArray)])
  -- @tg: implements:: [[openspec:query-codec#Shipped q: vocabulary]]
  writeJson (out / "q-vocab.json") (Json.mkObj [("format", (formatVersion : Nat)),
    ("elements", Json.arr (qVocab.map elementJ).toArray),
    ("names", Json.arr (qVocabNames.map fun (i, n) => Json.mkObj [("id", Json.str (idHex i)), ("name", Json.str n)]).toArray),
    ("builtins", Json.arr (builtinSpellings.map fun (i, n) =>
      Json.mkObj [("id", Json.str (idHex i)), ("spelling", Json.str n)]).toArray)])
  -- @tg: implements:: [[openspec:certified-checking#Verdict records]]
  writeJson (out / "chk-vocabulary.json") (Json.mkObj [("format", (formatVersion : Nat)),
    ("elements", Json.arr (chkVocab.map elementJ).toArray),
    ("names", Json.arr (chkVocabNames.map fun (i, n) => Json.mkObj [("id", Json.str (idHex i)), ("name", Json.str n)]).toArray)])
  -- @tg: implements:: [[openspec:certified-checking#Certificate statement]]
  writeJson (out / "certified-checking" / "cert-base" / "golden.json") (Json.mkObj [("format", (formatVersion : Nat)),
    ("cases", Json.arr (Cert.Golden.cases.map fun (n, c) => Json.mkObj [("name", Json.str n),
      ("certificate", Json.str (hexOf (Cert.encodeCert c))),
      ("ctors", Json.arr ((Cert.ctorsOf (Cert.mkEdb c.facts)).map fun k => Json.str (Cert.ctorStr k)).toArray),
      ("statement", Json.str (Cert.exprStr (Cert.mkStatement c)))]).toArray)])
  writeJson (out / "golden-ids.json") (Json.mkObj [("format", (formatVersion : Nat)), ("hash", Json.str "blake3"),
    ("ids", Json.arr (IdentityExamples.golden.map fun (n, i) =>
      Json.mkObj [("name", Json.str n), ("id", Json.str (idHex i))]).toArray)])
  -- the query codec: one vector per scenario a codec call or commit sequence shows, and the golden query ids
  for v in CodecVectors.all do
    let n := v.named
    writeJson (out / n.capability / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json"))
      (vectorJ n.capability n.requirement n.scenario n.request)
  writeJson (out / "golden-query-ids.json") CodecVectors.goldenJ
  for k in [0:count] do
    writeJson (out / "random" / s!"seed-{seed}" / s!"{k}.json")
      (vectorJ "random" s!"seed-{seed}" (toString k) (RandomVectors.sequence (seed * 1000 + k) 6))
  IO.println s!"wrote {Vectors.all.length} named vectors, {CodecVectors.all.length} codec vectors, prelude, golden ids and {count} random vectors to {out}"
  -- format 1: the reasoning vectors (add-reasoning task 3.2)
  let mut rejected : List String := []
  for x in ReasonVectors.all do
    let j := vectorJ "reasoning" x.requirement x.scenario x.request
    let outs := ((j.getObjValD "expected").getObjValD "commits").getArr?.toOption.getD #[]
    if outs.toList.any (fun c => ((c.getObjValD "result").getObjVal? "ok").toOption.isNone) then
      rejected := rejected ++ [x.scenario]
    writeJson (out / "reasoning" / Vectors.slug x.requirement / (Vectors.slug x.scenario ++ ".json")) j
  IO.println s!"wrote {ReasonVectors.all.length} reasoning vectors to {out}"
  -- the `serve` path on the hand-written `reach a Y` request
  unless ReasonVectors.serveAnswersReach do rejected := rejected ++ ["serve: reach a Y"]
  -- format 2: the typing vectors (design D10)
  let out2 : System.FilePath := (argOf args "--out2").getD ((out.parent.getD ".") / "v2").toString
  let mut bad : List String := rejected
  for v in Typing.Fx.typingVectors ++ Typing.Fx.typingCoverage do
    let dir := if Typing.Fx.typingCoverage.any (·.scenario == v.scenario) then out2 / "typing" / "coverage"
      else out2 / "typing" / Vectors.slug v.requirement
    let j := vectorJ "typing" v.requirement v.scenario v.request
    if v.givenOk then
      let outs := ((j.getObjValD "expected").getObjValD "commits").getArr?.toOption.getD #[]
      if outs.toList.dropLast.any (fun c => ((c.getObjValD "result").getObjVal? "ok").toOption.isNone) then
        bad := bad ++ [v.scenario]
    writeJson (dir / (Vectors.slug v.scenario ++ ".json")) j
  IO.println s!"wrote {Typing.Fx.typingVectors.length} typing vectors and {Typing.Fx.typingCoverage.length} coverage vectors to {out2}"
  -- format 2: the query engine vectors (add-query-engine D10, task 4.2)
  for n in QueryVectors.all do
    let j := vectorJ n.capability n.requirement n.scenario n.request
    let outs := ((j.getObjValD "expected").getObjValD "commits").getArr?.toOption.getD #[]
    if outs.toList.any (fun c => ((c.getObjValD "result").getObjVal? "ok").toOption.isNone) then
      bad := bad ++ [n.scenario]
    writeJson (out2 / n.capability / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json")) j
  IO.println s!"wrote {QueryVectors.all.length} query engine vectors to {out2}"
  -- format 3: compaction and reopen (add-persistent-stores D9, task 3.2)
  let out3 : System.FilePath := (argOf args "--out3").getD ((out.parent.getD ".") / "v3").toString
  for n in CompactionVectors.all do
    writeJson (out3 / n.capability / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json"))
      (vectorJ n.capability n.requirement n.scenario n.request)
  IO.println s!"wrote {CompactionVectors.all.length} compaction vectors to {out3}"
  -- front-end evaluation vectors (add-query-frontends task 6.2)
  let outFe : System.FilePath := (argOf args "--out-frontends").getD ((out.parent.getD ".") / "frontends" / "eval").toString
  for (name, r) in Frontend.EvalRef.vectors do
    let j := Frontend.EvalRef.vectorJ name r
    if (j.getObjValD "expected").getObjValD "agree" != Json.bool true then
      bad := bad ++ [s!"frontend-eval:{name}"]
    writeJson (outFe / (name ++ ".json")) j
  IO.println s!"wrote {Frontend.EvalRef.vectors.length} frontend-eval vectors to {outFe}"
  -- certified checking (add-certified-checking task 5.2): `serve` requests and the reference's replies
  let ccVectors ← Check.ChkVectors.allVectors
  for n in ccVectors do
    let reply ← Check.RefServe.serveCheck n.request
    if (reply.getObjValD "error") != Json.null then bad := bad ++ [s!"certified-checking:{n.scenario}"]
    let twin : List (String × Json) ← match n.twin with
      | none => pure []
      | some t =>
        let r2 ← Check.RefServe.serveCheck t
        let digests (r : Json) : List Json :=
          ((r.getObjValD "judged").getArr?.toOption.getD #[]).toList.map (·.getObjValD "frameDigest")
        -- a `judged` reply: the digests agree; any other reply (a built Certificate): the replies are equal
        let same := if (digests reply).isEmpty then r2 == reply else digests r2 == digests reply
        -- a judgment that is an `error` read no rules: the twin would compare nothing
        let errored := ((reply.getObjValD "judged").getArr?.toOption.getD #[]).any fun x =>
          x.getObjValD "outcome" == Json.str "error"
        if !same || errored || (r2.getObjValD "error") != Json.null then bad := bad ++ [s!"certified-checking:{n.scenario}: twin"]
        pure [("twin", Json.mkObj [("request", t), ("expected", r2)])]
    writeJson (out / "certified-checking" / Vectors.slug n.requirement / (Vectors.slug n.scenario ++ ".json"))
      (Json.mkObj (([("format", toJson (3 : Nat)), ("capability", Json.str "certified-checking"),
        ("requirement", Json.str n.requirement), ("scenario", Json.str n.scenario),
        ("request", n.request), ("expected", reply)] : List (String × Json)) ++ twin))
  IO.println s!"wrote {ccVectors.length} certified-checking vectors to {out}"
  unless bad.isEmpty do
    IO.eprintln s!"error: a fixture or GIVEN commit was rejected in: {bad}"
    return 1
  return 0

partial def serveLoop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := String.ofList (line.toList.filter fun c => c != '\n' && c != '\r')
  if !line.isEmpty then
    let reply ← match Json.parse line with
      | .error e => pure (Json.mkObj [("format", (formatVersion : Nat)), ("error", Json.str e)])
      | .ok j =>
        if j.getObjValD "kind" == Json.str "frontend-eval" then
          pure (Frontend.EvalRef.serveJson j)
        else if ["obligations", "judge", "commit-tx", "drain", "history", "cert"].any
            (fun k => j.getObjValD "kind" == Json.str k) then
          Check.RefServe.serveCheck j
        else
          match parseRequest j with
          | .ok r => Datalog.Solve.runAllIO r
          | .error e => pure (Json.mkObj [("format", (formatVersion : Nat)), ("error", Json.str e)])
    stdout.putStrLn reply.compress
    stdout.flush
  serveLoop stdin stdout

open CheckSmallTyping in
/-- `check-small --typing [--disable-affected N] [--source NAME]` (design D10).
Exit 0: every law held. With `--disable-affected N`, exit 1: the check failed as
it must, and its first counterexample is the clause's named witness, on which
the FastChecker and the mutant disagree; exit 3: the mutation went undetected
or the counterexample is not the named witness. -/
def checkSmallTyping (args : List String) : IO UInt32 := do
  let dis := (argOf args "--disable-affected").getD ""
  unless dis == "" || clauses.contains dis do
    IO.eprintln s!"unknown clause {dis}; expected one of {clauses}"; return 2
  let srcs := match argOf args "--source" with
    | some n => sources.filter (fun (s : GraphSource) => s.name == n)
    | none => sources
  let t0 ← IO.monoMsNow
  let mut found : Option Failure := none
  for src in srcs do
    let t1 ← IO.monoMsNow
    let r := runSource src dis
    let t2 ← IO.monoMsNow
    IO.println s!"check-small --typing [{src.name}, ≤ {src.bound} client Elements, deltas ≤ 2 ops, disabled {if dis == "" then "none" else dis}]: {r.states} graphs, {r.candidates} candidates, {r.kernelClean} kernel-clean, {r.typedWF} on a typed-well-formed graph, {r.incomplete} with a judgment changed outside affected ({t2 - t1} ms)"
    if let some f := r.failure then
      found := some f
      break
  let t3 ← IO.monoMsNow
  IO.println s!"total {t3 - t0} ms"
  match found, dis with
  | none, "" => IO.println "every law held: affected_complete, fastCheck = fullCheck, Bool decisions, refined_sound"; return 0
  | some f, "" =>
    IO.eprintln s!"FAILED ({f.source}): {f.why}\n  graph before: {compact f.state}\n  delta: {compact f.delta}\n  {repr f.state}\n  {repr f.delta}"; return 1
  | none, _ => IO.eprintln s!"disabling clause {dis} was not detected"; return 3
  | some f, _ =>
    IO.eprintln s!"FAILED as expected with clause {dis} disabled ({f.source}): {f.why}\n  graph before: {compact f.state}\n  delta: {compact f.delta}"
    match witnesses.find? (·.clause == dis) with
    | none => IO.eprintln s!"no named witness for clause {dis}"; return 3
    | some w =>
      if w.source == f.source && w.stateD == f.state && w.deltaD == f.delta then
        let (good, bad) := witnessOutcomes w
        IO.eprintln s!"the counterexample replays as the named witness vector {w.name}: the FastChecker gives {good}, the mutant {bad}"
        return if good != bad then 1 else 3
      else
        IO.eprintln s!"the counterexample differs from the named witness {w.name}"; return 3

def checkSmall (args : List String) : IO UInt32 := do
  if args.contains "--typing" then return ← checkSmallTyping args
  if args.contains "--reasoning" then return ← CheckSmallReasoning.main (args.contains "--neg-reads-current")
  let disabled := match argOf args "--disable" with
    | some r => RuleId.all.filter (·.name == r)
    | none => []
  let depth := (argOf args "--depth" >>= String.toNat?).getD 3
  let r := CheckSmall.run disabled depth (!args.contains "--no-compact")
  IO.println s!"check-small: {r.states} states, {r.commits} commits, {r.accepted} accepted (depth {depth}, disabled {disabled.map (·.name)})"
  IO.println s!"compaction: {r.compactions} compactions, {r.compared} commits compared after them"
  match r.failure with
  | none => IO.println "every accepted commit kept WF; every compaction kept WF and every later commit agreed"; return 0
  | some f => IO.eprintln s!"FAILED: {f}"; return 1

/-- `cert-check <certificate-hex-file> --graph <vector.json> [--horizon N]` (design D8): re-check a
stored Certificate against the graph of a vector's commits. Exit 0 passed, 1 failed (the step is
named), 3 unverifiable, 2 a malformed argument. -/
def certCheck (args : List String) : IO UInt32 := do
  let some file := args.head? | IO.eprintln "cert-check: a Certificate file is required"; return 2
  let some gpath := argOf args "--graph" | IO.eprintln "cert-check: --graph <vector.json> is required"; return 2
  let horizon : Int := ((argOf args "--horizon" >>= String.toInt?).getD 0)
  let hex := (← IO.FS.readFile file).trimAscii.toString
  let some bs := Cert.hexBytes hex | IO.eprintln "cert-check: the Certificate file is not hex"; return 2
  let some c := Cert.decodeCert bs | IO.eprintln "cert-check: the Certificate does not decode"; return 2
  let j ← match Json.parse (← IO.FS.readFile gpath) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"cert-check: {gpath}: {e}"; return 2
  let req ← match parseRequest (j.getObjValD "request") with
    | .ok r => pure r
    | .error e => IO.eprintln s!"cert-check: {e}"; return 2
  let (g, _) := Sc.replay blake3 req.commits
  let r ← Cert.checkCertificate g horizon c
  IO.println r.show
  return (match r with | .passed => 0 | .failed _ _ => 1 | .unverifiable _ => 3)

def main (args : List String) : IO UInt32 := do
  match args with
  | "gen" :: rest => gen rest
  | "cert-check" :: rest => certCheck rest
  | "serve" :: _ => serveLoop (← IO.getStdin) (← IO.getStdout); return 0
  | "check-small" :: rest => checkSmall rest
  | _ => IO.eprintln "usage: metastrudel-ref (gen --seed N --count K --out DIR | serve | check-small [--disable RULE] [--depth D] [--no-compact] | check-small --typing [--disable-affected N] [--source NAME] | check-small --reasoning [--neg-reads-current])"; return 2
