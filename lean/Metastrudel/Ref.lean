import Metastrudel.RandomVectors

/-!
# `metastrudel-ref`: the executable Lean reference

* `gen --seed N --count K --out DIR`: write the vector corpus.
* `serve`: line-delimited JSON requests on stdin, replies on stdout.
* `check-small [--disable RULE] [--depth D]`: the small-scope model check.

This is an executable shell (IO, partial loops are allowed here only).
-/
open Lean Metastrudel Metastrudel.Js

def writeJson (path : System.FilePath) (j : Json) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path (j.pretty ++ "\n")

def vectorJ (cap req scen : String) (r : Request) : Json :=
  Json.mkObj [("format", (formatVersion : Nat)), ("capability", Json.str cap), ("requirement", Json.str req),
    ("scenario", Json.str scen), ("request", requestJ r), ("expected", runRequest r)]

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
  writeJson (out / "golden-ids.json") (Json.mkObj [("format", (formatVersion : Nat)), ("hash", Json.str "blake3"),
    ("ids", Json.arr (IdentityExamples.golden.map fun (n, i) =>
      Json.mkObj [("name", Json.str n), ("id", Json.str (idHex i))]).toArray)])
  for k in [0:count] do
    writeJson (out / "random" / s!"seed-{seed}" / s!"{k}.json")
      (vectorJ "random" s!"seed-{seed}" (toString k) (RandomVectors.sequence (seed * 1000 + k) 6))
  IO.println s!"wrote {Vectors.all.length} named vectors, prelude, golden ids and {count} random vectors to {out}"
  return 0

partial def serveLoop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := String.ofList (line.toList.filter fun c => c != '\n' && c != '\r')
  if !line.isEmpty then
    let reply := match Json.parse line >>= parseRequest with
      | .ok r => runRequest r
      | .error e => Json.mkObj [("format", (formatVersion : Nat)), ("error", Json.str e)]
    stdout.putStrLn reply.compress
    stdout.flush
  serveLoop stdin stdout

def checkSmall (args : List String) : IO UInt32 := do
  let disabled := match argOf args "--disable" with
    | some r => RuleId.all.filter (·.name == r)
    | none => []
  let depth := (argOf args "--depth" >>= String.toNat?).getD 3
  let r := CheckSmall.run disabled depth
  IO.println s!"check-small: {r.states} states, {r.commits} commits, {r.accepted} accepted (depth {depth}, disabled {disabled.map (·.name)})"
  match r.failure with
  | none => IO.println "every accepted commit kept WF"; return 0
  | some f => IO.eprintln s!"FAILED: {f}"; return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "gen" :: rest => gen rest
  | "serve" :: _ => serveLoop (← IO.getStdin) (← IO.getStdout); return 0
  | "check-small" :: rest => checkSmall rest
  | _ => IO.eprintln "usage: metastrudel-ref (gen --seed N --count K --out DIR | serve | check-small [--disable RULE] [--depth D])"; return 2
