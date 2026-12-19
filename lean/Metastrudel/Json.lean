import Lean.Data.Json
import Metastrudel.FastCheck
import Metastrudel.Plan
import Metastrudel.History
import Metastrudel.Compaction

/-!
# The JSON format of `metastrudel-ref` (formats 1, 2 and 3)

Executable shell code (design D9): ids are 32-hex strings, bytes are base64,
64-bit and larger integers are decimal strings. A request replays commits
from the initial graph (`base`) and runs named scans and lookups after each commit; a reply
holds, per commit, the result or the violation set, and the scan results as
sets (sorted by id, then transaction start). Every version carries its
storage bytes, so the codec is checked on every vector.

Format 2 (design D10 of `add-typing`, [[tg.md/adr/0073-test-vector-format-registry]])
is format 1 with optional entries: a request-level `checker` (`none` or
`fast`, default `none`) and, per commit, a `checker` that overrides it,
`typed` queries (`name`, `context`, `term`, `type`), `matches` queries
(`name`, `pattern`, `input`) and `affected: true`. A reply adds, per commit,
the checker name in an `ok` result, the query answers (`true`/`false`;
`match`/`nomatch`/`invalid`) and the affected set of the commit's candidate
(`null` when the kernel rejected it). A commit with checker `fast` runs
`commitChecked (fastCheckAfter last)`, where `last` is the checker of the
last commit that changed a version (ADR 0080); `none` runs `commit`.

The query engine (design D10 of `add-query-engine`) adds three optional
format 2 entries per commit: `queries` (a query in the engine form, an as-of,
an optional scope Context and arguments; the reply is the sorted Answers or the
error that refused it), `planChecks` (a query and a plan; the reply is
`planOk` and the plan's `run` Answers) and `history` (a range, a pattern, a
limit and a resume cursor; the reply is the events and the cursor of the last
one). Variables are numbers and an Answer is an array of `[var, term]`.

Format 3 (design D9 of `add-persistent-stores`) is format 2 with maintenance
steps in the `commits` array: `{"compact": "<µs>"}` compacts the store
(`Db.compact`), `{"reopen": true}` is the identity here (a durable store
closes and reopens), and `{"retain": {"now", "keepFor"?, "keepCommits"?,
"maxSkew"?}}` runs one retention policy run (`Db.retain`, design D11; `maxSkew`
defaults to one hour). A step may carry the format 2 query entries, run after
it. Its reply holds `compact`, with `{"ok": {"horizon", "removed"}}` or
`{"err": {"future-horizon": {"horizon", "last"}}}`, `retain`, with
`{"ok": {"horizon", "removed", "outcome"}}` (`compacted` or `clock-ahead`), or
`reopen: true`, in place of `result`. Every read goes through the store's horizon: a view, query or plan
below it answers `"compacted-view"`, and so does a history range that starts
below it. Before any compaction the horizon is `Timestamp.min`, so formats 1
and 2 answer as before.

A format 1 request may carry `solves` (task 3.1 of `add-reasoning`): each a
name, an as-of, an optional scope Context, a goal (`pred` and `args`, each
`{"var": n}` or `{"term": …}`) and an optional `stepLimit`, answered after the
commits by `Datalog.Solve.runAll` under `solves.<name>` of the reply.
-/
namespace Metastrudel.Js
open Lean

def formatVersion : Nat := 1
/-- The formats this reference reads and writes. -/
def formatVersions : List Nat := [1, 2, 3]

/-! ## Hex, base64, integers -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

def hexOf (b : Bytes) : String := String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

def idHex (i : Id) : String := hexOf (natBE 16 i.raw)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseIdHex (s : String) : Except String Id := do
  unless s.length == 32 do throw s!"id must be 32 hex digits: {s}"
  let n ← s.toList.foldlM (fun acc c => match hexVal c with
    | some v => pure (acc * 16 + v)
    | none => throw s!"bad hex digit in {s}") 0
  pure ⟨n⟩

def b64chars : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def b64enc (b : Bytes) : String :=
  let rec go : List UInt8 → List Char
    | a :: b :: c :: rest =>
      let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
      b64chars[n / 262144]! :: b64chars[n / 4096 % 64]! :: b64chars[n / 64 % 64]! :: b64chars[n % 64]! :: go rest
    | [a, b] =>
      let n := a.toNat * 65536 + b.toNat * 256
      [b64chars[n / 262144]!, b64chars[n / 4096 % 64]!, b64chars[n / 64 % 64]!, '=']
    | [a] =>
      let n := a.toNat * 65536
      [b64chars[n / 262144]!, b64chars[n / 4096 % 64]!, '=', '=']
    | [] => []
  String.ofList (go b)

def b64val (c : Char) : Option Nat := b64chars.idxOf? c

def b64dec (s : String) : Except String Bytes := do
  let cs := s.toList.filter (· != '=')
  let vals ← cs.mapM fun c => match b64val c with | some v => pure v | none => throw s!"bad base64: {s}"
  let rec go : List Nat → List UInt8
    | a :: b :: c :: d :: rest =>
      let n := a * 262144 + b * 4096 + c * 64 + d
      UInt8.ofNat (n / 65536) :: UInt8.ofNat (n / 256 % 256) :: UInt8.ofNat (n % 256) :: go rest
    | [a, b, c] => let n := a * 262144 + b * 4096 + c * 64; [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256)]
    | [a, b] => let n := a * 262144 + b * 4096; [UInt8.ofNat (n / 65536)]
    | _ => []
  pure (go vals)

def intStr (i : Int) : Json := Json.str (toString i)

def parseInt (j : Json) : Except String Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some i => pure i
  | none => throw s!"not a decimal integer: {s}"

/-! ## Encoding -/

def valueJ : Value → Json
  | .bool b => Json.mkObj [("bool", Json.bool b)]
  | .int i => Json.mkObj [("int", intStr i)]
  | .dec m s => Json.mkObj [("dec", Json.mkObj [("m", intStr m), ("s", (s : Nat))])]
  | .str b => Json.mkObj [("str", Json.str (b64enc b))]
  | .bytes b => Json.mkObj [("bytes", Json.str (b64enc b))]
  | .time t => Json.mkObj [("time", intStr t)]
  | .duration d => Json.mkObj [("duration", intStr d)]
  | .iri b => Json.mkObj [("iri", Json.str (b64enc b))]

def termJ : Term → Json
  | .ref i => Json.mkObj [("ref", Json.str (idHex i))]
  | .val v => Json.mkObj [("val", valueJ v)]

def intervalJ (i : Interval) : Json :=
  Json.mkObj [("start", intStr i.start), ("end", match i.stop with | none => Json.null | some e => intStr e)]

def linkJ : Option (Id × Term) → Json
  | none => Json.null
  | some (s, o) => Json.mkObj [("subject", Json.str (idHex s)), ("object", termJ o)]

def elementJ (e : Element) : Json :=
  Json.mkObj [("id", Json.str (idHex e.id)), ("home", Json.str (idHex e.home)), ("type", Json.str (idHex e.type)),
    ("link", linkJ e.link), ("valid", intervalJ e.valid), ("tx", intervalJ e.tx),
    ("bytes", Json.str (b64enc (encodeBytes e)))]

def newElementJ (n : NewElement) : Json :=
  Json.mkObj [("id", Json.str (idHex n.id)), ("home", Json.str (idHex n.home)), ("type", Json.str (idHex n.type)),
    ("link", linkJ n.link), ("valid", match n.valid with | none => Json.null | some i => intervalJ i)]

def opJ : Op → Json
  | .assert n => Json.mkObj [("assert", newElementJ n)]
  | .retract i => Json.mkObj [("retract", Json.str (idHex i))]

def violationJ (v : Violation) : Json :=
  Json.mkObj [("source", match v.source with | .kernel => Json.str "kernel" | .checker n => Json.mkObj [("checker", Json.str n)]),
    ("rule", Json.str v.rule.name), ("elements", Json.arr (v.elements.map (Json.str ∘ idHex)).toArray),
    ("context", match v.context with | none => Json.null | some c => Json.str (idHex c))]

def idsJ (l : List Id) : Json := Json.arr (l.map (Json.str ∘ idHex)).toArray

def resultJ (r : CommitResult) : Json :=
  Json.mkObj [("tx", intStr r.tx), ("asserted", idsJ r.asserted), ("retracted", idsJ r.retracted), ("noops", idsJ r.noops)]

/-! ## Scans and requests -/

/-- An as-of in a request: an explicit transaction time, or `"last"`, and an optional valid time. -/
structure AsOfSpec where
  tx : Option Int   -- none = the last commit
  valid : Option Int

def asOfSpecJ (a : AsOfSpec) : Json :=
  Json.mkObj ([("tx", match a.tx with | none => Json.str "last" | some t => intStr t)] ++
    match a.valid with | none => [] | some v => [("valid", intStr v)])

def tyFilterJ : TyFilter → Json
  | .exact t => Json.mkObj [("exact", Json.str (idHex t))]
  | .withSubtypes t => Json.mkObj [("withSubtypes", Json.str (idHex t))]

def patternJ (p : ScanPattern) : Json :=
  Json.mkObj <|
    (match p.shape with | none => [] | some .atom => [("shape", Json.str "atom")] | some .link => [("shape", Json.str "link")]) ++
    (match p.home with | none => [] | some h => [("home", Json.str (idHex h))]) ++
    (match p.type with | none => [] | some t => [("type", tyFilterJ t)]) ++
    (match p.subject with | none => [] | some s => [("subject", Json.str (idHex s))]) ++
    (match p.object with | none => [] | some o => [("object", termJ o)]) ++
    (match p.memberOf with | none => [] | some m => [("memberOf", Json.str (idHex m))])

structure ScanSpec where
  name : String
  asOf : AsOfSpec
  pattern : ScanPattern

structure LookupSpec where
  name : String
  asOf : AsOfSpec
  id : Id

/-- A deliberately weak hash for generated tests: the first byte of BLAKE3,
then zeros, so content ids collide often and `id-collision` is reachable. -/
def weak8 (b : Bytes) : Bytes := (blake3 b).take 1 ++ List.replicate 31 0

def hashNamed : String → Option (Bytes → Bytes)
  | "blake3" => some blake3
  | "weak8" => some weak8
  | _ => none

/-- The default step limit of a solve ([[openspec:reasoning#Budgets]]). -/
def defaultStepLimit : Nat := 1000000

/-- A format 2 `typed` query: is `term` of type `type` in Context `context`
(`typedB holdsAll`, with the term's Element, or the Context for a Value, as carrier). -/
structure TypedQ where
  name : String
  context : Id
  term : Term
  type : Id
  /-- Judge External predicates as not holding (`of`'s judgment, ADR 0071), not as holding. -/
  none : Bool := false

/-- A format 2 `matches` query: `match`, `nomatch`, or `invalid` when the pattern does not parse. -/
structure MatchQ where
  name : String
  pattern : String
  input : String

/-! ### Engine entries (add-query-engine D10) -/

open Metastrudel.Eval in
/-- A format 2 `queries` entry: the Answers of `query` as of `asOf`, in the
Context `scope` (All when absent), with arguments `args`. -/
structure QueryQ where
  name : String
  asOf : AsOfSpec
  scope : Option Id := none
  args : Answer := []
  query : Query

open Metastrudel.Eval in
/-- A format 2 `planChecks` entry: `planOk` of `plan` for `query`, and the plan's Answers. -/
structure PlanQ where
  name : String
  asOf : AsOfSpec
  scope : Option Id := none
  query : Query
  plan : Plan

/-- A format 2 `history` entry: the events of `[lo, hi)` matching `pattern`,
after `after`, at most `limit`. -/
structure HistoryQ where
  name : String
  lo : Int
  hi : Int
  pattern : ScanPattern := {}
  limit : Nat := 10000
  after : Option History.Cursor := none

/-- A format 1 `solves` entry (design D2 of `add-reasoning`, task 3.1): the
Call `pred args` solved in the Context `scope` (All when absent) as of `asOf`,
after every commit, within `stepLimit` steps. An argument is a variable or a
Term (`{"var": n}` or `{"term": …}`). The rule set is the `q:` elements the
commits stored. -/
structure SolveQ where
  name : String
  asOf : AsOfSpec
  scope : Option Id := none
  pred : Id
  args : List Query.Term
  stepLimit : Nat := defaultStepLimit

/-- The format 2 entries of one commit. -/
structure CommitQ where
  checker : Option String := none
  typed : List TypedQ := []
  matchQs : List MatchQ := []
  affected : Bool := false
  queries : List QueryQ := []
  planChecks : List PlanQ := []
  history : List HistoryQ := []

def CommitQ.isDefault (q : CommitQ) : Bool :=
  q.checker.isNone && q.typed.isEmpty && q.matchQs.isEmpty && !q.affected && q.queries.isEmpty &&
    q.planChecks.isEmpty && q.history.isEmpty

def checkerNames : List String := ["none", "fast"]

/-- A codec call of a format 1 request: the ABI function and its exact request
bytes (design D8), with the source text of a `parse` call for readers. The
reply is the function's status and response bytes (`CodecVectors.runCodec`). -/
structure CodecCall where
  name : String
  call : String
  request : Bytes
  source : Option String := none

def codecCallNames : List String := ["parse", "print", "encode", "decode", "clauses", "retract", "echo"]

/-- A format 3 maintenance step between commits (design D9 of `add-persistent-stores`). -/
inductive Maint
  | compact (h : Timestamp)
  | reopen
  | retain (p : Retention) (now : Timestamp)
  deriving Repr, BEq

/-- A retention policy's JSON: `keepFor` and `maxSkew` in µs, `keepCommits` a count. -/
def retentionJ (p : Retention) (now : Timestamp) : Json :=
  Json.mkObj ([("now", intStr now)] ++
    (match p.keepFor with | some d => [("keepFor", intStr d)] | none => []) ++
    (match p.keepCommits with | some n => [("keepCommits", toJson n)] | none => []) ++
    (if p.maxSkew == Retention.keepAll.maxSkew then [] else [("maxSkew", intStr p.maxSkew)]))

/-- One entry of a request's sequence: a commit, or a format 3 maintenance step. -/
inductive ReqStep
  | commit (d : Delta) (clock : Timestamp)
  | maint (m : Maint)

structure Request where
  format : Nat := 1
  hash : String := "blake3"
  /-- Format 2: the checker of every commit without its own. -/
  checker : String := "none"
  commits : List (Delta × Timestamp)
  /-- Format 2: per commit, by position (a missing entry is the default). -/
  queries : List CommitQ := []
  scans : List ScanSpec := []
  lookups : List LookupSpec := []
  decodes : List (String × Bytes) := []
  /-- Codec calls, answered after the commits (add-query-codec D11). -/
  codec : List CodecCall := []
  /-- Format 3: the whole sequence, commits and maintenance steps; empty when
  the sequence is `commits` alone. -/
  steps : List ReqStep := []
  /-- Format 1: solves, answered after the commits (add-reasoning task 3.1). -/
  solves : List SolveQ := []

/-- The sequence a request runs: `steps` when given, else its commits. -/
def Request.seq (r : Request) : List ReqStep :=
  if r.steps.isEmpty then r.commits.map fun (d, t) => .commit d t else r.steps

def Request.queryAt (r : Request) (i : Nat) : CommitQ := (r.queries[i]?).getD {}

section EngineJ
open Metastrudel.Eval

def slotJ : Slot → Json
  | .var v => Json.mkObj [("var", toJson v)]
  | .term t => Json.mkObj [("term", termJ t)]
  | .any => Json.str "_"

def shapeJ : Shape → Json
  | .atom => Json.str "atom"
  | .link => Json.str "link"

/-- A Match: `_` slots, no shape, no closure and the scope All are left out. -/
def matchJ (m : Match) : Json :=
  let sl (k : String) (s : Slot) : List (String × Json) := if s == .any then [] else [(k, slotJ s)]
  Json.mkObj <|
    (match m.shape with | none => [] | some sh => [("shape", shapeJ sh)]) ++
    sl "id" m.id ++ sl "home" m.home ++ sl "type" m.type ++ sl "subject" m.subject ++ sl "object" m.object ++
    (if m.withSubtypes then [("withSubtypes", Json.bool true)] else []) ++
    (match m.scope with | .all => [] | .slot s => [("scope", slotJ s)])

def cmpOpJ : CmpOp → Json
  | .eq => Json.str "eq"
  | .ne => Json.str "ne"
  | .lt => Json.str "lt"
  | .le => Json.str "le"

def varsJ (l : List Var) : Json := Json.arr (l.map fun v => toJson v).toArray

mutual
def goalJ : Goal → Json
  | .match_ m => Json.mkObj [("match", matchJ m)]
  | .cmp op a b => Json.mkObj [("cmp", Json.mkObj [("op", cmpOpJ op), ("a", slotJ a), ("b", slotJ b)])]
  | .not ls b => Json.mkObj [("not", Json.mkObj [("locals", varsJ ls), ("body", Json.arr (goalsJ b).toArray)])]
  | .scoped sl b => Json.mkObj [("scoped", Json.mkObj [("scope", slotJ sl), ("body", Json.arr (goalsJ b).toArray)])]
  | .call p as sc => Json.mkObj [("call", Json.mkObj ([("pred", Json.str (idHex p)),
      ("args", Json.arr (as.map slotJ).toArray)] ++
      (match sc with | .all => [] | .slot s => [("scope", slotJ s)])))]
def goalsJ : List Goal → List Json
  | [] => []
  | g :: gs => goalJ g :: goalsJ gs
end

def queryJ (q : Query) : Json :=
  Json.mkObj [("answer", varsJ q.answer), ("body", Json.arr (goalsJ q.body).toArray)]

def slotNameJ : SlotName → Json
  | .home => Json.str "home"
  | .type => Json.str "type"
  | .subject => Json.str "subject"
  | .object => Json.str "object"

def accessJ : Access → Json
  | .lookup => Json.str "lookup"
  | .scan ps => Json.mkObj [("scan", Json.arr (ps.map slotNameJ).toArray)]

mutual
def stepJ : Step → Json
  | .match_ i m acc => Json.mkObj [("match", Json.mkObj [("goal", toJson i), ("match", matchJ m), ("access", accessJ acc)])]
  | .cmp i op a b => Json.mkObj [("cmp", Json.mkObj [("goal", toJson i), ("op", cmpOpJ op), ("a", slotJ a), ("b", slotJ b)])]
  | .not i ls sub => Json.mkObj [("not", Json.mkObj [("goal", toJson i), ("locals", varsJ ls),
      ("steps", Json.arr (stepsJ sub).toArray)])]
  | .call i p as sc => Json.mkObj [("call", Json.mkObj ([("goal", toJson i), ("pred", Json.str (idHex p)),
      ("args", Json.arr (as.map slotJ).toArray)] ++
      (match sc with | .all => [] | .slot s => [("scope", slotJ s)])))]
def stepsJ : List Step → List Json
  | [] => []
  | st :: rest => stepJ st :: stepsJ rest
end

def planJ (p : Plan) : Json :=
  Json.mkObj [("answer", varsJ p.answer), ("steps", Json.arr (stepsJ p.steps).toArray)]

def answerJ (τ : Answer) : Json := Json.arr (τ.map fun (v, t) => Json.arr #[toJson v, termJ t]).toArray

def answersJ (l : List Answer) : Json := Json.arr (l.map answerJ).toArray

def evalErrorJ : EvalError → Json
  | .unsupportedGoal w => Json.mkObj [("unsupported-goal", Json.str w)]
  | .unsafeVariable v => Json.mkObj [("unsafe-variable", toJson v)]
  | .unknownArgument v => Json.mkObj [("unknown-argument", toJson v)]
  | .callNeedsReasoner p => Json.mkObj [("call-needs-reasoner", Json.str (idHex p))]

def scopeIdJ : Option Id → List (String × Json)
  | none => []
  | some m => [("scope", Json.str (idHex m))]

def queryQJ (q : QueryQ) : Json :=
  Json.mkObj ([("name", Json.str q.name), ("asOf", asOfSpecJ q.asOf)] ++ scopeIdJ q.scope ++
    (if q.args.isEmpty then [] else [("args", answerJ q.args)]) ++ [("query", queryJ q.query)])

def planQJ (q : PlanQ) : Json :=
  Json.mkObj ([("name", Json.str q.name), ("asOf", asOfSpecJ q.asOf)] ++ scopeIdJ q.scope ++
    [("query", queryJ q.query), ("plan", planJ q.plan)])

end EngineJ

def eventKindJ : History.EventKind → Json
  | .retract => Json.str "retract"
  | .assert => Json.str "assert"

def cursorJ (c : History.Cursor) : Json :=
  Json.mkObj [("at", intStr c.time), ("kind", eventKindJ c.kind), ("id", Json.str (idHex c.id)),
    ("start", intStr c.start)]

def eventJ (ev : History.Event) : Json :=
  Json.mkObj [("at", intStr ev.time), ("kind", eventKindJ ev.kind), ("element", elementJ ev.e)]

def historyQJ (q : HistoryQ) : Json :=
  Json.mkObj ([("name", Json.str q.name), ("lo", intStr q.lo), ("hi", intStr q.hi), ("pattern", patternJ q.pattern)] ++
    (if q.limit == 10000 then [] else [("limit", toJson q.limit)]) ++
    (match q.after with | none => [] | some c => [("after", cursorJ c)]))

def typedQJ (q : TypedQ) : Json :=
  Json.mkObj [("name", Json.str q.name), ("context", Json.str (idHex q.context)), ("term", termJ q.term),
    ("type", Json.str (idHex q.type))]

def matchQJ (q : MatchQ) : Json :=
  Json.mkObj [("name", Json.str q.name), ("pattern", Json.str q.pattern), ("input", Json.str q.input)]

/-- A solve argument: `{"var": n}` or `{"term": …}`; other Terms are not sent. -/
def solveArgJ : Query.Term → Json
  | .var i => Json.mkObj [("var", toJson i)]
  | .const x => Json.mkObj [("term", termJ (.ref x))]
  | .val v => Json.mkObj [("term", termJ (.val v))]
  | _ => Json.null

def solveQJ (q : SolveQ) : Json :=
  Json.mkObj ([("name", Json.str q.name), ("asOf", asOfSpecJ q.asOf)] ++
    (match q.scope with | some m => [("scope", Json.str (idHex m))] | none => []) ++
    [("goal", Json.mkObj [("pred", Json.str (idHex q.pred)), ("args", Json.arr (q.args.map solveArgJ).toArray)])] ++
    (if q.stepLimit == defaultStepLimit then [] else [("stepLimit", intStr q.stepLimit)]))

/-- The format 2 entries of a commit, only those that are not defaults. -/
def commitQJ (q : CommitQ) : List (String × Json) :=
  (match q.checker with | some c => [("checker", Json.str c)] | none => []) ++
  (if q.typed.isEmpty then [] else [("typed", Json.arr (q.typed.map typedQJ).toArray)]) ++
  (if q.matchQs.isEmpty then [] else [("matches", Json.arr (q.matchQs.map matchQJ).toArray)]) ++
  (if q.affected then [("affected", Json.bool true)] else []) ++
  (if q.queries.isEmpty then [] else [("queries", Json.arr (q.queries.map queryQJ).toArray)]) ++
  (if q.planChecks.isEmpty then [] else [("planChecks", Json.arr (q.planChecks.map planQJ).toArray)]) ++
  (if q.history.isEmpty then [] else [("history", Json.arr (q.history.map historyQJ).toArray)])

def requestJ (r : Request) : Json :=
  Json.mkObj ([("format", toJson r.format), ("hash", Json.str r.hash)] ++
    (if r.format ≥ 2 then [("checker", Json.str r.checker)] else []) ++ [
    ("commits", Json.arr (r.seq.zipIdx.map fun (st, i) =>
      Json.mkObj ((match st with
        | .commit d t => [("tx", intStr t), ("delta", Json.arr (d.map opJ).toArray)]
        | .maint (.compact h) => [("compact", intStr h)]
        | .maint .reopen => [("reopen", Json.bool true)]
        | .maint (.retain p now) => [("retain", retentionJ p now)]) ++
        (if r.format ≥ 2 then commitQJ (r.queryAt i) else []))).toArray),
    ("scans", Json.arr (r.scans.map fun s =>
      Json.mkObj [("name", Json.str s.name), ("asOf", asOfSpecJ s.asOf), ("pattern", patternJ s.pattern)]).toArray),
    ("lookups", Json.arr (r.lookups.map fun l =>
      Json.mkObj [("name", Json.str l.name), ("asOf", asOfSpecJ l.asOf), ("id", Json.str (idHex l.id))]).toArray),
    ("decodes", Json.arr (r.decodes.map fun (n, b) =>
      Json.mkObj [("name", Json.str n), ("bytes", Json.str (b64enc b))]).toArray)] ++
    (if r.codec.isEmpty then [] else [("codec", Json.arr (r.codec.map fun c =>
      Json.mkObj ([("name", Json.str c.name), ("call", Json.str c.call), ("request", Json.str (b64enc c.request))] ++
        (match c.source with | some t => [("source", Json.str t)] | none => []))).toArray)]) ++
    (if r.solves.isEmpty then [] else [("solves", Json.arr (r.solves.map solveQJ).toArray)]))

/-! ## Running a request -/

def sortVersions (l : List Element) : List Element :=
  l.mergeSort fun a b => a.id.raw < b.id.raw || (a.id.raw == b.id.raw && decide (a.tx.start ≤ b.tx.start))

def resolveAsOf (g : Graph) (a : AsOfSpec) : Option AsOf :=
  let last := g.lastTx
  let t := a.tx.getD last
  if t > last then none
  else some (match a.valid with | none => .tx t | some v => .bitemporal v t)

def futureView : Json := Json.str "future-view"
def compactedView : Json := Json.str "compacted-view"

/-- An as-of against a store: `future-view` after the last commit,
`compacted-view` below the horizon (`Db.view`), else the as-of. -/
def resolveIn (db : Db) (a : AsOfSpec) : Except Json AsOf :=
  match resolveAsOf db.graph a with
  | none => .error futureView
  | some at_ => if at_.txTime < db.horizon then .error compactedView else .ok at_

/-- The Checker a format 2 commit names, given the checker of the last commit. -/
def checkerFn : String → Option String → Cand → List Violation
  | "fast", last => Typing.fastCheckAfter last
  | _, _ => fun _ => []

/-- The answer to a `typed` query on the live set `S`. -/
def typedAnswer (S : List Element) (q : TypedQ) : Bool :=
  let k := match q.term with | .ref x => x | .val _ => q.context
  Typing.typedB (if q.none then Typing.holdsNone else Typing.holdsAll) S q.context k q.term q.type

/-- The answer to a `matches` query. -/
def matchAnswer (q : MatchQ) : String :=
  match Pattern.parse q.pattern with
  | none => "invalid"
  | some re => if Pattern.matchB re q.input.toList then "match" else "nomatch"

/-! ### Answering the engine entries -/

def scopeOf : Option Id → Scope
  | none => .all
  | some m => .ctx m

open Metastrudel.Eval in
/-- The reply to a `queries` entry. -/
def queryReply (db : Db) (q : QueryQ) : Json :=
  let g := db.graph
  match resolveIn db q.asOf with
  | .error e => e
  | .ok a => match answer g a (scopeOf q.scope) q.args q.query with
    | .ok l => Json.mkObj [("answers", answersJ l)]
    | .error e => Json.mkObj [("error", evalErrorJ e)]

open Metastrudel.Eval in
/-- The reply to a `planChecks` entry: the check, and the plan's Answers. -/
def planReply (db : Db) (q : PlanQ) : Json :=
  let g := db.graph
  match resolveIn db q.asOf with
  | .error e => e
  | .ok a => Json.mkObj [("planOk", Json.bool (planOk q.query.annotate q.plan)),
      ("answers", answersJ (normalizeAnswers (run g a (scopeOf q.scope) q.plan)))]

/-- The history pattern of a scan pattern, or the reason it is refused. -/
def historyPatternOf (p : ScanPattern) : Except String History.HistoryPattern := do
  if p.memberOf.isSome then throw "unsupported-pattern"
  let type ← match p.type with
    | none => pure none
    | some (.exact t) => pure (some t)
    | some (.withSubtypes _) => throw "unsupported-pattern"
  pure { shape := p.shape, home := p.home, type, subject := p.subject, object := p.object }

/-- The reply to a `history` entry: `future-view` when the range ends more than
1µs after the last commit, `unsupported-pattern`, `compacted-view` when the
range starts below the horizon, or the events after the cursor (at most
`limit`) and the cursor of the last one. -/
def historyReply (db : Db) (q : HistoryQ) : Json :=
  let g := db.graph
  if q.hi > g.lastTx + 1 then futureView else
  match historyPatternOf q.pattern with
  | .error e => Json.str e
  | .ok p =>
    if q.lo < db.horizon then compactedView else
    let all := History.history g q.lo q.hi p
    let after := match q.after with
      | none => all
      | some c => all.filter fun ev => decide (c.key < ev.key)
    let page := after.take q.limit
    Json.mkObj [("events", Json.arr (page.map eventJ).toArray),
      ("cursor", match page.getLast? with | none => Json.null | some ev => cursorJ (History.cursorOf ev))]

/-- The reply to a compaction step. -/
def compactReplyJ : Except CompactError (Db × Nat) → Json
  | .ok (db, n) => Json.mkObj [("ok", Json.mkObj [("horizon", intStr db.horizon), ("removed", toJson n)])]
  | .error (.futureHorizon h l) =>
    Json.mkObj [("err", Json.mkObj [("future-horizon", Json.mkObj [("horizon", intStr h), ("last", intStr l)])])]

/-- The reply to a retain step. -/
def retainReplyJ : Except CompactError (Db × Nat × RetainOutcome) → Json
  | .ok (db, n, o) => Json.mkObj [("ok", Json.mkObj [("horizon", intStr db.horizon), ("removed", toJson n),
      ("outcome", Json.str (match o with | .compacted => "compacted" | .clockAhead => "clock-ahead"))])]
  | .error e => compactReplyJ (.error e)

-- @tg: implements:: [[openspec:typing#Typing reference and differential testing]]
-- @tg: implements:: [[openspec:persistence#Retention target]]
-- @tg: implements:: [[openspec:store#Compaction horizon]]
-- @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
def runRequest (r : Request) : Json := Id.run do
  let H := (hashNamed r.hash).getD blake3
  let v2 := r.format ≥ 2
  let mut db : Db := Db.empty base
  let mut last : Option String := none
  let mut outs : Array Json := #[]
  for (st, i) in r.seq.zipIdx do
    let q := r.queryAt i
    let chk := q.checker.getD r.checker
    let g0 := db.graph
    let affected : Json := match st with
      | .commit d clock => if !q.affected then Json.null else
        let cand := mkCand H g0 d (txTime g0 clock)
        if (Rules.all cand).isEmpty then idsJ (Typing.affected cand) else Json.null
      | .maint _ => Json.null
    let head : (String × Json) ← match st with
      | .commit d clock => do
        let outcome := if v2 then Typing.commitChecked (checkerFn chk last) H g0 d clock else commit H g0 d clock
        match outcome with
        | .ok (g', cr) => do
          db := { db with graph := g' }
          if !(cr.asserted.isEmpty && cr.retracted.isEmpty) then last := some chk
          let rj := resultJ cr
          pure ("result", Json.mkObj [("ok", if v2 then rj.setObjVal! "checker" (Json.str chk) else rj)])
        | .error vs => pure ("result", Json.mkObj [("err", Json.arr (vs.map violationJ).toArray)])
      | .maint (.compact h) => do
        let out := db.compact h
        if let .ok (db', _) := out then db := db'
        pure ("compact", compactReplyJ out)
      | .maint .reopen => pure ("reopen", Json.bool true)
      | .maint (.retain p now) => do
        let out := db.retain p now
        if let .ok (db', _, _) := out then db := db'
        pure ("retain", retainReplyJ out)
    let g := db.graph
    let scans := r.scans.map fun s => (s.name, match resolveIn db s.asOf with
      | .error e => e
      | .ok a => Json.arr ((sortVersions (scan g a s.pattern)).map elementJ).toArray)
    let lookups := r.lookups.map fun l => (l.name, match resolveIn db l.asOf with
      | .error e => e
      | .ok a => match lookup g a l.id with | some e => elementJ e | none => Json.null)
    let S := Graph.liveSet g
    let extra : List (String × Json) := if !v2 then [] else
      (if q.typed.isEmpty then [] else
        [("typed", Json.mkObj (q.typed.map fun t => (t.name, Json.bool (typedAnswer S t))))]) ++
      (if q.matchQs.isEmpty then [] else
        [("matches", Json.mkObj (q.matchQs.map fun m => (m.name, Json.str (matchAnswer m))))]) ++
      (if q.affected then [("affected", affected)] else []) ++
      (if q.queries.isEmpty then [] else
        [("queries", Json.mkObj (q.queries.map fun e => (e.name, queryReply db e)))]) ++
      (if q.planChecks.isEmpty then [] else
        [("planChecks", Json.mkObj (q.planChecks.map fun e => (e.name, planReply db e)))]) ++
      (if q.history.isEmpty then [] else
        [("history", Json.mkObj (q.history.map fun e => (e.name, historyReply db e)))])
    outs := outs.push (Json.mkObj ([head, ("scans", Json.mkObj scans), ("lookups", Json.mkObj lookups)] ++ extra))
  let decodes := r.decodes.map fun (n, b) => (n, match decodeBytes b with | some e => elementJ e | none => Json.null)
  return Json.mkObj [("format", (r.format : Nat)), ("commits", Json.arr outs), ("decodes", Json.mkObj decodes)]

/-! ## Decoding requests -/

def getOpt (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def parseIdJ (j : Json) : Except String Id := do parseIdHex (← j.getStr?)

def parseValue (j : Json) : Except String Value := do
  if let some v := getOpt j "bool" then return .bool (← v.getBool?)
  if let some v := getOpt j "int" then return .int (← parseInt v)
  if let some v := getOpt j "dec" then return .dec (← parseInt (← v.getObjVal? "m")) (← (← v.getObjVal? "s").getNat?)
  if let some v := getOpt j "str" then return .str (← b64dec (← v.getStr?))
  if let some v := getOpt j "bytes" then return .bytes (← b64dec (← v.getStr?))
  if let some v := getOpt j "time" then return .time (← parseInt v)
  if let some v := getOpt j "duration" then return .duration (← parseInt v)
  if let some v := getOpt j "iri" then return .iri (← b64dec (← v.getStr?))
  throw s!"bad value: {j.compress}"

def parseTerm (j : Json) : Except String Term := do
  if let some v := getOpt j "ref" then return .ref (← parseIdJ v)
  if let some v := getOpt j "val" then return .val (← parseValue v)
  throw s!"bad term: {j.compress}"

def parseInterval (j : Json) : Except String Interval := do
  let s ← parseInt (← j.getObjVal? "start")
  let e ← match getOpt j "end" with | none => pure none | some v => some <$> parseInt v
  pure ⟨s, e⟩

def parseLink (j : Json) : Except String (Option (Id × Term)) :=
  match getOpt j "link" with
  | none => pure none
  | some l => do pure (some (← parseIdJ (← l.getObjVal? "subject"), ← parseTerm (← l.getObjVal? "object")))

def parseNew (j : Json) : Except String NewElement := do
  pure ⟨← parseIdJ (← j.getObjVal? "id"), ← parseIdJ (← j.getObjVal? "home"), ← parseIdJ (← j.getObjVal? "type"),
    ← parseLink j, ← match getOpt j "valid" with | none => pure none | some v => some <$> parseInterval v⟩

def parseOp (j : Json) : Except String Op := do
  if let some v := getOpt j "assert" then return .assert (← parseNew v)
  if let some v := getOpt j "retract" then return .retract (← parseIdJ v)
  throw s!"bad op: {j.compress}"

def parseAsOf (j : Json) : Except String AsOfSpec := do
  let tx ← match ← j.getObjVal? "tx" with
    | Json.str "last" => pure none
    | v => some <$> parseInt v
  let valid ← match getOpt j "valid" with | none => pure none | some v => some <$> parseInt v
  pure ⟨tx, valid⟩

def parsePattern (j : Json) : Except String ScanPattern := do
  let shape ← match getOpt j "shape" with
    | none => pure none
    | some (Json.str "atom") => pure (some Shape.atom)
    | some (Json.str "link") => pure (some Shape.link)
    | some v => throw s!"bad shape {v.compress}"
  let ty ← match getOpt j "type" with
    | none => pure none
    | some t => match getOpt t "exact", getOpt t "withSubtypes" with
      | some x, _ => some <$> (TyFilter.exact <$> parseIdJ x)
      | _, some x => some <$> (TyFilter.withSubtypes <$> parseIdJ x)
      | _, _ => throw "bad type filter"
  let opt (k : String) : Except String (Option Id) := match getOpt j k with
    | none => pure none
    | some v => some <$> parseIdJ v
  pure { shape, home := ← opt "home", type := ty, subject := ← opt "subject",
         object := ← match getOpt j "object" with | none => pure none | some v => some <$> parseTerm v,
         memberOf := ← opt "memberOf" }

def arrOr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (Json.arr a) => a
  | _ => #[]

def parseTypedQ (j : Json) : Except String TypedQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, context := ← parseIdJ (← j.getObjVal? "context"),
         term := ← parseTerm (← j.getObjVal? "term"), type := ← parseIdJ (← j.getObjVal? "type"),
         none := (j.getObjValAs? String "ext").toOption == some "none" }

def parseMatchQ (j : Json) : Except String MatchQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, pattern := ← (← j.getObjVal? "pattern").getStr?,
         input := ← (← j.getObjVal? "input").getStr? }

def parseCheckerName (j : Json) : Except String String := do
  let n ← j.getStr?
  unless checkerNames.contains n do throw s!"unknown checker {n}"
  pure n

/-! ### Decoding the engine entries -/

section EngineP
open Metastrudel.Eval

def parseVar (j : Json) : Except String Var := j.getNat?

def parseSlot (j : Json) : Except String Slot := do
  if j == Json.str "_" then return .any
  if let some v := getOpt j "var" then return .var (← parseVar v)
  if let some t := getOpt j "term" then return .term (← parseTerm t)
  throw s!"bad slot: {j.compress}"

def parseShape (j : Json) : Except String Shape := do
  match ← j.getStr? with
  | "atom" => pure .atom
  | "link" => pure .link
  | s => throw s!"bad shape {s}"

def parseMatch (j : Json) : Except String Match := do
  let sl (k : String) : Except String Slot := match getOpt j k with
    | none => pure .any
    | some v => parseSlot v
  pure { shape := ← match getOpt j "shape" with | none => pure none | some v => some <$> parseShape v,
         id := ← sl "id", home := ← sl "home", type := ← sl "type", subject := ← sl "subject",
         object := ← sl "object",
         withSubtypes := ← match getOpt j "withSubtypes" with | none => pure false | some b => b.getBool?,
         scope := ← match getOpt j "scope" with | none => pure .all | some v => ScopeRef.slot <$> parseSlot v }

def parseCmpOp (j : Json) : Except String CmpOp := do
  match ← j.getStr? with
  | "eq" => pure .eq
  | "ne" => pure .ne
  | "lt" => pure .lt
  | "le" => pure .le
  | o => throw s!"bad comparison {o}"

def parseVars (j : Json) : Except String (List Var) := do (← j.getArr?).toList.mapM parseVar

/-- Goals nest at most this deep in a request. -/
def maxDepth : Nat := 64

def parseGoal : Nat → Json → Except String Goal
  | 0, _ => throw "goals nest too deep"
  | n + 1, j => do
    if let some m := getOpt j "match" then return .match_ (← parseMatch m)
    if let some c := getOpt j "cmp" then
      return .cmp (← parseCmpOp (← c.getObjVal? "op")) (← parseSlot (← c.getObjVal? "a")) (← parseSlot (← c.getObjVal? "b"))
    if let some c := getOpt j "not" then
      return .not (← parseVars (← c.getObjVal? "locals")) (← (arrOr c "body").toList.mapM (parseGoal n))
    if let some c := getOpt j "scoped" then
      return .scoped (← parseSlot (← c.getObjVal? "scope")) (← (arrOr c "body").toList.mapM (parseGoal n))
    if let some c := getOpt j "call" then
      return .call (← parseIdJ (← c.getObjVal? "pred")) (← (arrOr c "args").toList.mapM parseSlot)
        (← match getOpt c "scope" with | none => pure .all | some v => ScopeRef.slot <$> parseSlot v)
    throw s!"bad goal: {j.compress}"

def parseQuery (j : Json) : Except String Query := do
  pure ⟨← parseVars (← j.getObjVal? "answer"), ← (arrOr j "body").toList.mapM (parseGoal maxDepth)⟩

def parseSlotName (j : Json) : Except String SlotName := do
  match ← j.getStr? with
  | "home" => pure .home
  | "type" => pure .type
  | "subject" => pure .subject
  | "object" => pure .object
  | s => throw s!"bad slot name {s}"

def parseAccess (j : Json) : Except String Access := do
  if j == Json.str "lookup" then return .lookup
  if let some ps := getOpt j "scan" then return .scan (← (← ps.getArr?).toList.mapM parseSlotName)
  throw s!"bad access: {j.compress}"

def parseStep : Nat → Json → Except String Step
  | 0, _ => throw "steps nest too deep"
  | n + 1, j => do
    if let some c := getOpt j "match" then
      return .match_ (← (← c.getObjVal? "goal").getNat?) (← parseMatch (← c.getObjVal? "match"))
        (← parseAccess (← c.getObjVal? "access"))
    if let some c := getOpt j "cmp" then
      return .cmp (← (← c.getObjVal? "goal").getNat?) (← parseCmpOp (← c.getObjVal? "op"))
        (← parseSlot (← c.getObjVal? "a")) (← parseSlot (← c.getObjVal? "b"))
    if let some c := getOpt j "not" then
      return .not (← (← c.getObjVal? "goal").getNat?) (← parseVars (← c.getObjVal? "locals"))
        (← (arrOr c "steps").toList.mapM (parseStep n))
    throw s!"bad step: {j.compress}"

def parsePlan (j : Json) : Except String Plan := do
  pure ⟨← parseVars (← j.getObjVal? "answer"), ← (arrOr j "steps").toList.mapM (parseStep maxDepth)⟩

def parseAnswer (j : Json) : Except String Answer := do
  (← j.getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [v, t] => pure (← parseVar v, ← parseTerm t)
    | _ => throw s!"bad binding: {p.compress}"

def parseScopeId (j : Json) : Except String (Option Id) :=
  match getOpt j "scope" with
  | none => pure none
  | some v => some <$> parseIdJ v

def parseQueryQ (j : Json) : Except String QueryQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, asOf := ← parseAsOf (← j.getObjVal? "asOf"),
         scope := ← parseScopeId j,
         args := ← match getOpt j "args" with | none => pure [] | some a => parseAnswer a,
         query := ← parseQuery (← j.getObjVal? "query") }

def parsePlanQ (j : Json) : Except String PlanQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, asOf := ← parseAsOf (← j.getObjVal? "asOf"),
         scope := ← parseScopeId j, query := ← parseQuery (← j.getObjVal? "query"),
         plan := ← parsePlan (← j.getObjVal? "plan") }

end EngineP

def parseEventKind (j : Json) : Except String History.EventKind := do
  match ← j.getStr? with
  | "retract" => pure .retract
  | "assert" => pure .assert
  | k => throw s!"bad event kind {k}"

def parseCursor (j : Json) : Except String History.Cursor := do
  pure ⟨← parseInt (← j.getObjVal? "at"), ← parseEventKind (← j.getObjVal? "kind"), ← parseIdJ (← j.getObjVal? "id"),
    ← parseInt (← j.getObjVal? "start")⟩

def parseHistoryQ (j : Json) : Except String HistoryQ := do
  pure { name := ← (← j.getObjVal? "name").getStr?, lo := ← parseInt (← j.getObjVal? "lo"),
         hi := ← parseInt (← j.getObjVal? "hi"),
         pattern := ← match getOpt j "pattern" with | none => pure {} | some v => parsePattern v,
         limit := ← match getOpt j "limit" with | none => pure 10000 | some v => v.getNat?,
         after := ← match getOpt j "after" with | none => pure none | some v => some <$> parseCursor v }

/-- The format 2 entries of one commit object. -/
def parseCommitQ (c : Json) : Except String CommitQ := do
  let checker ← match getOpt c "checker" with
    | none => pure none
    | some n => some <$> parseCheckerName n
  let typed ← (arrOr c "typed").toList.mapM parseTypedQ
  let matchQs ← (arrOr c "matches").toList.mapM parseMatchQ
  let affected ← match getOpt c "affected" with
    | none => pure false
    | some b => b.getBool?
  let queries ← (arrOr c "queries").toList.mapM parseQueryQ
  let planChecks ← (arrOr c "planChecks").toList.mapM parsePlanQ
  let history ← (arrOr c "history").toList.mapM parseHistoryQ
  pure { checker, typed, matchQs, affected, queries, planChecks, history }

/-- One entry of `commits`: a commit, or (format 3) a `compact` or `reopen` step. -/
def parseStep3 (c : Json) : Except String ReqStep := do
  if let some h := getOpt c "compact" then return .maint (.compact (← parseInt h))
  if let some r := getOpt c "retain" then
    let now ← parseInt (← r.getObjVal? "now")
    let keepFor ← match getOpt r "keepFor" with | none => pure none | some v => some <$> parseInt v
    let keepCommits ← match getOpt r "keepCommits" with | none => pure none | some v => some <$> v.getNat?
    let maxSkew ← match getOpt r "maxSkew" with | none => pure Retention.keepAll.maxSkew | some v => parseInt v
    return .maint (.retain ⟨keepFor, keepCommits, maxSkew⟩ now)
  if let some b := getOpt c "reopen" then
    unless (← b.getBool?) do throw "reopen must be true"
    return .maint .reopen
  let d ← (arrOr c "delta").toList.mapM parseOp
  pure (.commit d (← parseInt (← c.getObjVal? "tx")))

/-- A solve argument: a variable or a Term (an id or a Value). -/
def parseSolveArg (j : Json) : Except String Query.Term := do
  if let some v := getOpt j "var" then return .var (← v.getNat?)
  if let some t := getOpt j "term" then
    return match ← parseTerm t with
      | .ref x => .const x
      | .val v => .val v
  throw s!"bad solve argument: {j.compress}"

def parseSolveQ (j : Json) : Except String SolveQ := do
  let goal ← j.getObjVal? "goal"
  pure { name := ← (← j.getObjVal? "name").getStr?, asOf := ← parseAsOf (← j.getObjVal? "asOf"),
         scope := ← parseScopeId j, pred := ← parseIdJ (← goal.getObjVal? "pred"),
         args := ← (arrOr goal "args").toList.mapM parseSolveArg,
         stepLimit := ← match getOpt j "stepLimit" with
           | none => pure defaultStepLimit
           | some v => do
             let i ← parseInt v
             if i < 0 then throw "stepLimit must not be negative"
             pure i.toNat }

def parseRequest (j : Json) : Except String Request := do
  let fmt ← (← j.getObjVal? "format").getNat?
  unless formatVersions.contains fmt do throw s!"unknown format {fmt}"
  let hash ← match getOpt j "hash" with
    | none => pure "blake3"
    | some h => do
      let n ← h.getStr?
      if (hashNamed n).isNone then throw s!"unknown hash {n}"
      pure n
  let checker ← match getOpt j "checker" with
    | none => pure "none"
    | some n => parseCheckerName n
  let cs := (arrOr j "commits").toList
  let seq ← cs.mapM parseStep3
  let commits := seq.filterMap fun | .commit d t => some (d, t) | .maint _ => none
  let hasMaint := seq.any fun | .maint _ => true | .commit .. => false
  if fmt < 3 && hasMaint then throw s!"compact, reopen and retain steps are format 3"
  let queries ← cs.mapM parseCommitQ
  if fmt == 1 && ((getOpt j "checker").isSome || queries.any (!·.isDefault)) then
    throw "format 1 request with format 2 entries"
  let scans ← (arrOr j "scans").toList.mapM fun s => do
    pure { name := ← (← s.getObjVal? "name").getStr?, asOf := ← parseAsOf (← s.getObjVal? "asOf"),
           pattern := ← parsePattern (← s.getObjVal? "pattern") : ScanSpec }
  let lookups ← (arrOr j "lookups").toList.mapM fun l => do
    pure { name := ← (← l.getObjVal? "name").getStr?, asOf := ← parseAsOf (← l.getObjVal? "asOf"),
           id := ← parseIdJ (← l.getObjVal? "id") : LookupSpec }
  let decodes ← (arrOr j "decodes").toList.mapM fun d => do
    pure (← (← d.getObjVal? "name").getStr?, ← b64dec (← (← d.getObjVal? "bytes").getStr?))
  let codec ← (arrOr j "codec").toList.mapM fun c => do
    let call ← (← c.getObjVal? "call").getStr?
    unless codecCallNames.contains call do throw s!"unknown codec call {call}"
    pure { name := ← (← c.getObjVal? "name").getStr?, call,
           request := ← b64dec (← (← c.getObjVal? "request").getStr?),
           source := (getOpt c "source").bind (·.getStr?.toOption) : CodecCall }
  if fmt != 1 && !codec.isEmpty then throw "codec calls are format 1"
  let solves ← (arrOr j "solves").toList.mapM parseSolveQ
  if fmt != 1 && !solves.isEmpty then throw "solves are format 1"
  pure { format := fmt, hash, checker, commits, queries := if fmt == 1 then [] else queries, scans, lookups, decodes,
         codec, steps := if hasMaint then seq else [], solves }

/-- Round trip check of the codec helpers. -/
example : True := trivial
#guard b64enc [] == "" && b64enc [0x66] == "Zg==" && b64enc [0x66, 0x6f] == "Zm8=" && b64enc [0x66, 0x6f, 0x6f] == "Zm9v"
#guard (b64dec "Zm9vYmFy").toOption == some "foobar".toUTF8.toList
#guard (parseIdHex (idHex ⟨70001⟩)).toOption == some ⟨70001⟩

end Metastrudel.Js
