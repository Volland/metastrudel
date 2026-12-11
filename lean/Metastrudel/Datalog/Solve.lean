import Metastrudel.Datalog.Route
import Metastrudel.CodecVectors
import Metastrudel.Elpi.Solve

/-!
# The `solve` request of `metastrudel-ref`

Task 3.1 of `add-reasoning`: a format 1 request may carry `solves`, answered
after its commits (from the prelude, like every request). The rule set is
whatever `q:` elements the commits stored: `ruleBase` reads it from the
solve's resolved view through the codec's `clausesOf`, as it reads the facts.

The reply of one solve, under `solves.<name>` of the reply:

* `{"error": {"engine": {"code", "at"}}}` when a stored clause of a collected
  predicate (or one whose head does not read) does not decode ([[openspec:reasoning#Undecodable clauses fail the solve]]);
  `"future-view"` for an as-of after the last commit.
* otherwise `ruleBase` (the ids of the collected `q:Clause`s, sorted),
  `routes` (each SCC, in dependency order, with `datalog` or `lean-elpi`),
  `strata` (the strata of the `datalog` SCCs, each a list of SCCs) and
  `notes`, then either `error` (`unknown-predicate`, `arity` or
  `external-under-negation`) or `outcome`, `steps` and, when evaluated,
  `demanded` and `answers`.

The outcome is `complete` or `exhausted` when every SCC routes to `datalog`:
`naive` over the demanded pairs, and `answers` of the goal. Steps are the
derived tuples of that evaluation (a Datalog step count is not replayable
across engines, [[openspec:reasoning#Budget steps]]), and a solve whose
evaluation derives more than its step limit is `exhausted` with no answers.
When an SCC routes to `lean-elpi` the reference does not run it (task 3.4
adds lean-elpi solves): the outcome is `not-run`, a reference-only value
outside the run outcomes, with no `answers`, steps 0, and the SCCs it did not
run under `notRun`.
-/
namespace Metastrudel.Datalog.Solve

open Lean Metastrudel Metastrudel.Js Metastrudel.Datalog

def scopeJ : Scope → Json
  | .all => Json.str "all"
  | .ctx m => Json.str (idHex m)

def idListJ (l : List Id) : Json := Json.arr (l.map (Json.str ∘ idHex)).toArray

def noteJ : Note → Json
  | .fragment h p r => Json.mkObj ([("note", Json.str r.name), ("home", Json.str (idHex h)), ("pred", Json.str (idHex p))])
  | .flounderingRisk h p vs => Json.mkObj [("note", Json.str "floundering-risk"), ("home", Json.str (idHex h)),
      ("pred", Json.str (idHex p)), ("vars", toJson vs)]
  | .notStratified c => Json.mkObj [("note", Json.str "not-stratified"), ("cycle", idListJ c)]
  | .foreignClause h p c => Json.mkObj [("note", Json.str "foreign-clause"), ("home", Json.str (idHex h)),
      ("pred", Json.str (idHex p)), ("clause", Json.str (idHex c))]
  | .typingClauseIgnored h c => Json.mkObj [("note", Json.str "typing-clause-ignored"), ("home", Json.str (idHex h)),
      ("clause", Json.str (idHex c))]

/-- A fragment note on `unsafe-head` also names the unbound head variables. -/
def noteWithVars (rb : RuleBase) (n : Note) : Json :=
  match n with
  | .fragment h p .unsafeHead =>
    let vs := (rb.clauses.filter fun rc => rc.home == h && rc.clause.pred == p).flatMap fun rc =>
      match lower rc.home rc.clause with
      | .ok d => unsafeHeadVars d
      | .error _ => []
    (noteJ n).setObjVal! "vars" (toJson vs.eraseDups)
  | n => noteJ n

def routesJ (rs : List (List Id × Route)) : Json :=
  Json.arr (rs.map fun (c, r) => Json.mkObj [("scc", idListJ c), ("route", Json.str r.name)]).toArray

def strataJ (S : List (List (List Id))) : Json :=
  Json.arr (S.map fun st => Json.arr (st.map idListJ).toArray).toArray

def tuplesJ (l : List (List Term)) : Json :=
  Json.arr (l.map fun ts => Json.arr (ts.map termJ).toArray).toArray

/-- The goal of a solve: one Call, as a clause whose head holds the Call's arguments. -/
def goalClause (pred : Id) (args : List Query.Term) : Query.Clause := .mk 0 args [.call pred args]

/-- The predicates of the `datalog` SCCs of a routing. -/
def datalogPreds (rs : List (List Id × Route)) : List Id :=
  (rs.filter (·.2 == .datalog)).flatMap (·.1)

/-- A reasoning error, before evaluation ([[openspec:reasoning#Reasoning errors]]):
the goal's predicate has no clause in the rule base (`of` excepted), a clause
of it has another arity, or a `not` reaches an External refinement. -/
def solveError (rb : RuleBase) (V : List Element) (pred : Id) (arity : Nat) : Option Json :=
  let own := rb.clauses.filter (·.clause.pred == pred)
  if pred != Eval.Builtin.of && own.isEmpty then
    some (Json.mkObj [("unknown-predicate", Json.str (idHex pred))])
  else if pred != Eval.Builtin.of && own.any (·.clause.args.length != arity) then
    some (Json.mkObj [("arity", Json.mkObj [("pred", Json.str (idHex pred)), ("args", toJson arity)])])
  else if pred == Eval.Builtin.of && arity != 3 then
    some (Json.mkObj [("arity", Json.mkObj [("pred", Json.str (idHex pred)), ("args", toJson arity)])])
  else match extUnderNegHit rb V with
    | some (p, t) => some (Json.mkObj [("external-under-negation",
        Json.mkObj [("pred", Json.str (idHex p)), ("type", Json.str (idHex t))])])
    | none => none

/-- The reply to one solve in the view `a` of `g`. -/
-- @tg: implements:: [[openspec:reasoning#Naive evaluator in the reference]]
-- @tg: implements:: [[openspec:reasoning#Rules and facts are read from one view]]
-- @tg: implements:: [[openspec:reasoning#Reasoning errors]] {confidence: partial}
def solveAt (g : Graph) (a : AsOf) (q : SolveQ) : Json :=
  let goal := goalClause q.pred q.args
  let s : Scope := match q.scope with | some m => .ctx m | none => .all
  match ruleBase g a goal with
  | .error e => Json.mkObj [("error", Json.mkObj [("engine",
      Json.mkObj [("code", Json.str e.code.name), ("at", CodecVectors.errorAtJ e.at_)])])]
  | .ok rb =>
    let rs := route rb
    let dl := datalogPreds rs
    let strata := match stratify (clausesOn dl rb.program) with
      | .ok S => strataJ S
      | .error _ => Json.null
    let head : List (String × Json) :=
      [("ruleBase", idListJ ((rb.clauses.map fun rc => Query.clauseId blake3 rc.home rc.clause).mergeSort
          fun x y => x.raw ≤ y.raw)),
       ("routes", routesJ rs), ("strata", strata),
       ("notes", Json.arr ((notes rb).map (noteWithVars rb)).toArray)]
    match solveError rb (view g a) q.pred q.args.length with
    | some e => Json.mkObj (head ++ [("error", e)])
    | none =>
      if rs.any (·.2 == .leanElpi) then
        Json.mkObj (head ++ [("outcome", Json.str "not-run"), ("steps", toJson (0 : Nat)),
          ("notRun", Json.arr ((rs.filter (·.2 == .leanElpi)).map (idListJ ·.1)).toArray)])
      else match lower 0 goal with
        | .error r => Json.mkObj (head ++ [("outcome", Json.str "not-run"), ("steps", toJson (0 : Nat)),
            ("goal", Json.str r.name)])
        | .ok d =>
          let P := rb.program
          let D := demanded P g a s d
          let M := naive P g a D
          let dJ := Json.arr (D.map fun (s', p) => Json.mkObj [("scope", scopeJ s'), ("pred", Json.str (idHex p))]).toArray
          if M.length > q.stepLimit then
            Json.mkObj (head ++ [("outcome", Json.str "exhausted"), ("steps", toJson q.stepLimit),
              ("demanded", dJ), ("answers", Json.arr #[])])
          else
            Json.mkObj (head ++ [("outcome", Json.str "complete"), ("steps", toJson M.length),
              ("demanded", dJ), ("answers", tuplesJ (answers P g a s d))])

/-- The graph after the commits of a format 1 request (a rejected commit
changes nothing), as `runRequest` replays them. -/
def finalGraph (r : Request) : Graph :=
  let H := (hashNamed r.hash).getD blake3
  r.commits.foldl (fun g (d, clock) => match commit H g d clock with
    | .ok (g', _) => g'
    | .error _ => g) base

/-- The reply to one solve after the request's commits. -/
def solveReply (g : Graph) (q : SolveQ) : Json :=
  match resolveAsOf g q.asOf with
  | none => futureView
  | some a => solveAt g a q

/-- `runFull`, with the replies of the solves when there are any. -/
def runAll (r : Request) : Json :=
  let j := CodecVectors.runFull r
  if r.solves.isEmpty then j
  else
    let g := finalGraph r
    j.setObjVal! "solves" (Json.mkObj (r.solves.map fun q => (q.name, solveReply g q)))

/-! ## lean-elpi solves in the reference

A rule base with an SCC routed to lean-elpi is run on lean-elpi, with the Lean host functions:
`metastrudel.scan`, `get` and `member` read the graph, `metastrudel.call` and `of` are
answered by `naive` and `ofB` (`Elpi.refBackend`), so the reference can judge a rule base that
calls `datalog` predicates or types atoms with no Rust in the loop. -/

/-- A solve's argument as a goal argument: bound (`some`) or an output (`none`). -/
def goalArgOf : Query.Term → Option Term
  | .const x => some (.ref x)
  | .val v => some (.val v)
  | _ => none

/-- The slices a reference solve runs in. -/
def refSlice : Nat := 10000

-- @tg: implements:: [[openspec:reasoning#Reference host functions]]
/-- The reply to one solve, with the SCCs that route to lean-elpi run there (`solveAt` answers
`not-run` for them). The outcome is `complete` when the search ends, `exhausted` at the step
limit, and a goal with an unbound answer is an error. -/
def solveAtIO (g : Graph) (a : AsOf) (q : SolveQ) : IO Json := do
  let j := solveAt g a q
  -- a step limit of 0 asks for the analysis only (routes, strata, notes): nothing is evaluated
  if q.stepLimit == 0 then return j
  let notRun := j.getObjValD "outcome" == Json.str "not-run" && (j.getObjVal? "notRun").isOk
  unless notRun do return j
  let goal := goalClause q.pred q.args
  let s : Scope := match q.scope with | some m => .ctx m | none => .all
  match ruleBase g a goal with
  | .error _ => return j
  | .ok rb =>
    let fn := Elpi.hostFn (Elpi.refBackend rb.program g a)
    let args := q.args.map goalArgOf
    let h ← match ← Elpi.Solve.start fn rb s q.pred args q.stepLimit with
      | .ok h => pure h
      -- a program lean-elpi cannot load (a function symbol, say) stays `not-run`, analysis intact, with the reason
      | .error m => return j.setObjVal! "notRunReason" (Json.str m)
    let mut answers : List (List Term) := []
    let mut outcome := "complete"
    let mut err : Option String := none
    repeat
      let (o, _) ← Elpi.Solve.slice h refSlice
      match o with
      | .solution t => answers := answers ++ [t]
      | .paused => pure ()
      | .exhausted => break
      | .outOfFuel => outcome := "exhausted"; break
      | .nonGround => err := some "non-ground-answer"; break
      | .error m => err := some m; break
    let used ← Elpi.Solve.usedOf h
    Elpi.Solve.drop h
    let head := match j with
      | .obj kvs => Json.mkObj (kvs.toList.filter fun (k, _) => k != "outcome" && k != "steps" && k != "notRun")
      | _ => j
    match err with
    | some "non-ground-answer" => return head.setObjVal! "error" (Json.str "non-ground-answer")
    | some m => return head.setObjVal! "error" (Json.mkObj [("engine", Json.mkObj [("message", Json.str m)])])
    | none =>
      return head.setObjVal! "outcome" (Json.str outcome) |>.setObjVal! "steps" (toJson used)
        |>.setObjVal! "answers" (tuplesJ answers.eraseDups)

/-- The reply to one solve after the request's commits, on lean-elpi where the router says so. -/
def solveReplyIO (g : Graph) (q : SolveQ) : IO Json :=
  match resolveAsOf g q.asOf with
  | none => pure futureView
  | some a => solveAtIO g a q

/-- `runAll`, with the solves of lean-elpi SCCs run in the reference. -/
def runAllIO (r : Request) : IO Json := do
  let j := CodecVectors.runFull r
  if r.solves.isEmpty then return j
  let g := finalGraph r
  let mut replies : List (String × Json) := []
  for q in r.solves do
    replies := replies ++ [(q.name, ← solveReplyIO g q)]
  return j.setObjVal! "solves" (Json.mkObj replies)

end Metastrudel.Datalog.Solve
