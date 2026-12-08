import Metastrudel.Json
import Metastrudel.Frontend.Order
import Metastrudel.Frontend.Sparql.Translate
import Metastrudel.Frontend.Sparql.Ref
import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Cypher.Ref
import Metastrudel.Datalog.Semantics

/-!
# `frontend-eval` requests and vector generation for `metastrudel-ref`

Task 6.2 of `add-query-frontends`:
* `serveJson` answers a `frontend-eval` JSON request: replays a commit sequence
  from `Metastrudel.base`, builds the view, name table and value classes, runs
  the reference evaluator (`Sparql.Ref.evalRows` / `Cypher.Ref.evalRows`) on the
  projection (`rdfProj` / `pgProj`) and the translated program on the M4 Datalog
  semantics, and returns both row sets and (with `ORDER BY`) both ordered
  sequences.
* `vectors` defines deterministic front-end evaluation vectors written by
  `metastrudel-ref gen` into `testvectors/frontends/eval/`.
-/
namespace Metastrudel.Frontend.EvalRef

open Lean Metastrudel Metastrudel.Js Metastrudel.Frontend Metastrudel.Datalog

/-- One `frontend-eval` request (commits from `base`, scope, home library,
language, query text, and optional `asOf`). -/
structure EvalRequest where
  commits : List (Delta × Timestamp)
  asOf : Option AsOfSpec := none
  scope : Scope := .all
  home : Id
  lang : Lang
  query : String

def langOfStr : String → Except String Lang
  | "sparql" => .ok .sparql
  | "cypher" => .ok .cypher
  | s => .error s!"unknown frontend lang: {s}"

def langStr : Lang → String
  | .sparql => "sparql"
  | .cypher => "cypher"

def parseScope (j : Json) : Except String Scope :=
  match j.getStr? with
  | .ok "all" => .ok .all
  | .ok s => do pure (.ctx (← parseIdHex s))
  | .error e => .error e

def parseTxInt (j : Json) : Except String Int :=
  match j.getInt? with
  | .ok n => .ok n
  | .error _ => parseInt j

def parseEvalRequest (j : Json) : Except String EvalRequest := do
  let cs ← (arrOr j "commits").toList.mapM fun c => do
    let d ← (arrOr c "delta").toList.mapM parseOp
    let tx ← parseTxInt (← c.getObjVal? "tx")
    pure (d, tx)
  let asOf ← match getOpt j "asOf" with
    | none => pure none
    | some a => some <$> parseAsOf a
  let scope ← match getOpt j "scope" with
    | none => pure .all
    | some s => parseScope s
  let home ← parseIdJ (← j.getObjVal? "home")
  let lang ← langOfStr (← (← j.getObjVal? "lang").getStr?)
  let query ← (← j.getObjVal? "query").getStr?
  pure { commits := cs, asOf, scope, home, lang, query }

/-- Name table of `home` read from `V` (`q:Name` atoms in `home`, with live
`q:symbol` Str and live `q:target` Ref, sorted by symbol then target). -/
def nameTableOf (V : List Element) (home : Id) : Query.NameTable :=
  let names := V.filter fun e => e.type == ⟨32787⟩ && e.link.isNone && memberB V home e.id
  let entries := names.filterMap fun n =>
    let sym := V.findSome? fun l =>
      match l.link with
      | some (s, .val (.str bs)) =>
        if l.type == ⟨32822⟩ && s == n.id then String.fromUTF8? ⟨bs.toArray⟩ else none
      | _ => none
    let tgt := V.findSome? fun l =>
      match l.link with
      | some (s, .ref t) => if l.type == ⟨32814⟩ && s == n.id then some t else none
      | _ => none
    match sym, tgt with
    | some s, some t =>
      match V.find? (·.id == t) with
      | some te => some (s, t, te.type)
      | none => none
    | _, _ => none
  entries.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1.raw ≤ b.2.1.raw)

/-- Refined value types in `V` (`refines` or `sub_of` descendants of Primitives 21..28). -/
def valueClassesOf (V : List Element) : List Id :=
  let prims : List Id := (List.range 8).map fun i => ⟨21 + i⟩
  let step (seen : List Id) : List Id :=
    let next := V.filterMap fun e =>
      match e.link with
      | some (sub, .ref obj) =>
        if (e.type == P.refines || e.type == P.sub_of) && seen.contains obj && !seen.contains sub
        then some sub else none
      | _ => none
    (seen ++ next).eraseDups
  let rec close : Nat → List Id → List Id
    | 0, s => s
    | n + 1, s =>
      let s' := step s
      if s'.length == s.length then s else close n s'
  (close V.length prims).filter fun id => !prims.contains id

/-- Every non-primitive Type atom in `V` (used to materialise class/label projections). -/
def classesOf (V : List Element) : List Id :=
  let vcs := valueClassesOf V
  (V.filterMap fun e =>
    if e.link.isNone && e.type == P.Type_ && !Typing.isPrimitive e.id && !vcs.contains e.id
    then some e.id else none).eraseDups

/-- Run a `Compiled` program through the M4 Datalog semantics on `V` in `scope`. -/
def runCompiled (home : Id) (V : List Element) (scope : Scope) (c : Compiled) : Option (List ResultRow) :=
  let lowered := c.program.clauses.map fun cl => (lower home cl).toOption
  if lowered.any Option.isNone then none else
  let P := lowered.filterMap id
  let n := 2 * c.shape.columns.length
  let D := (nodes P).map fun p => (scope, p)
  let M : FactSet := match stratify P with
    | .ok S => S.foldl (fun low st =>
        let ps := st.flatten
        normFacts (low ++ iter (fun J => tpOn (clausesOn ps P) V (adom P V) (pairsOn ps D) low (low ++ J)) 60 []))
        []
    | .error _ => []
  let goalCl : DClause :=
    ⟨⟨999999⟩, (List.range n).map DTerm.var, [.call c.entry ((List.range n).map DTerm.var)], home⟩
  let tuples := normTuples (evalClause ⟨V, adom P V, M, M⟩ scope goalCl)
  let rec cells : List Term → List (Option Term)
    | f :: x :: rest => (match f with | .val (.bool true) => some x | _ => none) :: cells rest
    | _ => []
  some (tuples.map cells)

def dedupRows (rows : List ResultRow) : List ResultRow := rows.eraseDups

def sortByOrder (lang : Lang) (keys : List (Nat × Dir)) (rows : List ResultRow) : List ResultRow :=
  rows.mergeSort fun a b => cmpRow lang keys a b != .gt

def applyMods (c : Compiled) (rows : List ResultRow) : List ResultRow :=
  let ordered := if c.modifiers.order.isEmpty then rows
    else sortByOrder c.shape.lang c.modifiers.order rows
  let dropped := ordered.drop c.modifiers.offset
  match c.modifiers.limit with
  | some k => dropped.take k
  | none => dropped

def rowJ (r : ResultRow) : Json :=
  Json.arr (r.map fun | none => Json.null | some t => termJ t).toArray

def rowsJ (rs : List ResultRow) : Json :=
  Json.arr (rs.map rowJ).toArray

def errorJ (e : FrontendError) : Json :=
  Json.mkObj [
    ("lang", Json.str (langStr e.lang)),
    ("kind", Json.str e.kind.name),
    ("construct", match e.construct with | some c => Json.str c.name | none => Json.null),
    ("message", Json.str e.message)
  ]

/-- Evaluate one `EvalRequest` and return the JSON reply. -/
def evalRequest (req : EvalRequest) : Json :=
  -- Replay commits from `base`
  let (g, lastTx, commitResults) := req.commits.foldl
    (fun (acc : Graph × Timestamp × List Json) (d, tx) =>
      let (g, last, rs) := acc
      match commit blake3 g d tx with
      | .ok (g', _) => (g', tx, rs ++ [Json.mkObj [("ok", Json.bool true), ("tx", tx)]])
      | .error vs => (g, last, rs ++ [Json.mkObj [("ok", Json.bool false), ("violations", vs.length)]]))
    (base, 0, [])
  let asOf : AsOf := match req.asOf with
    | none => .tx lastTx
    | some a =>
      let t := a.tx.getD lastTx
      match a.valid with
      | none => .tx t
      | some v => .bitemporal v t
  let V := view g asOf
  let nt := nameTableOf V req.home
  let vcs := valueClassesOf V
  let env : Sparql.Env := { nt, valueClasses := vcs }
  let classes := classesOf V
  let finish (c : Compiled) (refBag : List ResultRow) : Json :=
    let refSet := sortByOrder c.shape.lang [] (dedupRows refBag)
    let transRaw := (runCompiled req.home V req.scope c).getD []
    let transSet := sortByOrder c.shape.lang [] (dedupRows transRaw)
    let refSeq := applyMods c refSet
    let transSeq := applyMods c transSet
    let ordered := !c.modifiers.order.isEmpty
    let agree := if ordered then refSeq == transSeq else refSet == transSet
    Json.mkObj [
      ("kind", Json.str "frontend-eval"),
      ("lang", Json.str (langStr req.lang)),
      ("commits", Json.arr commitResults.toArray),
      ("columns", Json.arr (c.shape.columns.map fun (n, _) => Json.str n).toArray),
      ("ordered", Json.bool ordered),
      ("refSet", rowsJ refSet),
      ("translatedSet", rowsJ transSet),
      ("refSeq", rowsJ refSeq),
      ("translatedSeq", rowsJ transSeq),
      ("agree", Json.bool agree)
    ]
  match req.lang with
  | .sparql =>
    match Sparql.check env req.query with
    | .error e => Json.mkObj [("kind", Json.str "frontend-eval"), ("commits", Json.arr commitResults.toArray), ("error", errorJ e)]
    | .ok q =>
      match Sparql.translate blake3 req.home env q with
      | .error e => Json.mkObj [("kind", Json.str "frontend-eval"), ("commits", Json.arr commitResults.toArray), ("error", errorJ e)]
      | .ok c =>
        let refBag := Sparql.Ref.evalRows { nt, supers := PS.supers V, ds := rdfProj V req.scope classes } q
        finish c refBag
  | .cypher =>
    match Cypher.check env req.query with
    | .error e => Json.mkObj [("kind", Json.str "frontend-eval"), ("commits", Json.arr commitResults.toArray), ("error", errorJ e)]
    | .ok q =>
      match Cypher.translate blake3 req.home env q with
      | .error e => Json.mkObj [("kind", Json.str "frontend-eval"), ("commits", Json.arr commitResults.toArray), ("error", errorJ e)]
      | .ok c =>
        let refBag := Cypher.Ref.evalUnmodified { nt, supers := PS.supers V, pg := pgProj V req.scope classes } q
        finish c refBag

/-- Entry point for `metastrudel-ref serve` when `"kind": "frontend-eval"`. -/
def serveJson (j : Json) : Json :=
  match parseEvalRequest j with
  | .ok req => evalRequest req
  | .error e => Json.mkObj [("kind", Json.str "frontend-eval"), ("error", Json.str e)]

/-! ## Deterministic vector generation (`testvectors/frontends/eval/`) -/

def mkAtom (i h t : Nat) : NewElement := ⟨⟨i⟩, ⟨h⟩, ⟨t⟩, none, none⟩
def mkLink (i h t s : Nat) (o : Term) : NewElement := ⟨⟨i⟩, ⟨h⟩, ⟨t⟩, some (⟨s⟩, o), none⟩

def mkQName (home : Id) (sym : String) (target : Id) : List NewElement :=
  let e1 : KeyEntry := ⟨⟨32822⟩, .val (.str sym.toUTF8.toList), []⟩
  let e2 : KeyEntry := ⟨⟨32814⟩, .ref target, []⟩
  let nid := contentId blake3 home ⟨32787⟩ [e1, e2]
  [⟨nid, home, ⟨32787⟩, none, none⟩,
   ⟨keyLinkId blake3 nid e1, home, e1.type, some (nid, e1.object), none⟩,
   ⟨keyLinkId blake3 nid e2, home, e2.type, some (nid, e2.object), none⟩]

def fixtureHome : Id := ⟨90100⟩

def fixtureDelta : Delta :=
  let lib := fixtureHome
  let person : Id := ⟨90200⟩
  let knows : Id := ⟨90201⟩
  let age : Id := ⟨90202⟩
  let alice : Id := ⟨91001⟩
  let bob : Id := ⟨91002⟩
  let carol : Id := ⟨91003⟩
  let baseEls : List NewElement := [
    mkAtom lib.raw 1 32768, -- q:Library
    mkAtom person.raw 1 2,
    mkAtom knows.raw 1 3,
    mkAtom age.raw 1 7,
    mkAtom alice.raw 1 person.raw,
    mkAtom bob.raw 1 person.raw,
    mkAtom carol.raw 1 person.raw,
    mkLink 92001 1 knows.raw alice.raw (.ref bob),
    mkLink 92002 1 knows.raw bob.raw (.ref carol),
    mkLink 92003 1 age.raw alice.raw (.val (.int 30)),
    mkLink 92004 1 age.raw bob.raw (.val (.int 15))
  ]
  let names :=
    mkQName lib "Person" person ++ mkQName lib "knows" knows ++ mkQName lib "age" age ++
    mkQName lib "alice" alice ++ mkQName lib "bob" bob ++ mkQName lib "carol" carol
  (baseEls ++ names).map Op.assert

def reqJ (r : EvalRequest) : Json :=
  Json.mkObj [
    ("kind", Json.str "frontend-eval"),
    ("commits", Json.arr (r.commits.map fun (d, tx) =>
      Json.mkObj [("delta", Json.arr (d.map opJ).toArray), ("tx", intStr tx)]).toArray),
    ("scope", match r.scope with | .all => Json.str "all" | .ctx c => Json.str (idHex c)),
    ("home", Json.str (idHex r.home)),
    ("lang", Json.str (langStr r.lang)),
    ("query", Json.str r.query)
  ]

def vectors : List (String × EvalRequest) := [
  ("sparql-optional-order", {
    commits := [(fixtureDelta, 1000)],
    home := fixtureHome,
    lang := .sparql,
    query := "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } } ORDER BY ?a"
  }),
  ("sparql-two-hop", {
    commits := [(fixtureDelta, 1000)],
    home := fixtureHome,
    lang := .sparql,
    query := "SELECT ?z WHERE { ms:alice ms:knows ?y . ?y ms:knows ?z }"
  }),
  ("sparql-minus", {
    commits := [(fixtureDelta, 1000)],
    home := fixtureHome,
    lang := .sparql,
    query := "SELECT ?x WHERE { ?x a ms:Person MINUS { ?x ms:age ?a } }"
  }),
  ("cypher-property-order", {
    commits := [(fixtureDelta, 1000)],
    home := fixtureHome,
    lang := .cypher,
    query := "MATCH (p:Person) RETURN p, p.age ORDER BY p.age DESC LIMIT 2"
  }),
  ("cypher-two-hop", {
    commits := [(fixtureDelta, 1000)],
    home := fixtureHome,
    lang := .cypher,
    query := "MATCH (a:Person)-[:knows]->(b)-[:knows]->(c) RETURN a, c"
  })
]

def vectorJ (name : String) (r : EvalRequest) : Json :=
  Json.mkObj [
    ("name", Json.str name),
    ("request", reqJ r),
    ("expected", evalRequest r)
  ]

-- #guard that every generated vector agrees between reference and translated semantics
#guard vectors.all fun (_, r) =>
  (evalRequest r).getObjValD "agree" == Json.bool true

end Metastrudel.Frontend.EvalRef
