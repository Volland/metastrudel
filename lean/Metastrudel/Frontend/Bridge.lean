import Metastrudel.Wire
import Metastrudel.Frontend.Sparql.Translate
import Metastrudel.Frontend.Sparql.Decompile
import Metastrudel.Frontend.Sparql.Symbols
import Metastrudel.Frontend.Cypher.Decompile

/-!
# The front-end bridge: what crosses the C ABI

Design D2 of `add-query-frontends`. The front-end calls reuse the payloads of the codec
wire format (`Wire.lean`, [[openspec:query-codec#ABI payloads and statuses]]); no payload
kind is added.

* `names`: `[ids [lang], text src]` → `[text names]`, the names the query uses, separated
  by NUL, so Rust can look up their `q:Name` atoms in the view and send a name table.
* `print`: `[ids [lang], text src]` → `[text printed]`, the source parsed and printed back (design D9).
* `compile`: `[ids [lang], id home, nameTable nt, ids valueClasses, text src]` →
  `[program, locals, id entry, ids layout, text columns]`.
* `render`: `[ids [lang, home], nameTable nt, program q, locals ls, id entry, ids layout, text columns]` →
  `[text rendered]` (or status 5 `not-expressible` when outside the translation's image).
* `assemble`: `[ids [lang, n], clauses [⟨0, answerTerms, []⟩]]` →
  `[clauses [⟨0, rowTerms, []⟩]]`, where each `rowTerm` is `.const i` for `some (.ref i)`,
  `.val v` for `some (.val v)`, and `.var 0` for `none` (unbound).
* A `FrontendError` answers `names`, `compile` or `render` with status 5: `[ids numbers, text strings]`.

The `layout` ids are `[lang, n, var₁ … varₙ, offset, hasLimit, limit, m, col₁, dir₁ … colₘ, dirₘ]`
(a direction is 0 for ascending, 1 for descending), and `columns` are the n column names
separated by NUL. The error numbers are `[lang, kind, l₀, c₀, l₁, c₁, hasConstruct, construct,
hasLimit, limit, hasSubject]` and its strings are `message`, `subject` and the limit's name,
separated by NUL. A kind and a construct are their index in `ErrorKind.all` and `Construct.all`.
-/
namespace Metastrudel.Frontend.Bridge

open Metastrudel Metastrudel.Wire Metastrudel.Frontend

def nat (n : Nat) : Id := ⟨n⟩

def langOf : Nat → Option Lang
  | 0 => some .sparql
  | 1 => some .cypher
  | _ => none

def langTag : Lang → Nat
  | .sparql => 0
  | .cypher => 1

def nul : String := "\x00"

def joinNul (xs : List String) : String := nul.intercalate xs

/-! ## Names -/

/-- The name to look up for an IRI: none for a literal id. -/
def lookupName (s : String) : Option String :=
  match literalId? s with
  | some _ => none
  | none => some (iriName s)

def sparqlNames (q : Sparql.Query) : List String :=
  ((Sparql.leavesG q.where_).filterMap fun
    | .node (.iri s _) | .cls (.iri s _) | .pathIri s _ => lookupName s
    | _ => none).eraseDups

def cypherNames (q : Cypher.Query) : List String :=
  ((Cypher.queryNames q).filterMap fun
    | .label i | .other i => lookupName i.name).eraseDups

/-- The names a query uses, or its first fault of phase 1 or 2 (a later phase does not need
the names to be known). -/
def namesOf (lang : Lang) (src : String) (lim : Limits := {}) : Except FrontendError (List String) :=
  match lang with
  | .sparql =>
    match Sparql.parse src lim with
    | .error e => .error e
    | .ok ⟨some q, []⟩ => .ok (sparqlNames q)
    | .ok ⟨_, cf⟩ => .error ((Sparql.earliest cf).getD (Sparql.synErr (Sparql.srcSpan src) "no query"))
  | .cypher =>
    match Cypher.parse src lim with
    | .error e => .error e
    | .ok ⟨some q, []⟩ => .ok (cypherNames q)
    | .ok ⟨_, cf⟩ => .error ((Sparql.earliest cf).getD (Cypher.synErr (Cypher.srcSpan src) "no query"))

/-- The canonical text of a query: parse it, then print the AST (design D9). A source
that does not parse, or has a fault of phase 1 or 2, answers with that fault. -/
def printOf (lang : Lang) (src : String) (lim : Limits := {}) : Except FrontendError String :=
  match lang with
  | .sparql =>
    match Sparql.parse src lim with
    | .error e => .error e
    | .ok ⟨some q, []⟩ => .ok (Sparql.print q)
    | .ok ⟨_, cf⟩ => .error ((Sparql.earliest cf).getD (Sparql.synErr (Sparql.srcSpan src) "no query"))
  | .cypher =>
    match Cypher.parse src lim with
    | .error e => .error e
    | .ok ⟨some q, []⟩ => .ok (Cypher.print q)
    | .ok ⟨_, cf⟩ => .error ((Sparql.earliest cf).getD (Cypher.synErr (Cypher.srcSpan src) "no query"))

/-! ## Compiling -/

/-- Phases 1–5 and the translation. -/
def compileFor (lang : Lang) (env : Sparql.Env) (H : Bytes → Bytes) (home : Id) (src : String) :
    Except FrontendError Compiled :=
  match lang with
  | .sparql => do Sparql.translate H home env (← Sparql.check env src)
  | .cypher => do Cypher.translate H home env (← Cypher.check env src)

/-! ## Payloads -/

def layoutIds (c : Compiled) : List Id :=
  [nat (langTag c.shape.lang), nat c.shape.columns.length] ++ c.shape.columns.map (nat ·.2) ++
  [nat c.modifiers.offset, nat (if c.modifiers.limit.isSome then 1 else 0),
   nat (c.modifiers.limit.getD 0), nat c.modifiers.order.length] ++
  c.modifiers.order.flatMap fun (i, d) => [nat i, nat (match d with | .asc => 0 | .desc => 1)]

def compiledPayloads (c : Compiled) : List Payload :=
  [.program c.program, .locals c.locals, .id c.entry, .ids (layoutIds c),
   .text (joinNul (c.shape.columns.map (·.1)))]

/-- Read a `Compiled` back from the payloads of a `compile` response. -/
def compiledOfPayloads : List Payload → Option Compiled
  | [.program q, .locals ls, .id entry, .ids lay, .text cols] => do
    match lay.map (·.raw) with
    | lang :: n :: rest =>
      let l ← langOf lang
      let names := if n == 0 then [] else cols.splitOn nul
      if names.length != n || rest.length < n + 4 then none else
      let vars := rest.take n
      let r1 := rest.drop n
      match r1 with
      | off :: hasLim :: lim :: m :: ord =>
        if ord.length != 2 * m then none else
        let pairs := (List.range m).map fun i =>
          (ord.getD (2 * i) 0, if ord.getD (2 * i + 1) 0 == 0 then Dir.asc else Dir.desc)
        some { program := q, entry, locals := ls,
               shape := ⟨names.zip vars, l⟩,
               modifiers := { order := pairs, offset := off, limit := if hasLim == 1 then some lim else none } }
      | _ => none
    | _ => none
  | _ => none

def errorIds (e : FrontendError) : List Id :=
  [nat (langTag e.lang), nat ((ErrorKind.all.idxOf? e.kind).getD 0),
   nat e.span.start.line, nat e.span.start.col, nat e.span.stop.line, nat e.span.stop.col,
   nat (if e.construct.isSome then 1 else 0),
   nat ((e.construct.bind fun c => Construct.all.idxOf? c).getD 0),
   nat (if e.limit.isSome then 1 else 0), nat ((e.limit.map (·.2)).getD 0),
   nat (if e.subject.isSome then 1 else 0)]

/-- The error strings are NUL-separated, so a NUL inside one (source text echoed into a message)
would shift the fields; it is shown as `␀` (U+2400) instead. -/
def noNul (s : String) : String := s.map fun c => if c == '\x00' then '␀' else c

def errorPayloads (e : FrontendError) : List Payload :=
  [.ids (errorIds e),
   .text (joinNul [noNul e.message, noNul (e.subject.getD ""), noNul ((e.limit.map (·.1)).getD "")])]

def errorOfPayloads : List Payload → Option FrontendError
  | [.ids ns, .text t] =>
    match ns.map (·.raw), t.splitOn nul with
    | [lang, kind, l0, c0, l1, c1, hasC, con, hasL, lim, hasS], [msg, subj, lname] => do
      let l ← langOf lang
      let k ← ErrorKind.all[kind]?
      let c ← if hasC == 1 then (Construct.all[con]?).map some else some none
      some { lang := l, kind := k, construct := c,
             limit := if hasL == 1 then some (lname, lim) else none,
             subject := if hasS == 1 then some subj else none,
             span := ⟨⟨l0, c0⟩, ⟨l1, c1⟩⟩, message := msg }
    | _, _ => none
  | _ => none

/-! ## Row assembly (design D2, D6) -/

/-- Assemble one `ResultRow` from one Answer of the entry predicate `ans(B1, V1, …, Bn, Vn)`.
Returns `none` if the Answer's length is not `2 * n` or a flag is not a Bool. -/
def assemble (shape : ResultShape) (answer : List Term) : Option ResultRow :=
  go shape.columns.length answer
where
  go : Nat → List Term → Option ResultRow
    | 0, [] => some []
    | n + 1, .val (.bool true) :: x :: rest => (go n rest).map (some x :: ·)
    | n + 1, .val (.bool false) :: _ :: rest => (go n rest).map (none :: ·)
    | _, _ => none

def termToQuery : Term → Query.Term
  | .ref i => .const i
  | .val v => .val v

def termOfQuery : Query.Term → Option Term
  | .const i => some (.ref i)
  | .val v => some (.val v)
  | _ => none

def answerPayloads (lang : Lang) (n : Nat) (answer : List Term) : List Payload :=
  [.ids [nat (langTag lang), nat n], .clauses [⟨⟨0⟩, answer.map termToQuery, []⟩]]

def answerOfClause : Query.Clause → Option (List Term)
  | ⟨_, args, []⟩ => args.mapM termOfQuery
  | _ => none

def rowPayloads (row : ResultRow) : List Payload :=
  [.clauses [⟨⟨0⟩, row.map fun
    | some (.ref i) => .const i
    | some (.val v) => .val v
    | none => .var 0, []⟩]]

def rowOfPayloads : List Payload → Option ResultRow
  | [.clauses [⟨_, args, []⟩]] => args.mapM fun
    | .const i => some (some (.ref i))
    | .val v => some (some (.val v))
    | .var 0 => some none
    | _ => none
  | _ => none

/-! ## Rendering (design D9) -/

mutual
def hasLamTerm : Query.Term → Bool
  | .lam _ _ => true
  | .app _ ts => hasLamTerms ts
  | _ => false
def hasLamTerms : List Query.Term → Bool
  | [] => false
  | t :: ts => hasLamTerm t || hasLamTerms ts
end

mutual
def hasPiGoal : Query.Goal → Bool
  | .pi _ _ => true
  | .call _ ts => hasLamTerms ts
  | .not gs | .sigma _ gs | .within _ gs => hasPiGoals gs
  | .or l r => hasPiGoals l || hasPiGoals r
  | .hyp cs gs => hasPiClauses cs || hasPiGoals gs
  | .match_ _ => false
def hasPiGoals : List Query.Goal → Bool
  | [] => false
  | g :: gs => hasPiGoal g || hasPiGoals gs
def hasPiClauses : List Query.Clause → Bool
  | [] => false
  | .mk _ args body :: cs => hasLamTerms args || hasPiGoals body || hasPiClauses cs
end

mutual
def hasHypGoal : Query.Goal → Bool
  | .hyp _ _ => true
  | .pi _ gs | .sigma _ gs | .not gs | .within _ gs => hasHypGoals gs
  | .or l r => hasHypGoals l || hasHypGoals r
  | _ => false
def hasHypGoals : List Query.Goal → Bool
  | [] => false
  | g :: gs => hasHypGoal g || hasHypGoals gs
end

mutual
def hasCutGoal : Query.Goal → Bool
  | .call p _ => p == ⟨32902⟩
  | .pi _ gs | .sigma _ gs | .not gs | .within _ gs => hasCutGoals gs
  | .or l r => hasCutGoals l || hasCutGoals r
  | .hyp cs gs => hasCutClauses cs || hasCutGoals gs
  | .match_ _ => false
def hasCutGoals : List Query.Goal → Bool
  | [] => false
  | g :: gs => hasCutGoal g || hasCutGoals gs
def hasCutClauses : List Query.Clause → Bool
  | [] => false
  | .mk _ _ body :: cs => hasCutGoals body || hasCutClauses cs
end

mutual
def callTargetsGoal : Query.Goal → List Id
  | .call p _ => [p]
  | .pi _ gs | .sigma _ gs | .not gs | .within _ gs => callTargetsGoals gs
  | .or l r => callTargetsGoals l ++ callTargetsGoals r
  | .hyp cs gs => callTargetsClauses cs ++ callTargetsGoals gs
  | .match_ _ => []
def callTargetsGoals : List Query.Goal → List Id
  | [] => []
  | g :: gs => callTargetsGoal g ++ callTargetsGoals gs
def callTargetsClauses : List Query.Clause → List Id
  | [] => []
  | .mk _ _ body :: cs => callTargetsGoals body ++ callTargetsClauses cs
end

def clausePred : Query.Clause → Id | .mk p _ _ => p
def clauseArgs : Query.Clause → List Query.Term | .mk _ args _ => args
def clauseBody : Query.Clause → List Query.Goal | .mk _ _ body => body

/-- True when the call graph of `q.clauses` has a cycle (including a self-loop). -/
def isRecursive (q : Query.Program) : Bool :=
  let preds := (q.clauses.map clausePred).eraseDups
  let edges := q.clauses.flatMap fun c =>
    (callTargetsGoals (clauseBody c)).filter (preds.contains ·) |>.map (clausePred c, ·)
  let step (rs : List (Id × Id)) : List (Id × Id) :=
    let next := rs.flatMap fun (a, b) =>
      edges.filterMap fun (u, v) => if b == u then some (a, v) else none
    (rs ++ next).eraseDups
  let rec close : Nat → List (Id × Id) → List (Id × Id)
    | 0, rs => rs
    | n + 1, rs =>
      let rs' := step rs
      if rs'.length == rs.length then rs else close n rs'
  let reach := close preds.length edges.eraseDups
  reach.any fun (a, b) => a == b

-- @tg: implements:: [[openspec:frontends#Rendering outside the image]]
/-- The first construct outside a front-end translation's image (design D9). -/
def notExpressibleReason (q : Query.Program) (entry : Id) (shape : ResultShape) : Option Construct :=
  if hasPiClauses q.clauses then some .pi
  else if q.clauses.any (fun c => hasHypGoals (clauseBody c)) then some .hypothetical
  else if hasCutClauses q.clauses then some .cut
  else if isRecursive q then some .recursion
  else
    let entryClauses := q.clauses.filter (clausePred · == entry)
    if entryClauses.isEmpty || entryClauses.any (fun c => (clauseArgs c).length != 2 * shape.columns.length) then
      some .nonFlagEntry
    else none

/-- The texts a Compiled query may have in `lang`, best first: names by symbol, then by id IRI. -/
def textsOf (lang : Lang) (H : Bytes → Bytes) (home : Id) (env : Sparql.Env) (c : Compiled) : List String :=
  match lang with
  | .sparql => match Sparql.Decompile.liftFor H home env c with
    | some q => [Sparql.print (Sparql.named env.nt q), Sparql.print q]
    | none => []
  | .cypher => [Cypher.Decompile.symbol env.nt, idIri].filterMap fun sym =>
    (Cypher.Decompile.liftFor H home env sym c).map Cypher.print

-- @tg: implements:: [[openspec:frontends#Printing back]]
-- @tg: implements:: [[openspec:frontends#A query with no text found is refused]]
/-- Render a Compiled query back to `lang` (design D9): a text that compiles to that very query.
Rejects programs outside the translation's image with `not-expressible` and the first construct,
and, with no construct, a query none of the readings gives back. -/
def renderFor (lang : Lang) (H : Bytes → Bytes) (home : Id) (nt : Query.NameTable) (c : Compiled) :
    Except FrontendError String :=
  let sp : Span := ⟨⟨1, 1⟩, ⟨1, 1⟩⟩
  let langName := match lang with | .sparql => "SPARQL" | .cypher => "Cypher"
  match notExpressibleReason c.program c.entry c.shape with
  | some con =>
    .error { lang, kind := .notExpressible, construct := some con, span := sp,
             message := s!"not expressible in {langName}: {con.name}" }
  | none =>
    let env : Sparql.Env := { nt }
    match (textsOf lang H home env c).find? fun t =>
        match compileFor lang env H home t with | .ok c' => decide (c' = c) | .error _ => false with
    | some t => .ok t
    | none =>
      .error { lang, kind := .notExpressible, construct := none, span := sp,
               message := s!"no {langName} text was found that compiles to this query" }

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: proof}
-- @tg: verifies:: [[openspec:frontends#A query with no text found is refused]] {level: proof}
/-- Whatever is rendered compiles to the same Compiled query: the same program, so the same
root id, the same shape and the same modifiers. -/
theorem renderFor_compile {lang : Lang} {H : Bytes → Bytes} {home : Id} {nt : Query.NameTable} {c : Compiled}
    {t : String} (h : renderFor lang H home nt c = .ok t) : compileFor lang { nt } H home t = .ok c := by
  simp only [renderFor] at h
  split at h
  · cases h
  · split at h
    · rename_i hf; cases h
      have := List.find?_some hf
      split at this
      · rename_i c' e; rw [e, of_decide_eq_true this]
      · cases this
    · cases h

end Metastrudel.Frontend.Bridge
