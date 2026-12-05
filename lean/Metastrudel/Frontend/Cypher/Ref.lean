import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Proj

/-!
# The Cypher reference evaluator

`Cypher.Ref.eval` of design D7 of `add-query-frontends`: openCypher 9 for the accepted
clauses, over the property-graph projection of a view and scope.

* Nodes match homomorphically (two node variables may bind the same node); within one
  `MATCH` clause two relationships are never the same (relationship isomorphism).
* A relationship type, like a property key, is read as itself or any subtype of it.
* `OPTIONAL MATCH` binds nulls when it has no match; `WHERE` is three-valued, and a
  comparison with null is unknown.
* A property access `v.k` gives one row per Value of the Links `k` from `v`, and null when
  there is none (or when `v` is null).
* A path predicate holds when its pattern matches with the variables it names bound.
-/
namespace Metastrudel.Frontend.Cypher.Ref

open Metastrudel Metastrudel.Frontend

/-- A row of bindings; `none` is null. -/
abbrev Sol := List (String × Option Term)

structure Ctx where
  nt : Query.NameTable
  /-- `supers t`: `t` and its supertypes (`sub_of` closure). -/
  supers : Id → List Id
  pg : PropertyGraph

def nameOf (c : Ctx) (s : String) : Option Id :=
  match resolveName c.nt s with
  | .ok (x, _) => some x
  | .error _ => none

/-- A key or type `q` matches a declared type `t` when `t` is `q` or a subtype of it. -/
def readsAs (c : Ctx) (q t : Id) : Bool := (c.supers t).contains q

def litOf (l : LitForm) : Option Value :=
  match cypherLiteral l with
  | .ok v => some v
  | .error _ => none

/-- Bind a variable to a Term, or compare it when it is bound; a null never matches. -/
def bindVar (μ : Sol) (v : String) (t : Term) : Option Sol :=
  match List.lookup v μ with
  | some (some u) => if u == t then some μ else none
  | some none => none
  | none => some (μ ++ [(v, some t)])

def nodeHas (c : Ctx) (n : NodePat) (id : Id) : Bool :=
  (n.labels.all fun l => match nameOf c l.name with
    | some lid => ((c.pg.labels.lookup id).getD []).contains lid
    | none => false) &&
  (n.props.all fun p => match nameOf c p.key.name, litOf p.value with
    | some kid, some val => c.pg.props.any fun (e, t, v) => e == id && readsAs c kid t && v == val
    | _, _ => false)

def relHas (c : Ctx) (r : RelPat) (rel : Rel) : Bool :=
  (r.types.isEmpty || r.types.any fun t => match nameOf c t.name with
    | some tid => readsAs c tid rel.ty
    | none => false) &&
  (r.props.all fun p => match nameOf c p.key.name, litOf p.value with
    | some kid, some val => c.pg.props.any fun (e, t, v) => e == rel.id && readsAs c kid t && v == val
    | _, _ => false)

/-- The steps of a path from node `a`: each matching relationship with the node at its other end,
for the directions the pattern allows. -/
def stepsFrom (c : Ctx) (r : RelPat) (a : Id) : List (Rel × Id) :=
  c.pg.rels.flatMap fun rel =>
    if !relHas c r rel then []
    else
      let outs := if rel.src == a then [(rel, rel.dst)] else []
      let ins := if rel.dst == a && !(r.dir == .either && rel.src == rel.dst) then [(rel, rel.src)] else []
      match r.dir with
      | .out => outs
      | .inc => ins
      | .either => outs ++ ins

/-- The ways a path pattern extends `μ`, with the relationships used so far. -/
def matchPath (c : Ctx) (μ : Sol) (used : List Id) (p : PathPat) : List (Sol × List Id) :=
  let heads := c.pg.nodes.filter (nodeHas c p.head)
  let starts := heads.filterMap fun h => (bindVar μ (nodeName p.head) (.ref h)).map (·, h)
  let rec go : List (RelPat × NodePat) → List (Sol × Id × List Id) → List (Sol × Id × List Id)
    | [], acc => acc
    | (r, n) :: rest, acc =>
      go rest (acc.flatMap fun (μ', a, u) =>
        (stepsFrom c r a).filterMap fun (rel, b) =>
          if u.contains rel.id || !(nodeHas c n b) then none
          else do
            let μ1 ← bindVar μ' (relName r) (.ref rel.id)
            let μ2 ← bindVar μ1 (nodeName n) (.ref b)
            pure (μ2, b, rel.id :: u))
  (go p.steps (starts.map fun (μ', h) => (μ', h, used))).map fun (μ', _, u) => (μ', u)

/-- Property accesses: one row per Value, null when there is none or the variable is null. -/
def expandAccess (c : Ctx) (μ : Sol) (v k : String) : List Sol :=
  let key := propKey v k
  if (μ.lookup key).isSome then [μ]
  else
    match μ.lookup v, nameOf c k with
    | some (some (.ref id)), some kid =>
      let vals := (c.pg.props.filter fun (e, t, _) => e == id && readsAs c kid t).map (·.2.2)
      if vals.isEmpty then [μ ++ [(key, none)]] else vals.map fun x => μ ++ [(key, some (.val x))]
    | _, _ => [μ ++ [(key, none)]]

def expandAccesses (c : Ctx) (G : List Sol) (as : List (String × String)) : List Sol :=
  as.eraseDups.foldl (fun G' (v, k) => G'.flatMap fun μ => expandAccess c μ v k) G

def operandVal (c : Ctx) (μ : Sol) : Operand → Option Term
  | .var v => (μ.lookup v.name).join
  | .prop v k => (μ.lookup (propKey v.name k.name)).join
  | .lit l _ => (litOf l).map .val

/-- A `WHERE` expression under `μ` (its property accesses already expanded). -/
def evalExpr (c : Ctx) (μ : Sol) : Expr → Tri
  | .or a b => (evalExpr c μ a).or (evalExpr c μ b)
  | .and a b => (evalExpr c μ a).and (evalExpr c μ b)
  | .not e => (evalExpr c μ e).not
  | .bool b _ => .ofBool b
  | .cmp op a b _ =>
    match operandVal c μ a, operandVal c μ b with
    | some x, some y => cmpTable op x y
    | _, _ => .unknown
  | .isNull neg a _ => .ofBool ((operandVal c μ a).isNone != neg)
  | .path p => .ofBool !(matchPath c μ [] p).isEmpty

/-- A clause over the rows so far. -/
def evalClause (c : Ctx) (G : List Sol) (m : MatchClause) : List Sol :=
  G.flatMap fun μ =>
    let matched := m.pats.foldl (fun (acc : List (Sol × List Id)) p =>
      acc.flatMap fun (μ', u) => matchPath c μ' u p) [(μ, [])]
    let kept := matched.map (·.1) |>.flatMap fun μ' =>
      match m.cond with
      | some e => (expandAccesses c [μ'] (exprAccesses e)).filter fun μ'' => evalExpr c μ'' e == .true
      | none => [μ']
    if m.optional && kept.isEmpty then
      [μ ++ ((m.pats.flatMap pathNames').eraseDups.filter fun v => (μ.lookup v).isNone).map fun v => (v, none)]
    else kept

/-- The variable names of the clauses, in order of first occurrence. -/
def boundNames (s : Single) : List String :=
  (s.clauses.flatMap fun m => m.pats.flatMap pathNames').eraseDups

/-- The rows of one part of a query, before `DISTINCT` and the modifiers. -/
def evalSingle (c : Ctx) (s : Single) : List ResultRow :=
  let G := s.clauses.foldl (evalClause c) [[]]
  let accesses := (s.items.flatMap fun i => match i.e with | .prop v k => [(v.name, k.name)] | _ => []) ++
    (s.order.flatMap fun k => match k.e with | .prop v key => [(v.name, key.name)] | _ => [])
  let G' := expandAccesses c G accesses
  let keys : List String :=
    if s.star then (boundNames s).filter fun v => !Sparql.isBlank v
    else s.items.map fun i => match i.e with
      | .var v => v.name
      | .prop v k => propKey v.name k.name
      | .lit .. => ""
  G'.map fun μ => keys.map fun k => (μ.lookup k).join

-- @tg: implements:: [[openspec:frontends#Reference evaluators]]
/-- The rows of a query, before the request modifiers: the union of its parts. -/
def evalUnmodified (c : Ctx) (q : Query) : List ResultRow :=
  (q.first :: q.rest.map (·.2)).flatMap (evalSingle c)

end Metastrudel.Frontend.Cypher.Ref
