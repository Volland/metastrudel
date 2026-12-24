import Metastrudel.Frontend.Sparql.Check
import Metastrudel.Frontend.Proj

/-!
# The SPARQL reference evaluator

`Sparql.Ref.eval` of design D7 of `add-query-frontends`: the SPARQL 1.1 algebra
(§18.2: `BGP`, `Join`, `LeftJoin`, `Filter`, `Union`, `Minus`, `Graph`, then
projection) over the RDF projection of a view and scope, with bag results, the
ADR 0068 comparison table (`cmpTable`, an error is unknown), and the subtype reading of
a constant predicate: a Link triple of type `t` matches the predicate `q` when `q` is `t`
or a supertype of `t` (the recorded deviation `subtype-predicate`).

* A variable predicate matches Link triples only, binding the declared type.
* `a C` matches the typing triples of the projection.
* A path is the bag of pairs it connects (`pathPairs`): `p/q` joins on the node in the
  middle, `^p` swaps its ends, `p|q` is a union.
* `GRAPH c` reads the named graph of a member Context only.
-/
namespace Metastrudel.Frontend.Sparql.Ref

open Metastrudel Metastrudel.Frontend

/-- A solution mapping: variables to Terms. -/
abbrev Sol := List (String × Term)

/-- What evaluation reads besides the dataset: the name table and the supertype closure. -/
structure Ctx where
  nt : Query.NameTable
  /-- `supers t`: `t` and its supertypes (`sub_of` closure). -/
  supers : Id → List Id
  ds : RdfDataset

def compat (a b : Sol) : Bool :=
  a.all fun (v, t) => match List.lookup v b with
    | some u => t == u
    | none => true

def merge (a b : Sol) : Sol := a ++ b.filter fun (v, _) => (List.lookup v a).isNone

def joinS (A B : List Sol) : List Sol := A.flatMap fun a => (B.filter (compat a)).map (merge a)

/-- `Minus`: drop `a` when some `b` is compatible with it and shares a variable. -/
def minusS (A B : List Sol) : List Sol :=
  A.filter fun a => B.all fun b =>
    !(compat a b && (a.any fun (v, _) => (List.lookup v b).isSome))

/-! ## Basic graph patterns -/

def litTerm (l : LitForm) : Option Term :=
  match sparqlLiteral l with
  | .ok v => some (.val v)
  | .error _ => none

/-- Unify a node with a Term under `μ`: bind a variable, or compare a constant. -/
def unify (c : Ctx) (μ : Sol) (n : Node) (t : Term) : Option Sol :=
  match n with
  | .var v _ =>
    match List.lookup v μ with
    | some u => if u == t then some μ else none
    | none => some (μ ++ [(v, t)])
  | .iri s _ =>
    match resolveIri c.nt s with
    | .ok x => if t == .ref x then some μ else none
    | .error _ => none
  | .lit l _ =>
    match litTerm l with
    | some u => if u == t then some μ else none
    | none => none

/-- The pairs a path connects, one for each way to walk it: a sequence joins on the node in
the middle, `^p` swaps the ends and `p|q` has the pairs of both. The middle node has no name,
so it cannot meet a variable of the query or of another path. -/
def pathPairs (c : Ctx) (g : List Triple) : Path → List (Term × Term)
  | .iri s _ =>
    match resolveIri c.nt s with
    | .ok q => g.filterMap fun t => match t.p with
        | .link ty => if (c.supers ty).contains q then some (.ref t.s, t.o) else none
        | .typ => none
    | .error _ => []
  | .inv p => (pathPairs c g p).map fun (x, y) => (y, x)
  | .seq p q => (pathPairs c g p).flatMap fun (x, z) =>
      (pathPairs c g q).filterMap fun (z', y) => if z == z' then some (x, y) else none
  | .alt p q => pathPairs c g p ++ pathPairs c g q

/-- The solutions that extend `μ` by a triple pattern. -/
def evalTriple (c : Ctx) (g : List Triple) (μ : Sol) (s : Node) (vb : Verb) (o : Node) : List Sol :=
  match vb with
  | .a _ => g.filterMap fun t => match t.p with
      | .typ => (unify c μ s (.ref t.s)).bind fun μ1 => unify c μ1 o t.o
      | .link _ => none
  | .var v _ => g.filterMap fun t => match t.p with
      | .link ty => (unify c μ s (.ref t.s)).bind fun μ1 =>
          (unify c μ1 (.var v default) (.ref ty)).bind fun μ2 => unify c μ2 o t.o
      | .typ => none
  | .path p => (pathPairs c g p).filterMap fun (x, y) => (unify c μ s x).bind fun μ1 => unify c μ1 o y

/-- The Term a node denotes under `μ`, if it is bound. -/
def nodeVal (c : Ctx) (μ : Sol) : Node → Option Term
  | .var v _ => List.lookup v μ
  | .iri s _ => match resolveIri c.nt s with | .ok x => some (.ref x) | .error _ => none
  | .lit l _ => litTerm l

def filtersOf (g : List Elt) : List Sparql.Expr :=
  g.filterMap fun | .filter e => some e | _ => none

mutual
/-- A filter under `μ`, three-valued (an error is unknown). All of these recurse on a fuel,
which `evalFuel` makes as large as the query needs. -/
def evalExpr : Nat → Ctx → List Triple → Sol → Sparql.Expr → Tri
  | 0, _, _, _, _ => .unknown
  | n + 1, c, g, μ, e =>
    match e with
    | .or a b => (evalExpr n c g μ a).or (evalExpr n c g μ b)
    | .and a b => (evalExpr n c g μ a).and (evalExpr n c g μ b)
    | .not e => (evalExpr n c g μ e).not
    | .cmp op a b _ =>
      match nodeVal c μ a, nodeVal c μ b with
      | some x, some y => cmpTable op x y
      | _, _ => .unknown
    | .bound v _ => .ofBool (List.lookup v μ).isSome
    | .exists neg gp _ =>
      -- the group's own filters apply to its solutions, as for `evalGroup`
      let inner := (evalElts n c g [μ] gp).filter fun m => (filtersOf gp).all fun f => evalExpr n c g m f == .true
      let ne := !inner.isEmpty
      .ofBool (if neg then !ne else ne)

/-- The patterns of a group, left to right (its filters not yet applied). -/
def evalElts : Nat → Ctx → List Triple → List Sol → List Elt → List Sol
  | 0, _, _, _, _ => []
  | _, _, _, G, [] => G
  | n + 1, c, g, G, e :: es => evalElts n c g (evalElt n c g G e) es

def evalElt : Nat → Ctx → List Triple → List Sol → Elt → List Sol
  | 0, _, _, _, _ => []
  | n + 1, c, g, G, e =>
    match e with
    | .triple s v o => G.flatMap fun μ => evalTriple c g μ s v o
    | .union gs => joinS G (evalGroups n c g gs)
    | .optional gp _ =>
      let inner := evalElts n c g [[]] gp
      let fs := filtersOf gp
      G.flatMap fun a =>
        let bs := ((inner.filter (compat a)).map (merge a)).filter fun m =>
          fs.all fun f => evalExpr n c g m f == .true
        if bs.isEmpty then [a] else bs
    | .minus gp _ => minusS G (evalGroup n c g gp)
    | .graph nd gp _ =>
      match nd with
      | .iri s _ =>
        match resolveIri c.nt s with
        | .ok x =>
          match c.ds.named.lookup x with
          | some tr => joinS G (evalGroup n c tr gp)
          | none => []
        | .error _ => []
      | .var v _ =>
        let inner := c.ds.named.flatMap fun (cid, tr) =>
          (evalGroup n c tr gp).filterMap fun m => unify c m (.var v default) (.ref cid)
        joinS G inner
      | .lit .. => []
    | .filter _ => G

/-- A group from the empty solution: its patterns, then its filters over all of them. -/
def evalGroup : Nat → Ctx → List Triple → List Elt → List Sol
  | 0, _, _, _ => []
  | n + 1, c, g, gp =>
    (evalElts n c g [[]] gp).filter fun μ => (filtersOf gp).all fun f => evalExpr n c g μ f == .true

def evalGroups : Nat → Ctx → List Triple → List (List Elt) → List Sol
  | 0, _, _, _ => []
  | _, _, _, [] => []
  | n + 1, c, g, gp :: gps => evalGroup n c g gp ++ evalGroups n c g gps
end

mutual
/-- The fuel the reference evaluator needs for a filter, an element, the elements of a group. -/
def evE : Sparql.Expr → Nat
  | .or a b | .and a b => max (evE a) (evE b) + 1
  | .not e => evE e + 1
  | .cmp _ _ _ _ | .bound _ _ => 1
  | .exists _ g _ => evL g + 1
def evElt : Elt → Nat
  | .triple _ _ _ => 1
  | .union gs => evGs gs + 1
  | .optional g _ | .minus g _ | .graph _ g _ => evL g + 2
  | .filter e => evE e + 1
def evL : List Elt → Nat
  | [] => 1
  | e :: es => max (evElt e) (evL es) + 1
def evGs : List (List Elt) → Nat
  | [] => 0
  | g :: gs => max (evL g + 1) (evGs gs) + 1
end

/-- Fuel for the recursion over groups: at least 4096, and as much as the query needs. A group
takes one unit for each of its elements, so a long query can need more than 4096. -/
def evalFuel (q : Sparql.Query) : Nat := max 4096 (evL q.where_ + 1)

-- @tg: implements:: [[openspec:frontends#Reference evaluators]]
/-- The solutions of the query's pattern over the default graph, before projection and
modifiers (`Sparql.Ref.evalUnmodified`, design D7). -/
def evalUnmodified (c : Ctx) (q : Sparql.Query) : List Sol := evalGroup (evalFuel q) c c.ds.default q.where_

/-- The rows: each solution restricted to the projected variables, in order. -/
def evalRows (c : Ctx) (q : Sparql.Query) : List ResultRow :=
  (evalUnmodified c q).map fun μ => (projected q).map fun v => List.lookup v μ

end Metastrudel.Frontend.Sparql.Ref
