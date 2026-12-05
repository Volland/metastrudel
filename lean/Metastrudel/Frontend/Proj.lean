import Metastrudel.Datalog.Semantics

/-!
# Projections of a view for the front-ends

The RDF and property-graph projections of design D7 of `add-query-frontends`
([[tg.md/adr/0090-front-end-reference-semantics-by-projection]]): the view of one
scope as an RDF dataset or a property graph, used only to define and test a
front-end's meaning.

* One triple (s, p, o) per Link in the scope, with p the Link's declared type, so a
  link to a subtype of `p` is a `p` triple only when the reference reads it so.
* A typing triple (x, `rdf:type`, C) for each constant class `C` of the query and
  each Element x that is a member of the scope with derived type `C` (`ofBV`).
* A named graph for each Context that is a member of the scope, built with that
  Context as scope.
* A property-graph node for each Atom that is a member of the scope, a relationship
  for each Link in the scope between two nodes, a label for each derived type among
  the query's labels, and a property for each Value-object Link in the scope.
-/
namespace Metastrudel.Frontend

open Metastrudel
open Metastrudel.Datalog (ofBV)

/-- A predicate of the RDF projection: a Link's declared type, or `rdf:type`. -/
inductive RdfPred
  | link (t : Id)
  | typ
  deriving DecidableEq, Repr, Inhabited

structure Triple where
  s : Id
  p : RdfPred
  o : Term
  deriving DecidableEq, Repr, Inhabited

structure RdfDataset where
  default : List Triple
  /-- The named graphs: a member Context and its triples. -/
  named : List (Id × List Triple)
  deriving Repr

/-- One triple per Link in the scope, with its declared type. -/
def linkTriples (V : List Element) (s : Scope) : List Triple :=
  V.filterMap fun e =>
    if inScope V s e.id then e.link.map fun (sub, ob) => ⟨sub, .link e.type, ob⟩ else none

/-- A typing triple for each class and each member of the scope that has that derived type. -/
def typeTriples (V : List Element) (s : Scope) (classes : List Id) : List Triple :=
  classes.flatMap fun c =>
    (V.filter fun x => inScope V s x.id && ofBV V s (.ref x.id) c).map fun x => ⟨x.id, .typ, .ref c⟩

def triples (V : List Element) (s : Scope) (classes : List Id) : List Triple :=
  linkTriples V s ++ typeTriples V s classes

/-- The Contexts that are members of the scope. -/
def memberContexts (V : List Element) (s : Scope) : List Id :=
  ((V.filter fun e => PS.isContext V e.id && inScope V s e.id).map (·.id)).eraseDups

-- @tg: implements:: [[openspec:frontends#RDF projection]]
def rdfProj (V : List Element) (s : Scope) (classes : List Id) : RdfDataset :=
  ⟨triples V s classes, (memberContexts V s).map fun c => (c, triples V (.ctx c) classes)⟩

-- @tg: verifies:: [[openspec:frontends#RDF projection]] {level: proof}
/-- Each triple of the default graph comes from a member of the scope: a Link in the scope
with its declared type, or the typing of a member; and each named graph is a member Context
read as a scope of its own. -/
theorem rdfProj_member (V : List Element) (s : Scope) (classes : List Id) :
    (∀ t ∈ (rdfProj V s classes).default,
      (∃ e ∈ V, inScope V s e.id = true ∧ e.link = some (t.s, t.o) ∧ t.p = .link e.type) ∨
      (∃ x ∈ V, inScope V s x.id = true ∧ t.s = x.id ∧ t.p = .typ ∧ ∃ c ∈ classes, t.o = .ref c)) ∧
    (∀ c g, (c, g) ∈ (rdfProj V s classes).named →
      PS.isContext V c = true ∧ inScope V s c = true ∧ g = triples V (.ctx c) classes) := by
  constructor
  · intro t ht
    simp only [rdfProj, triples, List.mem_append, linkTriples, typeTriples, List.mem_filterMap,
      List.mem_flatMap, List.mem_map, List.mem_filter] at ht
    rcases ht with ⟨e, he, h⟩ | ⟨c, hc, x, ⟨hx, hxs⟩, rfl⟩
    · left
      by_cases hs : inScope V s e.id = true
      · simp only [hs, ite_true] at h
        obtain ⟨⟨sub, ob⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨e, he, hs, by simpa using hl, rfl⟩
      · simp [hs] at h
    · right
      simp only [Bool.and_eq_true] at hxs
      exact ⟨x, hx, hxs.1, rfl, rfl, c, hc, rfl⟩
  · intro c g hg
    simp only [rdfProj, List.mem_map] at hg
    obtain ⟨c', hc', hcg⟩ := hg
    simp only [Prod.mk.injEq] at hcg
    obtain ⟨rfl, rfl⟩ := hcg
    unfold memberContexts at hc'
    rw [List.mem_eraseDups, List.mem_map] at hc'
    obtain ⟨e, he, rfl⟩ := hc'
    obtain ⟨_, hb⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at hb
    exact ⟨hb.1, hb.2, rfl⟩

/-! ## The property graph -/

structure Rel where
  id : Id
  ty : Id
  src : Id
  dst : Id
  deriving DecidableEq, Repr, Inhabited

structure PropertyGraph where
  nodes : List Id
  rels : List Rel
  /-- The labels of a node: the derived types among the query's labels. -/
  labels : List (Id × List Id)
  /-- The properties: (element, key, Value). -/
  props : List (Id × Id × Value)
  deriving Repr

def pgNodes (V : List Element) (s : Scope) : List Id :=
  (V.filter fun e => e.isAtom && inScope V s e.id).map (·.id)

def pgRels (V : List Element) (s : Scope) : List Rel :=
  let ns := pgNodes V s
  V.filterMap fun e =>
    if inScope V s e.id then
      match e.link with
      | some (sub, .ref ob) =>
        if ns.contains sub && ns.contains ob then some ⟨e.id, e.type, sub, ob⟩ else none
      | _ => none
    else none

def pgLabels (V : List Element) (s : Scope) (labels : List Id) : List (Id × List Id) :=
  (pgNodes V s).map fun n => (n, labels.filter fun l => ofBV V s (.ref n) l)

def pgProps (V : List Element) (s : Scope) : List (Id × Id × Value) :=
  V.filterMap fun e =>
    if inScope V s e.id then
      match e.link with
      | some (sub, .val v) => some (sub, e.type, v)
      | _ => none
    else none

-- @tg: implements:: [[openspec:frontends#Property-graph projection]]
def pgProj (V : List Element) (s : Scope) (labels : List Id) : PropertyGraph :=
  ⟨pgNodes V s, pgRels V s, pgLabels V s labels, pgProps V s⟩

-- @tg: verifies:: [[openspec:frontends#Property-graph projection]] {level: proof}
/-- Nodes are the Atoms that are members of the scope, a relationship is a Link in the scope
between two nodes with its declared type, and a property is a Value-object Link in the scope. -/
theorem pgProj_member (V : List Element) (s : Scope) (labels : List Id) :
    (∀ n ∈ (pgProj V s labels).nodes, ∃ e ∈ V, e.id = n ∧ e.isAtom = true ∧ inScope V s n = true) ∧
    (∀ r ∈ (pgProj V s labels).rels, ∃ e ∈ V, e.id = r.id ∧ inScope V s e.id = true ∧
      e.link = some (r.src, .ref r.dst) ∧ r.ty = e.type ∧
      r.src ∈ (pgProj V s labels).nodes ∧ r.dst ∈ (pgProj V s labels).nodes) ∧
    (∀ p ∈ (pgProj V s labels).props, ∃ e ∈ V, inScope V s e.id = true ∧
      e.link = some (p.1, .val p.2.2) ∧ p.2.1 = e.type) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [pgProj, pgNodes, List.mem_map, List.mem_filter, Bool.and_eq_true] at hn
    obtain ⟨e, ⟨he, hat, hs⟩, rfl⟩ := hn
    exact ⟨e, he, rfl, hat, hs⟩
  · intro r hr
    simp only [pgProj, pgRels, List.mem_filterMap] at hr
    obtain ⟨e, he, h⟩ := hr
    by_cases hs : inScope V s e.id = true
    · simp only [hs, ite_true] at h
      cases hl : e.link with
      | none => simp [hl] at h
      | some l =>
        obtain ⟨sub, ob⟩ := l
        cases ob with
        | val v => simp [hl] at h
        | ref d =>
          simp only [hl] at h
          by_cases hc : (pgNodes V s).contains sub && (pgNodes V s).contains d
          · simp only [hc, ite_true, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
            exact ⟨e, he, rfl, hs, hl, rfl, by simpa [pgProj] using hc.1, by simpa [pgProj] using hc.2⟩
          · rw [if_neg hc] at h
            cases h
    · simp [hs] at h
  · intro p hp
    simp only [pgProj, pgProps, List.mem_filterMap] at hp
    obtain ⟨e, he, h⟩ := hp
    by_cases hs : inScope V s e.id = true
    · simp only [hs, ite_true] at h
      cases hl : e.link with
      | none => simp [hl] at h
      | some l =>
        obtain ⟨sub, ob⟩ := l
        cases ob with
        | ref d => simp [hl] at h
        | val v =>
          simp only [hl, Option.some.injEq] at h
          subst h
          exact ⟨e, he, hs, hl, rfl⟩
    · simp [hs] at h

/-! ## The projection scenarios -/

namespace ProjExamples

def el (i h t : Nat) (link : Option (Nat × Term)) : Element :=
  ⟨⟨i⟩, ⟨h⟩, ⟨t⟩, link.map (fun (a, o) => (⟨a⟩, o)), default, default⟩

-- team42 (id 42) and team7 (id 7) are Contexts; alice 100 and bob 101 live in team42; dave 103
-- in team7. knows is type 60, name type 61, friend type 62.
def ctx42 : Element := el 42 1 10 none
def ctx7 : Element := el 7 1 10 none
def alice : Element := el 100 42 50 none
def bob : Element := el 101 42 50 none
def dave : Element := el 103 7 50 none

def sc42 : Scope := .ctx ⟨42⟩

-- Links outside the scope are invisible: a name Link on alice homed in team7.
def viewA : List Element := [ctx42, ctx7, alice, el 200 7 61 (some (100, .val (.int 1)))]

-- @tg: verifies:: [[openspec:frontends#RDF projection#Links outside the scope are invisible]] {level: unit}
#guard (linkTriples viewA sc42).isEmpty

-- One triple per Link, with its declared type.
def viewB : List Element := [ctx42, alice, bob, el 201 42 62 (some (100, .ref ⟨101⟩))]

-- @tg: verifies:: [[openspec:frontends#RDF projection#One triple per Link]] {level: unit}
#guard linkTriples viewB sc42 == [⟨⟨100⟩, .link ⟨62⟩, .ref ⟨101⟩⟩]

-- A knows Link from alice (team42) to dave (team7): a triple, but no relationship.
def viewC : List Element := [ctx42, ctx7, alice, dave, el 202 42 60 (some (100, .ref ⟨103⟩))]

-- @tg: verifies:: [[openspec:frontends#Property-graph projection#Link to an outside Atom is not a relationship]] {level: unit}
#guard linkTriples viewC sc42 == [⟨⟨100⟩, .link ⟨60⟩, .ref ⟨103⟩⟩]
#guard (pgProj viewC sc42 []).nodes == [⟨100⟩]
#guard (pgProj viewC sc42 []).rels.isEmpty

-- a Link between two members is a relationship, typed by its declared type; a Value-object
-- Link is a property
def viewD : List Element :=
  [ctx42, alice, bob, el 201 42 62 (some (100, .ref ⟨101⟩)), el 204 42 61 (some (100, .val (.int 5)))]
#guard (pgProj viewD sc42 []).rels == [⟨⟨201⟩, ⟨62⟩, ⟨100⟩, ⟨101⟩⟩]
#guard (pgProj viewD sc42 []).props == [(⟨100⟩, ⟨61⟩, .int 5)]

-- Contexts that are members of the scope are the named graphs
#guard (memberContexts [ctx42, ctx7, alice] .all) == [⟨42⟩, ⟨7⟩]
#guard (memberContexts [ctx42, ctx7, alice] sc42) == []

end ProjExamples

end Metastrudel.Frontend
