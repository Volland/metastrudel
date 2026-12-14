import Lean
import Metastrudel.Cert.Base

/-!
# The Certificate statement: facts in the Frame, `mkEdb` and `mkStatement`

Design D8 of `add-certified-checking` (task 4.2, [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]).
`Holds` says what a fact means in a Frame; `factsIn` checks every listed fact against it
(`factsIn_iff`). `mkEdb` builds, from the listed facts alone, the Lean declaration of the
inductive `Edb : Fact → Prop` with one constructor per fact, and `mkStatement` the Prop
`Holds_p Edb M s` that the Certificate proves. Both are total and pinned by golden vectors; their
one semantic property is `mkEdb_ctors`.

The names of the judgment `Holds_p` and of the constants an exported signature uses are fixed
by lean-elpi's LF export (task 4.3); `holdsConst` is the one place that names them here.
-/
namespace Metastrudel
namespace Cert

open Typing Lean Check

/-! ## What a fact means in a Frame -/

/-- The fact holds in the Frame `f`. -/
def Holds (f : Frame) : Fact → Prop
  | .el i h t => ∃ x ∈ f, x.id = i ∧ x.home = h ∧ x.type = t ∧ x.link = none
  | .link i h t s o => ∃ x ∈ f, x.id = i ∧ x.home = h ∧ x.type = t ∧ x.link = some (s, o)
  | .member c e => memberB (f.map FrameEl.toElement) c e = true
  | .cmp op a b => Eval.cmp op (.val a) (.val b) = true

def holdsB (f : Frame) : Fact → Bool
  | .el i h t => f.any fun x => x.id == i && x.home == h && x.type == t && x.link == none
  | .link i h t s o => f.any fun x => x.id == i && x.home == h && x.type == t && x.link == some (s, o)
  | .member c e => memberB (f.map FrameEl.toElement) c e
  | .cmp op a b => Eval.cmp op (.val a) (.val b)

theorem holdsB_iff {f : Frame} {x : Fact} : holdsB f x = true ↔ Holds f x := by
  cases x <;> simp [holdsB, Holds, List.any_eq_true, and_assoc]

def FactsIn (f : Frame) (c : Certificate) : Prop := ∀ x ∈ c.facts, Holds f x

def factsIn (f : Frame) (c : Certificate) : Bool := c.facts.all (holdsB f)

-- @tg: verifies:: [[openspec:certified-checking#Certificate statement]] {level: proof}
theorem factsIn_iff {f : Frame} {c : Certificate} : factsIn f c = true ↔ FactsIn f c := by
  simp [factsIn, FactsIn, List.all_eq_true, holdsB_iff]

/-! ## The Edb declaration -/

def factTy : Expr := mkConst ``Fact
def edbName : Name := `Metastrudel.Cert.Edb

def natE (n : Nat) : Expr := mkRawNatLit n

def intE (i : Int) : Expr :=
  if 0 ≤ i then mkApp (mkConst ``Int.ofNat) (natE i.toNat)
  else mkApp (mkConst ``Int.negSucc) (natE (-i - 1).toNat)

def idE (i : Id) : Expr := mkApp (mkConst ``Id.mk) (natE i.raw)

def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [levelZero]) ty x acc)
    (mkApp (mkConst ``List.nil [levelZero]) ty)

def bytesE (b : List UInt8) : Expr :=
  listE (mkConst ``UInt8) (b.map fun x => mkApp (mkConst ``UInt8.ofNat) (natE x.toNat))

def valueE : Value → Expr
  | .bool b => mkApp (mkConst ``Value.bool) (mkConst (if b then ``Bool.true else ``Bool.false))
  | .int i => mkApp (mkConst ``Value.int) (intE i)
  | .dec m s => mkApp2 (mkConst ``Value.dec) (intE m) (natE s)
  | .str b => mkApp (mkConst ``Value.str) (bytesE b)
  | .bytes b => mkApp (mkConst ``Value.bytes) (bytesE b)
  | .time t => mkApp (mkConst ``Value.time) (intE t)
  | .duration d => mkApp (mkConst ``Value.duration) (intE d)
  | .iri b => mkApp (mkConst ``Value.iri) (bytesE b)

def termE : Term → Expr
  | .ref i => mkApp (mkConst ``Term.ref) (idE i)
  | .val v => mkApp (mkConst ``Term.val) (valueE v)

def cmpE : Eval.CmpOp → Expr
  | .eq => mkConst ``Eval.CmpOp.eq | .ne => mkConst ``Eval.CmpOp.ne
  | .lt => mkConst ``Eval.CmpOp.lt | .le => mkConst ``Eval.CmpOp.le

/-- The fact as a term of type `Fact`. -/
def factE : Fact → Expr
  | .el a b c => mkApp3 (mkConst ``Fact.el) (idE a) (idE b) (idE c)
  | .link a b c d o => mkApp5 (mkConst ``Fact.link) (idE a) (idE b) (idE c) (idE d) (termE o)
  | .member a b => mkApp2 (mkConst ``Fact.member) (idE a) (idE b)
  | .cmp op x y => mkApp3 (mkConst ``Fact.cmp) (cmpE op) (valueE x) (valueE y)

/-- The constructor of the `i`-th fact: `Edb.f<i> : Edb <fact>`. -/
def factCtor (i : Nat) (x : Fact) : Constructor :=
  { name := edbName ++ Name.mkSimple s!"f{i}", type := mkApp (mkConst edbName) (factE x) }

/-- The declaration `inductive Edb : Fact → Prop`, one constructor per listed fact, in order. -/
def mkEdb (fs : List Fact) : Declaration :=
  .inductDecl [] 0
    [{ name := edbName, type := mkForall `a .default factTy (mkSort levelZero),
       ctors := fs.mapIdx factCtor }] false

/-- The constructors of an inductive declaration. -/
def ctorsOf : Declaration → List Constructor
  | .inductDecl _ _ types _ => types.flatMap (·.ctors)
  | _ => []

-- @tg: verifies:: [[openspec:certified-checking#Certificate statement]] {level: proof}
/-- The constructors of `mkEdb fs` are exactly the facts, in order. -/
theorem mkEdb_ctors (fs : List Fact) : ctorsOf (mkEdb fs) = fs.mapIdx factCtor := by
  simp [mkEdb, ctorsOf]

/-- The namespace of the exported signature of a checking predicate (`Elpi/LF.lean`'s `sigName`,
capitalised by the export). -/
def exportNs : Name := `Mscert

/-- The exported judgment of the checking predicate `p`: the family `holds_<p>` of its LF signature. -/
def holdsConst (p : Id) : Expr := mkConst (exportNs ++ Name.mkSimple s!"Holds_{p.raw}")

/-- The Prop the Certificate proves: the judgment of the checking predicate for the Context and
the subject of its obligation (a checking predicate takes `(ctx : id) (subject : term)`). The facts
are not part of it: the exported rules premise the fact judgment `Edb`, which `mkEdb` defines
from the listed facts. -/
def mkStatement (c : Certificate) : Expr :=
  mkApp2 (holdsConst c.ob.pred) (idE c.ob.ctx) (termE c.ob.subject)

/-! ## Printing, for the golden vectors -/

/-- A deterministic text of the Exprs `mkEdb` and `mkStatement` build (constants, applications,
literals, binders over a sort). -/
partial def exprStr : Expr → String
  | .const n _ => n.toString
  | .app f a => s!"({exprStr f} {exprStr a})"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => s.quote
  | .sort _ => "Prop"
  | .forallE n t b _ => s!"(∀ {n} : {exprStr t}, {exprStr b})"
  | _ => "?"

def ctorStr (c : Constructor) : String := s!"{c.name} : {exprStr c.type}"

/-! ## Scenarios -/

namespace EdbTests

def fr : Frame :=
  [⟨⟨10⟩, ⟨1⟩, ⟨2⟩, none, ⟨0, none⟩⟩, ⟨⟨11⟩, ⟨1⟩, ⟨3⟩, some (⟨10⟩, .val (.int 4)), ⟨0, none⟩⟩]

def c (fs : List Fact) : Certificate :=
  { ob := ⟨⟨1⟩, .offline 10, ⟨1⟩, ⟨10⟩, .ref ⟨10⟩, ⟨2⟩⟩, judgedAt := 5, frameDigest := [], facts := fs,
    decls := [], proof := [] }

-- facts about Elements of the Frame hold
#guard factsIn fr (c [.el ⟨10⟩ ⟨1⟩ ⟨2⟩, .link ⟨11⟩ ⟨1⟩ ⟨3⟩ ⟨10⟩ (.val (.int 4)), .member ⟨1⟩ ⟨10⟩,
  .cmp .lt (.int 1) (.int 2)])
-- Fact outside the judging view: an Element the Frame does not list
#guard !factsIn fr (c [.el ⟨99⟩ ⟨1⟩ ⟨2⟩])
-- a fact with a wrong field does not hold
#guard !factsIn fr (c [.el ⟨10⟩ ⟨1⟩ ⟨3⟩]) && !factsIn fr (c [.cmp .lt (.int 2) (.int 1)])
-- the constructors are the facts, one each, in order
#guard (ctorsOf (mkEdb (c []).facts)).isEmpty
#guard (ctorsOf (mkEdb [.el ⟨1⟩ ⟨2⟩ ⟨3⟩, .member ⟨4⟩ ⟨5⟩])).map ctorStr ==
  ["Metastrudel.Cert.Edb.f0 : (Metastrudel.Cert.Edb (((Metastrudel.Cert.Fact.el (Metastrudel.Id.mk 1)) (Metastrudel.Id.mk 2)) (Metastrudel.Id.mk 3)))",
   "Metastrudel.Cert.Edb.f1 : (Metastrudel.Cert.Edb ((Metastrudel.Cert.Fact.member (Metastrudel.Id.mk 4)) (Metastrudel.Id.mk 5)))"]

end EdbTests


/-! ## Golden cases

`metastrudel-ref gen` writes these to `testvectors/v1/certified-checking/cert-base/golden.json`:
the Certificate bytes, the constructors `mkEdb` builds and the statement `mkStatement` builds. -/

namespace Golden

def ob : Obligation := ⟨⟨70001⟩, .offline 1000, ⟨70002⟩, ⟨70003⟩, .val (.str "x".toUTF8.toList), ⟨70004⟩⟩

def cert (fs : List Fact) : Certificate :=
  { ob, judgedAt := 10, frameDigest := List.replicate 32 7, facts := fs, decls := [1, 2, 3], proof := [4, 5] }

def cases : List (String × Certificate) :=
  [("no-facts", cert []),
   ("every-kind", cert [.el ⟨1⟩ ⟨2⟩ ⟨3⟩, .link ⟨4⟩ ⟨5⟩ ⟨6⟩ ⟨7⟩ (.ref ⟨8⟩), .link ⟨4⟩ ⟨5⟩ ⟨6⟩ ⟨7⟩ (.val (.int (-3))),
     .member ⟨9⟩ ⟨10⟩, .cmp .lt (.int 1) (.int 2), .cmp .eq (.str [97]) (.str [97])]),
   ("values", cert [.cmp .le (.dec 25 1) (.dec 3 0), .cmp .ne (.bool true) (.bool false),
     .cmp .lt (.time (-1)) (.time 1), .cmp .eq (.iri [104]) (.bytes [0, 255])])]

end Golden

end Cert
end Metastrudel
