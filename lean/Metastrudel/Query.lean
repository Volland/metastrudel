import Metastrudel.Vocab
import Metastrudel.Identity

/-!
# The canonical query AST

Design D3 of the query codec ([[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]]).
A stored query decodes to exactly one `Program`: variables are numbered by
binding order within each outermost clause, constants are ids, and Values are
kernel Values. Library predicates and function symbols are ids too, computed
with the same hash `H` as `encode` (`localId`), so the locals list ties them
back to their names.

* `Normal`: the numbering is canonical.
* `Encodable`: the codec can store the program faithfully.
* `LocalsOk`: the locals list names exactly the library predicates and symbols
  the program uses, in order of first occurrence.

Every codec law is stated under `Good := Normal ∧ Encodable ∧ LocalsOk`.
The hash is a parameter `H : Bytes → Bytes`, as in the kernel.
-/
namespace Metastrudel.Query

/-- A Match slot: a variable, a constant, or (object slot only) a Value. -/
inductive Slot
  | var (i : Nat)
  | const (x : Id)
  | val (v : Value)
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive Shape
  | atom
  | link
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A Match: up to five slots, an exact (`q:type`) or subtype-closed (`q:isa`)
type slot, and an optional shape ([[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]). -/
structure MatchPat where
  id : Option Slot
  home : Option Slot
  ty : Option Slot
  subject : Option Slot
  object : Option Slot
  /-- `ty` is stored in `q:isa` -/
  withSubtypes : Bool
  shape : Option Shape
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive Term
  | var (i : Nat)
  | const (x : Id)
  | val (v : Value)
  | app (f : Id) (args : List Term)
  | lam (binder : Nat) (body : Term)
  deriving Repr, Inhabited

mutual
inductive Goal
  | match_ (m : MatchPat)
  | call (pred : Id) (args : List Term)
  | or (l r : List Goal)
  | not (body : List Goal)
  | pi (binder : Nat) (body : List Goal)
  | sigma (binder : Nat) (body : List Goal)
  | hyp (assume : List Clause) (body : List Goal)
  | within (scope : Slot) (body : List Goal)
/-- A clause `pred args :- body` (a program clause or an assumed clause). -/
inductive Clause
  | mk (pred : Id) (args : List Term) (body : List Goal)
end

deriving instance Repr for Goal
deriving instance Repr for Clause

instance : Inhabited Goal := ⟨.not []⟩
instance : Inhabited Clause := ⟨.mk default [] []⟩

/-! `DecidableEq` is written out: the deriving handler does not cover nested
inductives. -/

mutual
def Term.decEq : (a b : Term) → Decidable (a = b)
  | .var i, .var j => if h : i = j then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .const x, .const y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .val v, .val w => if h : v = w then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .app f as, .app g bs =>
    if h : f = g then
      match Term.decEqL as bs with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .lam b t, .lam c u =>
    if h : b = c then
      match Term.decEq t u with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .var _, .const _ | .var _, .val _ | .var _, .app _ _ | .var _, .lam _ _
  | .const _, .var _ | .const _, .val _ | .const _, .app _ _ | .const _, .lam _ _
  | .val _, .var _ | .val _, .const _ | .val _, .app _ _ | .val _, .lam _ _
  | .app _ _, .var _ | .app _ _, .const _ | .app _ _, .val _ | .app _ _, .lam _ _
  | .lam _ _, .var _ | .lam _ _, .const _ | .lam _ _, .val _ | .lam _ _, .app _ _ =>
    isFalse (by intro e; cases e)
def Term.decEqL : (a b : List Term) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | t :: ts, u :: us =>
    match Term.decEq t u, Term.decEqL ts us with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
end

instance : DecidableEq Term := Term.decEq

/-- Equal heads and equal parts, as one decision. -/
private def both {p q : Prop} (a : Decidable p) (b : Decidable q) : Decidable (p ∧ q) :=
  match a, b with
  | isTrue h, isTrue h' => isTrue ⟨h, h'⟩
  | isFalse h, _ => isFalse (fun e => h e.1)
  | _, isFalse h' => isFalse (fun e => h' e.2)

mutual
def Goal.decEq : (a b : Goal) → Decidable (a = b)
  | .match_ m, .match_ n => if h : m = n then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .call p as, .call q bs =>
    match both (decEq p q) (Term.decEqL as bs) with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .or l r, .or l' r' =>
    match both (Goal.decEqL l l') (Goal.decEqL r r') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .not b, .not b' =>
    match Goal.decEqL b b' with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .pi x b, .pi y b' =>
    match both (decEq x y) (Goal.decEqL b b') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .sigma x b, .sigma y b' =>
    match both (decEq x y) (Goal.decEqL b b') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .hyp a b, .hyp a' b' =>
    match both (Clause.decEqL a a') (Goal.decEqL b b') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .within s b, .within s' b' =>
    match both (decEq s s') (Goal.decEqL b b') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .match_ _, .call _ _
  | .match_ _, .or _ _
  | .match_ _, .not _
  | .match_ _, .pi _ _
  | .match_ _, .sigma _ _
  | .match_ _, .hyp _ _
  | .match_ _, .within _ _
  | .call _ _, .match_ _
  | .call _ _, .or _ _
  | .call _ _, .not _
  | .call _ _, .pi _ _
  | .call _ _, .sigma _ _
  | .call _ _, .hyp _ _
  | .call _ _, .within _ _
  | .or _ _, .match_ _
  | .or _ _, .call _ _
  | .or _ _, .not _
  | .or _ _, .pi _ _
  | .or _ _, .sigma _ _
  | .or _ _, .hyp _ _
  | .or _ _, .within _ _
  | .not _, .match_ _
  | .not _, .call _ _
  | .not _, .or _ _
  | .not _, .pi _ _
  | .not _, .sigma _ _
  | .not _, .hyp _ _
  | .not _, .within _ _
  | .pi _ _, .match_ _
  | .pi _ _, .call _ _
  | .pi _ _, .or _ _
  | .pi _ _, .not _
  | .pi _ _, .sigma _ _
  | .pi _ _, .hyp _ _
  | .pi _ _, .within _ _
  | .sigma _ _, .match_ _
  | .sigma _ _, .call _ _
  | .sigma _ _, .or _ _
  | .sigma _ _, .not _
  | .sigma _ _, .pi _ _
  | .sigma _ _, .hyp _ _
  | .sigma _ _, .within _ _
  | .hyp _ _, .match_ _
  | .hyp _ _, .call _ _
  | .hyp _ _, .or _ _
  | .hyp _ _, .not _
  | .hyp _ _, .pi _ _
  | .hyp _ _, .sigma _ _
  | .hyp _ _, .within _ _
  | .within _ _, .match_ _
  | .within _ _, .call _ _
  | .within _ _, .or _ _
  | .within _ _, .not _
  | .within _ _, .pi _ _
  | .within _ _, .sigma _ _
  | .within _ _, .hyp _ _ =>
    isFalse (by intro e; cases e)
def Goal.decEqL : (a b : List Goal) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | g :: gs, g' :: gs' =>
    match both (Goal.decEq g g') (Goal.decEqL gs gs') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
def Clause.decEq : (a b : Clause) → Decidable (a = b)
  | .mk p as b, .mk p' as' b' =>
    match both (decEq p p') (both (Term.decEqL as as') (Goal.decEqL b b')) with
    | isTrue ⟨h, h', h''⟩ => isTrue (h ▸ h' ▸ h'' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
def Clause.decEqL : (a b : List Clause) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | c :: cs, c' :: cs' =>
    match both (Clause.decEq c c') (Clause.decEqL cs cs') with
    | isTrue ⟨h, h'⟩ => isTrue (h ▸ h' ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
end

instance : DecidableEq Goal := Goal.decEq
instance : DecidableEq Clause := Clause.decEq

namespace Clause
def pred : Clause → Id | mk p _ _ => p
def args : Clause → List Term | mk _ a _ => a
def body : Clause → List Goal | mk _ _ b => b
end Clause

structure Program where
  clauses : List Clause
  deriving DecidableEq, Repr, Inhabited

/-- A library-local node: a predicate (name, arity) or a function symbol. -/
inductive Local
  | pred (name : String) (arity : Nat)
  | sym (name : String)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- One space-separated name list per program clause (design D7). -/
abbrev Hints := List String

/-! ## Binding order -/

/-- A variable event in traversal order: a use of index `i`, or a binder `i`. -/
inductive Ev
  | use (i : Nat)
  | bind (i : Nat)
  deriving DecidableEq, Repr

def Slot.evs : Slot → List Ev
  | .var i => [.use i]
  | _ => []

def optEvs : Option Slot → List Ev
  | some s => s.evs
  | none => []

def MatchPat.evs (m : MatchPat) : List Ev :=
  optEvs m.id ++ optEvs m.home ++ optEvs m.ty ++ optEvs m.subject ++ optEvs m.object

mutual
def Term.evs : Term → List Ev
  | .var i => [.use i]
  | .const _ | .val _ => []
  | .app _ args => Term.evsL args
  | .lam b t => .bind b :: Term.evs t
def Term.evsL : List Term → List Ev
  | [] => []
  | t :: ts => Term.evs t ++ Term.evsL ts
end

mutual
/-- The events of a goal: its parts in field order. -/
def Goal.evs : Goal → List Ev
  | .match_ m => m.evs
  | .call _ args => Term.evsL args
  | .or l r => Goal.evsL l ++ Goal.evsL r
  | .not b => Goal.evsL b
  | .pi x b | .sigma x b => .bind x :: Goal.evsL b
  | .hyp a b => Clause.evsL a ++ Goal.evsL b
  | .within s b => s.evs ++ Goal.evsL b
def Goal.evsL : List Goal → List Ev
  | [] => []
  | g :: gs => Goal.evs g ++ Goal.evsL gs
/-- The events of a clause: head arguments, then goals in order. -/
def Clause.evs : Clause → List Ev
  | .mk _ args body => Term.evsL args ++ Goal.evsL body
def Clause.evsL : List Clause → List Ev
  | [] => []
  | c :: cs => Clause.evs c ++ Clause.evsL cs
end

-- @tg: implements:: [[decisions#Variable numbering and hints]]
/-- The binding sites of an event list: every binder where it stands, and
every other variable at its first occurrence. -/
def sites (es : List Ev) : List Nat :=
  es.foldl (fun acc e => match e with
    | .bind i => acc ++ [i]
    | .use i => if acc.contains i then acc else acc ++ [i]) []

mutual
def Goal.subtypesOk : Goal → Bool
  | .match_ m => !m.withSubtypes || m.ty.isSome
  | .call _ _ => true
  | .or l r => Goal.subtypesOkL l && Goal.subtypesOkL r
  | .not b | .pi _ b | .sigma _ b | .within _ b => Goal.subtypesOkL b
  | .hyp a b => Clause.subtypesOkL a && Goal.subtypesOkL b
def Goal.subtypesOkL : List Goal → Bool
  | [] => true
  | g :: gs => Goal.subtypesOk g && Goal.subtypesOkL gs
def Clause.subtypesOk : Clause → Bool
  | .mk _ _ body => Goal.subtypesOkL body
def Clause.subtypesOkL : List Clause → Bool
  | [] => true
  | c :: cs => Clause.subtypesOk c && Clause.subtypesOkL cs
end

/-- A clause is normal when its binding sites are exactly `0, 1, …, n-1` and
every subtype-closed Match has a type slot. -/
def Clause.Normal (c : Clause) : Prop :=
  sites c.evs = List.range (sites c.evs).length ∧ c.subtypesOk = true

def Program.Normal (q : Program) : Prop := ∀ c ∈ q.clauses, c.Normal

def Clause.isNormal (c : Clause) : Bool :=
  sites c.evs == List.range (sites c.evs).length && c.subtypesOk

def Program.isNormal (q : Program) : Bool := q.clauses.all Clause.isNormal

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}
theorem isNormal_iff (q : Program) : q.isNormal = true ↔ q.Normal := by
  simp [Program.isNormal, Program.Normal, Clause.isNormal, Clause.Normal]

/-! ## Node ids

Every node is a content-addressed atom of home `h`, keyed by its key Links
(design D2). Positions are 1-based. -/

def posE (n : Nat) : KeyEntry := ⟨Q.pos, .val (.int n), []⟩
def refE (t x : Id) : KeyEntry := ⟨t, .ref x, []⟩
def refAt (t x : Id) (n : Nat) : KeyEntry := ⟨t, .ref x, [posE n]⟩

/-- `[(x, 1), (y, 2), …]`. -/
def numbered {α} (l : List α) : List (α × Nat) := l.zipIdx 1

def strV (s : String) : Value := .str s.toUTF8.toList

/-- The id of the `q:Pred` or `q:Sym` node of a local in home `h`. -/
def localId (H : Bytes → Bytes) (h : Id) : Local → Id
  | .pred n k => contentId H h Q.Pred [⟨Q.symbol, .val (strV n), []⟩, ⟨Q.arity, .val (.int k), []⟩]
  | .sym n => contentId H h Q.Sym [⟨Q.symbol, .val (strV n), []⟩]

def varId (H : Bytes → Bytes) (h : Id) (i : Nat) : Id :=
  contentId H h Q.Var [⟨Q.index, .val (.int i), []⟩]

-- @tg: implements:: [[openspec:query-codec#Query references pin their targets]]
def constId (H : Bytes → Bytes) (h : Id) (x : Id) : Id :=
  contentId H h Q.Const [refE Q.target x]

/-- The object of a term-carrying key Link: a node id, or a Value. -/
def slotObj (H : Bytes → Bytes) (h : Id) : Slot → Metastrudel.Term
  | .var i => .ref (varId H h i)
  | .const x => .ref (constId H h x)
  | .val v => .val v

def Shape.id : Shape → Id
  | .atom => 32901
  | .link => 32902

-- @tg: implements:: [[openspec:query-codec#Stored queries are queryable]]
def MatchPat.entries (H : Bytes → Bytes) (h : Id) (m : MatchPat) : List KeyEntry :=
  let e (t : Id) : Option Slot → List KeyEntry
    | some s => [⟨t, slotObj H h s, []⟩]
    | none => []
  e Q.id_ m.id ++ e Q.home_ m.home ++ e (if m.withSubtypes then Q.isa else Q.type_) m.ty ++
    e Q.subject m.subject ++ e Q.object m.object ++
    (match m.shape with | some s => [refE Q.shape s.id] | none => [])

mutual
def termObj (H : Bytes → Bytes) (h : Id) : Term → Metastrudel.Term
  | .var i => .ref (varId H h i)
  | .const x => .ref (constId H h x)
  | .val v => .val v
  | .app f args => .ref (contentId H h Q.App (refE Q.fun_ f :: argEntries H h 1 args))
  | .lam b t => .ref (contentId H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩])
/-- The `q:arg` entries of an argument list, positions from `n`. -/
def argEntries (H : Bytes → Bytes) (h : Id) (n : Nat) : List Term → List KeyEntry
  | [] => []
  | t :: ts => ⟨Q.arg, termObj H h t, [posE n]⟩ :: argEntries H h (n + 1) ts
end

mutual
def goalId (H : Bytes → Bytes) (h : Id) : Goal → Id
  | .match_ m => contentId H h Q.Match (m.entries H h)
  | .call p args => contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)
  | .or l r => contentId H h Q.Or
      [refE Q.left (contentId H h Q.And (bodyEntries H h 1 l)),
       refE Q.right (contentId H h Q.And (bodyEntries H h 1 r))]
  | .not b => contentId H h Q.Not (bodyEntries H h 1 b)
  | .pi x b => contentId H h Q.Pi (refE Q.binder (varId H h x) :: bodyEntries H h 1 b)
  | .sigma x b => contentId H h Q.Sigma (refE Q.binder (varId H h x) :: bodyEntries H h 1 b)
  | .hyp a b => contentId H h Q.Hyp (assumeEntries H h 1 a ++ bodyEntries H h 1 b)
  | .within s b => contentId H h Q.Within (⟨Q.scope, slotObj H h s, []⟩ :: bodyEntries H h 1 b)
/-- The `q:body` entries of a goal list, positions from `n`. -/
def bodyEntries (H : Bytes → Bytes) (h : Id) (n : Nat) : List Goal → List KeyEntry
  | [] => []
  | g :: gs => refAt Q.body (goalId H h g) n :: bodyEntries H h (n + 1) gs
/-- The `q:assume` entries of assumed clauses, positions from `n`. -/
def assumeEntries (H : Bytes → Bytes) (h : Id) (n : Nat) : List Clause → List KeyEntry
  | [] => []
  | c :: cs => refAt Q.assume (clauseNodeId H h Q.HypClause c) n :: assumeEntries H h (n + 1) cs
/-- A clause node of type `t` (`q:Clause` or `q:HypClause`). -/
def clauseNodeId (H : Bytes → Bytes) (h : Id) (t : Id) : Clause → Id
  | .mk p args body =>
    contentId H h t (refE Q.head (contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)) ::
      bodyEntries H h 1 body)
end

-- @tg: implements:: [[decisions#Query node shapes]]
/-- The id of the `q:Clause` node of a program clause in home `h`. -/
def clauseId (H : Bytes → Bytes) (h : Id) (c : Clause) : Id := clauseNodeId H h Q.Clause c

/-! ## Referenced ids -/

mutual
def Term.refs : Term → List Id
  | .var _ | .val _ => []
  | .const x => [x]
  | .app f args => f :: Term.refsL args
  | .lam _ t => Term.refs t
def Term.refsL : List Term → List Id
  | [] => []
  | t :: ts => Term.refs t ++ Term.refsL ts
end

def Slot.refs : Slot → List Id
  | .const x => [x]
  | _ => []

mutual
/-- The ids a goal refers to, in traversal order. -/
def Goal.refs : Goal → List Id
  | .match_ m => [m.id, m.home, m.ty, m.subject, m.object].flatMap fun
      | some s => s.refs
      | none => []
  | .call p args => p :: Term.refsL args
  | .or l r => Goal.refsL l ++ Goal.refsL r
  | .not b | .pi _ b | .sigma _ b => Goal.refsL b
  | .hyp a b => Clause.refsL a ++ Goal.refsL b
  | .within s b => s.refs ++ Goal.refsL b
def Goal.refsL : List Goal → List Id
  | [] => []
  | g :: gs => Goal.refs g ++ Goal.refsL gs
def Clause.refs : Clause → List Id
  | .mk p args body => p :: Term.refsL args ++ Goal.refsL body
def Clause.refsL : List Clause → List Id
  | [] => []
  | c :: cs => Clause.refs c ++ Clause.refsL cs
end

def Program.refs (q : Program) : List Id := Clause.refsL q.clauses

/-! ## Encodable programs -/

/-- The nesting bound of terms, goals and clauses. -/
def maxDepth : Nat := 4096

def builtinArity : List (Id × Nat) :=
  [(32896, 0), (32897, 0), (32898, 3),
   (32903, 2), (32904, 2), (32905, 2), (32906, 2), (32907, 2), (32908, 2), (32909, 2)]

/-- `q.answer`, the head of an ad-hoc goal. -/
def answer : Id := 32899

def u32Ok (n : Nat) : Bool := n < 2 ^ 32

/-- The check of every term position: no Value inside a compound, every Value
in bounds, every number and length below `2^32`, nesting at most `d`. -/
def Term.ok : Nat → Term → Bool
  | 0, _ => false
  | _ + 1, .var i => u32Ok i
  | _ + 1, .const _ => true
  | _ + 1, .val v => v.inBounds
  | d + 1, .app _ args => u32Ok (args.length + 1) && args.all (Term.ok d)
  | d + 1, .lam b t => u32Ok b && Term.ok d t

def Slot.ok (objectSlot : Bool) : Slot → Bool
  | .var i => u32Ok i
  | .const _ => true
  | .val v => objectSlot && v.inBounds

def MatchPat.ok (m : MatchPat) : Bool :=
  let s (o : Bool) : Option Slot → Bool | some x => x.ok o | none => true
  s false m.id && s false m.home && s false m.ty && s false m.subject && s true m.object

/-- The arity a Call of `p` must have, if `p` is a local predicate of `ls`
in home `h` or a builtin. -/
def arityOf (H : Bytes → Bytes) (h : Id) (ls : List Local) (p : Id) : Option Nat :=
  match ls.find? (fun l => match l with | .pred _ _ => localId H h l == p | .sym _ => false) with
  | some (.pred _ k) => some k
  | _ => (builtinArity.find? (·.1 == p)).map (·.2)

/-- A head is a Call of a local predicate of `h` with its arity. -/
def headOk (H : Bytes → Bytes) (h : Id) (ls : List Local) (p : Id) (n : Nat) : Bool :=
  ls.any fun l => match l with
    | .pred _ k => localId H h l == p && k == n
    | .sym _ => false

def callOk (H : Bytes → Bytes) (h : Id) (ls : List Local) (p : Id) (n : Nat) : Bool :=
  p != answer && match arityOf H h ls p with
    | some k => k == n
    | none => true

mutual
def Goal.ok (H : Bytes → Bytes) (h : Id) (ls : List Local) : Nat → Goal → Bool
  | 0, _ => false
  | _ + 1, .match_ m => m.ok
  | d + 1, .call p args => callOk H h ls p args.length && u32Ok (args.length + 1) &&
      args.all (Term.ok d)
  | d + 1, .or l r => u32Ok l.length && u32Ok r.length && Goal.okL H h ls d l && Goal.okL H h ls d r
  | d + 1, .not b => u32Ok b.length && Goal.okL H h ls d b
  | d + 1, .pi x b | d + 1, .sigma x b => u32Ok x && u32Ok (b.length + 1) && Goal.okL H h ls d b
  | d + 1, .hyp a b => u32Ok (a.length + b.length) && Clause.okL H h ls d a && Goal.okL H h ls d b
  | d + 1, .within s b => s.ok false && u32Ok (b.length + 1) && Goal.okL H h ls d b
def Goal.okL (H : Bytes → Bytes) (h : Id) (ls : List Local) (d : Nat) : List Goal → Bool
  | [] => true
  | g :: gs => Goal.ok H h ls d g && Goal.okL H h ls d gs
def Clause.ok (H : Bytes → Bytes) (h : Id) (ls : List Local) : Nat → Clause → Bool
  | 0, _ => false
  | d + 1, .mk p args body => headOk H h ls p args.length && u32Ok (args.length + 1) &&
      u32Ok (body.length + 1) && args.all (Term.ok d) && Goal.okL H h ls d body
def Clause.okL (H : Bytes → Bytes) (h : Id) (ls : List Local) (d : Nat) : List Clause → Bool
  | [] => true
  | c :: cs => Clause.ok H h ls d c && Clause.okL H h ls d cs
end

/-- The single clause of an ad-hoc goal: head `q.answer` over distinct variables. -/
def adHoc : Program → Bool
  | ⟨[.mk p args _]⟩ => p == answer && args.all (fun | .var _ => true | _ => false) && args.Nodup
  | _ => false

/-- `Encodable H h ls q` (design D3): (1) only a Match object slot holds a
Value and a within scope is a variable or constant; (2) every Value and every
id the program names is in the bounds of the identity encoding; (3) every head
is a local predicate of `h` with its arity, except the single `q.answer` clause
of an ad-hoc goal; (4) every Call of a local predicate or builtin has its
arity; (5) nesting is at most `maxDepth`; (6) every index, binder and position,
and the number of key Links of every node, is below `2^32`. -/
-- @tg: implements:: [[openspec:query-codec#Encodable programs]]
def isEncodable (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Bool :=
  u32Ok q.clauses.length && q.refs.all (fun x => decide (x.raw < 2 ^ 128)) &&
  if adHoc q then
    q.clauses.all fun c => Goal.okL H h ls maxDepth c.body && c.args.all (Term.ok maxDepth)
  else
    Clause.okL H h ls (maxDepth + 1) q.clauses

def Encodable (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Prop :=
  isEncodable H h ls q = true

theorem isEncodable_iff (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) :
    isEncodable H h ls q = true ↔ Encodable H h ls q := Iff.rfl

/-! ## Locals -/


/-- `LocalsOk H h ls q`: `ls` has no duplicates, each of its ids occurs in `q`,
and `ls` is in order of first occurrence. -/
-- @tg: implements:: [[openspec:query-codec#Program locals]]
def isLocalsOk (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Bool :=
  let ids := ls.map (localId H h)
  ls.Nodup && ids.Nodup && ids.all (q.refs.contains ·) &&
    (q.refs.filter (ids.contains ·)).eraseDups == ids

def LocalsOk (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Prop :=
  isLocalsOk H h ls q = true

theorem isLocalsOk_iff (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) :
    isLocalsOk H h ls q = true ↔ LocalsOk H h ls q := Iff.rfl

abbrev Good (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) : Prop :=
  q.Normal ∧ Encodable H h ls q ∧ LocalsOk H h ls q

/-! ## Examples -/

namespace Examples
/-- The library of the examples. -/
def lib : Id := 70100
def owns : Id := 70101
def ownerL : Local := .pred "owner" 2
def ownersL : Local := .pred "owners" 1
def owner : Id := localId blake3 lib ownerL
def owners : Id := localId blake3 lib ownersL

/-- `owners X :- owns E, owner E X.` with `owns` an atom type (`of q.here E owns`). -/
def ownersQ : Program :=
  ⟨[.mk owners [.var 0]
     [.call 32898 [.const 32900, .var 1, .const owns], .call owner [.var 1, .var 0]]]⟩

#guard ownersQ.isNormal
#guard isEncodable blake3 lib [ownersL, ownerL] ownersQ
#guard isLocalsOk blake3 lib [ownersL, ownerL] ownersQ
-- the wrong order of first occurrence, or a missing local, fails
#guard !isLocalsOk blake3 lib [ownerL, ownersL] ownersQ
#guard !isEncodable blake3 lib [ownerL] ownersQ
-- numbering must follow binding order
#guard !(Program.isNormal ⟨[.mk owners [.var 1] [.call owner [.var 0, .var 1]]]⟩)
-- a binder is a binding site where it stands
#guard (Program.isNormal ⟨[.mk owners [.var 0] [.pi 1 [.call owner [.var 1, .var 0]]]]⟩)
-- a head that Calls a builtin, a Value in a subject slot, a wrong builtin arity
#guard !isEncodable blake3 lib [] ⟨[.mk 32898 [.var 0, .var 1, .var 2] []]⟩
#guard !isEncodable blake3 lib [ownersL] ⟨[.mk owners [.var 0]
  [.match_ ⟨none, none, none, some (.val (.int 1)), some (.var 0), false, none⟩]]⟩
#guard !isEncodable blake3 lib [ownersL] ⟨[.mk owners [.var 0] [.call 32903 [.var 0]]]⟩
-- an ad-hoc goal: head q.answer over distinct variables
#guard isEncodable blake3 lib [ownerL] ⟨[.mk answer [.var 0, .var 1] [.call owner [.var 0, .var 1]]]⟩
#guard !isEncodable blake3 lib [ownerL] ⟨[.mk answer [.var 0, .var 0] [.call owner [.var 0, .var 0]]]⟩
-- goal order is part of a clause id; ids are content ids of home lib
#guard clauseId blake3 lib (.mk owners [.var 0] [.call owner [.var 0, .var 1], .call owner [.var 1, .var 0]]) !=
  clauseId blake3 lib (.mk owners [.var 0] [.call owner [.var 1, .var 0], .call owner [.var 0, .var 1]])
#guard (clauseId blake3 lib (ownersQ.clauses.headD default)).isHashed
end Examples

end Metastrudel.Query
