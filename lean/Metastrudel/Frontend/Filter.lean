import Metastrudel.Eval
import Metastrudel.Frontend.Common
import Metastrudel.Frontend.ValueOrder

/-!
# Filters: three-valued logic and the Kleene translation

Design D5 of `add-query-frontends` and
[[tg.md/adr/0068-front-end-values-follow-closed-primitives]]. A filter
(SPARQL `FILTER`, Cypher `WHERE`) is an `Expr` over the variables of a row.
Its reference meaning is `eval3`, Kleene logic over the comparison table of
ADR 0068 (`cmpTable`): a comparison is unknown when a side is unbound, and an
order comparison is unknown unless both sides are Values of one Primitive.

The translation builds two negation-free goal forms, `T φ` and `F φ`
(`KForm`), from the M3 comparison builtins (`Eval.cmp`, interface A6) and the
bound flags `B = true` / `B = false` of design D5. A `disj` is an auxiliary
predicate with one clause per branch, so no `q:Or` is emitted. An unbound
variable holds the filler `false` in the translated program; every comparison
is guarded by the flags of its variables, so a filler is never compared.
`kleene_sound` proves that `T φ` holds exactly when `φ` is true and `F φ`
exactly when it is false.

An existence atom (`EXISTS`, `NOT EXISTS`, a Cypher path predicate) is
two-valued: it is `atom j`, whose truth `σ j` is the answer of the auxiliary
predicate `ex_j`; `T` Calls it and `F` negates the Call.
-/
namespace Metastrudel.Frontend

/-- Kleene truth values. -/
inductive Tri
  | true
  | false
  | unknown
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Tri

def ofBool (b : Bool) : Tri := if b then .true else .false

def not : Tri → Tri
  | .true => .false
  | .false => .true
  | .unknown => .unknown

def and : Tri → Tri → Tri
  | .false, _ => .false
  | _, .false => .false
  | .true, .true => .true
  | _, _ => .unknown

def or : Tri → Tri → Tri
  | .true, _ => .true
  | _, .true => .true
  | .false, .false => .false
  | _, _ => .unknown

end Tri

/-- A comparison operand: a variable (its column in the row) or a constant
Term (a resolved IRI or a literal Value). -/
inductive Operand
  | var (i : Nat)
  | term (t : Term)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The source comparisons: `=`, `!=` (Cypher `<>`), `<`, `<=`, `>`, `>=`. -/
inductive SrcCmp
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Hashable, Inhabited

-- @tg: implements:: [[openspec:frontends#Filters use three-valued logic]]
/-- A filter expression. `bound i` is SPARQL `BOUND` and Cypher `IS NOT NULL`;
`atom j` is an existence pattern. -/
inductive Expr
  | cmp (op : SrcCmp) (a b : Operand)
  | bound (i : Nat)
  | not (e : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | lit (b : Bool)
  | atom (j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The value of an operand in a row: unbound when its column is. -/
def Operand.value (ρ : ResultRow) : Operand → Option Term
  | .var i => ρ.cell i
  | .term t => some t

-- @tg: implements:: [[openspec:frontends#Comparisons follow closed primitives]]
/-- The comparison table of ADR 0068 on two bound terms: `=` and `!=` are Term
equality, two-valued; `<`, `<=`, `>`, `>=` are true or false only between two
Values of one Primitive, in its order, and unknown otherwise. -/
def cmpTable : SrcCmp → Term → Term → Tri
  | .eq, a, b => .ofBool (a == b)
  | .ne, a, b => .ofBool (a != b)
  | .lt, .val x, .val y => if x.prim = y.prim then .ofBool (Value.cmp x y == .lt) else .unknown
  | .le, .val x, .val y => if x.prim = y.prim then .ofBool (Value.cmp x y != .gt) else .unknown
  | .gt, .val x, .val y => if x.prim = y.prim then .ofBool (Value.cmp y x == .lt) else .unknown
  | .ge, .val x, .val y => if x.prim = y.prim then .ofBool (Value.cmp y x != .gt) else .unknown
  | _, _, _ => .unknown

/-- The reference meaning of a filter on a row, with `σ` the truth of each
existence atom. -/
def eval3 (σ : Nat → Bool) (ρ : ResultRow) : Expr → Tri
  | .cmp op a b =>
    match a.value ρ, b.value ρ with
    | some x, some y => cmpTable op x y
    | _, _ => .unknown
  | .bound i => .ofBool (ρ.cell i).isSome
  | .not e => (eval3 σ ρ e).not
  | .and a b => (eval3 σ ρ a).and (eval3 σ ρ b)
  | .or a b => (eval3 σ ρ a).or (eval3 σ ρ b)
  | .lit b => .ofBool b
  | .atom j => .ofBool (σ j)

/-! ## The translated goals -/

/-- One goal of a translated filter. -/
inductive KGoal
  /-- `B_i = b`: the bound flag of variable `i`. -/
  | flag (i : Nat) (b : Bool)
  /-- An M3 comparison builtin (`=`, `!=`, `<`, `=<`) on two terms. -/
  | cmp (op : Eval.CmpOp) (a b : Operand)
  /-- `ex_j(S)` -/
  | call (j : Nat)
  /-- `not ex_j(S)` -/
  | ncall (j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A negation-free goal form: a conjunction in one clause body, or a
disjunction, which becomes an auxiliary predicate with one clause per branch. -/
inductive KForm
  | goal (g : KGoal)
  | conj (a b : KForm)
  | disj (a b : KForm)
  | top
  | bot
  deriving DecidableEq, Repr, Inhabited

/-- The filler an unbound variable holds in the translated program (design D5). -/
def filler : Term := .val (.bool false)

/-- The Term a variable holds in the translated program. -/
def Operand.held (ρ : ResultRow) (a : Operand) : Term := (a.value ρ).getD filler

def KGoal.holds (σ : Nat → Bool) (ρ : ResultRow) : KGoal → Bool
  | .flag i b => (ρ.cell i).isSome == b
  | .cmp op a b => Eval.cmp op (a.held ρ) (b.held ρ)
  | .call j => σ j
  | .ncall j => !σ j

def KForm.holds (σ : Nat → Bool) (ρ : ResultRow) : KForm → Bool
  | .goal g => g.holds σ ρ
  | .conj a b => a.holds σ ρ && b.holds σ ρ
  | .disj a b => a.holds σ ρ || b.holds σ ρ
  | .top => true
  | .bot => false

/-- The flag guard of an operand: `B = true` for a variable, nothing for a constant. -/
def guard : Operand → KForm
  | .var i => .goal (.flag i true)
  | .term _ => .top

def guarded (a b : Operand) (g : KGoal) : KForm := .conj (.conj (guard a) (guard b)) (.goal g)

/-- The goal that holds when the comparison is true (`T`), and when it is false (`F`). -/
def cmpT : SrcCmp → Operand → Operand → KGoal
  | .eq, a, b => .cmp .eq a b
  | .ne, a, b => .cmp .ne a b
  | .lt, a, b => .cmp .lt a b
  | .le, a, b => .cmp .le a b
  | .gt, a, b => .cmp .lt b a
  | .ge, a, b => .cmp .le b a

def cmpF : SrcCmp → Operand → Operand → KGoal
  | .eq, a, b => .cmp .ne a b
  | .ne, a, b => .cmp .eq a b
  | .lt, a, b => .cmp .le b a
  | .le, a, b => .cmp .lt b a
  | .gt, a, b => .cmp .le a b
  | .ge, a, b => .cmp .lt a b

-- @tg: implements:: [[openspec:frontends#Filters use three-valued logic]]
/-- The Kleene translation: `(T φ, F φ)`. `T(¬φ) = F φ`, `T(φ ∧ ψ) = T φ, T ψ`,
`F(φ ∧ ψ) = F φ ; F ψ`, and dually for `∨`. -/
def TF : Expr → KForm × KForm
  | .cmp op a b => (guarded a b (cmpT op a b), guarded a b (cmpF op a b))
  | .bound i => (.goal (.flag i true), .goal (.flag i false))
  | .not e => ((TF e).2, (TF e).1)
  | .and a b => (.conj (TF a).1 (TF b).1, .disj (TF a).2 (TF b).2)
  | .or a b => (.disj (TF a).1 (TF b).1, .conj (TF a).2 (TF b).2)
  | .lit b => if b then (.top, .bot) else (.bot, .top)
  | .atom j => (.goal (.call j), .goal (.ncall j))

def T (φ : Expr) : KForm := (TF φ).1
def F (φ : Expr) : KForm := (TF φ).2

/-! ## Soundness -/

theorem guard_holds (σ : Nat → Bool) (ρ : ResultRow) (a : Operand) :
    (guard a).holds σ ρ = (a.value ρ).isSome := by
  cases a <;> simp [guard, KForm.holds, KGoal.holds, Operand.value]

theorem term_of_value {ρ : ResultRow} {a : Operand} {x : Term} (h : a.value ρ = some x) :
    a.held ρ = x := by simp [Operand.held, h]


theorem cmpT_holds (σ : Nat → Bool) (ρ : ResultRow) (op : SrcCmp) {a b : Operand} {x y : Term}
    (ha : a.value ρ = some x) (hb : b.value ρ = some y) :
    (cmpT op a b).holds σ ρ = true ↔ cmpTable op x y = .true := by
  have ta := term_of_value ha
  have tb := term_of_value hb
  rcases x with i | u <;> rcases y with j | v <;> cases op <;>
    simp only [cmpT, KGoal.holds, ta, tb, Eval.cmp, cmpTable, Tri.ofBool] <;>
    (try rw [← Value.cmp_swap u v]) <;>
    (try (generalize Value.cmp u v = c; cases c)) <;>
    (try by_cases hp : u.prim = v.prim) <;>
    (try have hp' := fun e : v.prim = u.prim => hp e.symm) <;>
    simp_all

theorem cmpF_holds (σ : Nat → Bool) (ρ : ResultRow) (op : SrcCmp) {a b : Operand} {x y : Term}
    (ha : a.value ρ = some x) (hb : b.value ρ = some y) :
    (cmpF op a b).holds σ ρ = true ↔ cmpTable op x y = .false := by
  have ta := term_of_value ha
  have tb := term_of_value hb
  rcases x with i | u <;> rcases y with j | v <;> cases op <;>
    simp only [cmpF, KGoal.holds, ta, tb, Eval.cmp, cmpTable, Tri.ofBool] <;>
    (try rw [← Value.cmp_swap u v]) <;>
    (try (generalize Value.cmp u v = c; cases c)) <;>
    (try by_cases hp : u.prim = v.prim) <;>
    (try have hp' := fun e : v.prim = u.prim => hp e.symm) <;>
    simp_all

-- @tg: verifies:: [[openspec:frontends#Filters use three-valued logic]] {level: proof}
-- @tg: verifies:: [[openspec:frontends#Comparisons follow closed primitives]] {level: proof}
/-- `T φ` holds exactly when `φ` is true, and `F φ` exactly when it is false,
on every row: so a row is kept exactly when its filter is true, and
incomparable Values, which fail both order builtins, are unknown. -/
theorem kleene_sound (σ : Nat → Bool) (φ : Expr) (ρ : ResultRow) :
    ((T φ).holds σ ρ = true ↔ eval3 σ ρ φ = .true) ∧
    ((F φ).holds σ ρ = true ↔ eval3 σ ρ φ = .false) := by
  induction φ with
  | cmp op a b =>
    simp only [T, F, TF, guarded, KForm.holds, guard_holds, eval3]
    cases ha : a.value ρ <;> cases hb : b.value ρ <;> simp
    exact ⟨cmpT_holds σ ρ op ha hb, cmpF_holds σ ρ op ha hb⟩
  | bound i =>
    simp only [T, F, TF, KForm.holds, KGoal.holds, eval3, Tri.ofBool]
    cases (ρ.cell i).isSome <;> simp
  | not e ih =>
    simp only [T, F, TF, eval3] at ih ⊢
    cases h : eval3 σ ρ e <;> simp_all [Tri.not]
  | and a b iha ihb =>
    simp only [T, F, TF, KForm.holds, eval3] at iha ihb ⊢
    cases ha : eval3 σ ρ a <;> cases hb : eval3 σ ρ b <;> simp_all [Tri.and]
  | or a b iha ihb =>
    simp only [T, F, TF, KForm.holds, eval3] at iha ihb ⊢
    cases ha : eval3 σ ρ a <;> cases hb : eval3 σ ρ b <;> simp_all [Tri.or]
  | lit b =>
    cases b <;> simp [T, F, TF, KForm.holds, eval3, Tri.ofBool]
  | atom j =>
    simp only [T, F, TF, KForm.holds, KGoal.holds, eval3, Tri.ofBool]
    cases σ j <;> simp

/-- A row is kept by a filter exactly when its `T` form holds. -/
def keeps (σ : Nat → Bool) (φ : Expr) (ρ : ResultRow) : Bool := (T φ).holds σ ρ

/-! ## Examples (spec scenarios) -/

namespace FilterExamples

def alice : Term := .ref ⟨70001⟩
def i30 : Term := .val (.int 30)
def str7 : Term := .val (.ofString "7")
def none' : Nat → Bool := fun _ => false

-- Unknown under OR: `p.age > 30 OR p.name = "Alice"` with no age: kept.
def ageGt30 : Expr := .cmp .gt (.var 1) (.term (.val (.int 30)))
def nameAlice : Expr := .cmp .eq (.var 2) (.term (.val (.ofString "Alice")))
def rowAlice : ResultRow := [some alice, none, some (.val (.ofString "Alice"))]
#guard eval3 none' rowAlice ageGt30 == .unknown
#guard keeps none' (.or ageGt30 nameAlice) rowAlice
-- Unknown under NOT: `NOT p.age > 30`: not kept.
#guard !keeps none' (.not ageGt30) rowAlice
#guard eval3 none' rowAlice (.not ageGt30) == .unknown
-- No numeric promotion: Dec 5.0 = Int 5 is false; Int 5 = Int 5 is true.
#guard eval3 none' [some (.val (.mkDec 50 1))] (.cmp .eq (.var 0) (.term (.val (.int 5)))) == .false
#guard keeps none' (.cmp .eq (.var 0) (.term (.val (.int 5)))) [some (.val (.int 5))]
-- Ordering across primitives is unknown: Str "7" < Int 10, and its negation, keep nothing.
def codeLt10 : Expr := .cmp .lt (.var 0) (.term (.val (.int 10)))
#guard !keeps none' codeLt10 [some str7]
#guard !keeps none' (.not codeLt10) [some str7]
-- `!=` is two-valued on bound terms: Int 1 != Dec 1.0 is true.
#guard keeps none' (.cmp .ne (.var 0) (.term (.val (.mkDec 10 1)))) [some (.val (.int 1))]
-- BOUND / IS NOT NULL.
#guard keeps none' (.not (.bound 1)) rowAlice
#guard !keeps none' (.bound 1) rowAlice
-- The filler never compares: `?a = false` with ?a unbound is unknown, though the filler is `false`.
#guard !keeps none' (.cmp .eq (.var 1) (.term filler)) rowAlice
#guard !keeps none' (.not (.cmp .eq (.var 1) (.term filler))) rowAlice
-- An element reference is never ordered.
#guard eval3 none' [some alice] (.cmp .le (.var 0) (.var 0)) == .unknown
#guard keeps none' (.cmp .le (.var 0) (.var 0)) [some i30]

end FilterExamples

end Metastrudel.Frontend
