import Metastrudel.Graph
import Metastrudel.Wf
import Metastrudel.Query

/-!
# The query engine form and its meaning

Design D1 of the query engine. The engine form (`Var`, `Slot`, `ScopeRef`,
`Match`, `CmpOp`, `Goal`, `Query`, `Answer`, `Interp`) is independent of the
codec's AST; `ofDecoded` converts one decoded clause into it and refuses what
M3 does not run ([[openspec:query#Unsupported goals are refused]]).
`Query.annotate` fills the local variables of every negation.
-/
namespace Metastrudel.Eval

abbrev Var := Nat

/-- A slot of a Match, a comparison or a Call: a variable, a Term, or `_`. -/
inductive Slot
  | var (v : Var)
  | term (t : Term)
  | any
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The scope of a Match: All, or a slot holding a variable or `.term (.ref m)`. -/
inductive ScopeRef
  | all
  | slot (s : Slot)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A Match: five slots, an optional shape, the closure flag of the type slot
(`q:isa`, [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]]), and the
scope that `flatten` pushes onto it (D2). -/
structure Match where
  shape : Option Shape := none
  id : Slot := .any
  home : Slot := .any
  type : Slot := .any
  subject : Slot := .any
  object : Slot := .any
  withSubtypes : Bool := false
  scope : ScopeRef := .all
  deriving DecidableEq, Repr, Inhabited

instance : Hashable Shape := ⟨fun | .atom => 0 | .link => 1⟩

instance : Hashable Match :=
  ⟨fun m => mixHash (hash m.shape) (mixHash (hash m.id) (mixHash (hash m.home) (mixHash (hash m.type)
    (mixHash (hash m.subject) (mixHash (hash m.object) (mixHash (hash m.withSubtypes) (hash m.scope)))))))⟩

inductive CmpOp
  | eq
  | ne
  | lt
  | le
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive Goal
  | match_ (m : Match)
  | cmp (op : CmpOp) (a b : Slot)
  /-- `locals`: the variables that occur only in `body`, filled by `Query.annotate`. -/
  | not (locals : List Var) (body : List Goal)
  | scoped (s : Slot) (body : List Goal)
  /-- Refused in M3 (`call-needs-reasoner`), run by M4. -/
  | call (pred : Id) (args : List Slot) (scope : ScopeRef)
  deriving Repr, Inhabited

/-! `DecidableEq` and `Hashable` are written out: the deriving handlers do not
cover the nested `List Goal`. -/

mutual
def Goal.decEq : (a b : Goal) → Decidable (a = b)
  | .match_ m, .match_ n => if h : m = n then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .cmp o a b, .cmp o' a' b' =>
    if h : o = o' ∧ a = a' ∧ b = b' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .not l b, .not k c =>
    if h : l = k then
      match Goal.decEqL b c with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .scoped s b, .scoped t c =>
    if h : s = t then
      match Goal.decEqL b c with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .call p as sc, .call p' as' sc' =>
    if h : p = p' ∧ as = as' ∧ sc = sc' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .match_ _, .cmp _ _ _ | .match_ _, .not _ _ | .match_ _, .scoped _ _ | .match_ _, .call _ _ _
  | .cmp _ _ _, .match_ _ | .cmp _ _ _, .not _ _ | .cmp _ _ _, .scoped _ _ | .cmp _ _ _, .call _ _ _
  | .not _ _, .match_ _ | .not _ _, .cmp _ _ _ | .not _ _, .scoped _ _ | .not _ _, .call _ _ _
  | .scoped _ _, .match_ _ | .scoped _ _, .cmp _ _ _ | .scoped _ _, .not _ _ | .scoped _ _, .call _ _ _
  | .call _ _ _, .match_ _ | .call _ _ _, .cmp _ _ _ | .call _ _ _, .not _ _ | .call _ _ _, .scoped _ _ =>
    isFalse (by intro e; cases e)
def Goal.decEqL : (a b : List Goal) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | g :: gs, k :: ks =>
    match Goal.decEq g k, Goal.decEqL gs ks with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
end

instance : DecidableEq Goal := Goal.decEq

mutual
def Goal.hash : Goal → UInt64
  | .match_ m => mixHash 1 (Hashable.hash m)
  | .cmp o a b => mixHash 2 (mixHash (Hashable.hash o) (mixHash (Hashable.hash a) (Hashable.hash b)))
  | .not l b => mixHash 3 (mixHash (Hashable.hash l) (Goal.hashL b))
  | .scoped s b => mixHash 4 (mixHash (Hashable.hash s) (Goal.hashL b))
  | .call p as sc => mixHash 5 (mixHash (Hashable.hash p) (mixHash (Hashable.hash as) (Hashable.hash sc)))
def Goal.hashL : List Goal → UInt64
  | [] => 7
  | g :: gs => mixHash (Goal.hash g) (Goal.hashL gs)
end

instance : Hashable Goal := ⟨Goal.hash⟩

/-- A query: the answer variables and a body read as a conjunction. -/
structure Query where
  answer : List Var
  body : List Goal
  deriving DecidableEq, Repr, Inhabited

instance : Hashable Query := ⟨fun q => mixHash (hash q.answer) (Goal.hashL q.body)⟩

/-- An Answer: one Term per answer variable, sorted by variable. -/
abbrev Answer := List (Var × Term)

/-- What a Call means (M4 makes it scope-indexed). -/
abbrev Interp := Scope → Id → List Term → Prop

/-! ## Variables -/

def Slot.vars : Slot → List Var
  | .var v => [v]
  | _ => []

def ScopeRef.vars : ScopeRef → List Var
  | .all => []
  | .slot s => s.vars

def Match.vars (m : Match) : List Var :=
  m.id.vars ++ m.home.vars ++ m.type.vars ++ m.subject.vars ++ m.object.vars ++ m.scope.vars

mutual
/-- Every variable occurrence of a goal, in order, with repeats. -/
def Goal.vars : Goal → List Var
  | .match_ m => m.vars
  | .cmp _ a b => a.vars ++ b.vars
  | .not _ b => Goal.varsL b
  | .scoped s b => s.vars ++ Goal.varsL b
  | .call _ as sc => as.flatMap Slot.vars ++ sc.vars
def Goal.varsL : List Goal → List Var
  | [] => []
  | g :: gs => Goal.vars g ++ Goal.varsL gs
end

/-- Sorted and duplicate-free. -/
def sortVars (l : List Var) : List Var :=
  (l.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []).mergeSort (· ≤ ·)

/-! ## Annotation of negations -/

mutual
/-- Annotate one goal; `outside` holds every variable occurring outside it. -/
def Goal.annotate (outside : List Var) : Goal → Goal
  | .not _ b => .not (sortVars ((Goal.varsL b).filter (fun v => !outside.contains v))) (Goal.annotateL outside [] b)
  | .scoped s b => .scoped s (Goal.annotateL (outside ++ s.vars) [] b)
  | g => g
/-- Annotate a conjunction; `before` holds the variables of the goals already passed. -/
def Goal.annotateL (outside before : List Var) : List Goal → List Goal
  | [] => []
  | g :: gs => Goal.annotate (outside ++ before ++ Goal.varsL gs) g :: Goal.annotateL outside (before ++ Goal.vars g) gs
end

/-- Fill the `locals` of every negation: the variables of its body that occur
nowhere else in the query, answer variables included. -/
def Query.annotate (q : Query) : Query :=
  { q with body := Goal.annotateL q.answer [] q.body }

/-- Every negation's `locals` is exactly the set `annotate` computes. -/
def Annotated (q : Query) : Prop := q.annotate = q

instance (q : Query) : Decidable (Annotated q) := inferInstanceAs (Decidable (_ = _))

/-- The errors of the engine (spec `Unsupported goals are refused`, `Safe
queries`, `Unknown arguments are refused`, `Calls need a reasoner`). -/
inductive EvalError
  | unsupportedGoal (what : String)
  | unsafeVariable (v : Var)
  | unknownArgument (v : Var)
  | callNeedsReasoner (pred : Id)
  deriving DecidableEq, Repr

/-! ## Meaning

A substitution gives some variables a Term. A Match holds when some Element of
the view, in the Match's scope, agrees with every slot; the semantics reads
only an Element's id, home, type and link, never its intervals. -/

abbrev Subst := Var → Option Term

/-- `σ` with `v` set to `t`. -/
def Subst.set (σ : Subst) (v : Var) (t : Term) : Subst := fun w => if w = v then some t else σ w

/-- The Term a slot stands for under `σ`, if any. -/
def Slot.get (σ : Subst) : Slot → Option Term
  | .var v => σ v
  | .term t => some t
  | .any => none

/-- A slot agrees with a field: a variable takes its value, a Term must equal
it, `_` accepts anything. -/
def Slot.agrees (σ : Subst) : Slot → Term → Bool
  | .var v, t => σ v == some t
  | .term u, t => u == t
  | .any, _ => true

/-- The scope a slot names: a Context id; a Value, an unbound variable or `_`
names none. -/
def Slot.scope? (σ : Subst) (s : Slot) : Option Scope :=
  match s.get σ with
  | some (.ref m) => some (.ctx m)
  | _ => none

/-- The scope a Match is judged in: its own (pushed by `flatten`), or the
enclosing one when it has none. `none` is a scope with no members: a Value,
an unbound variable, or `_`. -/
def ScopeRef.resolve (σ : Subst) (outer : Option Scope) : ScopeRef → Option Scope
  | .all => outer
  | .slot s => s.scope? σ

/-- The type slot: exact, or (`withSubtypes`) any declared type whose `sub_of`
closure in the view holds the slot's type. -/
def typeAgrees (V : List Element) (σ : Subst) (m : Match) (ty : Id) : Bool :=
  if m.withSubtypes then
    match m.type.get σ with
    | some (.ref t) => PS.descends V ty t
    | _ => false
  else m.type.agrees σ (.ref ty)

/-- One Element satisfies a Match under `σ` in scope `s`. -/
def matchesEl (V : List Element) (s : Option Scope) (σ : Subst) (m : Match) (e : Element) : Bool :=
  (match m.scope.resolve σ s with | some sc => inScope V sc e.id | none => false) &&
  (match m.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) &&
  m.id.agrees σ (.ref e.id) && m.home.agrees σ (.ref e.home) && typeAgrees V σ m e.type &&
  (match e.link with
    | none => m.subject == .any && m.object == .any
    | some (sub, ob) => m.subject.agrees σ (.ref sub) && m.object.agrees σ ob)

def SatMatch (V : List Element) (s : Option Scope) (σ : Subst) (m : Match) : Prop :=
  ∃ e ∈ V, matchesEl V s σ m e = true

/-- Comparisons: `=` and `!=` by Term equality; `<` and `=<` only between
Values of one Primitive, in its order ([[openspec:query#Comparisons]]). -/
def cmp : CmpOp → Term → Term → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, .val x, .val y => x.prim == y.prim && Value.cmp x y == .lt
  | .le, .val x, .val y => x.prim == y.prim && (Value.cmp x y).isLE
  | _, _, _ => false

mutual
/-- The meaning of a goal over the view `V` in scope `s` under `σ`. A negation
re-chooses only its local variables; `M |- G` judges G in the scope M names,
which has no members when M is not an id. -/
def SatGoal (I : Interp) (V : List Element) (s : Option Scope) (σ : Subst) : Goal → Prop
  | .match_ m => SatMatch V s σ m
  | .cmp op a b => ∃ x y, a.get σ = some x ∧ b.get σ = some y ∧ cmp op x y = true
  | .not locals body => ¬ ∃ σ' : Subst, (∀ v, v ∉ locals → σ' v = σ v) ∧ SatAll I V s σ' body
  | .scoped sl body => SatAll I V (sl.scope? σ) σ body
  | .call p args sc => ∃ r ts, sc.resolve σ s = some r ∧ args.mapM (·.get σ) = some ts ∧ I r p ts
def SatAll (I : Interp) (V : List Element) (s : Option Scope) (σ : Subst) : List Goal → Prop
  | [] => True
  | g :: gs => SatGoal I V s σ g ∧ SatAll I V s σ gs
end

/-- The Answer `σ` gives: one Term per answer variable, sorted by variable;
none when an answer variable is unbound. -/
def restrict (σ : Subst) (answer : List Var) : Option Answer :=
  (sortVars answer).mapM fun v => (σ v).map (v, ·)

/-- No Call holds. -/
def noCalls : Interp := fun _ _ _ => False

/-- What a query reads of a version: its id, home, type and link. Its
intervals decide only whether it is in the view. -/
def observe (e : Element) : Element :=
  { e with valid := ⟨0, none⟩, tx := ⟨0, none⟩ }

/-- The view `a` of `g` as a query reads it. -/
def View (g : Graph) (a : AsOf) : List Element := (view g a).map observe

/-- `τ` is an Answer of `q` as of `a` in scope `s`. -/
def IsAnswerI (I : Interp) (g : Graph) (a : AsOf) (s : Scope) (q : Query) (τ : Answer) : Prop :=
  ∃ σ, SatAll I (View g a) (some s) σ q.body ∧ restrict σ q.answer = some τ

def IsAnswer (g : Graph) (a : AsOf) (s : Scope) (q : Query) (τ : Answer) : Prop :=
  IsAnswerI noCalls g a s q τ

mutual
def Goal.hasCall : Goal → Bool
  | .call _ _ _ => true
  | .not _ b => Goal.hasCallL b
  | .scoped _ b => Goal.hasCallL b
  | _ => false
def Goal.hasCallL : List Goal → Bool
  | [] => false
  | g :: gs => Goal.hasCall g || Goal.hasCallL gs
end

/-! ## Bound variables and safety

[[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]: `Bound` is a least
fixpoint over a conjunction, in any order. A Match binds its slots, entering
scoped bodies but not negations; an `=` binds one side once the other is a
Term or bound. -/

mutual
/-- The variables the Matches of a goal bind, through scoped bodies, not
through negations. -/
def Goal.binds : Goal → List Var
  | .match_ m => m.id.vars ++ m.home.vars ++ m.type.vars ++ m.subject.vars ++ m.object.vars
  | .scoped _ b => Goal.bindsL b
  | .call _ as _ => as.flatMap Slot.vars
  | _ => []
def Goal.bindsL : List Goal → List Var
  | [] => []
  | g :: gs => Goal.binds g ++ Goal.bindsL gs
end

mutual
/-- The `=` comparisons of a goal, through scoped bodies, not through negations. -/
def Goal.eqs : Goal → List (Slot × Slot)
  | .cmp .eq a b => [(a, b)]
  | .scoped _ b => Goal.eqsL b
  | _ => []
def Goal.eqsL : List Goal → List (Slot × Slot)
  | [] => []
  | g :: gs => Goal.eqs g ++ Goal.eqsL gs
end

/-- A slot is known under the bound set `B`: a Term, or a bound variable. -/
def Slot.known (B : List Var) : Slot → Bool
  | .var v => B.contains v
  | .term _ => true
  | .any => false

/-- `v` is bound in the conjunction `gs` given the variables `outer` bound
around it. -/
inductive Bound (outer : List Var) (gs : List Goal) : Var → Prop
  | outer {v} : v ∈ outer → Bound outer gs v
  | match_ {v} : v ∈ Goal.bindsL gs → Bound outer gs v
  | eqL {a v} : (a, Slot.var v) ∈ Goal.eqsL gs → (∀ w, a = .var w → Bound outer gs w) → a ≠ .any →
      Bound outer gs v
  | eqR {b v} : (Slot.var v, b) ∈ Goal.eqsL gs → (∀ w, b = .var w → Bound outer gs w) → b ≠ .any →
      Bound outer gs v

/-- One round of `=` binding. -/
def eqRound (B : List Var) (es : List (Slot × Slot)) : List Var :=
  es.foldl (fun B (a, b) =>
    match a, b with
    | .var v, b => if b.known B && !B.contains v then B ++ [v] else
        match b with | .var w => if Slot.known B (.var v) && !B.contains w then B ++ [w] else B | _ => B
    | a, .var w => if a.known B && !B.contains w then B ++ [w] else B
    | _, _ => B) B

def boundF : Nat → List Var → List (Slot × Slot) → List Var
  | 0, B, _ => B
  | n + 1, B, es => boundF n (eqRound B es) es

/-- The Bool check of `Bound`: the bound set of a conjunction. -/
def boundSet (outer : List Var) (gs : List Goal) : List Var :=
  let es := Goal.eqsL gs
  boundF (es.length + 1) (outer ++ Goal.bindsL gs) es

mutual
/-- The safety of one goal of a conjunction: `B` is the conjunction's bound
set, `others` the bound set of the conjunction without this goal. A scoped
body is judged with `others` around it: a variable bound only inside the
scoped goal is not bound before it. -/
def Goal.safeB (B others : List Var) : Goal → Bool
  | .match_ m =>
    (m.scope.vars.all others.contains) && (!m.withSubtypes || (m.type != .any && m.type.vars.all others.contains))
  | .cmp _ a b => a.vars.all B.contains && b.vars.all B.contains && a != .any && b != .any
  | .not ls body => (Goal.varsL body).all (fun v => ls.contains v || B.contains v) && Goal.safeConj B body
  | .scoped sl body => sl.vars.all others.contains && sl != .any && Goal.safeConj others body
  -- A Call binds its arguments and needs its scope, as a Match does
  | .call _ _ sc => sc.vars.all others.contains
/-- Every goal of a conjunction is safe, given the variables `outer` bound around it. -/
def Goal.safeConj (outer : List Var) (gs : List Goal) : Bool :=
  Goal.safeEach outer (boundSet outer gs) [] gs
def Goal.safeEach (outer B : List Var) (before : List Goal) : List Goal → Bool
  | [] => true
  | g :: gs => Goal.safeB B (boundSet outer (before ++ gs)) g && Goal.safeEach outer B (before ++ [g]) gs
end

/-! ## Scopes are pushed onto Matches (D2) -/

mutual
/-- Remove every `scoped` goal, setting the scope of each Match inside to the
innermost scope; negations keep their place, their bodies flattened. -/
def Goal.flatten (r : ScopeRef) : Goal → List Goal
  | .match_ m => [.match_ { m with scope := r }]
  | .not ls b => [.not ls (Goal.flattenL r b)]
  | .scoped s b => Goal.flattenL (.slot s) b
  | .call p as _ => [.call p as r]
  | g => [g]
def Goal.flattenL (r : ScopeRef) : List Goal → List Goal
  | [] => []
  | g :: gs => Goal.flatten r g ++ Goal.flattenL r gs
end

def Query.flatten (q : Query) : Query := ⟨q.answer, Goal.flattenL .all q.body⟩

/-! ## Some order runs every goal

The eligibility closure of the planner, over the flattened body: a safe query
has no goal that waits forever (ADR 0076). -/

/-- A goal can run once `B` is bound: a Match once its scope variable and its
closure type slot are; a comparison once both sides are (an `=` once one
side is); a negation once the variables it shares are. -/
def eligible (B : List Var) : Goal → Bool
  | .match_ m => m.scope.vars.all B.contains && (!m.withSubtypes || m.type.known B)
  | .cmp .eq a b => a.known B || b.known B
  | .cmp _ a b => a.known B && b.known B
  | .not ls body => (Goal.varsL body).all fun v => ls.contains v || B.contains v
  | .call _ _ sc => sc.vars.all B.contains
  | _ => false

/-- What a goal binds when it runs. -/
def Goal.runBinds : Goal → List Var
  | .match_ m => m.id.vars ++ m.home.vars ++ m.type.vars ++ m.subject.vars ++ m.object.vars
  | .cmp _ a b => a.vars ++ b.vars
  | .call _ as _ => as.flatMap Slot.vars
  | _ => []


/-- Index the goals of a level. -/
def indexed (gs : List Goal) : List (Nat × Goal) := (List.range gs.length).zip gs

mutual
/-- The number of goals, nested bodies included. -/
def Goal.count : Goal → Nat
  | .not _ b => Goal.countL b + 1
  | .scoped _ b => Goal.countL b + 1
  | _ => 1
def Goal.countL : List Goal → Nat
  | [] => 0
  | g :: gs => Goal.count g + Goal.countL gs
end

/-- Fuel for `greedy`: every chain of calls takes at most one step per goal
and one level per negation, so twice the goal count and one more suffice. -/
def fuel (gs : List Goal) : Nat := 2 * Goal.countL gs + 2

/-- The variables a goal waits for under `B`: what `eligible` needs and `B` lacks. -/
def Goal.waitsFor (B : List Var) : Goal → List Var
  | .match_ m => (m.scope.vars ++ (if m.withSubtypes then m.type.vars else [])).filter (!B.contains ·)
  | .cmp _ a b => (a.vars ++ b.vars).filter (!B.contains ·)
  | .not ls body => (Goal.varsL body).filter (fun v => !ls.contains v && !B.contains v)
  | .call _ _ sc => sc.vars.filter (!B.contains ·)
  | _ => []

mutual
/-- Run the eligibility closure of `greedy` over a level; the first variable
the first goal that never becomes eligible waits for, if any. -/
def stuckGoals : Nat → List Var → List (Nat × Goal) → Option Var
  | 0, _, _ => none
  | f + 1, B, pending =>
    match pending.find? (fun (_, g) => eligible B g) with
    | none => pending.head?.bind fun (_, g) => (g.waitsFor B).head?
    | some (i, g) =>
      let rest := pending.filter (fun (j, _) => j != i)
      match g with
      | .not _ body => (stuckLevel f B body).orElse fun _ => stuckGoals f B rest
      | _ => stuckGoals f (B ++ g.runBinds) rest
def stuckLevel : Nat → List Var → List Goal → Option Var
  | 0, _, _ => none
  | f + 1, B, gs => stuckGoals f B (indexed gs)
end

/-- The first variable that no order of the flattened body binds in time:
a cycle of scopes, such as `M |- (el _ _ T N _), N |- (el M _ _ _ _)`. -/
def Query.stuck (q : Query) : Option Var :=
  let body := (Query.flatten q).body
  stuckLevel (fuel body) [] body

/-- The Bool check of `Safe`: every answer variable is bound by the body,
every goal is safe, and some order runs every goal. -/
def Query.safe (q : Query) : Bool :=
  q.answer.all (boundSet [] q.body).contains && Goal.safeConj [] q.body && q.stuck.isNone

mutual
/-- `Safe` for one goal of a conjunction, as a Prop over `Bound`. -/
def SafeGoal (outer : List Var) (gs : List Goal) (rest : List Goal) : Goal → Prop
  | .match_ m =>
    (∀ v ∈ m.scope.vars, Bound outer rest v) ∧ (m.withSubtypes → m.type ≠ .any ∧ ∀ v ∈ m.type.vars, Bound outer rest v)
  | .cmp _ a b => (∀ v ∈ a.vars ++ b.vars, Bound outer gs v) ∧ a ≠ .any ∧ b ≠ .any
  | .not ls body => (∀ v ∈ Goal.varsL body, v ∉ ls → Bound outer gs v) ∧ SafeConj (boundSet outer gs) body
  | .scoped sl body => (∀ v ∈ sl.vars, Bound outer rest v) ∧ sl ≠ .any ∧ SafeConj (boundSet outer rest) body
  | .call _ _ sc => ∀ v ∈ sc.vars, Bound outer rest v
def SafeConj (outer : List Var) (gs : List Goal) : Prop :=
  SafeEach outer gs [] gs
def SafeEach (outer : List Var) (gs before : List Goal) : List Goal → Prop
  | [] => True
  | g :: rest => SafeGoal outer gs (before ++ rest) g ∧ SafeEach outer gs (before ++ [g]) rest
end

/-- A safe query: every answer variable is bound by the body, every comparison
is bound, every variable a negation shares with the rest is bound outside it,
every scope variable and closure type slot is bound by other goals, and some
order of the flattened body runs every goal ([[openspec:query#Safe queries]]). -/
def Safe (q : Query) : Prop := (∀ v ∈ q.answer, Bound [] q.body v) ∧ SafeConj [] q.body ∧ q.stuck = none

/-! ## Arguments -/

def Slot.inst (ρ : Answer) : Slot → Slot
  | .var v => match ρ.lookup v with | some t => .term t | none => .var v
  | s => s

def ScopeRef.inst (ρ : Answer) : ScopeRef → ScopeRef
  | .all => .all
  | .slot s => .slot (s.inst ρ)

def Match.inst (ρ : Answer) (m : Match) : Match :=
  { m with id := m.id.inst ρ, home := m.home.inst ρ, type := m.type.inst ρ, subject := m.subject.inst ρ,
           object := m.object.inst ρ, scope := m.scope.inst ρ }

mutual
def Goal.inst (ρ : Answer) : Goal → Goal
  | .match_ m => .match_ (m.inst ρ)
  | .cmp op a b => .cmp op (a.inst ρ) (b.inst ρ)
  | .not ls b => .not ls (Goal.instL ρ b)
  | .scoped s b => .scoped (s.inst ρ) (Goal.instL ρ b)
  | .call p as sc => .call p (as.map (·.inst ρ)) (sc.inst ρ)
def Goal.instL (ρ : Answer) : List Goal → List Goal
  | [] => []
  | g :: gs => Goal.inst ρ g :: Goal.instL ρ gs
end

/-- Instantiate a query with arguments ρ; a variable of ρ that is not an
answer variable is refused with `unknown-argument`. The instantiated query's
answer variables are those ρ leaves open. -/
def Query.instantiate (ρ : Answer) (q : Query) : Except EvalError Query :=
  match ρ.find? (fun (v, _) => !q.answer.contains v) with
  | some (v, _) => .error (.unknownArgument v)
  | none => .ok ⟨q.answer.filter (fun v => (ρ.lookup v).isNone), Goal.instL ρ q.body⟩


/-! ## Conversion from the decoded form

Design D1, *Conversion from the decoded form*. -/

namespace Builtin
def cut : Id := 32897
def fail : Id := 32896
def of : Id := 32898
def here : Id := 32900
def eq : Id := 32903
def ne : Id := 32904
def lt : Id := 32905
def le : Id := 32906
def gt : Id := 32907
def ge : Id := 32908
/-- `is` and the arithmetic builtins `+`, `-`, `*`, `div`, `mod`. -/
def arithmetic : List Id := [32909, 32910, 32911, 32912, 32913, 32914]
end Builtin

abbrev EM := Except EvalError

instance {α : Type} [BEq α] : BEq (EM α) :=
  ⟨fun a b => match a, b with
    | .ok x, .ok y => x == y
    | .error e, .error f => e == f
    | _, _ => false⟩

/-- A constant in a non-scope position: `q.here` is the run's Context, and has
no id in a run in All. -/
def ofConst (s : Scope) (x : Id) : EM Slot :=
  if x = Builtin.here then
    match s with
    | .ctx m => pure (.term (.ref m))
    | .all => throw (.unsupportedGoal "q.here outside a scope in a run in All")
  else pure (.term (.ref x))

def ofSlot (s : Scope) : Query.Slot → EM Slot
  | .var i => pure (.var i)
  | .const x => ofConst s x
  | .val v => pure (.term (.val v))

def ofOptSlot (s : Scope) : Option Query.Slot → EM Slot
  | none => pure .any
  | some x => ofSlot s x

def ofTerm (s : Scope) : Query.Term → EM Slot
  | .var i => pure (.var i)
  | .const x => ofConst s x
  | .val v => pure (.term (.val v))
  | .app _ _ => throw (.unsupportedGoal "a compound term")
  | .lam _ _ => throw (.unsupportedGoal "a λ-term")

def ofShape : Query.Shape → Shape
  | .atom => .atom
  | .link => .link

/-- A Match keeps its slots; a closure Match with `_` in its type slot is
refused ([[openspec:query#Subtype closure in a Match]]). -/
def ofMatch (s : Scope) (m : Query.MatchPat) : EM Match := do
  if m.withSubtypes && m.ty.isNone then throw (.unsupportedGoal "a closure Match with _ in its type slot")
  pure { shape := m.shape.map ofShape, id := ← ofOptSlot s m.id, home := ← ofOptSlot s m.home,
         type := ← ofOptSlot s m.ty, subject := ← ofOptSlot s m.subject, object := ← ofOptSlot s m.object,
         withSubtypes := m.withSubtypes }

/-- A Call: a comparison builtin becomes `cmp` (`>` and `>=` with their sides
swapped); `!`, `fail`, `is` and the arithmetic builtins are refused; every
other predicate, `of` included, stays a Call. -/
def ofCall (s : Scope) (p : Id) (args : List Query.Term) : EM Goal := do
  let as ← args.mapM (ofTerm s)
  let two (k : Slot → Slot → Goal) : EM Goal :=
    match as with
    | [a, b] => pure (k a b)
    | _ => throw (.unsupportedGoal "a comparison without two arguments")
  if p = Builtin.eq then two (.cmp .eq)
  else if p = Builtin.ne then two (.cmp .ne)
  else if p = Builtin.lt then two (.cmp .lt)
  else if p = Builtin.le then two (.cmp .le)
  else if p = Builtin.gt then two (fun a b => .cmp .lt b a)
  else if p = Builtin.ge then two (fun a b => .cmp .le b a)
  else if p = Builtin.cut then throw (.unsupportedGoal "cut")
  else if p = Builtin.fail then throw (.unsupportedGoal "fail")
  else if Builtin.arithmetic.contains p then throw (.unsupportedGoal "an arithmetic builtin")
  else pure (.call p as .all)

mutual
def ofGoal (s : Scope) : Query.Goal → EM (List Goal)
  | .match_ m => do pure [.match_ (← ofMatch s m)]
  | .call p args => do pure [← ofCall s p args]
  | .or _ _ => throw (.unsupportedGoal "a disjunction")
  | .not b => do pure [.not [] (← ofGoals s b)]
  | .pi _ _ => throw (.unsupportedGoal "pi")
  | .sigma _ _ => throw (.unsupportedGoal "sigma")
  | .hyp _ _ => throw (.unsupportedGoal "=>")
  | .within sc b => do
    let body ← ofGoals s b
    match sc, s with
    | .const x, .all => if x = Builtin.here then pure body else pure [.scoped (.term (.ref x)) body]
    | sc, _ => pure [.scoped (← ofSlot s sc) body]
def ofGoals (s : Scope) : List Query.Goal → EM (List Goal)
  | [] => pure []
  | g :: gs => do pure ((← ofGoal s g) ++ (← ofGoals s gs))
end

def headVar : Query.Term → EM Var
  | .var i => pure i
  | _ => throw (.unsupportedGoal "a head argument that is not a variable")

/-- Convert one decoded clause, run in scope `s`, into an annotated query: the
head's distinct variables are the answer variables. -/
def ofDecoded (s : Scope) : Query.Clause → EM Query
  | .mk _ args body => do
    let vs ← args.mapM headVar
    let answer := vs.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []
    pure (Query.annotate ⟨answer, ← ofGoals s body⟩)

/-! ## Laws -/

mutual
/-- No Match carries a scope of its own yet: the form `flatten` starts from. -/
def Goal.unscoped : Goal → Bool
  | .match_ m => m.scope == .all
  | .not _ b => Goal.unscopedL b
  | .scoped _ b => Goal.unscopedL b
  | .call _ _ sc => sc == .all
  | _ => true
def Goal.unscopedL : List Goal → Bool
  | [] => true
  | g :: gs => Goal.unscoped g && Goal.unscopedL gs
end

/-- What a view must satisfy for scopes to behave: every home is a Context,
and every Membership Link starts at a Context. -/
structure ViewOk (V : List Element) : Prop where
  home : ∀ e ∈ V, PS.isContext V e.home = true
  member : ∀ l ∈ V, PS.isMembershipType V l.type = true → ∀ x o, l.link = some (x, o) → PS.isContext V x = true

section Laws
variable {I : Interp} {V : List Element} {s : Option Scope} {σ : Subst}

theorem SatAll_iff {gs : List Goal} : SatAll I V s σ gs ↔ ∀ g ∈ gs, SatGoal I V s σ g := by
  induction gs with
  | nil => simp [SatAll]
  | cons g gs ih => simp [SatAll, ih]

theorem SatAll_append {l l' : List Goal} : SatAll I V s σ (l ++ l') ↔ SatAll I V s σ l ∧ SatAll I V s σ l' := by
  simp only [SatAll_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩
  · rintro ⟨h, h'⟩ g (hg | hg); exact h g hg; exact h' g hg

mutual
theorem SatGoal_indep {J : Interp} : ∀ (g : Goal) {s : Option Scope} {σ : Subst}, Goal.hasCall g = false →
    (SatGoal I V s σ g ↔ SatGoal J V s σ g)
  | .match_ _, _, _, _ => by simp only [SatGoal]
  | .cmp _ _ _, _, _, _ => by simp only [SatGoal]
  | .not _ b, _, _, h => by
    simp only [Goal.hasCall] at h
    simp only [SatGoal]
    constructor
    · rintro hn ⟨σ', h1, h2⟩; exact hn ⟨σ', h1, (SatAll_indep b h).2 h2⟩
    · rintro hn ⟨σ', h1, h2⟩; exact hn ⟨σ', h1, (SatAll_indep b h).1 h2⟩
  | .scoped _ b, _, _, h => by
    simp only [Goal.hasCall] at h
    simp only [SatGoal]
    exact SatAll_indep b h
  | .call _ _ _, _, _, h => by simp [Goal.hasCall] at h
theorem SatAll_indep {J : Interp} : ∀ (gs : List Goal) {s : Option Scope} {σ : Subst}, Goal.hasCallL gs = false →
    (SatAll I V s σ gs ↔ SatAll J V s σ gs)
  | [], _, _, _ => by simp only [SatAll]
  | g :: gs, _, _, h => by
    simp only [Goal.hasCallL, Bool.or_eq_false_iff] at h
    simp only [SatAll]
    exact and_congr (SatGoal_indep g h.1) (SatAll_indep gs h.2)
end

mutual
theorem vars_annotate : ∀ (o : List Var) (g : Goal), Goal.vars (Goal.annotate o g) = Goal.vars g
  | _, .match_ _ => by simp [Goal.annotate]
  | _, .cmp _ _ _ => by simp [Goal.annotate]
  | o, .not _ b => by simp only [Goal.annotate, Goal.vars]; exact varsL_annotateL o [] b
  | o, .scoped _ b => by simp only [Goal.annotate, Goal.vars]; rw [varsL_annotateL]
  | _, .call _ _ _ => by simp [Goal.annotate]
theorem varsL_annotateL : ∀ (o before : List Var) (gs : List Goal),
    Goal.varsL (Goal.annotateL o before gs) = Goal.varsL gs
  | _, _, [] => by simp [Goal.annotateL]
  | o, before, g :: gs => by
    simp only [Goal.annotateL, Goal.varsL]
    rw [vars_annotate, varsL_annotateL]
end

mutual
theorem annotate_idem : ∀ (o : List Var) (g : Goal), Goal.annotate o (Goal.annotate o g) = Goal.annotate o g
  | _, .match_ _ => by simp [Goal.annotate]
  | _, .cmp _ _ _ => by simp [Goal.annotate]
  | o, .not _ b => by simp only [Goal.annotate]; rw [varsL_annotateL, annotateL_idem]
  | o, .scoped _ b => by simp only [Goal.annotate]; rw [annotateL_idem]
  | _, .call _ _ _ => by simp [Goal.annotate]
theorem annotateL_idem : ∀ (o before : List Var) (gs : List Goal),
    Goal.annotateL o before (Goal.annotateL o before gs) = Goal.annotateL o before gs
  | _, _, [] => by simp [Goal.annotateL]
  | o, before, g :: gs => by
    simp only [Goal.annotateL]
    rw [varsL_annotateL, vars_annotate, annotate_idem, annotateL_idem]
end

theorem annotate_annotated (q : Query) : Annotated q.annotate := by
  unfold Annotated Query.annotate
  simp only [annotateL_idem]

-- @tg: verifies:: [[openspec:query#Negation is scoped absence]] {level: proof}
theorem not_iff_absent {ls : List Var} {body : List Goal} :
    SatGoal I V s σ (.not ls body) ↔ ∀ σ' : Subst, (∀ v, v ∉ ls → σ' v = σ v) → ¬ SatAll I V s σ' body := by
  simp only [SatGoal, not_exists, not_and]

-- @tg: verifies:: [[openspec:query#Negation is scoped absence]] {level: proof}
theorem not_local {ls : List Var} {body : List Goal} {σ₁ σ₂ : Subst} (h : ∀ v, v ∉ ls → σ₁ v = σ₂ v) :
    SatGoal I V s σ₁ (.not ls body) ↔ SatGoal I V s σ₂ (.not ls body) := by
  simp only [SatGoal]
  constructor
  · rintro hn ⟨σ', h', hs⟩; exact hn ⟨σ', fun v hv => (h' v hv).trans (h v hv).symm, hs⟩
  · rintro hn ⟨σ', h', hs⟩; exact hn ⟨σ', fun v hv => (h' v hv).trans (h v hv), hs⟩

-- @tg: verifies:: [[openspec:query#Scope terms]] {level: proof}
theorem memberB_nonctx {m x : Id} (hv : ViewOk V) (hm : PS.isContext V m = false) : memberB V m x = false := by
  unfold memberB
  rw [Bool.or_eq_false_iff]
  constructor
  · split
    · rename_i e he
      unfold PS.find at he
      have hmem : e ∈ V := List.mem_of_find?_eq_some he
      cases hh : (e.home == m)
      · rfl
      · have h1 := hv.home e hmem
        rw [beq_iff_eq.1 hh, hm] at h1; cases h1
    · rfl
  · rw [List.any_eq_false]
    intro l hl hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have h1 := hv.member l hl hc.1.1 m (.ref x) hc.1.2
    rw [hm] at h1; cases h1

-- `view_wf` (every reachable graph's live set is a `ViewOk` view) lives in
-- `ViewWf.lean`, which can see the commit rules of `FastCheck.lean`.

-- @tg: verifies:: [[openspec:query#Comparisons]] {level: proof}
theorem cmp_iff {op : CmpOp} {a b : Term} : cmp op a b = true ↔ match op with
    | .eq => a = b
    | .ne => a ≠ b
    | .lt => ∃ x y, a = .val x ∧ b = .val y ∧ x.prim = y.prim ∧ Value.cmp x y = .lt
    | .le => ∃ x y, a = .val x ∧ b = .val y ∧ x.prim = y.prim ∧ (Value.cmp x y).isLE = true := by
  cases op <;> cases a <;> cases b <;> simp [cmp]

/-! `boundSet` against `Bound`: one round of `=` binding, pair by pair. -/

def eqStep (B : List Var) : Slot × Slot → List Var := fun (a, b) =>
    match a, b with
    | .var v, b => if b.known B && !B.contains v then B ++ [v] else
        match b with | .var w => if Slot.known B (.var v) && !B.contains w then B ++ [w] else B | _ => B
    | a, .var w => if a.known B && !B.contains w then B ++ [w] else B
    | _, _ => B

theorem eqRound_eq (B : List Var) (es : List (Slot × Slot)) : eqRound B es = es.foldl eqStep B := rfl

def Fires (B : List Var) (p : Slot × Slot) (x : Var) : Prop :=
  (p.1 = .var x ∧ p.2.known B = true) ∨ (p.2 = .var x ∧ p.1.known B = true)

theorem eqStep_cases (B : List Var) (p : Slot × Slot) :
    eqStep B p = B ∨ ∃ x, x ∉ B ∧ eqStep B p = B ++ [x] ∧ Fires B p x := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [eqStep, Slot.known, Fires] <;> grind

theorem known_mono {B B' : List Var} (h : ∀ x ∈ B, x ∈ B') {s : Slot} : s.known B = true → s.known B' = true := by
  cases s <;> simp [Slot.known] <;> grind

def fullyB (B : List Var) (p : Slot × Slot) : Bool := p.1.vars.all B.contains && p.2.vars.all B.contains

theorem fullyB_mono {B B' : List Var} (h : ∀ x ∈ B, x ∈ B') {p : Slot × Slot} : fullyB B p = true → fullyB B' p = true := by
  simp only [fullyB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  grind

theorem eqStep_sup {B : List Var} {p : Slot × Slot} {x : Var} (hx : x ∈ B) : x ∈ eqStep B p := by
  rcases eqStep_cases B p with h | ⟨y, -, h, -⟩ <;> rw [h] <;> simp [hx]

theorem foldl_sup : ∀ (l : List (Slot × Slot)) {B : List Var} {x : Var}, x ∈ B → x ∈ l.foldl eqStep B
  | [], _, _, hx => hx
  | _ :: l, _, _, hx => foldl_sup l (eqStep_sup hx)

theorem foldl_length : ∀ (l : List (Slot × Slot)) (B : List Var), B.length ≤ (l.foldl eqStep B).length
  | [], _ => Nat.le_refl _
  | p :: l, B => by
    refine Nat.le_trans ?_ (foldl_length l (eqStep B p))
    rcases eqStep_cases B p with h | ⟨y, -, h, -⟩ <;> rw [h] <;> simp

/-- At a fixpoint of a round, no pair fires. -/
theorem step_of_fix : ∀ (l : List (Slot × Slot)) {B : List Var}, l.foldl eqStep B = B → ∀ p ∈ l, eqStep B p = B
  | [], _, _, _, hp => by simp at hp
  | q :: l, B, h, p, hp => by
    have hq : eqStep B q = B := by
      rcases eqStep_cases B q with hq | ⟨y, -, hq, -⟩
      · exact hq
      · have := foldl_length l (eqStep B q)
        simp only [List.foldl_cons] at h
        rw [h, hq] at this; simp at this; omega
    simp only [List.foldl_cons, hq] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hq
    · exact step_of_fix l h p hp

/-- A changing round settles some pair. -/
theorem settles : ∀ (l : List (Slot × Slot)) {B : List Var}, l.foldl eqStep B ≠ B →
    ∃ p ∈ l, fullyB B p = false ∧ fullyB (l.foldl eqStep B) p = true
  | [], _, h => absurd rfl h
  | q :: l, B, h => by
    simp only [List.foldl_cons] at h ⊢
    rcases eqStep_cases B q with hq | ⟨y, hy, hq, hf⟩
    · rw [hq] at h ⊢
      obtain ⟨p, hp, h1, h2⟩ := settles l h
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
    · refine ⟨q, List.mem_cons_self .., ?_, ?_⟩
      · rcases q with ⟨a, b⟩
        simp only [fullyB, Bool.and_eq_false_iff, List.all_eq_false, List.contains_iff_mem]
        rcases hf with ⟨ha, -⟩ | ⟨hb, -⟩
        · left; subst ha; simp [Slot.vars, hy]
        · right; subst hb; simp [Slot.vars, hy]
      · apply fullyB_mono (fun x hx => foldl_sup l hx)
        rw [hq]
        rcases q with ⟨a, b⟩
        simp only [fullyB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
        rcases hf with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp only at ha hb <;> subst_vars
        · cases b <;> simp_all [Slot.vars, Slot.known]
        · cases a <;> simp_all [Slot.vars, Slot.known]

theorem countP_lt {B B' : List Var} (hm : ∀ x ∈ B, x ∈ B') : ∀ (l : List (Slot × Slot)),
    (∃ p ∈ l, fullyB B p = false ∧ fullyB B' p = true) →
    l.countP (fun p => !fullyB B' p) < l.countP (fun p => !fullyB B p)
  | [], ⟨_, hp, _⟩ => by simp at hp
  | q :: l, ⟨p, hp, h1, h2⟩ => by
    have hle : ∀ l : List (Slot × Slot), l.countP (fun p => !fullyB B' p) ≤ l.countP (fun p => !fullyB B p) := by
      intro l
      apply List.countP_mono_left
      intro x _ hx
      cases h : fullyB B x
      · rfl
      · simp [fullyB_mono hm h] at hx
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [h1, h2]; have := hle l; omega
    · have := countP_lt hm l ⟨p, hp, h1, h2⟩
      split <;> split <;> grind [fullyB_mono]

theorem boundF_fix {es : List (Slot × Slot)} {B : List Var} (h : eqRound B es = B) : ∀ n, boundF n B es = B
  | 0 => rfl
  | n + 1 => by simp only [boundF, h]; exact boundF_fix h n

theorem boundF_settles (es : List (Slot × Slot)) : ∀ (n : Nat) (B : List Var),
    es.countP (fun p => !fullyB B p) < n → eqRound (boundF n B es) es = boundF n B es
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, B, h => by
    simp only [boundF]
    by_cases hf : eqRound B es = B
    · rw [hf, boundF_fix hf]; exact hf
    · apply boundF_settles es n
      rw [eqRound_eq] at hf ⊢
      have := countP_lt (fun x hx => foldl_sup es hx) es (settles es hf)
      omega

theorem boundF_sup : ∀ (n : Nat) {B : List Var} {es : List (Slot × Slot)} {x : Var}, x ∈ B → x ∈ boundF n B es
  | 0, _, _, _, hx => hx
  | n + 1, _, es, _, hx => boundF_sup n (by rw [eqRound_eq]; exact foldl_sup es hx)

theorem known_bound {outer : List Var} {gs : List Goal} {B : List Var} (hB : ∀ x ∈ B, Bound outer gs x)
    {s : Slot} (h : s.known B = true) : (∀ w, s = .var w → Bound outer gs w) ∧ s ≠ .any := by
  cases s <;> simp_all [Slot.known]

theorem eqStep_sound {outer : List Var} {gs : List Goal} {B : List Var} (hB : ∀ x ∈ B, Bound outer gs x)
    {p : Slot × Slot} (hp : p ∈ Goal.eqsL gs) : ∀ x ∈ eqStep B p, Bound outer gs x := by
  intro x hx
  rcases eqStep_cases B p with h | ⟨y, -, h, hf⟩
  · rw [h] at hx; exact hB x hx
  · rw [h] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hB x hx
    · simp at hx; subst hx
      rcases p with ⟨a, b⟩
      rcases hf with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp only at ha hb <;> subst_vars
      · obtain ⟨h1, h2⟩ := known_bound hB hb; exact Bound.eqR hp h1 h2
      · obtain ⟨h1, h2⟩ := known_bound hB ha; exact Bound.eqL hp h1 h2

theorem foldl_sound {outer : List Var} {gs : List Goal} : ∀ (l : List (Slot × Slot)), (∀ p ∈ l, p ∈ Goal.eqsL gs) →
    ∀ {B : List Var}, (∀ x ∈ B, Bound outer gs x) → ∀ x ∈ l.foldl eqStep B, Bound outer gs x
  | [], _, _, hB => hB
  | p :: l, hl, _, hB => foldl_sound l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (eqStep_sound hB (hl p (List.mem_cons_self ..)))

theorem boundF_sound {outer : List Var} {gs : List Goal} : ∀ (n : Nat) {B : List Var}, (∀ x ∈ B, Bound outer gs x) →
    ∀ x ∈ boundF n B (Goal.eqsL gs), Bound outer gs x
  | 0, _, hB => hB
  | n + 1, _, hB => boundF_sound n (by rw [eqRound_eq]; exact foldl_sound _ (fun _ h => h) hB)

theorem eqStep_closedL {F : List Var} {a : Slot} {v : Var} (h : eqStep F (a, .var v) = F) (ha : a.known F = true) :
    v ∈ F := by
  cases a <;> simp_all [eqStep, Slot.known] <;> grind

theorem eqStep_closedR {F : List Var} {b : Slot} {v : Var} (h : eqStep F (.var v, b) = F) (hb : b.known F = true) :
    v ∈ F := by
  cases b <;> simp_all [eqStep, Slot.known] <;> grind

-- @tg: verifies:: [[openspec:query#Bound variables]] {level: proof}
theorem bound_check_iff {outer : List Var} {gs : List Goal} {v : Var} : v ∈ boundSet outer gs ↔ Bound outer gs v := by
  unfold boundSet
  simp only
  constructor
  · intro hv
    refine boundF_sound _ ?_ v hv
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Bound.outer h
    · exact Bound.match_ h
  · intro hb
    have hfix := boundF_settles (Goal.eqsL gs) ((Goal.eqsL gs).length + 1) (outer ++ Goal.bindsL gs)
      (Nat.lt_succ_of_le (List.countP_le_length))
    rw [eqRound_eq] at hfix
    have hstep := step_of_fix _ hfix
    induction hb with
    | outer h => exact boundF_sup _ (List.mem_append_left _ h)
    | match_ h => exact boundF_sup _ (List.mem_append_right _ h)
    | @eqL a w hp _ ha ih =>
      apply eqStep_closedL (hstep _ hp)
      cases a with
      | var u => simpa [Slot.known] using ih u rfl
      | term => rfl
      | any => exact absurd rfl ha
    | @eqR b w hp _ hb ih =>
      apply eqStep_closedR (hstep _ hp)
      cases b with
      | var u => simpa [Slot.known] using ih u rfl
      | term => rfl
      | any => exact absurd rfl hb

mutual
theorem safeB_iff : ∀ (g : Goal) (outer : List Var) (gs rest : List Goal),
    Goal.safeB (boundSet outer gs) (boundSet outer rest) g = true ↔ SafeGoal outer gs rest g
  | .match_ m, outer, gs, rest => by
    simp only [Goal.safeB, SafeGoal, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      bound_check_iff, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
    cases m.withSubtypes <;> simp
  | .cmp _ a b, outer, gs, rest => by
    simp only [Goal.safeB, SafeGoal, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      bound_check_iff, bne_iff_ne, ne_eq, List.mem_append]
    grind
  | .not ls body, outer, gs, rest => by
    simp only [Goal.safeB, SafeGoal, Goal.safeConj, SafeConj, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem, Bool.or_eq_true, bound_check_iff, safeEach_iff body (boundSet outer gs) body []]
    apply and_congr_left'
    apply forall_congr'; intro v; apply forall_congr'; intro _
    by_cases h : v ∈ ls <;> simp [h]
  | .scoped sl body, outer, gs, rest => by
    simp only [Goal.safeB, SafeGoal, Goal.safeConj, SafeConj, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem, bound_check_iff, bne_iff_ne, ne_eq,
      safeEach_iff body (boundSet outer rest) body [], and_assoc]
  | .call _ _ sc, outer, gs, rest => by
    simp only [Goal.safeB, SafeGoal, List.all_eq_true, List.contains_iff_mem, bound_check_iff]
theorem safeEach_iff : ∀ (l : List Goal) (outer : List Var) (gs before : List Goal),
    Goal.safeEach outer (boundSet outer gs) before l = true ↔ SafeEach outer gs before l
  | [], _, _, _ => by simp [Goal.safeEach, SafeEach]
  | g :: l, outer, gs, before => by
    simp only [Goal.safeEach, SafeEach, Bool.and_eq_true, safeB_iff g outer gs (before ++ l),
      safeEach_iff l outer gs (before ++ [g])]
end

-- @tg: verifies:: [[openspec:query#Safe queries]] {level: proof}
theorem safe_check_iff {q : Query} : q.safe = true ↔ Safe q := by
  simp only [Query.safe, Safe, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bound_check_iff,
    Goal.safeConj, SafeConj, safeEach_iff, Option.isNone_iff_eq_none, and_assoc]

theorem isAnswer_indep_interp {g : Graph} {a : AsOf} {sc : Scope} {q : Query} {τ : Answer} :
    Goal.hasCallL q.body = false → (IsAnswerI I g a sc q τ ↔ IsAnswer g a sc q τ) := by
  intro h
  unfold IsAnswer IsAnswerI
  exact exists_congr fun σ => and_congr_left' (SatAll_indep q.body h)

theorem resolve_congr {r : ScopeRef} {σ' : Subst} (h : ∀ v ∈ r.vars, σ' v = σ v) :
    r.resolve σ' s = r.resolve σ s := by
  cases r with
  | all => rfl
  | slot x =>
    cases x with
    | var v => simp [ScopeRef.resolve, Slot.scope?, Slot.get, h v (by simp [ScopeRef.vars, Slot.vars])]
    | term _ => rfl
    | any => rfl

theorem matchesEl_scope {m : Match} {r : ScopeRef} {e : Element} (hm : m.scope = .all) :
    matchesEl V s σ { m with scope := r } e = matchesEl V (r.resolve σ s) σ m e := by
  simp only [matchesEl, typeAgrees, hm, ScopeRef.resolve]

mutual
/-- No negation in `g` has a variable of `vs` (the innermost scope) among its locals. -/
def Goal.localsFree (vs : List Var) : Goal → Bool
  | .not ls b => ls.all (fun v => !vs.contains v) && Goal.localsFreeL vs b
  | .scoped sl b => Goal.localsFreeL sl.vars b
  | _ => true
def Goal.localsFreeL (vs : List Var) : List Goal → Bool
  | [] => true
  | g :: gs => Goal.localsFree vs g && Goal.localsFreeL vs gs
end

mutual
theorem flatten_sat : ∀ (g : Goal) {r : ScopeRef} {s : Option Scope} {σ : Subst},
    Goal.unscoped g = true → Goal.localsFree r.vars g = true →
    (SatAll I V s σ (Goal.flatten r g) ↔ SatGoal I V (r.resolve σ s) σ g)
  | .match_ m, r, s, σ, hu, _ => by
    simp only [Goal.unscoped, beq_iff_eq] at hu
    show SatMatch V s σ { m with scope := r } ∧ True ↔ SatMatch V (r.resolve σ s) σ m
    unfold SatMatch
    rw [and_true]
    exact exists_congr fun e => and_congr_right fun _ => by rw [matchesEl_scope hu]
  | .cmp _ _ _, _, _, _, _, _ => by simp only [Goal.flatten, SatAll, SatGoal, and_true]
  | .call p as sc, r, s, σ, hu, _ => by
    simp only [Goal.unscoped, beq_iff_eq] at hu
    subst hu
    simp only [Goal.flatten, SatAll, SatGoal, and_true, ScopeRef.resolve]
  | .scoped sl b, r, s, σ, hu, hl => by
    simp only [Goal.unscoped] at hu
    simp only [Goal.localsFree] at hl
    simp only [Goal.flatten, SatGoal]
    exact flattenL_sat (r := .slot sl) b hu hl
  | .not ls b, r, s, σ, hu, hl => by
    simp only [Goal.unscoped] at hu
    simp only [Goal.localsFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hl
    simp only [Goal.flatten, SatAll, and_true, SatGoal]
    apply not_congr
    apply exists_congr
    intro σ'
    apply and_congr_right
    intro hσ
    rw [flattenL_sat b hu hl.2]
    rw [resolve_congr (fun v hv => hσ v (fun hm => by
      have h1 := hl.1 v hm
      simp [hv] at h1))]
theorem flattenL_sat : ∀ (gs : List Goal) {r : ScopeRef} {s : Option Scope} {σ : Subst},
    Goal.unscopedL gs = true → Goal.localsFreeL r.vars gs = true →
    (SatAll I V s σ (Goal.flattenL r gs) ↔ SatAll I V (r.resolve σ s) σ gs)
  | [], _, _, _, _, _ => by simp only [Goal.flattenL, SatAll]
  | g :: gs, r, s, σ, hu, hl => by
    simp only [Goal.unscopedL, Bool.and_eq_true] at hu
    simp only [Goal.localsFreeL, Bool.and_eq_true] at hl
    simp only [Goal.flattenL, SatAll]
    rw [SatAll_append, flatten_sat g hu.1 hl.1, flattenL_sat gs hu.2 hl.2]
end

theorem mem_foldl_dedup {v : Var} : ∀ (l init : List Var),
    v ∈ l.foldl (fun acc w => if acc.contains w then acc else acc ++ [w]) init ↔ v ∈ init ∨ v ∈ l
  | [], init => by simp
  | w :: ws, init => by
    rw [List.foldl_cons, mem_foldl_dedup ws]
    split
    · rename_i hw
      have hw' := List.contains_iff_mem.1 hw
      simp only [List.mem_cons]
      constructor
      · rintro (h | h); exact .inl h; exact .inr (.inr h)
      · rintro (h | rfl | h); exact .inl h; exact .inl hw'; exact .inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h); exact .inl h; exact .inr (.inl rfl); exact .inr (.inr h)
      · rintro (h | rfl | h); exact .inl (.inl h); exact .inl (.inr rfl); exact .inr h

theorem mem_sortVars {v : Var} {l : List Var} : v ∈ sortVars l ↔ v ∈ l := by
  unfold sortVars
  rw [List.mem_mergeSort, mem_foldl_dedup]
  simp

mutual
theorem localsFree_annotate : ∀ (o vs : List Var) (g : Goal), (∀ v ∈ vs, v ∈ o) →
    Goal.localsFree vs (Goal.annotate o g) = true
  | _, _, .match_ _, _ => by simp [Goal.annotate, Goal.localsFree]
  | _, _, .cmp _ _ _, _ => by simp [Goal.annotate, Goal.localsFree]
  | _, _, .call _ _ _, _ => by simp [Goal.annotate, Goal.localsFree]
  | o, vs, .scoped sl b, _ => by
    simp only [Goal.annotate, Goal.localsFree]
    exact localsFreeL_annotateL (o ++ sl.vars) [] sl.vars b (fun v hv => List.mem_append_right _ hv)
  | o, vs, .not _ b, h => by
    simp only [Goal.annotate, Goal.localsFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨fun v hv => ?_, localsFreeL_annotateL o [] vs b h⟩
    cases hc : vs.contains v
    · rfl
    · have hvo := h v (List.contains_iff_mem.1 hc)
      have := (mem_sortVars.1 hv)
      simp [List.mem_filter, hvo] at this
theorem localsFreeL_annotateL : ∀ (o before vs : List Var) (gs : List Goal), (∀ v ∈ vs, v ∈ o) →
    Goal.localsFreeL vs (Goal.annotateL o before gs) = true
  | _, _, _, [], _ => by simp [Goal.annotateL, Goal.localsFreeL]
  | o, before, vs, g :: gs, h => by
    simp only [Goal.annotateL, Goal.localsFreeL, Bool.and_eq_true]
    exact ⟨localsFree_annotate _ vs g (fun v hv => List.mem_append_left _ (List.mem_append_left _ (h v hv))),
      localsFreeL_annotateL o _ vs gs h⟩
end

theorem Annotated.localsFree {q : Query} (h : Annotated q) : Goal.localsFreeL [] q.body = true := by
  have hb : Goal.annotateL q.answer [] q.body = q.body := by
    have := congrArg Query.body h
    simpa [Query.annotate] using this
  rw [← hb]
  exact localsFreeL_annotateL q.answer [] [] q.body (by simp)

-- @tg: verifies:: [[openspec:query#Scope of a goal]] {level: proof}
/-- `flatten` keeps the meaning of an unscoped conjunction whose scope
variables are never local to a negation inside their scope. -/
theorem scope_flatten {r : ScopeRef} {gs : List Goal} : Goal.unscopedL gs = true →
    Goal.localsFreeL r.vars gs = true →
    (SatAll I V s σ (Goal.flattenL r gs) ↔ SatAll I V (r.resolve σ s) σ gs) :=
  flattenL_sat gs

-- @tg: verifies:: [[openspec:query#Scope of a goal]] {level: proof}
theorem scope_innermost {a b : Slot} {gs : List Goal} :
    SatGoal I V s σ (.scoped a [.scoped b gs]) ↔ SatGoal I V s σ (.scoped b gs) := by
  simp [SatGoal, SatAll]

end Laws

/-! ## Guards -/

section Guards
private def v (i : Nat) : Query.Term := .var i
private def alice : Id := 70001
private def nameT : Id := 70002
private def p : Id := 70003

-- @tg: verifies:: [[openspec:query#Accepted query form#Comparison builtin becomes a comparison]] {level: unit}
#guard ofDecoded .all (.mk p [v 0] [.call Builtin.ne [v 0, .val (.str [])]]) ==
  .ok ⟨[0], [.cmp .ne (.var 0) (.term (.val (.str [])))]⟩

-- @tg: verifies:: [[openspec:query#Accepted query form#Greater-than is read with its sides swapped]] {level: unit}
#guard ofDecoded .all (.mk p [v 0] [.call Builtin.gt [v 0, .val (.int 3)]]) ==
  .ok ⟨[0], [.cmp .lt (.term (.val (.int 3))) (.var 0)]⟩

-- A `=>` goal is refused, and so are a constant head argument, a disjunction and a compound term.
#guard ofDecoded .all (.mk p [v 0] [.hyp [] [.call p [v 0]]]) == .error (.unsupportedGoal "=>")
#guard ofDecoded .all (.mk p [.const alice] []) == .error (.unsupportedGoal "a head argument that is not a variable")
#guard ofDecoded .all (.mk p [v 0] [.or [] []]) == .error (.unsupportedGoal "a disjunction")
#guard ofDecoded .all (.mk p [v 0] [.call p [.app p [v 0]]]) == .error (.unsupportedGoal "a compound term")

-- @tg: verifies:: [[openspec:query#Subtype closure in a Match#Closure on an open type slot is refused]] {level: unit}
#guard ofDecoded .all (.mk p [v 0] [.match_ ⟨some (.var 0), none, none, none, none, true, none⟩]) ==
  .error (.unsupportedGoal "a closure Match with _ in its type slot")

-- q.here: dropped as the scope of a run in All, the run's Context otherwise.
#guard ofDecoded .all (.mk p [v 0] [.within (.const Builtin.here) [.call p [v 0]]]) == .ok ⟨[0], [.call p [.var 0] .all]⟩
#guard ofDecoded (.ctx alice) (.mk p [v 0] [.within (.const Builtin.here) [.call p [v 0]]]) ==
  .ok ⟨[0], [.scoped (.term (.ref alice)) [.call p [.var 0] .all]]⟩
#guard ofDecoded (.ctx alice) (.mk p [v 0] [.call Builtin.of [.const Builtin.here, v 0, .const nameT]]) ==
  .ok ⟨[0], [.call Builtin.of [.term (.ref alice), .var 0, .term (.ref nameT)] .all]⟩
#guard ofDecoded .all (.mk p [v 0] [.call Builtin.of [.const Builtin.here, v 0, .const nameT]]) ==
  .error (.unsupportedGoal "q.here outside a scope in a run in All")

-- Annotation: `name X N, not (name X M, M != N)` — M is local, X and N are not.
#guard ofDecoded .all (.mk p [v 0]
    [.match_ ⟨none, none, some (.const nameT), some (.var 0), some (.var 1), true, some .link⟩,
     .not [.match_ ⟨none, none, some (.const nameT), some (.var 0), some (.var 2), true, some .link⟩,
           .call Builtin.ne [v 2, v 1]]]) ==
  .ok ⟨[0], [.match_ { shape := some .link, type := .term (.ref nameT), subject := .var 0, object := .var 1, withSubtypes := true },
             .not [2] [.match_ { shape := some .link, type := .term (.ref nameT), subject := .var 0, object := .var 2, withSubtypes := true },
                       .cmp .ne (.var 2) (.var 1)]]⟩
end Guards

end Metastrudel.Eval
