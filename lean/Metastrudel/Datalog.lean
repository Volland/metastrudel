import Metastrudel.Eval

/-!
# Datalog: the IR, the fragment, ordered safety and stratification

Design D1 and the start of D2 of `add-reasoning`. `lower h` maps one decoded
clause of M2 (`Query.Clause`, homed in `h`) into a small first-order IR, or
reports the first `FragmentReason` in precedence order that applies anywhere
in the clause. `OrderedSafe` judges the lowered clause left to right
([[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]), with `X = t` as a
binder ([[tg.md/adr/0076-safety-is-order-free-and-equality-binds]]).
`stratify` computes the strata of SCCs of the predicate dependency graph, or
a negative cycle.

Every function here is total: structural recursion, or fuel bounded by the
number of predicates.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (CmpOp)

/-! ## The IR -/

/-- An argument: a variable, an id, a Value, or `q.here` (32900), which
evaluation replaces by the scope of the Call being evaluated (design D2). -/
inductive DTerm
  | var (i : Nat)
  | ref (id : Id)
  | val (v : Value)
  | here
  deriving DecidableEq, Repr, Inhabited

/-- A Match: M2's `Query.MatchPat` with `DTerm` slots. -/
structure DMatch where
  id : Option DTerm
  home : Option DTerm
  ty : Option DTerm
  subject : Option DTerm
  object : Option DTerm
  /-- `q:isa`: the type slot read through the `sub_of` closure, as M3's `typeAgrees`. -/
  withSubtypes : Bool
  shape : Option Query.Shape
  deriving DecidableEq, Repr, Inhabited

inductive Lit
  | match_ (m : DMatch)
  | call (p : Id) (args : List DTerm)
  /-- M2's `Goal.not`; variables only inside are existential, as in M3. -/
  | neg (body : List Lit)
  /-- `;`, M2's `Goal.or`. -/
  | or (l r : List Lit)
  /-- `=`, `!=`, `<`, `=<` with M3's `Eval.cmp`. -/
  | cmp (op : CmpOp) (a b : DTerm)
  /-- `M |- G`, M2's `Goal.within`. -/
  | scoped (m : DTerm) (body : List Lit)
  deriving Repr, Inhabited, BEq

structure DClause where
  head : Id
  args : List DTerm
  body : List Lit
  home : Id
  deriving Repr, Inhabited, BEq

/-! ## Fragment reasons -/

/-- The closed list of fragment reasons, in precedence order. -/
-- @tg: implements:: [[openspec:reasoning#Fragment reasons]]
inductive FragmentReason
  | higherOrder
  | hypothetical
  | cut
  /-- Kept for the closed list; M2's AST has no CHR form, so `lower` never produces it. -/
  | chr
  | functionSymbol
  | unsafeVariable
  | unsafeHead
  deriving DecidableEq, Repr, Inhabited

/-- The kebab-case name used in reports and test vectors. -/
def FragmentReason.name : FragmentReason → String
  | .higherOrder => "higher-order"
  | .hypothetical => "hypothetical"
  | .cut => "cut"
  | .chr => "chr"
  | .functionSymbol => "function-symbol"
  | .unsafeVariable => "unsafe-variable"
  | .unsafeHead => "unsafe-head"

/-- The reasons in precedence order. -/
def FragmentReason.precedence : List FragmentReason :=
  [.higherOrder, .hypothetical, .cut, .chr, .functionSymbol, .unsafeVariable, .unsafeHead]

/-- The reasons `lower` reports, in precedence order. -/
def lowerReasons : List FragmentReason := [.higherOrder, .hypothetical, .cut, .chr, .functionSymbol]

/-! ## Scanning a clause for lowering reasons -/


mutual
def termReasons : Query.Term → List FragmentReason
  | .var _ | .const _ | .val _ => []
  | .app _ args => .functionSymbol :: termsReasons args
  | .lam _ b => .higherOrder :: termReasons b
def termsReasons : List Query.Term → List FragmentReason
  | [] => []
  | t :: ts => termReasons t ++ termsReasons ts
end

/-- A Call of `!` is a cut; a Call of `is` or an arithmetic builtin a function symbol. -/
def callReasons (p : Id) : List FragmentReason :=
  if p = Eval.Builtin.cut then [.cut]
  else if Eval.Builtin.arithmetic.contains p then [.functionSymbol]
  else []

mutual
/-- Every lowering reason that occurs in a goal, assumed clauses included. -/
def goalReasons : Query.Goal → List FragmentReason
  | .match_ _ => []
  | .call p args => callReasons p ++ termsReasons args
  | .or l r => goalsReasons l ++ goalsReasons r
  | .not b => goalsReasons b
  | .pi _ b => .higherOrder :: goalsReasons b
  | .sigma _ b => .higherOrder :: goalsReasons b
  | .hyp a b => .hypothetical :: (clausesReasons a ++ goalsReasons b)
  | .within _ b => goalsReasons b
def goalsReasons : List Query.Goal → List FragmentReason
  | [] => []
  | g :: gs => goalReasons g ++ goalsReasons gs
def clauseReasons : Query.Clause → List FragmentReason
  | .mk _ args body => termsReasons args ++ goalsReasons body
def clausesReasons : List Query.Clause → List FragmentReason
  | [] => []
  | c :: cs => clauseReasons c ++ clausesReasons cs
end

/-- The first lowering reason, in precedence order, found anywhere in the clause. -/
def lowerReason? (c : Query.Clause) : Option FragmentReason :=
  lowerReasons.find? (clauseReasons c).contains

/-! ## Lowering -/

def lowerConst (x : Id) : DTerm := if x = Eval.Builtin.here then .here else .ref x

def lowerSlot : Query.Slot → DTerm
  | .var i => .var i
  | .const x => lowerConst x
  | .val v => .val v

def lowerTerm : Query.Term → Except FragmentReason DTerm
  | .var i => pure (.var i)
  | .const x => pure (lowerConst x)
  | .val v => pure (.val v)
  | .app _ _ => throw .functionSymbol
  | .lam _ _ => throw .higherOrder

def lowerMatch (m : Query.MatchPat) : DMatch :=
  { id := m.id.map lowerSlot, home := m.home.map lowerSlot, ty := m.ty.map lowerSlot,
    subject := m.subject.map lowerSlot, object := m.object.map lowerSlot,
    withSubtypes := m.withSubtypes, shape := m.shape }

/-- A comparison builtin becomes `cmp`, `>` and `>=` with their sides swapped,
as M3's `ofCall`; every other predicate, `of` included, stays a Call. -/
def lowerCall (p : Id) (args : List Query.Term) : Except FragmentReason Lit := do
  let as ← args.mapM lowerTerm
  if p = Eval.Builtin.cut then throw .cut
  if Eval.Builtin.arithmetic.contains p then throw .functionSymbol
  let two (k : DTerm → DTerm → Lit) : Lit :=
    match as with
    | [a, b] => k a b
    | _ => .call p as
  pure <|
    if p = Eval.Builtin.eq then two (.cmp .eq)
    else if p = Eval.Builtin.ne then two (.cmp .ne)
    else if p = Eval.Builtin.lt then two (.cmp .lt)
    else if p = Eval.Builtin.le then two (.cmp .le)
    else if p = Eval.Builtin.gt then two (fun a b => .cmp .lt b a)
    else if p = Eval.Builtin.ge then two (fun a b => .cmp .le b a)
    else .call p as

mutual
def lowerGoal : Query.Goal → Except FragmentReason Lit
  | .match_ m => pure (.match_ (lowerMatch m))
  | .call p args => lowerCall p args
  | .or l r => do pure (.or (← lowerGoals l) (← lowerGoals r))
  | .not b => do pure (.neg (← lowerGoals b))
  | .pi _ _ => throw .higherOrder
  | .sigma _ _ => throw .higherOrder
  | .hyp _ _ => throw .hypothetical
  | .within s b => do pure (.scoped (lowerSlot s) (← lowerGoals b))
def lowerGoals : List Query.Goal → Except FragmentReason (List Lit)
  | [] => pure []
  | g :: gs => do pure ((← lowerGoal g) :: (← lowerGoals gs))
end

/-- Lower a clause homed in `h`. The whole clause is scanned for each lowering
reason in precedence order before one is reported, so the reason does not
depend on where in the body the constructs stand. -/
-- @tg: implements:: [[openspec:reasoning#Datalog fragment]]
-- @tg: implements:: [[openspec:reasoning#Fragment reasons]]
def lower (h : Id) (c : Query.Clause) : Except FragmentReason DClause :=
  match lowerReason? c with
  | some r => .error r
  | none => do
    let args ← c.args.mapM lowerTerm
    let body ← lowerGoals c.body
    pure { head := c.pred, args, body, home := h }

/-! ## Ordered safety -/

def DTerm.vars : DTerm → List Nat
  | .var i => [i]
  | _ => []

/-- A non-variable term is always bound. -/
def DTerm.boundIn (b : List Nat) : DTerm → Bool
  | .var i => b.contains i
  | _ => true

def optVars : Option DTerm → List Nat
  | some t => t.vars
  | none => []

def DMatch.vars (m : DMatch) : List Nat :=
  optVars m.id ++ optVars m.home ++ optVars m.ty ++ optVars m.subject ++ optVars m.object

mutual
def Lit.vars : Lit → List Nat
  | .match_ m => m.vars
  | .call _ as => as.flatMap DTerm.vars
  | .neg b => Lit.varsL b
  | .or l r => Lit.varsL l ++ Lit.varsL r
  | .cmp _ a b => a.vars ++ b.vars
  | .scoped m b => m.vars ++ Lit.varsL b
def Lit.varsL : List Lit → List Nat
  | [] => []
  | l :: ls => Lit.vars l ++ Lit.varsL ls
end

def DClause.headVars (c : DClause) : List Nat := c.args.flatMap DTerm.vars

/-- The variables of `vs` not in the bound set `b`. -/
def unbound (b vs : List Nat) : List Nat := vs.filter (fun v => !b.contains v)

/-- `x = y`: a test when both sides are bound; binds the unbound side when
exactly one side is an unbound variable; unsafe when neither side is bound. -/
-- @tg: implements:: [[openspec:reasoning#Equality binds in clauses]]
def eqStep (b : List Nat) (x y : DTerm) : List Nat × List Nat :=
  match x.boundIn b, y.boundIn b, x, y with
  | true, true, _, _ => (b, [])
  | true, false, _, .var j => (b ++ [j], [])
  | false, true, .var i, _ => (b ++ [i], [])
  | _, _, _, _ => (b, unbound b (x.vars ++ y.vars))

mutual
/-- One step of the left-to-right walk: the bound set after the literal, and
the variables it uses before they are bound. `outer` holds the variables of
the clause outside this literal (head included): a `not` must find those of
its variables already bound; its other variables are local to it. -/
def Lit.walk (outer b : List Nat) : Lit → List Nat × List Nat
  | .match_ m => (b ++ m.vars, [])
  | .call _ as => (b ++ as.flatMap DTerm.vars, [])
  | .cmp .eq x y => eqStep b x y
  | .cmp _ x y => (b, unbound b (x.vars ++ y.vars))
  | .neg body =>
    (b, unbound b ((Lit.varsL body).filter outer.contains) ++ (Lit.walkL outer [] b body).2)
  | .or l r =>
    let wl := Lit.walkL outer [] b l
    let wr := Lit.walkL outer [] b r
    (wl.1.filter wr.1.contains, wl.2 ++ wr.2)
  | .scoped m body =>
    let w := Lit.walkL outer [] b body
    (w.1, unbound b m.vars ++ w.2)
/-- The walk over a conjunction; `pre` holds the variables of the literals
already walked in this conjunction. -/
def Lit.walkL (outer pre b : List Nat) : List Lit → List Nat × List Nat
  | [] => (b, [])
  | l :: ls =>
    let w := Lit.walk (outer ++ pre ++ Lit.varsL ls) b l
    let w' := Lit.walkL outer (pre ++ Lit.vars l) w.1 ls
    (w'.1, w.2 ++ w'.2)
end

/-- The walk over a clause body, in stored (`q:pos`) order, from no bound variable. -/
def walkBody (c : DClause) : List Nat × List Nat := Lit.walkL c.headVars [] [] c.body

/-- The variables used by a `not`, `!=`, `<`, `=<`, `=` or a scope before they are bound. -/
def unsafeVariables (c : DClause) : List Nat := (walkBody c).2.eraseDups

/-- The head variables no goal binds. -/
def unsafeHeadVars (c : DClause) : List Nat := (unbound (walkBody c).1 c.headVars).eraseDups

/-- Ordered safety: no variable is used before an earlier binder binds it, and
every head variable is bound by the end of the body. -/
-- @tg: implements:: [[openspec:reasoning#Ordered safety]]
def OrderedSafe (c : DClause) : Prop :=
  (walkBody c).2 = [] ∧ ∀ v ∈ c.headVars, v ∈ (walkBody c).1

def orderedSafe.check (c : DClause) : Bool :=
  (walkBody c).2.isEmpty && c.headVars.all (walkBody c).1.contains

-- @tg: verifies:: [[openspec:reasoning#Ordered safety]] {level: proof}
theorem orderedSafe_check_iff (c : DClause) : orderedSafe.check c = true ↔ OrderedSafe c := by
  simp [orderedSafe.check, OrderedSafe, List.isEmpty_iff, List.all_eq_true]

/-- The safety reason of a lowered clause: `unsafe-variable` before `unsafe-head`. -/
def safetyReason (c : DClause) : Option FragmentReason :=
  if !(walkBody c).2.isEmpty then some .unsafeVariable
  else if !c.headVars.all (walkBody c).1.contains then some .unsafeHead
  else none

theorem safetyReason_eq_none_iff (c : DClause) : safetyReason c = none ↔ OrderedSafe c := by
  rw [← orderedSafe_check_iff]
  unfold safetyReason orderedSafe.check
  cases (walkBody c).2.isEmpty <;> cases c.headVars.all (walkBody c).1.contains <;> simp

/-! ## The fragment -/

/-- A clause homed in `h` is in the Datalog fragment: it lowers and is ordered-safe. -/
def InFragment (h : Id) (c : Query.Clause) : Prop :=
  ∃ d, lower h c = .ok d ∧ OrderedSafe d

def inFragment.check (h : Id) (c : Query.Clause) : Bool :=
  match lower h c with
  | .ok d => orderedSafe.check d
  | .error _ => false

/-- The one reason a clause is outside the fragment: the first in precedence
order that applies. -/
def reason (h : Id) (c : Query.Clause) : Option FragmentReason :=
  match lower h c with
  | .ok d => safetyReason d
  | .error r => some r

-- @tg: verifies:: [[openspec:reasoning#Datalog fragment]] {level: proof}
theorem inFragment_check_iff (h : Id) (c : Query.Clause) :
    inFragment.check h c = true ↔ InFragment h c := by
  unfold inFragment.check InFragment
  cases lower h c <;> simp [orderedSafe_check_iff]

theorem reason_eq_none_iff (h : Id) (c : Query.Clause) : reason h c = none ↔ InFragment h c := by
  unfold reason InFragment
  cases lower h c <;> simp [safetyReason_eq_none_iff]

/-! ## The dependency graph and stratification (design D2) -/

mutual
/-- The predicates a literal Calls, each with whether the Call is under a
`not`. Edges go through `or`, `scoped` and `not` bodies. -/
def Lit.deps (neg : Bool) : Lit → List (Id × Bool)
  | .match_ _ => []
  | .cmp _ _ _ => []
  | .call p _ => [(p, neg)]
  | .neg b => Lit.depsL true b
  | .or l r => Lit.depsL neg l ++ Lit.depsL neg r
  | .scoped _ b => Lit.depsL neg b
def Lit.depsL (neg : Bool) : List Lit → List (Id × Bool)
  | [] => []
  | l :: ls => Lit.deps neg l ++ Lit.depsL neg ls
end

/-- The dependency edges `(p, q, negative)`: a clause of `p` Calls `q`. `of` is
a leaf: clauses whose head is `of` add no edge (M1's `Typed` is its meaning). -/
def edges (P : List DClause) : List (Id × Id × Bool) :=
  P.flatMap fun c =>
    if c.head = Eval.Builtin.of then [] else (Lit.depsL false c.body).map fun (q, n) => (c.head, q, n)

def sortIds (l : List Id) : List Id := l.eraseDups.mergeSort (fun a b => decide (a.raw ≤ b.raw))

/-- The predicates of the graph, in id order. -/
def nodes (P : List DClause) : List Id :=
  sortIds ((P.filter (·.head ≠ Eval.Builtin.of)).map (·.head) ++ (edges P).map (·.2.1))

def Dep (P : List DClause) (p q : Id) : Prop := ∃ n, (p, q, n) ∈ edges P

def NegDep (P : List DClause) (p q : Id) : Prop := (p, q, true) ∈ edges P

/-- Reflexive-transitive dependency. -/
inductive DependsStar (P : List DClause) : Id → Id → Prop
  | refl (p : Id) : DependsStar P p p
  | step {p q r : Id} : Dep P p q → DependsStar P q r → DependsStar P p r

/-- No SCC contains a negated dependency: no predicate depends on itself through a `not`. -/
def Stratified (P : List DClause) : Prop := ∀ p q, NegDep P p q → ¬ DependsStar P q p

def succs (E : List (Id × Id × Bool)) (p : Id) : List Id :=
  E.filterMap fun (a, b, _) => if a = p then some b else none

/-- Breadth-first closure: each round adds at least one new node, so fuel
`|nodes| + 1` suffices. -/
def closure (succ : Id → List Id) : Nat → List Id → List Id → List Id
  | 0, seen, _ => seen
  | fuel + 1, seen, frontier =>
    let next := ((frontier.flatMap succ).eraseDups).filter (fun x => !seen.contains x)
    if next.isEmpty then seen else closure succ fuel (seen ++ next) next

/-- The nodes reachable from `p` in one step or more. -/
def reachable (E : List (Id × Id × Bool)) (fuel : Nat) (p : Id) : List Id :=
  let s := (succs E p).eraseDups
  closure (succs E) fuel s s

/-- The SCCs of `N` (in id order of their least member), each in id order. -/
def sccs (N : List Id) (R : Id → List Id) : List (List Id) :=
  N.foldl (fun acc p =>
    if acc.any (·.contains p) then acc
    else acc ++ [N.filter fun q => q == p || ((R p).contains q && (R q).contains p)]) []

/-- For each SCC, the SCCs it depends on (by index), with whether through a `not`. -/
def compDeps (C : List (List Id)) (E : List (Id × Id × Bool)) : List (List (Nat × Bool)) :=
  C.map fun comp => E.filterMap fun (a, b, n) =>
    if comp.contains a && !comp.contains b then some (C.findIdx (·.contains b), n) else none

/-- Longest weighted paths in the SCC DAG by repeated relaxation; `|C| + 1`
rounds suffice because the DAG has no path longer than `|C| - 1`. -/
def relax (D : List (List (Nat × Bool))) (w : Bool → Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | fuel + 1, l => relax D w fuel (D.map fun ds => ds.foldl (fun m (j, n) => max m (l.getD j 0 + w n)) 0)

/-- Strata of SCCs in evaluation order: an SCC's stratum is the most negations on
a dependency path below it; within a stratum, an SCC comes after the SCCs it
depends on (by height, then by least id). -/
def strataOf (C : List (List Id)) (E : List (Id × Id × Bool)) : List (List (List Id)) :=
  let D := compDeps C E
  let lv := relax D (fun n => if n then 1 else 0) (C.length + 1) (C.map fun _ => 0)
  let ht := relax D (fun _ => 1) (C.length + 1) (C.map fun _ => 0)
  let order := (List.range C.length).mergeSort fun i j =>
    decide (ht.getD i 0 < ht.getD j 0 ∨ (ht.getD i 0 = ht.getD j 0 ∧ i ≤ j))
  let maxL := lv.foldl max 0
  ((List.range (maxL + 1)).map fun l =>
    (order.filter (fun i => lv.getD i 0 == l)).map (C.getD · [])).filter (!·.isEmpty)

/-- Breadth-first search for a path to `target`; `frontier` holds reversed paths. -/
def bfsPath (succ : Id → List Id) (target : Id) : Nat → List Id → List (List Id) → Option (List Id)
  | 0, _, _ => none
  | fuel + 1, seen, frontier =>
    match frontier.find? (·.head? == some target) with
    | some p => some p.reverse
    | none =>
      let (seen', next) := frontier.foldl (fun (acc : List Id × List (List Id)) path =>
        (succ (path.headD 0)).foldl (fun (acc : List Id × List (List Id)) q =>
          if acc.1.contains q then acc else (acc.1 ++ [q], acc.2 ++ [q :: path])) acc) (seen, [])
      if next.isEmpty then none else bfsPath succ target fuel seen' next

/-- The negative cycle through the negative edge `a → b`: `a`, then a shortest
path from `b` back to (but excluding) `a`. -/
def negCycle (E : List (Id × Id × Bool)) (fuel : Nat) (a b : Id) : List Id :=
  match bfsPath (succs E) a fuel [b] [[b]] with
  | some path => a :: path.dropLast
  | none => [a, b]

/-- The strata of SCCs in evaluation order, or the predicates of a negative
cycle (in cycle order, starting at the Caller of the negated edge). -/
-- @tg: implements:: [[openspec:reasoning#Stratification]] {confidence: partial}
def stratify (P : List DClause) : Except (List Id) (List (List (List Id))) :=
  let E := edges P
  let N := nodes P
  let fuel := N.length + 1
  let tbl := N.map fun p => (p, reachable E fuel p)
  let R := fun p => (tbl.lookup p).getD []
  match E.find? (fun (a, b, n) => n && (a == b || (R b).contains a)) with
  | some (a, b, _) => .error (negCycle E fuel a b)
  | none => .ok (strataOf (sccs N R) E)

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) :=
  ⟨fun a b => match a, b with
    | .ok x, .ok y => x == y
    | .error e, .error f => e == f
    | _, _ => false⟩

/-- The index of the stratum that holds `p`. -/
def stratumOf (S : List (List (List Id))) (p : Id) : Option Nat :=
  S.findIdx? (fun st => st.any (·.contains p))

theorem filter_sublist_filter {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, List.Sublist (l.filter p) (l.filter q)
  | [] => List.Sublist.slnil
  | a :: l => by
    have ih := filter_sublist_filter p q h l
    cases hpa : p a <;> cases hqa : q a
    · simpa [List.filter_cons, hpa, hqa] using ih
    · simpa [List.filter_cons, hpa, hqa] using ih.cons a
    · exact absurd (h a hpa) (by simp [hqa])
    · simpa [List.filter_cons, hpa, hqa] using ih.cons₂ a

/-- With fuel above the number of unseen nodes, the breadth-first closure is a closed set
that contains its seed. `frontier` holds the nodes whose successors are not yet read. -/
theorem closure_closed (succ : Id → List Id) (N : List Id) (hN : ∀ x y, y ∈ succ x → y ∈ N) :
    ∀ (fuel : Nat) (seen frontier : List Id),
      (∀ x ∈ frontier, x ∈ seen) →
      (∀ x ∈ seen, x ∉ frontier → ∀ y ∈ succ x, y ∈ seen) →
      (∀ x ∈ seen, x ∈ N) →
      (N.filter fun x => !seen.contains x).length < fuel →
      (∀ x ∈ seen, x ∈ closure succ fuel seen frontier) ∧
      (∀ x ∈ closure succ fuel seen frontier, ∀ y ∈ succ x, y ∈ closure succ fuel seen frontier) := by
  intro fuel
  induction fuel with
  | zero => intro seen frontier _ _ _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    intro seen frontier hf hcl hNs hm
    unfold closure
    dsimp only
    generalize hnx : List.filter (fun x => !seen.contains x) (List.flatMap succ frontier).eraseDups = next
    have hmem : ∀ y, y ∈ next ↔ (∃ f ∈ frontier, y ∈ succ f) ∧ y ∉ seen := by
      intro y
      rw [← hnx, List.mem_filter, List.mem_eraseDups, List.mem_flatMap]
      simp
    split
    · next hemp =>
      refine ⟨fun x hx => hx, ?_⟩
      intro x hx y hy
      by_cases hxf : x ∈ frontier
      · by_cases hys : y ∈ seen
        · exact hys
        · exfalso
          have : y ∈ next := (hmem y).mpr ⟨⟨x, hxf, hy⟩, hys⟩
          rw [List.isEmpty_iff.mp hemp] at this
          simp at this
      · exact hcl x hx hxf y hy
    · next hne =>
      have hnext : ∀ y ∈ next, y ∈ N := by
        intro y hy
        obtain ⟨⟨f, _, hyf⟩, _⟩ := (hmem y).mp hy
        exact hN f y hyf
      have hlt : (N.filter fun x => !(seen ++ next).contains x).length < n := by
        have hsub : List.Sublist (N.filter fun x => !(seen ++ next).contains x) (N.filter fun x => !seen.contains x) :=
          filter_sublist_filter _ _ (fun a ha => by simp at ha ⊢; exact ha.1) N
        have hle := hsub.length_le
        have hne' : next ≠ [] := fun h => by simp [h] at hne
        obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil next hne'
        have hy0N := hnext y0 hy0
        have hy0s : y0 ∉ seen := ((hmem y0).mp hy0).2
        have hin : y0 ∈ N.filter fun x => !seen.contains x := by simp [hy0N, hy0s]
        have hnotin : y0 ∉ N.filter fun x => !(seen ++ next).contains x := by simp [hy0]
        have hneq : (N.filter fun x => !(seen ++ next).contains x).length ≠
            (N.filter fun x => !seen.contains x).length := by
          intro heq
          have := hsub.eq_of_length heq
          rw [this] at hnotin
          exact hnotin hin
        omega
      obtain ⟨hs, hc⟩ := ih (seen ++ next) next (fun x hx => List.mem_append_right _ hx)
        (by
          intro x hx hxn y hy
          have hxs : x ∈ seen := by
            rcases List.mem_append.mp hx with h | h
            · exact h
            · exact absurd h hxn
          by_cases hxf : x ∈ frontier
          · by_cases hys : y ∈ seen
            · exact List.mem_append_left _ hys
            · exact List.mem_append_right _ ((hmem y).mpr ⟨⟨x, hxf, hy⟩, hys⟩)
          · exact List.mem_append_left _ (hcl x hxs hxf y hy))
        (by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hNs x h
          · exact hnext x h)
        hlt
      exact ⟨fun x hx => hs x (List.mem_append_left _ hx), hc⟩

theorem edge_target_mem_nodes (P : List DClause) {a b : Id} {n : Bool} (h : (a, b, n) ∈ edges P) :
    b ∈ nodes P := by
  unfold nodes sortIds
  rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨(a, b, n), h, rfl⟩)

theorem succs_mem_nodes (P : List DClause) (x y : Id) (h : y ∈ succs (edges P) x) : y ∈ nodes P := by
  unfold succs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨a, b, n⟩, hm, he⟩ := h
  by_cases hax : a = x
  · simp only [hax, if_true, Option.some.injEq] at he
    subst he
    exact edge_target_mem_nodes P hm
  · simp [hax] at he

/-- With the fuel `stratify` uses, the nodes reachable from `p` form a closed set that holds
every successor of `p`. -/
theorem reachable_closed (P : List DClause) (p : Id) :
    (∀ y ∈ succs (edges P) p, y ∈ reachable (edges P) ((nodes P).length + 1) p) ∧
    ∀ x ∈ reachable (edges P) ((nodes P).length + 1) p, ∀ y ∈ succs (edges P) x,
      y ∈ reachable (edges P) ((nodes P).length + 1) p := by
  unfold reachable
  have key := closure_closed (succs (edges P)) (nodes P) (succs_mem_nodes P) ((nodes P).length + 1)
    (succs (edges P) p).eraseDups (succs (edges P) p).eraseDups (fun x hx => hx)
    (fun x hx hxn => absurd hx hxn)
    (fun x hx => succs_mem_nodes P p x (List.mem_eraseDups.mp hx))
    (Nat.lt_succ_of_le (List.length_filter_le _ _))
  exact ⟨fun y hy => key.1 y (List.mem_eraseDups.mpr hy), key.2⟩

theorem closed_reach (P : List DClause) (R : List Id)
    (hcl : ∀ x ∈ R, ∀ y ∈ succs (edges P) x, y ∈ R) {y a : Id} (hy : y ∈ R)
    (h : DependsStar P y a) : a ∈ R := by
  induction h with
  | refl => exact hy
  | step hd _ ih =>
    obtain ⟨n, hn⟩ := hd
    refine ih (hcl _ hy _ ?_)
    unfold succs
    rw [List.mem_filterMap]
    exact ⟨_, hn, by simp⟩

theorem lookup_map_some {α β : Type} [BEq α] [LawfulBEq α] (N : List α) (f : α → β) (b : α)
    (hb : b ∈ N) : (N.map fun p => (p, f p)).lookup b = some (f b) := by
  induction N with
  | nil => simp at hb
  | cons q rest ih =>
    simp only [List.map_cons, List.lookup]
    by_cases hq : b == q
    · have := eq_of_beq hq; subst this; simp
    · have hne : b ≠ q := fun h => hq (by simp [h])
      simp only [hq]
      exact ih (by simpa [hne] using hb)

/-- A rule base that `stratify` accepts is stratified. -/
theorem stratify_stratified (P : List DClause) (S : List (List (List Id)))
    (h : stratify P = .ok S) : Stratified P := by
  intro a b hneg hdep
  unfold stratify at h
  simp only at h
  split at h
  · cases h
  · next hfind =>
    have hno := List.find?_eq_none.mp hfind (a, b, true) hneg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, true_and, List.contains_iff_mem,
      not_or] at hno
    obtain ⟨hab, hnc⟩ := hno
    cases hdep with
    | refl => exact hab rfl
    | step hd hrest =>
      rename_i y
      apply hnc
      have hbN := edge_target_mem_nodes P hneg
      rw [lookup_map_some (nodes P) (fun p => reachable (edges P) ((nodes P).length + 1) p) b hbN]
      simp only [Option.getD_some]
      have hcl := reachable_closed P b
      obtain ⟨n, hn⟩ := hd
      have hy : y ∈ reachable (edges P) ((nodes P).length + 1) b := by
        refine hcl.1 y ?_
        unfold succs
        rw [List.mem_filterMap]
        exact ⟨_, hn, by simp⟩
      exact closed_reach P _ hcl.2 hy hrest

theorem stratify_sound (P : List DClause) (S : List (List (List Id))) :
    stratify P = .ok S → Stratified P ∧
      ∀ p q n, (p, q, n) ∈ edges P → ∃ i j, stratumOf S p = some i ∧ stratumOf S q = some j ∧
        j ≤ i ∧ (n = true → j < i) := fun h => ⟨stratify_stratified P S h, sorry⟩

theorem DependsStar.trans {P : List DClause} {p q r : Id} (h : DependsStar P p q) :
    DependsStar P q r → DependsStar P p r := by
  induction h with
  | refl => exact id
  | step hd _ ih => exact fun h2 => .step hd (ih h2)

theorem succs_dep (P : List DClause) (p x : Id) (h : x ∈ succs (edges P) p) : Dep P p x := by
  unfold succs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨a, b, n⟩, hm, he⟩ := h
  by_cases hap : a = p
  · simp only [hap, if_true, Option.some.injEq] at he
    subst he; subst hap
    exact ⟨n, hm⟩
  · simp [hap] at he

/-- The breadth-first closure reports only reachable nodes. -/
theorem closure_sound (P : List DClause) (p : Id) :
    ∀ (fuel : Nat) (seen frontier : List Id), (∀ x ∈ seen, DependsStar P p x) →
      (∀ x ∈ frontier, x ∈ seen) → ∀ x ∈ closure (succs (edges P)) fuel seen frontier, DependsStar P p x := by
  intro fuel
  induction fuel with
  | zero => intro seen frontier hs _ x hx; exact hs x (by simpa [closure] using hx)
  | succ n ih =>
    intro seen frontier hs hf x hx
    unfold closure at hx
    dsimp only at hx
    split at hx
    · exact hs x hx
    · refine ih _ _ ?_ ?_ x hx
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · have hy' := (List.mem_filter.mp hy).1
          rw [List.mem_eraseDups, List.mem_flatMap] at hy'
          obtain ⟨f, hfm, hyf⟩ := hy'
          exact (hs f (hf f hfm)).trans (.step (succs_dep P f y hyf) (.refl y))
      · intro y hy; exact List.mem_append_right _ hy

theorem reachable_sound (P : List DClause) (fuel : Nat) (p x : Id)
    (h : x ∈ reachable (edges P) fuel p) : DependsStar P p x := by
  unfold reachable at h
  refine closure_sound P p fuel _ _ ?_ (fun y hy => hy) x h
  intro y hy
  rw [List.mem_eraseDups] at hy
  exact .step (succs_dep P p y hy) (.refl y)

theorem lookup_map_mem {α β : Type} [BEq α] [LawfulBEq α] (N : List α) (f : α → β) (b : α) (v : β)
    (h : (N.map fun p => (p, f p)).lookup b = some v) : v = f b := by
  induction N with
  | nil => simp at h
  | cons q rest ih =>
    simp only [List.map_cons, List.lookup] at h
    by_cases hq : b == q
    · have := eq_of_beq hq; subst this; simp [hq] at h; exact h.symm
    · simp [hq] at h; exact ih h

theorem stratify_complete (P : List DClause) : Stratified P → ∃ S, stratify P = .ok S := by
  intro hS
  unfold stratify
  simp only
  split
  · rename_i a b n hfind
    exfalso
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨hn, hab | hc⟩ := hp
    · subst hn; subst hab
      exact hS a a hmem (.refl a)
    · subst hn
      refine hS a b hmem ?_
      simp only [List.contains_iff_mem] at hc
      cases hl : ((nodes P).map fun p => (p, reachable (edges P) ((nodes P).length + 1) p)).lookup b with
      | none => simp [hl] at hc
      | some v =>
        simp only [hl, Option.getD_some] at hc
        have := lookup_map_mem (nodes P) (fun p => reachable (edges P) ((nodes P).length + 1) p) b v hl
        subst this
        exact reachable_sound P _ b a hc
  · exact ⟨_, rfl⟩

/-! ## Examples: the scenarios of the Datalog fragment, ordered safety and stratification -/

namespace Examples

open Query (Clause Goal MatchPat)

def lib : Id := 70200
def dependsOn : Id := 70201
def reach : Id := 70202
def p : Id := 70203
def q : Id := 70204
def r : Id := 70205
def alice : Id := 70206
def knows : Id := 70207
def knowsSomeone : Id := 70208
def lonely : Id := 70209
def person : Id := 70210
def move : Id := 70211
def win : Id := 70212

/-- A link Match `type subject object`. -/
def link (t : Id) (s o : Query.Slot) : Goal :=
  .match_ ⟨none, none, some (.const t), some s, some o, false, some .link⟩

/-- `reach X Y :- depends_on X Y.` -/
def reach1 : Clause := .mk reach [.var 0, .var 1] [link dependsOn (.var 0) (.var 1)]
/-- `reach X Z :- reach X Y, depends_on Y Z.` -/
def reach2 : Clause := .mk reach [.var 0, .var 1]
  [.call reach [.var 0, .var 2], link dependsOn (.var 2) (.var 1)]

-- @tg: verifies:: [[openspec:reasoning#Datalog fragment#Recursive path is in the fragment]] {level: unit}
#guard inFragment.check lib reach1 && inFragment.check lib reach2

/-- `p X :- pi x\ (q x => r x).` -/
def hypPi : Clause := .mk p [.var 0] [.pi 1 [.hyp [.mk q [.var 1] []] [.call r [.var 1]]]]

-- @tg: verifies:: [[openspec:reasoning#Datalog fragment#Hypothetical implication is outside]] {level: unit}
#guard reason lib hypPi == some .higherOrder && !inFragment.check lib hypPi

/-- `p N :- q M, N is M + 1.` -/
def arith : Clause := .mk p [.var 0]
  [.call q [.var 1], .call 32909 [.var 0, .app 32910 [.var 1, .val (.int 1)]]]

-- @tg: verifies:: [[openspec:reasoning#Datalog fragment#Arithmetic is outside]] {level: unit}
#guard reason lib arith == some .functionSymbol && !inFragment.check lib arith

/-- `p N :- q M, N is M + 1, !, pi x\ r x.` -/
def allThree : Clause := .mk p [.var 0]
  [.call q [.var 1], .call 32909 [.var 0, .app 32910 [.var 1, .val (.int 1)]],
   .call Eval.Builtin.cut [], .pi 2 [.call r [.var 2]]]

-- @tg: verifies:: [[openspec:reasoning#Fragment reasons#The first reason in precedence is reported]] {level: unit}
#guard reason lib allThree == some .higherOrder && (reason lib allThree).map (·.name) == some "higher-order"

-- precedence between the other lowering reasons, wherever they stand in the body
#guard reason lib (.mk p [.var 0] [.call Eval.Builtin.cut [], .hyp [] [.call r [.var 0]]]) == some .hypothetical
#guard reason lib (.mk p [.var 0] [.call 32909 [.var 0, .val (.int 1)], .call Eval.Builtin.cut []]) == some .cut
#guard reason lib (.mk p [.app 70299 [.var 0]] [.call r [.var 0]]) == some .functionSymbol
#guard reason lib (.mk p [.var 0] [.call r [.lam 1 (.var 1)]]) == some .higherOrder
-- a lowering reason comes before a safety reason
#guard reason lib (.mk p [.var 0, .var 1] [.call Eval.Builtin.cut []]) == some .cut
-- `>` and `>=` lower as swapped `<` and `=<`; `q.here` lowers to `here`
#guard (lower lib (.mk p [.var 0] [.call r [.var 0], .call Eval.Builtin.gt [.var 0, .val (.int 1)],
    .within (.const Eval.Builtin.here) [.call r [.const Eval.Builtin.here]]])).toOption.map (·.body) ==
  some [.call r [.var 0], .cmp .lt (.val (.int 1)) (.var 0), .scoped .here [.call r [.here]]]

/-- `p X :- r X, not (q X).` -/
def negAfter : Clause := .mk p [.var 0] [.call r [.var 0], .not [.call q [.var 0]]]

-- @tg: verifies:: [[openspec:reasoning#Ordered safety#Negation after its binder is safe]] {level: unit}
#guard inFragment.check lib negAfter && reason lib negAfter == none

/-- `p X :- not (q X), r X.` -/
def negBefore : Clause := .mk p [.var 0] [.not [.call q [.var 0]], .call r [.var 0]]

-- @tg: verifies:: [[openspec:reasoning#Ordered safety#Negation before its binder is outside the fragment]] {level: unit}
#guard reason lib negBefore == some .unsafeVariable &&
  (lower lib negBefore).toOption.map unsafeVariables == some [0]

/-- `p X Y :- r X.` -/
def headUnbound : Clause := .mk p [.var 0, .var 1] [.call r [.var 0]]

-- @tg: verifies:: [[openspec:reasoning#Ordered safety#Unbound head variable]] {level: unit}
#guard reason lib headUnbound == some .unsafeHead &&
  (lower lib headUnbound).toOption.map unsafeHeadVars == some [1]

/-- `p X :- X = alice, not (q X).` -/
def eqBinds : Clause := .mk p [.var 0] [.call Eval.Builtin.eq [.var 0, .const alice], .not [.call q [.var 0]]]

-- @tg: verifies:: [[openspec:reasoning#Equality binds in clauses#Equality binds]] {level: unit}
#guard inFragment.check lib eqBinds && reason lib eqBinds == none

-- more safety cases: a local variable of a `not` is existential; `!=` needs both
-- sides bound; `X = Y` with both unbound binds nothing; a scope variable must be
-- bound before `M |- G`; `;` binds what both branches bind
#guard inFragment.check lib (.mk p [.var 0] [.call r [.var 0], .not [.call q [.var 0, .var 1]]])
#guard reason lib (.mk p [.var 0] [.call Eval.Builtin.ne [.var 0, .const alice], .call r [.var 0]]) ==
  some .unsafeVariable
#guard reason lib (.mk p [.var 0] [.call Eval.Builtin.eq [.var 0, .var 1]]) == some .unsafeVariable
#guard reason lib (.mk p [.var 0] [.within (.var 1) [.call r [.var 0]], .call r [.var 1]]) ==
  some .unsafeVariable
#guard inFragment.check lib (.mk p [.var 0] [.call r [.var 1], .within (.var 1) [.call r [.var 0]]])
#guard inFragment.check lib (.mk p [.var 0] [.or [.call q [.var 0]] [.call r [.var 0]]])
#guard reason lib (.mk p [.var 0] [.or [.call q [.var 0]] [.call r [.var 1]]]) == some .unsafeHead

def lowerAll (cs : List Clause) : List DClause :=
  cs.filterMap fun c => (lower lib c).toOption

/-- `knows_someone X :- knows X Y.` and `lonely X :- person X, not (knows_someone X).`,
with `person X` as `of q.here X person`. -/
def lonelyP : List DClause := lowerAll
  [.mk knowsSomeone [.var 0] [link knows (.var 0) (.var 1)],
   .mk lonely [.var 0] [.call Eval.Builtin.of [.const Eval.Builtin.here, .var 0, .const person],
     .not [.call knowsSomeone [.var 0]]]]

-- @tg: verifies:: [[openspec:reasoning#Stratification#Negation on a lower stratum]] {level: unit}
#guard match stratify lonelyP with
  | .ok S => match stratumOf S knowsSomeone, stratumOf S lonely with
    | some i, some j => i < j
    | _, _ => false
  | .error _ => false

/-- `win X :- move X Y, not (win Y).` -/
def winP : List DClause := lowerAll
  [.mk win [.var 0] [link move (.var 0) (.var 1), .not [.call win [.var 1]]]]

-- @tg: verifies:: [[openspec:reasoning#Stratification#Negative cycle]] {level: unit}
#guard stratify winP == .error [win]

-- a negative cycle through two predicates, found through `;` and `M |- G` bodies
#guard stratify (lowerAll
  [.mk p [.var 0] [.call r [.var 0], .or [.not [.call q [.var 0]]] []],
   .mk q [.var 0] [.call r [.var 1], .within (.var 1) [.call p [.var 0]]]]) == .error [p, q]
-- positive recursion is one SCC in one stratum, after the leaf it Calls
#guard stratify (lowerAll [reach1, reach2]) == .ok [[[reach]]]
#guard stratify (lowerAll
  [.mk p [.var 0] [.call q [.var 0]], .mk q [.var 0] [.call p [.var 0], .call r [.var 0]]]) ==
  .ok [[[r], [p, q]]]

end Examples

end Metastrudel.Datalog
