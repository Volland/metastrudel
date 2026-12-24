import Metastrudel.Sig

/-!
# Typing

Design D1, D3 and D4 of `add-typing`: the derived typing judgment `Typed`
(with its External judgment `ext` and its carrier `k`), the Bool decision
`typedB` and `typed_check_iff`; the refinement predicates; one violation
function, Prop, Bool check and agreement theorem per typing rule id of
[[typing-rules]]; and `ConformsT`, `Conforms`, `SigConsistent`,
`RefinementsOk` and `TypedWF` with the laws `conforms_antitone` and
`refined_sound`.

Everything is a total function over `S : List Element`, a present set (the
live set after a delta, or a view). The FastChecker of `FastCheck.lean`
(task 6.x) runs these functions with `holdsAll`.
-/
namespace Metastrudel
namespace Typing

/-! ## External predicates (design D1, D8) -/

/-- The mode of an External predicate; both modes carry their budget, so the
budget is part of an Obligation's identity (M6 parses it). -/
inductive ExtMode
  | commit (budget : Nat)
  | offline (budget : Nat)
  deriving DecidableEq, Repr, Hashable

/-- One need for a subject to meet an External predicate (M6 judges it). -/
structure Obligation where
  pred : Id
  mode : ExtMode
  ctx : Id
  carrier : Id
  subject : Term
  refined : Id
  deriving DecidableEq, Repr, Hashable

/-- How External predicates are judged (M6). M1's FastChecker passes `holdsAll`. -/
abbrev ExtJudge := Obligation → Bool
def holdsAll : ExtJudge := fun _ => true
def holdsNone : ExtJudge := fun _ => false

/-! ## Primitives and `refines` -/

def primIds : List Id := [P.Bool_, P.Int_, P.Dec, P.Str, P.Bytes, P.Time, P.Duration, P.Iri]

/-- One of the eight Primitives (a prelude id). -/
def isPrimitive (x : Id) : Bool := primIds.contains x

/-- The Primitive of a Value. -/
def primType : Value → Id
  | .bool _ => P.Bool_ | .int _ => P.Int_ | .dec _ _ => P.Dec | .str _ => P.Str
  | .bytes _ => P.Bytes | .time _ => P.Time | .duration _ => P.Duration | .iri _ => P.Iri

theorem isPrimitive_primType (v : Value) : isPrimitive (primType v) = true := by
  cases v <;> rfl

/-- Present `refines` Links, as (refining, refined) pairs. -/
def refinesEdges (S : List Element) : List (Id × Id) :=
  S.filterMap fun e => if e.type = P.refines then
    match e.link with | some (a, .ref b) => some (a, b) | _ => none
  else none

/-- The objects of the present `refines` Links from `r`. -/
def bases (S : List Element) (r : Id) : List Id :=
  (refinesEdges S).filterMap fun p => if p.1 = r then some p.2 else none

/-- `r` and every type it reaches through present `refines` Links. -/
def reachRefines (S : List Element) (r : Id) : List Id :=
  PS.reachFrom (refinesEdges S) ((refinesEdges S).length + 1) [r] [r]

/-- The reflexive, transitive closure of present `refines` Links. -/
def reachesRefines (S : List Element) (r r' : Id) : Prop := Reach (refinesEdges S) r r'

/-- The terminal of the `refines` chain of `r`: `none` when `r` has no present
`refines` Link, or when the types its chain reaches that refine nothing are not
one type. -/
def termOf (S : List Element) (r : Id) : Option Id :=
  if (bases S r).isEmpty then none else
  match (reachRefines S r).filter (fun x => (bases S x).isEmpty) with
  | [] => none
  | p :: rest => if rest.all (· == p) then some p else none

/-- The base primitive of `r`: its terminal, when that is a Primitive. -/
def baseOf (S : List Element) (r : Id) : Option Id :=
  (termOf S r).filter isPrimitive

/-- The Prop side of `termOf`. -/
def IsTerm (S : List Element) (r p : Id) : Prop :=
  bases S r ≠ [] ∧ reachesRefines S r p ∧ bases S p = [] ∧
  ∀ x, reachesRefines S r x → bases S x = [] → x = p

/-- The Prop side of `baseOf`. -/
def IsBase (S : List Element) (r p : Id) : Prop :=
  bases S r ≠ [] ∧ isPrimitive p = true ∧ reachesRefines S r p ∧ bases S p = [] ∧
  ∀ x, reachesRefines S r x → bases S x = [] → x = p

theorem isBase_iff {S : List Element} {r p : Id} :
    IsBase S r p ↔ IsTerm S r p ∧ isPrimitive p = true :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, c, d, e⟩, b⟩, fun ⟨⟨a, c, d, e⟩, b⟩ => ⟨a, b, c, d, e⟩⟩

theorem mem_bases {S : List Element} {r b : Id} : b ∈ bases S r ↔ (r, b) ∈ refinesEdges S := by
  simp only [bases, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b'⟩, h, h2⟩; split at h2 <;> simp_all
  · intro h; exact ⟨(r, b), h, by simp⟩

theorem bases_ne_nil {S : List Element} {r : Id} : bases S r ≠ [] ↔ ∃ b, (r, b) ∈ refinesEdges S := by
  constructor
  · intro h; obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h; exact ⟨b, mem_bases.1 hb⟩
  · rintro ⟨b, hb⟩ h; have := mem_bases.2 hb; rw [h] at this; cases this

theorem mem_reachRefines {S : List Element} {r x : Id} : x ∈ reachRefines S r ↔ reachesRefines S r x :=
  mem_reachFrom_iff _ _ _ _ (Nat.le_refl _)

theorem termOf_eq_some {S : List Element} {r p : Id} : termOf S r = some p ↔ IsTerm S r p := by
  unfold termOf IsTerm
  by_cases hb : (bases S r).isEmpty = true
  · simp only [hb, ite_true, reduceCtorEq, false_iff]
    rintro ⟨h, -⟩; exact h (List.isEmpty_iff.1 hb)
  · simp only [hb, Bool.false_eq_true, ite_false]
    have hb' : bases S r ≠ [] := fun h => hb (by simp [h])
    have hmem : ∀ x, x ∈ (reachRefines S r).filter (fun x => (bases S x).isEmpty) ↔
        reachesRefines S r x ∧ bases S x = [] := by
      intro x; simp [List.mem_filter, mem_reachRefines]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i q rest hq
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h; subst h
          simp only [List.all_eq_true, beq_iff_eq] at hc
          have hq' := (hmem q).1 (by rw [hq]; simp)
          refine ⟨hb', hq'.1, hq'.2, fun x hx hx0 => ?_⟩
          have : x ∈ q :: rest := by rw [← hq]; exact (hmem x).2 ⟨hx, hx0⟩
          rcases List.mem_cons.1 this with h | h
          · exact h
          · exact hc x h
        · cases h
    · rintro ⟨-, hr, hp0, hall⟩
      have hpm := (hmem p).2 ⟨hr, hp0⟩
      split
      · rename_i he; rw [he] at hpm; cases hpm
      · rename_i q rest hq
        have hqp : q = p := by
          have := (hmem q).1 (by rw [hq]; simp); exact hall q this.1 this.2
        subst hqp
        have : rest.all (· == q) = true := by
          simp only [List.all_eq_true, beq_iff_eq]
          intro x hx
          have := (hmem x).1 (by rw [hq]; exact List.mem_cons_of_mem _ hx)
          exact hall x this.1 this.2
        simp [this]

theorem baseOf_eq_some {S : List Element} {r p : Id} : baseOf S r = some p ↔ IsBase S r p := by
  rw [isBase_iff, ← termOf_eq_some, baseOf]
  cases h : termOf S r with
  | none => simp
  | some q =>
    by_cases hq : isPrimitive q = true <;> simp [Option.filter, hq] <;> intro h <;> subst h <;> simp_all

/-- A `Reach` path either is empty or starts with an edge. -/
theorem Reach.head {es : List (Id × Id)} {s x : Id} (h : Reach es s x) :
    s = x ∨ ∃ y, (s, y) ∈ es ∧ Reach es y x := by
  induction h with
  | refl => exact .inl rfl
  | step _ he ih =>
    rcases ih with rfl | ⟨y, hy, hr⟩
    · exact .inr ⟨_, he, .refl⟩
    · exact .inr ⟨y, hy, .step hr he⟩

/-! ## Refinement predicates (design D3) -/

/-- The link type id reserved for M6's `external` ([[tg.md/adr/0064-external-predicates-are-prelude-links]]).
No committed graph holds a Link of this type before M6 (the prelude has no
id 34), so in M1 only a hand-built view carries an External predicate. -/
def extLinkType : Id := 34

/-- A refinement predicate on a type. -/
inductive Pred
  | minValue (m : Value)
  | maxValue (m : Value)
  | oneOf (m : Value)
  | length (spec : Value)
  | pattern (spec : Value)
  | external (pred : Id) (mode : ExtMode)
  deriving DecidableEq, Repr

/-- `commit N` or `offline N` (ADR 0064's mode Str). -/
def parseMode (v : Value) : Option ExtMode :=
  match v with
  | .str b =>
    if b.take 7 == "commit ".toUTF8.toList then (parseNat? (b.drop 7)).map .commit
    else if b.take 8 == "offline ".toUTF8.toList then (parseNat? (b.drop 8)).map .offline
    else none
  | _ => none

/-- `chk:mode`, the link type of a mode Link (`Chk.mode`). -/
def modeLinkType : Id := 40974

/-- The mode a Link's object states, if it parses. -/
def modeAt (o : Option Term) : Option ExtMode := match o with | some (.val v) => parseMode v | _ => none

-- @tg: implements:: [[openspec:certified-checking#The mode Link alone states the mode]]
/-- The mode of the External predicate Link `x`: the object of the one present `chk:mode` Link on
it; `commit 0` when there is none, more than one, or it does not parse (ADR 0064's `modeOf`). No
other Link on `x` counts, and the order of the present set does not matter. -/
def modeOf (S : List Element) (x : Id) : ExtMode :=
  match S.filter fun e => e.type == modeLinkType && e.subject? == some x with
  | [e] => (modeAt e.object?).getD (.commit 0)
  | _ => .commit 0

/-- The predicate a present Link states on `r`. -/
def predOf (S : List Element) (r : Id) (e : Element) : Option Pred :=
  match e.link with
  | some (s, .val w) =>
    if s ≠ r then none
    else if e.type = P.min_value then some (.minValue w)
    else if e.type = P.max_value then some (.maxValue w)
    else if e.type = P.one_of then some (.oneOf w)
    else if e.type = P.length then some (.length w)
    else if e.type = P.pattern then some (.pattern w)
    else none
  | some (s, .ref q) => if s = r ∧ e.type = extLinkType then some (.external q (modeOf S e.id)) else none
  | none => none

/-- The predicates on `r`. -/
def preds (S : List Element) (r : Id) : List Pred := S.filterMap (predOf S r)

/-- The `one_of` objects on `r`. -/
def oneOfs (S : List Element) (r : Id) : List Value :=
  (preds S r).filterMap fun | .oneOf m => some m | _ => none

def scalarString (b : List UInt8) : Option String := String.fromUTF8? ⟨b.toArray⟩

/-- The length of a Value: scalar values for Str and Iri, bytes for Bytes. -/
def lenOf : Value → Option Nat
  | .str b | .iri b => (scalarString b).map (·.length)
  | .bytes b => some b.length
  | _ => none

def textOf : Value → Option String
  | .str b | .iri b => scalarString b
  | _ => none

/-- `n ∈ [lo, hi]`, `hi = none` being ∞. -/
def inCard (n lo : Nat) (hi : Option Nat) : Bool :=
  decide (lo ≤ n) && match hi with | some h => decide (n ≤ h) | none => true

def InCard (n lo : Nat) (hi : Option Nat) : Prop := lo ≤ n ∧ ∀ h, hi = some h → n ≤ h

theorem inCard_iff {n lo : Nat} {hi : Option Nat} : inCard n lo hi = true ↔ InCard n lo hi := by
  unfold inCard InCard; cases hi <;> simp

/-- One predicate, judged on the Value `v` for the refined type `r`, in the
Context `M` with the carrier `k`. A `one_of` is judged with its siblings in `predsB`. -/
def predOk (ext : ExtJudge) (M k r : Id) (v : Value) : Pred → Bool
  | .minValue m => m.prim == v.prim && (Value.cmp m v).isLE
  | .maxValue m => m.prim == v.prim && (Value.cmp v m).isLE
  | .oneOf _ => true
  | .length spec => match parseCard spec, lenOf v with
    | some (lo, hi), some n => inCard n lo hi
    | _, _ => false
  | .pattern spec => match textOf spec with
    | some p => match Pattern.parse p, textOf v with
      | some re, some s => Pattern.matchB re s.toList
      | _, _ => false
    | none => false
  | .external p mode => ext ⟨p, mode, M, k, .val v, r⟩

/-- `v` meets the predicates of `r` (design D3). -/
def predsB (ext : ExtJudge) (S : List Element) (M k r : Id) (v : Value) : Bool :=
  (preds S r).all (predOk ext M k r v) && ((oneOfs S r).isEmpty || (oneOfs S r).contains v)

/-- The Prop side of `predsB`: every predicate holds, and `v` is one of the
`one_of` objects when there is at least one. -/
def predsHold (ext : ExtJudge) (S : List Element) (M k r : Id) (v : Value) : Prop :=
  (∀ p ∈ preds S r, predOk ext M k r v p = true) ∧ (oneOfs S r = [] ∨ v ∈ oneOfs S r)

theorem predsB_iff {ext : ExtJudge} {S : List Element} {M k r : Id} {v : Value} :
    predsB ext S M k r v = true ↔ predsHold ext S M k r v := by
  simp [predsB, predsHold, List.isEmpty_iff]

/-! ## Bindings as typing edges -/

/-- `M` binds the Parameter `p` to `a`: a present `conforms_to` Link of `M`
carries one present Binding of type `p`, with object `a`. -/
def Binds (S : List Element) (M p a : Id) : Prop :=
  ∃ c s, (c, s) ∈ conformances S M ∧ isParam S p = true ∧ bindingOf S c p = some a

/-- The Bindings of `M` as edges (bound type, Parameter). -/
def bindEdges (S : List Element) (M : Id) : List (Id × Id) :=
  (conformances S M).flatMap fun cs =>
    (bindings S cs.1).filterMap fun l => (bindingOf S cs.1 l.type).map fun a => (a, l.type)

theorem bindingOf_some {S : List Element} {c p a : Id} (h : bindingOf S c p = some a) :
    ∃ l ∈ S, l.type = p ∧ l.subject? = some c ∧ l.object? = some (.ref a) := by
  unfold bindingOf at h
  split at h
  · rename_i l hl
    have hm : l ∈ S.filter (fun l => l.type == p && l.subject? == some c) := by rw [hl]; simp
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
    split at h
    · rename_i a' ho; simp only [Option.some.injEq] at h; subst h; exact ⟨l, hm.1, hm.2.1, hm.2.2, ho⟩
    · cases h
  · cases h

theorem mem_bindEdges {S : List Element} {M a p : Id} : (a, p) ∈ bindEdges S M ↔ Binds S M p a := by
  simp only [bindEdges, Binds, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, s⟩, hcs, l, hl, a', hb, rfl, rfl⟩
    simp only [bindings, List.mem_filter, Bool.and_eq_true] at hl
    exact ⟨c, s, hcs, hl.2.1, hb⟩
  · rintro ⟨c, s, hcs, hp, hb⟩
    obtain ⟨l, hl, rfl, hsub, -⟩ := bindingOf_some hb
    refine ⟨(c, s), hcs, l, ?_, a, hb, rfl, rfl⟩
    simp only [bindings, List.mem_filter, Bool.and_eq_true, hsub, beq_self_eq_true, and_true]
    exact ⟨hl, hp⟩

/-- The edges of derived typing: `sub_of` Links and the Bindings of `M`. -/
def typeEdges (S : List Element) (M : Id) : List (Id × Id) := PS.subOfEdges S ++ bindEdges S M

/-! ## Derived typing (design D1) -/

/-- `r` ends its `refines` chain at one atom type that is not a Primitive (a
refined atom type, M6: [[tg.md/adr/0081-refined-value-types]]). -/
def refinedAtomB (S : List Element) (r : Id) : Bool :=
  match termOf S r with | some p => !isPrimitive p | none => false

def RefinedAtom (S : List Element) (r : Id) : Prop := ∃ p, IsTerm S r p ∧ isPrimitive p = false

theorem refinedAtomB_iff {S : List Element} {r : Id} : refinedAtomB S r = true ↔ RefinedAtom S r := by
  unfold refinedAtomB RefinedAtom
  cases h : termOf S r with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hp; rw [← termOf_eq_some, h] at hp; cases hp
  | some p =>
    simp only [Bool.not_eq_true']
    constructor
    · intro hp; exact ⟨p, termOf_eq_some.1 h, hp⟩
    · rintro ⟨q, hq, hp⟩; rw [← termOf_eq_some, h] at hq; cases hq; exact hp

/-- Whether `y` is a refined atom type depends only on the bases of the types its chain reaches. -/
theorem refinedAtomB_congr {S S' : List Element} {y : Id}
    (h : ∀ z, reachesRefines S y z → ∀ b, b ∈ bases S z ↔ b ∈ bases S' z) :
    refinedAtomB S y = refinedAtomB S' y := by
  have hr : ∀ z, reachesRefines S y z ↔ reachesRefines S' y z := by
    intro z; constructor
    · intro hz
      induction hz with
      | refl => exact .refl
      | @step z' w hz' he ih =>
        exact .step ih (mem_bases.1 ((h z' hz' w).1 (mem_bases.2 he)))
    · intro hz
      induction hz with
      | refl => exact .refl
      | @step z' w hz' he ih =>
        exact .step ih (mem_bases.1 ((h z' ih w).2 (mem_bases.2 he)))
  have h0 : ∀ z, reachesRefines S y z → (bases S z = [] ↔ bases S' z = []) := by
    intro z hz
    simp only [List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun b => not_congr (h z hz b)
  have hT : ∀ q, IsTerm S y q ↔ IsTerm S' y q := by
    intro q
    unfold IsTerm
    have hy0 := h0 y .refl
    constructor
    · rintro ⟨a, b, c, d⟩
      refine ⟨fun h' => a (hy0.2 h'), (hr q).1 b, (h0 q b).1 c, fun x hx hx0 => ?_⟩
      exact d x ((hr x).2 hx) ((h0 x ((hr x).2 hx)).2 hx0)
    · rintro ⟨a, b, c, d⟩
      refine ⟨fun h' => a (hy0.1 h'), (hr q).2 b, (h0 q ((hr q).2 b)).2 c, fun x hx hx0 => ?_⟩
      exact d x ((hr x).1 hx) ((h0 x hx).1 hx0)
  apply Bool.eq_iff_iff.2
  rw [refinedAtomB_iff, refinedAtomB_iff]
  exact exists_congr fun q => and_congr (hT q) Iff.rfl

/-- The Obligations an Element `x` of the refined atom type `r` raises in `M`: one per
External predicate of `r`, with `x` itself as carrier and subject (design D5). -/
def elementObligations (S : List Element) (M x r : Id) : List Obligation :=
  (preds S r).filterMap fun
    | .external p mode => some ⟨p, mode, M, x, .ref x, r⟩
    | _ => none

/-- `M ⊢ t : T` over the present set `S`, judging External predicates with
`ext` and naming `k` as the carrier of their Obligations. An Element of a refined
atom type has the terminal of its chain unconditionally, and a refined type of the
chain when its bases are typed and its External predicates hold (`refinedEl`). -/
inductive Typed (ext : ExtJudge) (S : List Element) (M k : Id) : Term → Id → Prop
  | declared {x : Id} {e : Element} : PS.find S x = some e → refinedAtomB S e.type = false →
      Typed ext S M k (.ref x) e.type
  | baseEl {x b : Id} {e : Element} : PS.find S x = some e → refinedAtomB S e.type = true →
      reachesRefines S e.type b → bases S b = [] → Typed ext S M k (.ref x) b
  | refinedEl {x r : Id} {e : Element} : PS.find S x = some e → reachesRefines S e.type r →
      refinedAtomB S r = true → (∀ b ∈ bases S r, Typed ext S M k (.ref x) b) →
      (∀ o ∈ elementObligations S M x r, ext o = true) → Typed ext S M k (.ref x) r
  | sub {t : Term} {a b : Id} : Typed ext S M k t a → (a, b) ∈ PS.subOfEdges S → Typed ext S M k t b
  | bound {t : Term} {a p : Id} : Typed ext S M k t a → Binds S M p a → Typed ext S M k t p
  | prim {v : Value} : Typed ext S M k (.val v) (primType v)
  | refined {v : Value} {r : Id} : bases S r ≠ [] → refinedAtomB S r = false →
      (∀ b ∈ bases S r, Typed ext S M k (.val v) b) →
      predsHold ext S M k r v → Typed ext S M k (.val v) r

/-- Every type reached from `s` by `sub_of` and the Bindings of `M`. -/
def typeReach (S : List Element) (M s : Id) : List Id :=
  PS.reachFrom (typeEdges S M) ((typeEdges S M).length + 1) [s] [s]

def typesFrom (S : List Element) (M : Id) (L : List Id) : List Id := L.flatMap (typeReach S M)

theorem mem_typeReach {S : List Element} {M s x : Id} :
    x ∈ typeReach S M s ↔ Reach (typeEdges S M) s x :=
  mem_reachFrom_iff _ _ _ _ (Nat.le_refl _)

theorem mem_typesFrom {S : List Element} {M x : Id} {L : List Id} :
    x ∈ typesFrom S M L ↔ ∃ s ∈ L, Reach (typeEdges S M) s x := by
  simp [typesFrom, mem_typeReach]

/-- The refined types: subjects of present `refines` Links. -/
def refCands (S : List Element) : List Id := (refinesEdges S).map (·.1)

/-- `r` is a refined type (of Values: not a refined atom type) whose bases are all in `T` and
whose predicates `v` meets. -/
def refinedStep (ext : ExtJudge) (S : List Element) (M k : Id) (v : Value) (T : List Id) (r : Id) : Bool :=
  !(bases S r).isEmpty && !refinedAtomB S r && (bases S r).all T.contains && predsB ext S M k r v

/-- `r`, a refined atom type on the chain of `t0`, whose bases are all in `T` and
whose External predicates hold for the Element `x`. -/
def elementStep (ext : ExtJudge) (S : List Element) (M x t0 : Id) (T : List Id) (r : Id) : Bool :=
  refinedAtomB S r && (reachRefines S t0).contains r && (bases S r).all T.contains &&
    (elementObligations S M x r).all ext

/-! ### The type set of a term

Both kinds of term close a seed and the refined types that the round before admits,
under `sub_of` and Bindings; the admitted types only grow, so the iteration
stabilizes after `|refCands| + 2` rounds. -/

/-- The admitting predicate only grows with the type set. -/
def Mono (adm : List Id → Id → Bool) : Prop :=
  ∀ A B : List Id, (∀ x ∈ A, x ∈ B) → ∀ r, adm A r = true → adm B r = true

/-- One round: the seed and the refined types `adm T` admits, closed under `sub_of` and Bindings. -/
def gStep (S : List Element) (M : Id) (seed : List Id) (adm : List Id → Id → Bool) (T : List Id) : List Id :=
  typesFrom S M (seed ++ (refCands S).filter (adm T))

def gTypesF (S : List Element) (M : Id) (seed : List Id) (adm : List Id → Id → Bool) : Nat → List Id
  | 0 => []
  | n + 1 => gStep S M seed adm (gTypesF S M seed adm n)

/-- The fuel `|refCands| + 2` is enough: `gTypes_fixpoint`. -/
def gTypes (S : List Element) (M : Id) (seed : List Id) (adm : List Id → Id → Bool) : List Id :=
  gTypesF S M seed adm ((refCands S).length + 2)

/-- The type set of a Value (fixpoint of `valStep`). -/
def valStep (ext : ExtJudge) (S : List Element) (M k : Id) (v : Value) (T : List Id) : List Id :=
  gStep S M [primType v] (refinedStep ext S M k v) T

def valTypesF (ext : ExtJudge) (S : List Element) (M k : Id) (v : Value) : Nat → List Id :=
  gTypesF S M [primType v] (refinedStep ext S M k v)

def valTypes (ext : ExtJudge) (S : List Element) (M k : Id) (v : Value) : List Id :=
  gTypes S M [primType v] (refinedStep ext S M k v)

/-- The seed of an Element whose declared type is `t0`: the terminal of its chain
when `t0` is a refined atom type, else `t0`. -/
def elemSeed (S : List Element) (t0 : Id) : List Id :=
  if refinedAtomB S t0 then (reachRefines S t0).filter fun b => (bases S b).isEmpty else [t0]

/-- The type set of the Element `x` of declared type `t0`. -/
def elemTypes (ext : ExtJudge) (S : List Element) (M x t0 : Id) : List Id :=
  gTypes S M (elemSeed S t0) (elementStep ext S M x t0)

-- @tg: implements:: [[openspec:typing#Derived typing]]
/-- The decision of `Typed`. -/
def typedB (ext : ExtJudge) (S : List Element) (M k : Id) : Term → Id → Bool
  | .ref x, T => match PS.find S x with
    | some e => (elemTypes ext S M x e.type).contains T
    | none => false
  | .val v, T => (valTypes ext S M k v).contains T

/-! ### The fixpoint -/

section Fix
variable {S : List Element} {M : Id} {seed : List Id} {adm : List Id → Id → Bool}

theorem gStep_mono (hm : Mono adm) {A B : List Id} (h : ∀ x ∈ A, x ∈ B) : ∀ x ∈ gStep S M seed adm A,
    x ∈ gStep S M seed adm B := by
  intro x hx
  simp only [gStep, mem_typesFrom, List.mem_append, List.mem_filter] at hx ⊢
  obtain ⟨s, hs, hr⟩ := hx
  refine ⟨s, ?_, hr⟩
  rcases hs with hs | ⟨hs1, hs2⟩
  · exact .inl hs
  · exact .inr ⟨hs1, hm A B h _ hs2⟩

theorem gTypesF_mono (hm : Mono adm) :
    ∀ n, ∀ x ∈ gTypesF S M seed adm n, x ∈ gTypesF S M seed adm (n + 1)
  | 0 => by simp [gTypesF]
  | n + 1 => gStep_mono hm (gTypesF_mono hm n)

theorem length_filter_mono {α} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · have hq := h a (by simp) hp
      simp [hp, hq]; omega
    · by_cases hq : q a = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; omega

theorem filter_eq_of_length {α} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true)
    (hl : (l.filter p).length = (l.filter q).length) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' : ∀ x ∈ l, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hm := length_filter_mono l p q h'
    by_cases hp : p a = true
    · have hq := h a (by simp) hp
      simp only [List.filter_cons, hp, hq, ite_true, List.length_cons] at hl ⊢
      rw [ih h' (by omega)]
    · by_cases hq : q a = true
      · simp only [List.filter_cons, hp, hq, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons] at hl; omega
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ite_false] at hl ⊢
        exact ih h' hl

/-- The number of refined types admitted after `n` rounds. -/
def gAdmitted (S : List Element) (M : Id) (seed : List Id) (adm : List Id → Id → Bool) (n : Nat) : Nat :=
  ((refCands S).filter (adm (gTypesF S M seed adm n))).length

theorem gAdmitted_mono (hm : Mono adm) (n : Nat) :
    gAdmitted S M seed adm n ≤ gAdmitted S M seed adm (n + 1) :=
  length_filter_mono _ _ _ fun _ _ h => hm _ _ (gTypesF_mono hm n) _ h

theorem gAdmitted_le (n : Nat) : gAdmitted S M seed adm n ≤ (refCands S).length :=
  List.length_filter_le _ _

theorem gAdmitted_stalls (hm : Mono adm) :
    ∃ n, n ≤ (refCands S).length ∧ gAdmitted S M seed adm n = gAdmitted S M seed adm (n + 1) := by
  apply Classical.byContradiction
  intro hne
  have hlt : ∀ n, n ≤ (refCands S).length →
      gAdmitted S M seed adm n < gAdmitted S M seed adm (n + 1) := by
    intro n hn
    have := gAdmitted_mono hm (S := S) (M := M) (seed := seed) n
    have : gAdmitted S M seed adm n ≠ gAdmitted S M seed adm (n + 1) :=
      fun h => hne ⟨n, hn, h⟩
    omega
  have hge : ∀ n, n ≤ (refCands S).length + 1 → n ≤ gAdmitted S M seed adm n := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih => intro hn; have := hlt n (by omega); have := ih (by omega); omega
  have := hge _ (Nat.le_refl _)
  have := gAdmitted_le (S := S) (M := M) (seed := seed) (adm := adm) ((refCands S).length + 1)
  omega

theorem gTypesF_stable {n : Nat}
    (h : gTypesF S M seed adm (n + 1) = gTypesF S M seed adm (n + 2)) :
    ∀ m, gTypesF S M seed adm (n + 1 + m) = gTypesF S M seed adm (n + 1) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show gStep S M seed adm (gTypesF S M seed adm (n + 1 + m)) = _
    rw [ih]; exact h.symm

/-- The type set is a fixpoint of `gStep`. -/
theorem gTypes_fixpoint (hm : Mono adm) :
    gStep S M seed adm (gTypes S M seed adm) = gTypes S M seed adm := by
  obtain ⟨n, hn, heq⟩ := gAdmitted_stalls hm (S := S) (M := M) (seed := seed)
  have hmo := gTypesF_mono hm (S := S) (M := M) (seed := seed) n
  have hf := filter_eq_of_length _ _ _ (fun _ _ h => hm _ _ hmo _ h) heq
  have h12 : gTypesF S M seed adm (n + 1) = gTypesF S M seed adm (n + 2) := by
    show gStep S M seed adm _ = gStep S M seed adm _
    unfold gStep; rw [hf]
  have hst := gTypesF_stable h12
  have e1 : gTypes S M seed adm = gTypesF S M seed adm (n + 1) := by
    unfold gTypes
    have := hst ((refCands S).length + 1 - n); rw [← this]; congr 1; omega
  have e2 : gStep S M seed adm (gTypes S M seed adm) = gTypesF S M seed adm (n + 1) := by
    rw [e1]; exact h12.symm
  rw [e2, e1]

/-- The type set is closed under `sub_of` and Bindings. -/
theorem gTypes_closed (hm : Mono adm) {a b : Id} (ha : a ∈ gTypes S M seed adm)
    (he : (a, b) ∈ typeEdges S M) : b ∈ gTypes S M seed adm := by
  rw [← gTypes_fixpoint hm] at ha ⊢
  simp only [gStep, mem_typesFrom] at ha ⊢
  obtain ⟨s, hs, hr⟩ := ha; exact ⟨s, hs, .step hr he⟩

theorem refinedStep_mono {ext : ExtJudge} {S : List Element} {M k : Id} {v : Value} :
    Mono (refinedStep ext S M k v) := by
  intro A B h r hr
  simp only [refinedStep, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hr ⊢
  exact ⟨⟨hr.1.1, fun x hx => h x (hr.1.2 x hx)⟩, hr.2⟩

theorem elementStep_mono {ext : ExtJudge} {S : List Element} {M x t0 : Id} :
    Mono (elementStep ext S M x t0) := by
  intro A B h r hr
  simp only [elementStep, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hr ⊢
  exact ⟨⟨⟨hr.1.1.1, hr.1.1.2⟩, fun y hy => h y (hr.1.2 y hy)⟩, hr.2⟩

end Fix

theorem valTypes_fixpoint {ext : ExtJudge} {S : List Element} {M k : Id} {v : Value} :
    valStep ext S M k v (valTypes ext S M k v) = valTypes ext S M k v :=
  gTypes_fixpoint refinedStep_mono

/-! ### `typed_check_iff` -/

theorem typed_reach {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {s x : Id}
    (h : Reach (typeEdges S M) s x) (ht : Typed ext S M k t s) : Typed ext S M k t x := by
  induction h with
  | refl => exact ht
  | step _ he ih =>
    rcases List.mem_append.1 he with h | h
    · exact .sub ih h
    · exact .bound ih (mem_bindEdges.1 h)

theorem valTypesF_sound {ext : ExtJudge} {S : List Element} {M k : Id} {v : Value} :
    ∀ n, ∀ x ∈ valTypesF ext S M k v n, Typed ext S M k (.val v) x
  | 0 => by simp [valTypesF, gTypesF]
  | n + 1 => by
    intro x hx
    simp only [valTypesF, gTypesF, gStep, mem_typesFrom, List.mem_append, List.mem_singleton,
      List.mem_filter] at hx
    obtain ⟨s, hs, hr⟩ := hx
    refine typed_reach hr ?_
    rcases hs with rfl | ⟨_, hs⟩
    · exact .prim
    · simp only [refinedStep, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, List.contains_iff_mem] at hs
      exact .refined hs.1.1.1 hs.1.1.2 (fun b hb => valTypesF_sound n b (hs.1.2 b hb)) (predsB_iff.1 hs.2)

theorem elemTypesF_sound {ext : ExtJudge} {S : List Element} {M k x : Id} {e : Element}
    (hf : PS.find S x = some e) :
    ∀ n, ∀ y ∈ gTypesF S M (elemSeed S e.type) (elementStep ext S M x e.type) n,
      Typed ext S M k (.ref x) y
  | 0 => by simp [gTypesF]
  | n + 1 => by
    intro y hy
    simp only [gTypesF, gStep, mem_typesFrom, List.mem_append, List.mem_filter] at hy
    obtain ⟨s, hs, hr⟩ := hy
    refine typed_reach hr ?_
    rcases hs with hs | ⟨hc, hs⟩
    · unfold elemSeed at hs
      by_cases hr : refinedAtomB S e.type = true
      · rw [if_pos hr] at hs
        simp only [List.mem_filter, mem_reachRefines, List.isEmpty_iff] at hs
        exact .baseEl hf hr hs.1 hs.2
      · have hr' : refinedAtomB S e.type = false := by simpa using hr
        rw [if_neg hr] at hs
        rcases List.mem_singleton.1 hs with rfl
        exact .declared hf hr'
    · simp only [elementStep, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        mem_reachRefines] at hs
      exact .refinedEl hf hs.1.1.2 hs.1.1.1 (fun b hb => elemTypesF_sound hf n b (hs.1.2 b hb))
        (fun o ho => hs.2 o ho)

theorem typed_complete {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {T : Id}
    (h : Typed ext S M k t T) :
    (∀ x, t = .ref x → ∃ e, PS.find S x = some e ∧ T ∈ elemTypes ext S M x e.type) ∧
    (∀ v, t = .val v → T ∈ valTypes ext S M k v) := by
  have hclosed : ∀ v a b, a ∈ valTypes ext S M k v → (a, b) ∈ typeEdges S M →
      b ∈ valTypes ext S M k v := fun v a b ha he => gTypes_closed refinedStep_mono ha he
  have hclosedE : ∀ x t0 a b, a ∈ elemTypes ext S M x t0 → (a, b) ∈ typeEdges S M →
      b ∈ elemTypes ext S M x t0 := fun x t0 a b ha he => gTypes_closed elementStep_mono ha he
  induction h with
  | @declared x e hf hr =>
    refine ⟨fun y hy => ?_, (fun v hv => by cases hv)⟩
    cases hy; refine ⟨e, hf, ?_⟩
    unfold elemTypes; rw [← gTypes_fixpoint elementStep_mono]
    simp only [gStep, mem_typesFrom, List.mem_append]
    refine ⟨e.type, .inl ?_, .refl⟩
    simp [elemSeed, hr]
  | @baseEl x b e hf hr hrb hb0 =>
    refine ⟨fun y hy => ?_, (fun v hv => by cases hv)⟩
    cases hy; refine ⟨e, hf, ?_⟩
    unfold elemTypes; rw [← gTypes_fixpoint elementStep_mono]
    simp only [gStep, mem_typesFrom, List.mem_append]
    refine ⟨b, .inl ?_, .refl⟩
    simp [elemSeed, hr, List.mem_filter, mem_reachRefines, hrb, hb0]
  | @refinedEl x r e hf hrr hra hall hobl ih =>
    refine ⟨fun y hy => ?_, (fun v hv => by cases hv)⟩
    cases hy; refine ⟨e, hf, ?_⟩
    unfold elemTypes; rw [← gTypes_fixpoint elementStep_mono]
    simp only [gStep, mem_typesFrom, List.mem_append]
    refine ⟨r, .inr ?_, .refl⟩
    have hne : bases S r ≠ [] := by
      have := refinedAtomB_iff.1 hra
      obtain ⟨p, hp, -⟩ := this; exact hp.1
    obtain ⟨b, hrb⟩ := bases_ne_nil.1 hne
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨(r, b), hrb, rfl⟩, ?_⟩
    simp only [elementStep, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      mem_reachRefines]
    refine ⟨⟨⟨hra, hrr⟩, fun b hb => ?_⟩, fun o ho => hobl o ho⟩
    obtain ⟨e', hf', hmem⟩ := (ih b hb).1 x rfl
    rw [hf] at hf'; cases hf'
    exact hmem
  | sub _ he ih =>
    refine ⟨fun x hx => ?_, fun v hv => hclosed v _ _ (ih.2 v hv) (List.mem_append_left _ he)⟩
    obtain ⟨e, hf, hr⟩ := ih.1 x hx
    exact ⟨e, hf, hclosedE _ _ _ _ hr (List.mem_append_left _ he)⟩
  | bound _ hb ih =>
    have he := List.mem_append_right (PS.subOfEdges S) (mem_bindEdges.2 hb)
    refine ⟨fun x hx => ?_, fun v hv => hclosed v _ _ (ih.2 v hv) he⟩
    obtain ⟨e, hf, hr⟩ := ih.1 x hx
    exact ⟨e, hf, hclosedE _ _ _ _ hr he⟩
  | @prim v =>
    refine ⟨(fun x hx => by cases hx), fun v' hv => ?_⟩
    cases hv
    unfold valTypes; rw [← gTypes_fixpoint refinedStep_mono]
    simp only [gStep, mem_typesFrom, List.mem_append, List.mem_singleton]
    exact ⟨_, .inl rfl, .refl⟩
  | @refined v r hb hna _ hp ih =>
    refine ⟨(fun x hx => by cases hx), fun v' hv => ?_⟩
    cases hv
    unfold valTypes; rw [← gTypes_fixpoint refinedStep_mono]
    simp only [gStep, mem_typesFrom, List.mem_append]
    refine ⟨r, .inr ?_, .refl⟩
    obtain ⟨b, hrb⟩ := bases_ne_nil.1 hb
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨(r, b), hrb, rfl⟩, ?_⟩
    simp only [refinedStep, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.contains_iff_mem]
    exact ⟨⟨⟨hb, hna⟩, fun b hb' => (ih b hb').2 v rfl⟩, predsB_iff.2 hp⟩

-- @tg: verifies:: [[openspec:typing#Derived typing]] {level: proof}
-- @tg: verifies:: [[openspec:typing#Value refinement semantics]] {level: proof}
/-- `typedB` decides derived typing. -/
theorem typed_check_iff {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {T : Id} :
    typedB ext S M k t T = true ↔ Typed ext S M k t T := by
  constructor
  · intro h
    cases t with
    | ref x =>
      simp only [typedB] at h
      split at h
      · rename_i e hf
        exact elemTypesF_sound hf _ _ (List.contains_iff_mem.1 h)
      · cases h
    | val v =>
      simp only [typedB, List.contains_iff_mem] at h
      exact valTypesF_sound _ _ h
  · intro h
    have hc := typed_complete h
    cases t with
    | ref x =>
      obtain ⟨e, hf, hr⟩ := hc.1 x rfl
      simp only [typedB, hf, List.contains_iff_mem]; exact hr
    | val v => simp only [typedB, List.contains_iff_mem]; exact hc.2 v rfl

instance (ext : ExtJudge) (S : List Element) (M k : Id) (t : Term) (T : Id) :
    Decidable (Typed ext S M k t T) :=
  decidable_of_iff _ typed_check_iff

theorem decide_typed {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {T : Id} :
    decide (Typed ext S M k t T) = typedB ext S M k t T := by
  cases h : typedB ext S M k t T
  · exact decide_eq_false fun h' => by rw [← typed_check_iff, h] at h'; cases h'
  · exact decide_eq_true (typed_check_iff.1 h)

-- @tg: verifies:: [[openspec:typing#Derived typing]] {level: proof}
/-- Typing is closed under `sub_of` chains: a subtype has its supertypes. -/
theorem typed_sub {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {a b : Id}
    (h : Typed ext S M k t a) (hr : Reach (PS.subOfEdges S) a b) : Typed ext S M k t b := by
  induction hr with
  | refl => exact h
  | step _ he ih => exact .sub ih he

-- @tg: verifies:: [[openspec:typing#Derived typing]] {level: proof}
/-- A judgment of External predicates that holds more keeps every typing. -/
theorem typed_ext_mono {ext ext' : ExtJudge} {S : List Element} {M k : Id} {t : Term} {T : Id}
    (hx : ∀ o, ext o = true → ext' o = true) (h : Typed ext S M k t T) : Typed ext' S M k t T := by
  induction h with
  | declared hf hr => exact .declared hf hr
  | baseEl hf hr hrb hb0 => exact .baseEl hf hr hrb hb0
  | refinedEl hf hrr hra _ hobl ih => exact .refinedEl hf hrr hra ih (fun o ho => hx _ (hobl o ho))
  | sub _ he ih => exact .sub ih he
  | bound _ hb ih => exact .bound ih hb
  | prim => exact .prim
  | refined hb hna _ hp ih =>
    refine .refined hb hna ih ⟨fun p hpm => ?_, hp.2⟩
    have := hp.1 p hpm
    cases p <;> first | exact this | exact hx _ this

theorem typed_carrier_imp {ext : ExtJudge} {S : List Element} {M k k' : Id} {t : Term} {T : Id}
    (hc : ∀ o k', ext { o with carrier := k' } = ext o) (h : Typed ext S M k t T) :
    Typed ext S M k' t T := by
  induction h with
  | declared hf hr => exact .declared hf hr
  | baseEl hf hr hrb hb0 => exact .baseEl hf hr hrb hb0
  | refinedEl hf hrr hra _ hobl ih => exact .refinedEl hf hrr hra ih hobl
  | sub _ he ih => exact .sub ih he
  | bound _ hb ih => exact .bound ih hb
  | prim => exact .prim
  | refined hb hna _ hp ih =>
    refine .refined hb hna ih ⟨fun p hpm => ?_, hp.2⟩
    have := hp.1 p hpm
    cases p with
    | external q mode =>
      simp only [predOk] at this ⊢
      rw [← this]; exact hc ⟨q, mode, _, _, _, _⟩ k'
    | _ => exact this

-- @tg: verifies:: [[openspec:typing#Derived typing]] {level: proof}
/-- The carrier is read only by External judgments that read it. -/
theorem typed_carrier_irrel {ext : ExtJudge} {S : List Element} {M k k' : Id} {t : Term} {T : Id}
    (h : ∀ o k', ext { o with carrier := k' } = ext o) :
    Typed ext S M k t T ↔ Typed ext S M k' t T :=
  ⟨typed_carrier_imp h, typed_carrier_imp h⟩

/-! ## The type order and rule views -/

theorem isEmpty_app {α} (a b : List α) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> simp

/-- The edges of the type order: `sub_of` and `refines` Links. -/
def ordEdges (S : List Element) : List (Id × Id) := PS.subOfEdges S ++ refinesEdges S

/-- `a ≤ b`: the reflexive, transitive closure of present `sub_of` and `refines` Links. -/
def TypeLe (S : List Element) (a b : Id) : Prop := Reach (ordEdges S) a b

def leB (S : List Element) (a b : Id) : Bool :=
  (PS.reachFrom (ordEdges S) ((ordEdges S).length + 1) [a] [a]).contains b

theorem leB_iff {S : List Element} {a b : Id} : leB S a b = true ↔ TypeLe S a b := by
  rw [leB, List.contains_iff_mem]; exact mem_reachFrom_iff _ _ _ _ (Nat.le_refl _)

def domainOf (r : SigRule) : Option Id := match r.body with | .domain D => some D | _ => none
def rangeOf (r : SigRule) : Option Id := match r.body with | .range D => some D | _ => none
def cardOf (r : SigRule) : Option (Nat × Option Nat) := match r.body with | .card lo hi => some (lo, hi) | _ => none

/-- The `domain` rules of a table. -/
def Table.domains (T : Table) : List SigRule := T.rules.filter fun r => (domainOf r).isSome

/-- A smaller table: its rules and member cardinalities are among the other's. -/
instance : HasSubset Table := ⟨fun T T' => T.rules ⊆ T'.rules ∧ T.memberCards ⊆ T'.memberCards⟩

/-- The Member Links of `M`. -/
def memberLinks (S : List Element) (M : Id) : List Element := S.filter fun l => l.isLink && memberFast S M l.id

/-- The Members of `M`, without duplicates. -/
def members (S : List Element) (M : Id) : List Id := dedupIds ((S.filter fun e => memberFast S M e.id).map (·.id))

theorem mem_members {S : List Element} {M x : Id} :
    x ∈ members S M ↔ ∃ e ∈ S, memberB S M e.id = true ∧ e.id = x := by
  simp [members, mem_dedupIds, and_assoc, memberFast_eq]

theorem mem_memberLinks {S : List Element} {M : Id} {l : Element} :
    l ∈ memberLinks S M ↔ l ∈ S ∧ l.isLink = true ∧ memberB S M l.id = true := by
  simp [memberLinks, memberFast_eq]

/-- The rules of `T` of one kind (`g`) applicable to the link type `L`, as (rule Link, type). -/
def appOf (g : SigRule → Option Id) (S : List Element) (T : Table) (L : Id) : List (Id × Id) :=
  T.rules.filterMap fun r => (g r).bind fun D => if PS.descends S L r.lt then some (r.link, D) else none

theorem appOf_mono {g : SigRule → Option Id} {S : List Element} {T T' : Table} {L : Id}
    (h : ∀ r ∈ T.rules, r ∈ T'.rules) {x : Id × Id} (hx : x ∈ appOf g S T L) : x ∈ appOf g S T' L := by
  simp only [appOf, List.mem_filterMap] at hx ⊢
  obtain ⟨r, hr, he⟩ := hx; exact ⟨r, h r hr, he⟩

theorem appOf_domain_eq {S : List Element} {T T' : Table} {L : Id}
    (h : T ⊆ T') (hd : T'.domains ⊆ T.domains) (x : Id × Id) :
    x ∈ appOf domainOf S T L ↔ x ∈ appOf domainOf S T' L := by
  refine ⟨appOf_mono h.1, fun hx => ?_⟩
  simp only [appOf, List.mem_filterMap] at hx ⊢
  obtain ⟨r, hr, he⟩ := hx
  refine ⟨r, ?_, he⟩
  have hs : (domainOf r).isSome = true := by
    cases hD : domainOf r with
    | none => rw [hD] at he; cases he
    | some _ => rfl
  have := hd (List.mem_filter.2 ⟨hr, hs⟩)
  exact (List.mem_filter.1 this).1

/-- Every live link type. -/
def linkTypes (S : List Element) : List Id :=
  dedupIds ((S.filter fun e => PS.isLinkType S e.id).map (·.id))

/-! ## Typing rules (design D4, [[typing-rules]])

Each rule has a violation function, its Prop restated as a quantified
statement, a Bool check and the agreement theorem `check_iff`. The rules of a
closed Context are first stated against an explicit rule table `T`
(`…T`), then against `table S M`. -/

/-! ### `domain` and `range` -/

def domainFails (ext : ExtJudge) (S : List Element) (M : Id) (l : Element) (r : SigRule) : Bool :=
  match l.link, domainOf r with
  | some (s, _), some D => PS.descends S l.type r.lt && !typedB ext S M l.id (.ref s) D
  | _, _ => false

def rangeFails (ext : ExtJudge) (S : List Element) (M : Id) (l : Element) (r : SigRule) : Bool :=
  match l.link, rangeOf r with
  | some (_, o), some D => PS.descends S l.type r.lt && !typedB ext S M l.id o D
  | _, _ => false

/-- Each Member Link of `M` paired with each rule of `T`. -/
def linkRulePairs (S : List Element) (M : Id) (T : Table) : List (Element × SigRule) :=
  (memberLinks S M).flatMap fun l => T.rules.map fun r => (l, r)

theorem forall_linkRulePairs {S : List Element} {M : Id} {T : Table} {f : Element × SigRule → Prop} :
    (∀ p ∈ linkRulePairs S M T, f p) ↔ ∀ l ∈ memberLinks S M, ∀ r ∈ T.rules, f (l, r) := by
  simp only [linkRulePairs, List.mem_flatMap, List.mem_map]
  constructor
  · intro h l hl r hr; exact h _ ⟨l, hl, r, hr, rfl⟩
  · rintro h _ ⟨l, hl, r, hr, rfl⟩; exact h l hl r hr

namespace domain
def violationsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : List Violation :=
  violIf (linkRulePairs S M T) (fun p => domainFails ext S M p.1 p.2)
    (fun p => tv .domain p.1.id [p.2.link] (some M))
/-- [[typing-rules#^domain]] -/
def violations (ext : ExtJudge) (S : List Element) (M : Id) : List Violation := violationsT ext S M (table S M)
def check (ext : ExtJudge) (S : List Element) (M : Id) : Bool := (violations ext S M).isEmpty
end domain

namespace range
def violationsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : List Violation :=
  violIf (linkRulePairs S M T) (fun p => rangeFails ext S M p.1 p.2)
    (fun p => tv .range p.1.id [p.2.link] (some M))
/-- [[typing-rules#^range]] -/
def violations (ext : ExtJudge) (S : List Element) (M : Id) : List Violation := violationsT ext S M (table S M)
def check (ext : ExtJudge) (S : List Element) (M : Id) : Bool := (violations ext S M).isEmpty
end range

/-- [[typing-rules#^domain]]: for each Member Link `l` of `M` and each `domain`
rule of `T` applicable to `l`'s type, the subject of `l` is typed by the rule's type (carrier `l`). -/
def DomainT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : Prop :=
  ∀ l ∈ S, memberB S M l.id = true → ∀ s o, l.link = some (s, o) →
    ∀ r ∈ T.rules, ∀ D, domainOf r = some D → PS.descends S l.type r.lt = true →
      Typed ext S M l.id (.ref s) D

/-- [[typing-rules#^range]]: the same for the object of `l` and each `range` rule. -/
def RangeT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : Prop :=
  ∀ l ∈ S, memberB S M l.id = true → ∀ s o, l.link = some (s, o) →
    ∀ r ∈ T.rules, ∀ D, rangeOf r = some D → PS.descends S l.type r.lt = true →
      Typed ext S M l.id o D

def Domain (ext : ExtJudge) (S : List Element) (M : Id) : Prop := DomainT ext S M (table S M)
def Range (ext : ExtJudge) (S : List Element) (M : Id) : Prop := RangeT ext S M (table S M)

theorem domainFails_false {ext : ExtJudge} {S : List Element} {M : Id} {l : Element} {r : SigRule} :
    domainFails ext S M l r = false ↔ ∀ s o, l.link = some (s, o) → ∀ D, domainOf r = some D →
      PS.descends S l.type r.lt = true → Typed ext S M l.id (.ref s) D := by
  unfold domainFails
  cases hl : l.link with
  | none => simp
  | some p =>
    obtain ⟨s, o⟩ := p
    cases hd : domainOf r with
    | none => simp
    | some D => simp [← typed_check_iff]

theorem rangeFails_false {ext : ExtJudge} {S : List Element} {M : Id} {l : Element} {r : SigRule} :
    rangeFails ext S M l r = false ↔ ∀ s o, l.link = some (s, o) → ∀ D, rangeOf r = some D →
      PS.descends S l.type r.lt = true → Typed ext S M l.id o D := by
  unfold rangeFails
  cases hl : l.link with
  | none => simp
  | some p =>
    obtain ⟨s, o⟩ := p
    cases hd : rangeOf r with
    | none => simp
    | some D => simp [← typed_check_iff]

theorem linkRule_iff {S : List Element} {M : Id} {T : Table} {f : Element → SigRule → Prop} :
    (∀ l ∈ memberLinks S M, ∀ r ∈ T.rules, f l r) ↔
    (∀ l ∈ S, memberB S M l.id = true → l.isLink = true → ∀ r ∈ T.rules, f l r) := by
  simp only [mem_memberLinks]
  exact ⟨fun h l hl hm hk => h l ⟨hl, hk, hm⟩, fun h l ⟨hl, hk, hm⟩ => h l hl hm hk⟩

theorem domain.checkT_iff {ext : ExtJudge} {S : List Element} {M : Id} {T : Table} :
    (domain.violationsT ext S M T).isEmpty = true ↔ DomainT ext S M T := by
  rw [domain.violationsT, violIf_isEmpty, forall_linkRulePairs, linkRule_iff]
  simp only [domainFails_false, DomainT]
  constructor
  · intro h l hl hm s o hlk r hr D hD hdesc
    exact h l hl hm (by simp [Element.isLink, hlk]) r hr s o hlk D hD hdesc
  · intro h l hl hm _ r hr s o hlk D hD hdesc
    exact h l hl hm s o hlk r hr D hD hdesc

-- @tg: verifies:: [[openspec:typing#Domain rule]] {level: proof}
-- @tg: verifies:: [[typing-rules#^domain]] {level: proof}
theorem domain.check_iff {ext : ExtJudge} {S : List Element} {M : Id} :
    domain.check ext S M = true ↔ Domain ext S M := domain.checkT_iff

theorem range.checkT_iff {ext : ExtJudge} {S : List Element} {M : Id} {T : Table} :
    (range.violationsT ext S M T).isEmpty = true ↔ RangeT ext S M T := by
  rw [range.violationsT, violIf_isEmpty, forall_linkRulePairs, linkRule_iff]
  simp only [rangeFails_false, RangeT]
  constructor
  · intro h l hl hm s o hlk r hr D hD hdesc
    exact h l hl hm (by simp [Element.isLink, hlk]) r hr s o hlk D hD hdesc
  · intro h l hl hm _ r hr s o hlk D hD hdesc
    exact h l hl hm s o hlk r hr D hD hdesc

-- @tg: verifies:: [[openspec:typing#Range rule]] {level: proof}
-- @tg: verifies:: [[typing-rules#^range]] {level: proof}
theorem range.check_iff {ext : ExtJudge} {S : List Element} {M : Id} :
    range.check ext S M = true ↔ Range ext S M := range.checkT_iff

/-! ### `card` -/

/-- The Member Links of `M` at or below `L` with subject `x`. -/
def linkCount (S : List Element) (M L x : Id) : Nat :=
  ((memberLinks S M).filter fun l => PS.descends S l.type L && l.subject? == some x).length

/-- The types of the `domain` rules of `T` applicable to `L`. -/
def domainTypes (S : List Element) (T : Table) (L : Id) : List Id := (appOf domainOf S T L).map (·.2)

/-- The subjects a `card` rule on `L` checks: those of the Member Links of `M`
at or below `L`, and, when `L` has an applicable `domain` rule, every Member
of `M` typed by all of them (carrier: the Member). -/
def checkedSet (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) (L : Id) : List Id :=
  dedupIds ((((memberLinks S M).filter fun l => PS.descends S l.type L).filterMap (·.subject?)) ++
    (if (domainTypes S T L).isEmpty then [] else
      (members S M).filter fun x => (domainTypes S T L).all fun D => typedB ext S M x (.ref x) D))

def Checked (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) (L x : Id) : Prop :=
  (∃ l ∈ S, l.isLink = true ∧ memberB S M l.id = true ∧ PS.descends S l.type L = true ∧ l.subject? = some x) ∨
  (domainTypes S T L ≠ [] ∧ x ∈ members S M ∧ ∀ D ∈ domainTypes S T L, Typed ext S M x (.ref x) D)

theorem mem_checkedSet {ext : ExtJudge} {S : List Element} {M : Id} {T : Table} {L x : Id} :
    x ∈ checkedSet ext S M T L ↔ Checked ext S M T L x := by
  unfold checkedSet Checked
  rw [mem_dedupIds, List.mem_append]
  apply or_congr
  · simp only [List.mem_filterMap, List.mem_filter, mem_memberLinks]
    constructor
    · rintro ⟨l, ⟨⟨hl, hk, hm⟩, hd⟩, hs⟩; exact ⟨l, hl, hk, hm, hd, hs⟩
    · rintro ⟨l, hl, hk, hm, hd, hs⟩; exact ⟨l, ⟨⟨hl, hk, hm⟩, hd⟩, hs⟩
  · by_cases he : (domainTypes S T L).isEmpty = true
    · simp only [he, ite_true, List.not_mem_nil, false_iff]
      rintro ⟨h, -⟩; exact h (List.isEmpty_iff.1 he)
    · simp only [he, Bool.false_eq_true, ite_false, List.mem_filter, List.all_eq_true,
        ← typed_check_iff]
      have : domainTypes S T L ≠ [] := fun h => he (by simp [h])
      simp [this]

def cardFails (S : List Element) (M : Id) (r : SigRule) (x : Id) : Bool :=
  match cardOf r with
  | some (lo, hi) => !inCard (linkCount S M r.lt x) lo hi
  | none => false

/-- Each `card` rule of `T` paired with each subject it checks. -/
def cardPairs (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : List (SigRule × Id) :=
  (T.rules.filter fun r => (cardOf r).isSome).flatMap fun r => (checkedSet ext S M T r.lt).map fun x => (r, x)

namespace card
def violationsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : List Violation :=
  violIf (cardPairs ext S M T) (fun p => cardFails S M p.1 p.2) (fun p => tv .card p.2 [p.1.link] (some M))
/-- [[typing-rules#^card]] -/
def violations (ext : ExtJudge) (S : List Element) (M : Id) : List Violation := violationsT ext S M (table S M)
def check (ext : ExtJudge) (S : List Element) (M : Id) : Bool := (violations ext S M).isEmpty
end card

/-- [[typing-rules#^card]]: for each `card` rule of `T` on `L` and each
checked subject `x`, the number of Member Links of `M` at or below `L` with
subject `x` is in the rule's interval. -/
def CardT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : Prop :=
  ∀ r ∈ T.rules, ∀ lo hi, cardOf r = some (lo, hi) →
    ∀ x, Checked ext S M T r.lt x → InCard (linkCount S M r.lt x) lo hi

def Card (ext : ExtJudge) (S : List Element) (M : Id) : Prop := CardT ext S M (table S M)

theorem card.checkT_iff {ext : ExtJudge} {S : List Element} {M : Id} {T : Table} :
    (card.violationsT ext S M T).isEmpty = true ↔ CardT ext S M T := by
  rw [card.violationsT, violIf_isEmpty, CardT]
  simp only [cardPairs, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · intro h r hr lo hi hc x hx
    have := h (r, x) ⟨r, ⟨hr, by simp [hc]⟩, x, mem_checkedSet.2 hx, rfl⟩
    simp only [cardFails, hc, Bool.not_eq_false'] at this
    exact inCard_iff.1 this
  · rintro h _ ⟨r, ⟨hr, hs⟩, x, hx, rfl⟩
    cases hc : cardOf r with
    | none => simp [cardFails, hc]
    | some c =>
      obtain ⟨lo, hi⟩ := c
      simp only [cardFails, hc, Bool.not_eq_false']
      exact inCard_iff.2 (h r hr lo hi hc x (mem_checkedSet.1 hx))

-- @tg: verifies:: [[openspec:typing#Cardinality rule]] {level: proof}
-- @tg: verifies:: [[typing-rules#^card]] {level: proof}
theorem card.check_iff {ext : ExtJudge} {S : List Element} {M : Id} :
    card.check ext S M = true ↔ Card ext S M := card.checkT_iff

/-! ### `member-card` -/

/-- The number of Members of `M` typed by `Ty` (carrier: the Member). -/
def memberCount (ext : ExtJudge) (S : List Element) (M Ty : Id) : Nat :=
  ((members S M).filter fun x => typedB ext S M x (.ref x) Ty).length

namespace memberCard
def violationsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : List Violation :=
  violIf T.memberCards (fun m => !inCard (memberCount ext S M m.type) m.lo m.hi)
    (fun m => tv .memberCard m.link [] (some M))
/-- [[typing-rules#^member-card]] -/
def violations (ext : ExtJudge) (S : List Element) (M : Id) : List Violation := violationsT ext S M (table S M)
def check (ext : ExtJudge) (S : List Element) (M : Id) : Bool := (violations ext S M).isEmpty
end memberCard

/-- [[typing-rules#^member-card]]: for each member cardinality of `T` on a
type `Ty`, the number of Members of `M` typed by `Ty` is in its interval. -/
def MemberCardsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : Prop :=
  ∀ m ∈ T.memberCards,
    InCard ((members S M).countP fun x => decide (Typed ext S M x (.ref x) m.type)) m.lo m.hi

def MemberCards (ext : ExtJudge) (S : List Element) (M : Id) : Prop := MemberCardsT ext S M (table S M)

theorem memberCount_eq {ext : ExtJudge} {S : List Element} {M Ty : Id} :
    memberCount ext S M Ty = (members S M).countP fun x => decide (Typed ext S M x (.ref x) Ty) := by
  rw [memberCount, List.countP_eq_length_filter]; simp only [decide_typed]

theorem memberCard.checkT_iff {ext : ExtJudge} {S : List Element} {M : Id} {T : Table} :
    (memberCard.violationsT ext S M T).isEmpty = true ↔ MemberCardsT ext S M T := by
  rw [memberCard.violationsT, violIf_isEmpty, MemberCardsT]
  simp only [Bool.not_eq_false', inCard_iff, memberCount_eq]

-- @tg: verifies:: [[openspec:typing#Member cardinality]] {level: proof}
-- @tg: verifies:: [[typing-rules#^member-card]] {level: proof}
theorem memberCard.check_iff {ext : ExtJudge} {S : List Element} {M : Id} :
    memberCard.check ext S M = true ↔ MemberCards ext S M := memberCard.checkT_iff

/-! ### `allowed-type` -/

def allowedOk (S : List Element) (M : Id) (e : Element) : Bool :=
  isPreludeId e.type || isParam S e.type ||
    (conformances S M).all fun cs => (allowed S M cs.1).any (leB S e.type)

namespace allowedType
/-- [[typing-rules#^allowed-type]] -/
def violations (S : List Element) (M : Id) : List Violation :=
  violIf (S.filter fun e => memberFast S M e.id) (fun e => !allowedOk S M e)
    (fun e => tv .allowedType e.id [e.type] (some M))
def check (S : List Element) (M : Id) : Bool := (violations S M).isEmpty
end allowedType

/-- [[typing-rules#^allowed-type]]: every Member of `M` whose declared type is
neither a prelude Element nor a Parameter has, for each `conforms_to` Link `c`
of `M`, a type `A` that `c` admits with `t ≤ A`. -/
def AllowedType (S : List Element) (M : Id) : Prop :=
  ∀ e ∈ S, memberB S M e.id = true → isPreludeId e.type = false → isParam S e.type = false →
    ∀ c s, (c, s) ∈ conformances S M → ∃ A ∈ allowed S M c, TypeLe S e.type A

-- @tg: verifies:: [[openspec:typing#Allowed member types]] {level: proof}
-- @tg: verifies:: [[typing-rules#^allowed-type]] {level: proof}
theorem allowedType.check_iff {S : List Element} {M : Id} :
    allowedType.check S M = true ↔ AllowedType S M := by
  rw [allowedType.check, allowedType.violations, violIf_isEmpty, AllowedType]
  simp only [List.mem_filter, Bool.not_eq_false', allowedOk, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, leB_iff, Prod.forall, memberFast_eq]
  constructor
  · intro h e he hm hp hq c s hcs
    rcases h e ⟨he, hm⟩ with (h1 | h1) | h1
    · rw [hp] at h1; cases h1
    · rw [hq] at h1; cases h1
    · exact h1 c s hcs
  · intro h e ⟨he, hm⟩
    by_cases hp : isPreludeId e.type = true
    · exact .inl (.inl hp)
    by_cases hq : isParam S e.type = true
    · exact .inl (.inr hq)
    exact .inr fun c s hcs => h e he hm (by simpa using hp) (by simpa using hq) c s hcs

/-! ### `binding` -/

def bindingsOfType (S : List Element) (c p : Id) : List Element := (bindings S c).filter (·.type == p)

/-- A Binding's object is a type that is not a Parameter. -/
def bindingObjOk (S : List Element) (l : Element) : Bool :=
  match l.object? with | some (.ref a) => !isParam S a | _ => false

def objIds (l : Element) : List Id := match l.object? with | some (.ref a) => [a] | _ => []

/-- The Parameters of every conformance of `M`. -/
def allParams (S : List Element) (M : Id) : List Id :=
  dedupIds ((conformances S M).flatMap fun cs => params S cs.2)

/-- The objects `M`'s `conforms_to` Links bind `p` to, one per Link with one Binding of `p`. -/
def boundTo (S : List Element) (M p : Id) : List Id := (conformances S M).filterMap fun cs => bindingOf S cs.1 p

def bindingLinksOn (S : List Element) (M p : Id) : List Id :=
  (conformances S M).flatMap fun cs => (bindingsOfType S cs.1 p).map (·.id)

def paramPairs (S : List Element) (M : Id) : List (Id × Id) :=
  (conformances S M).flatMap fun cs => (dedupIds (params S cs.2)).map fun p => (cs.1, p)

def bindingPairs (S : List Element) (M : Id) : List (Id × Element) :=
  (conformances S M).flatMap fun cs => (bindings S cs.1).map fun l => (cs.2, l)

namespace binding
/-- [[typing-rules#^binding]], in its three rows. -/
def violations (S : List Element) (M : Id) : List Violation :=
  violIf (paramPairs S M) (fun cp => (bindingsOfType S cp.1 cp.2).length != 1)
    (fun cp => tv .binding cp.1 (cp.2 :: (bindingsOfType S cp.1 cp.2).map (·.id)) (some M)) ++
  violIf (bindingPairs S M) (fun sl => !((params S sl.1).contains sl.2.type && bindingObjOk S sl.2))
    (fun sl => tv .binding sl.2.id (objIds sl.2) (some M)) ++
  violIf (allParams S M) (fun p => !((boundTo S M p).all fun a => (boundTo S M p).all (· == a)))
    (fun p => tv .binding p (bindingLinksOn S M p) (some M))
def check (S : List Element) (M : Id) : Bool := (violations S M).isEmpty
end binding

/-- [[typing-rules#^binding]]: each Parameter of a conformance has exactly
one Binding on its `conforms_to` Link; every Binding there binds such a
Parameter to a type that is not a Parameter; and no two `conforms_to` Links
of `M` bind one Parameter to different types. -/
def Binding (S : List Element) (M : Id) : Prop :=
  (∀ c s, (c, s) ∈ conformances S M → ∀ p ∈ params S s, (bindingsOfType S c p).length = 1) ∧
  (∀ c s, (c, s) ∈ conformances S M → ∀ l ∈ bindings S c,
    l.type ∈ params S s ∧ ∃ a, l.object? = some (.ref a) ∧ isParam S a = false) ∧
  (∀ p ∈ allParams S M, ∀ c₁ s₁ c₂ s₂ a₁ a₂, (c₁, s₁) ∈ conformances S M → (c₂, s₂) ∈ conformances S M →
    bindingOf S c₁ p = some a₁ → bindingOf S c₂ p = some a₂ → a₁ = a₂)

theorem bindingObjOk_iff {S : List Element} {l : Element} :
    bindingObjOk S l = true ↔ ∃ a, l.object? = some (.ref a) ∧ isParam S a = false := by
  unfold bindingObjOk
  split
  · rename_i a h; simp [h]
  · rename_i h; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro a ha; exact absurd ha (h a)

-- @tg: verifies:: [[openspec:typing#Parameters and bindings]] {level: proof}
-- @tg: verifies:: [[typing-rules#^binding]] {level: proof}
theorem binding.check_iff {S : List Element} {M : Id} :
    binding.check S M = true ↔ Binding S M := by
  rw [binding.check, binding.violations, isEmpty_app, isEmpty_app,
    Bool.and_eq_true, Bool.and_eq_true, violIf_isEmpty, violIf_isEmpty, violIf_isEmpty, Binding, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [paramPairs, List.mem_flatMap, List.mem_map, bne_eq_false_iff_eq]
    constructor
    · intro h c s hcs p hp
      exact h (c, p) ⟨(c, s), hcs, p, (mem_dedupIds _ _).2 hp, rfl⟩
    · rintro h _ ⟨⟨c, s⟩, hcs, p, hp, rfl⟩
      exact h c s hcs p ((mem_dedupIds _ _).1 hp)
  · simp only [bindingPairs, List.mem_flatMap, List.mem_map, Bool.not_eq_false', Bool.and_eq_true,
      List.contains_iff_mem, bindingObjOk_iff]
    constructor
    · intro h c s hcs l hl
      exact h (s, l) ⟨(c, s), hcs, l, hl, rfl⟩
    · rintro h _ ⟨⟨c, s⟩, hcs, l, hl, rfl⟩
      exact h c s hcs l hl
  · simp only [boundTo, Bool.not_eq_false', List.all_eq_true, List.mem_filterMap, beq_iff_eq,
      Prod.exists]
    constructor
    · intro h p hp c₁ s₁ c₂ s₂ a₁ a₂ h1 h2 hb1 hb2
      exact (h p hp a₂ ⟨c₂, s₂, h2, hb2⟩ a₁ ⟨c₁, s₁, h1, hb1⟩)
    · intro h p hp a ⟨c₂, s₂, h2, hb2⟩ b ⟨c₁, s₁, h1, hb1⟩
      exact h p hp c₁ s₁ c₂ s₂ b a h1 h2 hb1 hb2

/-! ### `rule-conflict` -/

/-- A set of applicable `domain` (or `range`) types is consistent: it is
empty, it names a Parameter at Signature level (`skip`), or it has a lower
type, a live type at or below each of its members. -/
def typeSetOkB (S : List Element) (skip : Bool) (rs : List (Id × Id)) : Bool :=
  rs.isEmpty || (skip && rs.any fun p => isParam S p.2) ||
    S.any fun e => PS.isType S e.id && rs.all fun p => leB S e.id p.2

def TypeSetOk (S : List Element) (skip : Bool) (rs : List (Id × Id)) : Prop :=
  rs ≠ [] → ¬ (skip = true ∧ ∃ p ∈ rs, isParam S p.2 = true) →
    ∃ e ∈ S, PS.isType S e.id = true ∧ ∀ p ∈ rs, TypeLe S e.id p.2

theorem typeSetOkB_iff {S : List Element} {skip : Bool} {rs : List (Id × Id)} :
    typeSetOkB S skip rs = true ↔ TypeSetOk S skip rs := by
  unfold typeSetOkB TypeSetOk
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true,
    List.all_eq_true, leB_iff]
  constructor
  · rintro ((h | ⟨hs, p, hp, hq⟩) | h) hne hns
    · exact absurd h hne
    · exact absurd ⟨hs, p, hp, hq⟩ hns
    · exact h
  · intro h
    by_cases hne : rs = []
    · exact .inl (.inl hne)
    by_cases hns : skip = true ∧ ∃ p ∈ rs, isParam S p.2 = true
    · exact .inl (.inr hns)
    exact .inr (h hne hns)

/-- The `card` rules of `T` whose subject is exactly `L`, as (rule Link, lo, hi). -/
def exactCards (T : Table) (L : Id) : List (Id × Nat × Option Nat) :=
  T.rules.filterMap fun r => (cardOf r).bind fun c => if r.lt = L then some (r.link, c.1, c.2) else none

/-- The member cardinalities of `T` on `Ty`, as (card Link, lo, hi). -/
def memberCardsOn (T : Table) (Ty : Id) : List (Id × Nat × Option Nat) :=
  T.memberCards.filterMap fun m => if m.type = Ty then some (m.link, m.lo, m.hi) else none

def cardTypes (T : Table) : List Id := dedupIds (T.memberCards.map (·.type))

/-- Intervals intersect: every lower bound is at most every upper bound. -/
def cardsMeetB (cs : List (Id × Nat × Option Nat)) : Bool :=
  cs.all fun a => cs.all fun b => match b.2.2 with | some h => decide (a.2.1 ≤ h) | none => true

def CardsMeet (cs : List (Id × Nat × Option Nat)) : Prop :=
  ∀ a ∈ cs, ∀ b ∈ cs, ∀ h, b.2.2 = some h → a.2.1 ≤ h

theorem cardsMeetB_iff {cs : List (Id × Nat × Option Nat)} : cardsMeetB cs = true ↔ CardsMeet cs := by
  unfold cardsMeetB CardsMeet
  simp only [List.all_eq_true]
  apply forall_congr'; intro a; apply imp_congr_right; intro _
  apply forall_congr'; intro b; apply imp_congr_right; intro _
  cases b.2.2 <;> simp

namespace ruleConflict
/-- [[typing-rules#^rule-conflict]] against the table `T`, reported with Context `ctx`. -/
def violationsT (S : List Element) (skip : Bool) (ctx : Id) (T : Table) : List Violation :=
  violIf (linkTypes S) (fun L => !typeSetOkB S skip (appOf domainOf S T L))
    (fun L => tv .ruleConflict L ((appOf domainOf S T L).map (·.1)) (some ctx)) ++
  violIf (linkTypes S) (fun L => !typeSetOkB S skip (appOf rangeOf S T L))
    (fun L => tv .ruleConflict L ((appOf rangeOf S T L).map (·.1)) (some ctx)) ++
  violIf (linkTypes S) (fun L => !cardsMeetB (exactCards T L))
    (fun L => tv .ruleConflict L ((exactCards T L).map (·.1)) (some ctx)) ++
  violIf (cardTypes T) (fun Ty => !((skip && isParam S Ty) || cardsMeetB (memberCardsOn T Ty)))
    (fun Ty => tv .ruleConflict Ty ((memberCardsOn T Ty).map (·.1)) (some ctx))
/-- At a closed Context `M`: its rule table, Parameters resolved. -/
def violations (S : List Element) (M : Id) : List Violation := violationsT S false M (table S M)
def check (S : List Element) (M : Id) : Bool := (violations S M).isEmpty
end ruleConflict

/-- The rules and member cardinalities of the extension closure of `s`, unresolved. -/
def ownTable (S : List Element) (s : Id) : Table :=
  ⟨(closure S s).flatMap fun s' => (decodeSig S s').rules,
   (closure S s).flatMap fun s' => (decodeSig S s').memberCards⟩

namespace ruleConflict
/-- At a Signature `s`: its closure's own rules; a set naming a Parameter is skipped. -/
def sigViolations (S : List Element) (s : Id) : List Violation := violationsT S true s (ownTable S s)
def sigCheck (S : List Element) (s : Id) : Bool := (sigViolations S s).isEmpty
end ruleConflict

/-- [[typing-rules#^rule-conflict]] against the table `T`: for every live link
type `L`, the applicable `domain` types have a lower type, so do the
applicable `range` types, and the `card` intervals on exactly `L` intersect;
and for every type, its member cardinalities intersect. -/
def RuleConflictT (S : List Element) (skip : Bool) (T : Table) : Prop :=
  (∀ L ∈ linkTypes S, TypeSetOk S skip (appOf domainOf S T L) ∧ TypeSetOk S skip (appOf rangeOf S T L) ∧
    CardsMeet (exactCards T L)) ∧
  (∀ Ty, ¬ (skip = true ∧ isParam S Ty = true) → CardsMeet (memberCardsOn T Ty))

def RuleConflict (S : List Element) (M : Id) : Prop := RuleConflictT S false (table S M)
def RuleConflictSig (S : List Element) (s : Id) : Prop := RuleConflictT S true (ownTable S s)

theorem memberCardsOn_ne_nil {T : Table} {Ty : Id} (h : memberCardsOn T Ty ≠ []) : Ty ∈ cardTypes T := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  simp only [memberCardsOn, List.mem_filterMap] at hx
  obtain ⟨m, hm, he⟩ := hx
  split at he
  · rename_i hT; rw [cardTypes, mem_dedupIds]; exact List.mem_map.2 ⟨m, hm, hT⟩
  · cases he

theorem ruleConflict.checkT_iff {S : List Element} {skip : Bool} {ctx : Id} {T : Table} :
    (ruleConflict.violationsT S skip ctx T).isEmpty = true ↔ RuleConflictT S skip T := by
  rw [ruleConflict.violationsT]
  simp only [isEmpty_app, Bool.and_eq_true, violIf_isEmpty, Bool.not_eq_false',
    typeSetOkB_iff, cardsMeetB_iff, Bool.or_eq_true, Bool.and_eq_true, RuleConflictT]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun L hL => ⟨h1 L hL, h2 L hL, h3 L hL⟩, fun Ty hTy => ?_⟩
    by_cases hn : memberCardsOn T Ty = []
    · rw [hn]; intro a ha; cases ha
    · rcases h4 Ty (memberCardsOn_ne_nil hn) with h | h
      · exact absurd h hTy
      · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨fun L hL => (h1 L hL).1, fun L hL => (h1 L hL).2.1⟩, fun L hL => (h1 L hL).2.2⟩, fun Ty _ => ?_⟩
    by_cases hs : skip = true ∧ isParam S Ty = true
    · exact .inl hs
    · exact .inr (h2 Ty hs)

-- @tg: verifies:: [[openspec:typing#Rule conflicts]] {level: proof}
-- @tg: verifies:: [[typing-rules#^rule-conflict]] {level: proof}
theorem ruleConflict.check_iff {S : List Element} {M : Id} :
    ruleConflict.check S M = true ↔ RuleConflict S M := ruleConflict.checkT_iff

-- @tg: verifies:: [[openspec:typing#Rule conflicts]] {level: proof}
theorem ruleConflict.sigCheck_iff {S : List Element} {s : Id} :
    ruleConflict.sigCheck S s = true ↔ RuleConflictSig S s := ruleConflict.checkT_iff

/-! ### `foreign-parameter` -/

/-- The type a `domain` or `range` rule names. -/
def namedType (r : SigRule) : Option Id :=
  match r.body with | .domain D | .range D => some D | .card _ _ => none

def foreignRule (S : List Element) (s : Id) (r : SigRule) : Bool :=
  match namedType r with | some D => isParam S D && !(params S s).contains D | none => false

namespace foreignParameter
/-- [[typing-rules#^foreign-parameter]] -/
def violations (S : List Element) (s : Id) : List Violation :=
  violIf (decodeSig S s).rules (foreignRule S s)
    (fun r => tv .foreignParameter r.link (namedType r).toList (some s)) ++
  violIf (decodeSig S s).memberCards (fun m => isParam S m.type && !(params S s).contains m.type)
    (fun m => tv .foreignParameter m.link [m.type] (some s))
def check (S : List Element) (s : Id) : Bool := (violations S s).isEmpty
end foreignParameter

/-- [[typing-rules#^foreign-parameter]]: every `domain` or `range` rule and
every member cardinality of `s` that names a Parameter names one of `s`'s closure. -/
def ForeignParameter (S : List Element) (s : Id) : Prop :=
  (∀ r ∈ (decodeSig S s).rules, ∀ D, namedType r = some D → isParam S D = true → D ∈ params S s) ∧
  (∀ m ∈ (decodeSig S s).memberCards, isParam S m.type = true → m.type ∈ params S s)

-- @tg: verifies:: [[openspec:typing#Foreign parameters]] {level: proof}
-- @tg: verifies:: [[typing-rules#^foreign-parameter]] {level: proof}
theorem foreignParameter.check_iff {S : List Element} {s : Id} :
    foreignParameter.check S s = true ↔ ForeignParameter S s := by
  rw [foreignParameter.check, foreignParameter.violations, isEmpty_app, Bool.and_eq_true,
    violIf_isEmpty, violIf_isEmpty, ForeignParameter]
  apply and_congr
  · apply forall_congr'; intro r; apply imp_congr_right; intro _
    unfold foreignRule
    cases namedType r <;> simp
  · simp

/-! ### `refinement` and `refined-instance` -/

/-- Types that are the subject of a present `refines` Link or predicate Link. -/
def refSubjects (S : List Element) : List Id :=
  dedupIds (S.filterMap fun e =>
    if e.type == P.refines || predicateLinkTypes.contains e.type || e.type == extLinkType then e.subject?
    else none)

theorem mem_refSubjects {S : List Element} {r : Id} :
    r ∈ refSubjects S ↔ ∃ e ∈ S, (e.type = P.refines ∨ e.type ∈ predicateLinkTypes ∨ e.type = extLinkType) ∧
      e.subject? = some r := by
  simp only [refSubjects, mem_dedupIds, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      exact ⟨e, he, by rcases hc with (h | h) | h <;> simp [h], h⟩
    · cases h
  · rintro ⟨e, he, hc, hs⟩
    refine ⟨e, he, ?_⟩
    have : (e.type == P.refines || predicateLinkTypes.contains e.type || e.type == extLinkType) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]; rcases hc with h | h | h <;> simp [h]
    rw [ite_eq_left this]; exact hs

theorem refines_mem_refSubjects {S : List Element} {a b : Id} (h : (a, b) ∈ refinesEdges S) :
    a ∈ refSubjects S := by
  simp only [refinesEdges, List.mem_filterMap] at h
  obtain ⟨e, he, h⟩ := h
  split at h
  · rename_i ht
    split at h
    · rename_i a' b' hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact mem_refSubjects.2 ⟨e, he, .inl ht, by simp [Element.subject?, hl]⟩
    · cases h
  · cases h

/-- The predicate Links on `r` fit the base primitive `p`. -/
def fitsB (S : List Element) (r p : Id) : Bool :=
  S.all fun e => e.subject? != some r ||
    ((!([P.min_value, P.max_value, P.one_of].contains e.type) ||
        match e.object? with | some (.val w) => primType w == p | _ => false) &&
     (e.type != P.length || [P.Str, P.Iri, P.Bytes].contains p) &&
     (e.type != P.pattern || [P.Str, P.Iri].contains p))

def Fits (S : List Element) (r p : Id) : Prop :=
  ∀ e ∈ S, e.subject? = some r →
    (e.type ∈ [P.min_value, P.max_value, P.one_of] → ∃ w, e.object? = some (.val w) ∧ primType w = p) ∧
    (e.type = P.length → p ∈ [P.Str, P.Iri, P.Bytes]) ∧
    (e.type = P.pattern → p ∈ [P.Str, P.Iri])

theorem fitsB_iff {S : List Element} {r p : Id} : fitsB S r p = true ↔ Fits S r p := by
  unfold fitsB Fits
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_iff_mem]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  have hobj : (match e.object? with | some (.val w) => primType w == p | _ => false) = true ↔
      ∃ w, e.object? = some (.val w) ∧ primType w = p := by
    split
    · rename_i w h; simp [h]
    · rename_i h; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w hw; exact fun _ => h w hw
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩) hs
    · exact absurd hs h
    · refine ⟨fun hm => ?_, fun hl => ?_, fun hp => ?_⟩
      · rcases h1 with h1 | h1
        · exact absurd hm (by simpa using h1)
        · exact hobj.1 h1
      · rcases h2 with h2 | h2
        · exact absurd hl h2
        · exact h2
      · rcases h3 with h3 | h3
        · exact absurd hp h3
        · exact h3
  · intro h
    by_cases hs : e.subject? = some r
    · obtain ⟨h1, h2, h3⟩ := h hs
      refine .inr ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases hm : e.type ∈ [P.min_value, P.max_value, P.one_of]
        · exact .inr (hobj.2 (h1 hm))
        · exact .inl (by simpa using hm)
      · by_cases hl : e.type = P.length
        · exact .inr (h2 hl)
        · exact .inl hl
      · by_cases hp : e.type = P.pattern
        · exact .inr (h3 hp)
        · exact .inl hp
    · exact .inl hs

/-- `r`, the subject of a `refines` or predicate Link, is well formed. -/
def refOkB (S : List Element) (r : Id) : Bool :=
  !isPrimitive r && (match termOf S r with | some p => fitsB S r p | none => false) &&
    !((bases S r).any fun b => (reachRefines S b).contains r)

/-- A `sub_of` Link into a Primitive or a refined type (of a Primitive or of an atom type) has a subject that refines it. -/
def subOfOkB (S : List Element) (a r : Id) : Bool :=
  !(isPrimitive r || (termOf S r).isSome) || (reachRefines S a).contains r

namespace refinement
/-- [[typing-rules#^refinement]] -/
def violations (S : List Element) : List Violation :=
  violIf (refSubjects S) (fun r => !refOkB S r) (fun r => tv .refinement r [] none) ++
  violIf (PS.subOfEdges S) (fun p => !subOfOkB S p.1 p.2) (fun p => tv .refinement p.1 [] none)
def check (S : List Element) : Bool := (violations S).isEmpty
end refinement

namespace refinedInstance
/-- [[typing-rules#^refined-instance]] -/
def violations (S : List Element) : List Violation :=
  violIf S (fun e => isPrimitive e.type || (baseOf S e.type).isSome)
    (fun e => tv .refinedInstance e.id [e.type] none)
def check (S : List Element) : Bool := (violations S).isEmpty
end refinedInstance

/-- [[typing-rules#^refinement]]: every subject `r` of a `refines` or predicate
Link is not a Primitive, has a base primitive `p` its predicates fit, and does
not reach itself through `refines`; and a `sub_of` Link into a Primitive or a
refined type has a subject that refines it. -/
def Refinement (S : List Element) : Prop :=
  (∀ r ∈ refSubjects S, isPrimitive r = false ∧ (∃ p, IsTerm S r p ∧ Fits S r p) ∧
    ∀ b ∈ bases S r, ¬ reachesRefines S b r) ∧
  (∀ a r, (a, r) ∈ PS.subOfEdges S → (isPrimitive r = true ∨ ∃ p, IsTerm S r p) → reachesRefines S a r)

/-- [[typing-rules#^refined-instance]]: no live Element has a Primitive or a
refined type as its declared type. -/
def RefinedInstance (S : List Element) : Prop :=
  ∀ e ∈ S, isPrimitive e.type = false ∧ ∀ p, ¬ IsBase S e.type p

theorem baseOf_isSome {S : List Element} {r : Id} : (baseOf S r).isSome = true ↔ ∃ p, IsBase S r p := by
  rw [Option.isSome_iff_exists]; simp only [baseOf_eq_some]

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness]] {level: proof}
-- @tg: verifies:: [[openspec:typing#Subtyping into a value type]] {level: proof}
-- @tg: verifies:: [[typing-rules#^refinement]] {level: proof}
theorem refinement.check_iff {S : List Element} :
    refinement.check S = true ↔ Refinement S := by
  rw [refinement.check, refinement.violations, isEmpty_app, Bool.and_eq_true,
    violIf_isEmpty, violIf_isEmpty, Refinement]
  apply and_congr
  · apply forall_congr'; intro r; apply imp_congr_right; intro _
    simp only [refOkB, Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      List.contains_iff_mem, mem_reachRefines]
    have hb : (match termOf S r with | some p => fitsB S r p | none => false) = true ↔
        ∃ p, IsTerm S r p ∧ Fits S r p := by
      cases h : termOf S r with
      | none =>
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro p hp; rw [← termOf_eq_some, h] at hp; cases hp
      | some p =>
        rw [fitsB_iff]
        constructor
        · intro hf; exact ⟨p, termOf_eq_some.1 h, hf⟩
        · rintro ⟨q, hq, hf⟩; rw [← termOf_eq_some, h] at hq; cases hq; exact hf
    rw [hb]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun b hb hr => h3 b hb hr⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun b hb hr => h3 b hb hr⟩
  · simp only [subOfOkB, Bool.not_eq_false', Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.contains_iff_mem, mem_reachRefines, Prod.forall]
    apply forall_congr'; intro a; apply forall_congr'; intro r; apply imp_congr_right; intro _
    constructor
    · rintro (⟨h1, h2⟩ | h) hc
      · rcases hc with hc | ⟨p, hp⟩
        · rw [h1] at hc; cases hc
        · cases h2' : termOf S r with
          | none => rw [← termOf_eq_some, h2'] at hp; cases hp
          | some _ => rw [h2'] at h2; cases h2
      · exact h
    · intro h
      by_cases hc : isPrimitive r = true ∨ ∃ p, IsTerm S r p
      · exact .inr (h hc)
      · refine .inl ⟨by simpa using fun h' => hc (.inl h'), ?_⟩
        cases h2 : termOf S r with
        | none => rfl
        | some p => exact absurd (.inr ⟨p, termOf_eq_some.1 h2⟩) hc

-- @tg: verifies:: [[openspec:typing#Refined types classify values]] {level: proof}
-- @tg: verifies:: [[typing-rules#^refined-instance]] {level: proof}
theorem refinedInstance.check_iff {S : List Element} :
    refinedInstance.check S = true ↔ RefinedInstance S := by
  rw [refinedInstance.check, refinedInstance.violations, violIf_isEmpty, RefinedInstance]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  rw [Bool.or_eq_false_iff]
  apply and_congr Iff.rfl
  rw [← Bool.not_eq_true, baseOf_isSome]; simp

/-! ## Conformance (design D4) -/

/-- The rules of a closed Context judged against the rule table `T`. -/
def ConformsT (ext : ExtJudge) (S : List Element) (M : Id) (T : Table) : Prop :=
  RuleConflictT S false T ∧ DomainT ext S M T ∧ RangeT ext S M T ∧ CardT ext S M T ∧ MemberCardsT ext S M T

/-- The closed Context `M` conforms: its rule table holds, and so do `binding` and `allowed-type`. -/
def Conforms (ext : ExtJudge) (S : List Element) (M : Id) : Prop :=
  ConformsT ext S M (table S M) ∧ Binding S M ∧ AllowedType S M

/-- The Signature `s` is consistent. -/
def SigConsistent (S : List Element) (s : Id) : Prop := RuleConflictSig S s ∧ ForeignParameter S s

/-- No `refinement` or `refined-instance` violation. -/
def RefinementsOk (S : List Element) : Prop := Refinement S ∧ RefinedInstance S

/-- A closed Context: the subject of a present `conforms_to` Link. -/
def closedB (S : List Element) (M : Id) : Bool := !(conformances S M).isEmpty
def isSignatureB (S : List Element) (s : Id) : Bool := PS.typeIs S s P.Signature

/-- Every closed Context conforms, every Signature is consistent, and every refinement is well formed. -/
def TypedWF (ext : ExtJudge) (S : List Element) : Prop :=
  (∀ M, closedB S M = true → Conforms ext S M) ∧ (∀ s, isSignatureB S s = true → SigConsistent S s) ∧
  RefinementsOk S

/-- The violations of a closed Context. -/
def contextViolations (ext : ExtJudge) (S : List Element) (M : Id) : List Violation :=
  ruleConflict.violations S M ++ domain.violations ext S M ++ range.violations ext S M ++
  card.violations ext S M ++ memberCard.violations ext S M ++ binding.violations S M ++
  allowedType.violations S M

/-- The violations of a Signature. -/
def sigViolations (S : List Element) (s : Id) : List Violation :=
  ruleConflict.sigViolations S s ++ foreignParameter.violations S s

/-- The violations of the refinements of `S`, with no Context. -/
def refinementViolations (S : List Element) : List Violation :=
  refinement.violations S ++ refinedInstance.violations S

def conformsB (ext : ExtJudge) (S : List Element) (M : Id) : Bool := (contextViolations ext S M).isEmpty
def sigConsistentB (S : List Element) (s : Id) : Bool := (sigViolations S s).isEmpty
def refinementsOkB (S : List Element) : Bool := (refinementViolations S).isEmpty

-- @tg: verifies:: [[openspec:typing#Conformance]] {level: proof}
theorem conforms_check_iff {ext : ExtJudge} {S : List Element} {M : Id} :
    conformsB ext S M = true ↔ Conforms ext S M := by
  have h1 := @ruleConflict.check_iff S M; have h2 := @domain.check_iff ext S M
  have h3 := @range.check_iff ext S M; have h4 := @card.check_iff ext S M
  have h5 := @memberCard.check_iff ext S M; have h6 := @binding.check_iff S M
  have h7 := @allowedType.check_iff S M
  unfold ruleConflict.check at h1; unfold domain.check at h2; unfold range.check at h3
  unfold card.check at h4; unfold memberCard.check at h5; unfold binding.check at h6
  unfold allowedType.check at h7
  simp only [conformsB, contextViolations, isEmpty_app, Bool.and_eq_true, h1, h2, h3, h4, h5, h6, h7,
    Conforms, ConformsT, RuleConflict, Domain, Range, Card, MemberCards, and_assoc]

-- @tg: verifies:: [[openspec:typing#Signature consistency]] {level: proof}
theorem sigConsistent_check_iff {S : List Element} {s : Id} :
    sigConsistentB S s = true ↔ SigConsistent S s := by
  have h1 := @ruleConflict.sigCheck_iff S s; have h2 := @foreignParameter.check_iff S s
  unfold ruleConflict.sigCheck at h1; unfold foreignParameter.check at h2
  simp only [sigConsistentB, sigViolations, isEmpty_app, Bool.and_eq_true, h1, h2, SigConsistent]

-- @tg: verifies:: [[openspec:typing#Refinement judgment]] {level: proof}
theorem refinementsOk_check_iff {S : List Element} :
    refinementsOkB S = true ↔ RefinementsOk S := by
  have h1 := @refinement.check_iff S; have h2 := @refinedInstance.check_iff S
  unfold refinement.check at h1; unfold refinedInstance.check at h2
  simp only [refinementsOkB, refinementViolations, isEmpty_app, Bool.and_eq_true, h1, h2, RefinementsOk]

/-! ### Adding rules only adds violations -/

theorem typeSetOk_mono {S : List Element} {rs rs' : List (Id × Id)} (h : ∀ x ∈ rs, x ∈ rs')
    (h' : TypeSetOk S false rs') : TypeSetOk S false rs := by
  intro hne _
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨e, he, ht, hall⟩ := h' (fun h0 => by rw [h0] at h; exact absurd (h x hx) (by simp)) (by simp)
  exact ⟨e, he, ht, fun p hp => hall p (h p hp)⟩

theorem cardsMeet_mono {cs cs' : List (Id × Nat × Option Nat)} (h : ∀ x ∈ cs, x ∈ cs')
    (h' : CardsMeet cs') : CardsMeet cs :=
  fun a ha b hb => h' a (h a ha) b (h b hb)

theorem checked_congr {ext : ExtJudge} {S : List Element} {M : Id} {T T' : Table} {L x : Id}
    (hD : ∀ p, p ∈ appOf domainOf S T L ↔ p ∈ appOf domainOf S T' L) :
    Checked ext S M T L x ↔ Checked ext S M T' L x := by
  have hm : ∀ D, D ∈ domainTypes S T L ↔ D ∈ domainTypes S T' L := by
    intro D; simp only [domainTypes, List.mem_map, hD]
  have hne : domainTypes S T L ≠ [] ↔ domainTypes S T' L ≠ [] := by
    constructor
    · intro h h0; obtain ⟨D, hD'⟩ := List.exists_mem_of_ne_nil _ h; rw [hm, h0] at hD'; cases hD'
    · intro h h0; obtain ⟨D, hD'⟩ := List.exists_mem_of_ne_nil _ h; rw [← hm, h0] at hD'; cases hD'
  unfold Checked
  apply or_congr Iff.rfl
  rw [hne]
  apply and_congr Iff.rfl; apply and_congr Iff.rfl
  exact forall_congr' fun D => imp_congr (hm D) Iff.rfl

-- @tg: verifies:: [[openspec:typing#Adding rules only adds violations]] {level: proof}
/-- A larger rule table that brings no new `domain` rule only adds violations
([[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]]): `range` and
`card` rules and member cardinalities may be added, `domain` rules may not. -/
theorem conforms_antitone {ext : ExtJudge} {S : List Element} {M : Id} {T T' : Table}
    (h : T ⊆ T') (hd : T'.domains ⊆ T.domains) : ConformsT ext S M T' → ConformsT ext S M T := by
  rintro ⟨⟨hc1, hc2⟩, hdom, hran, hcard, hmc⟩
  have hD := fun L => appOf_domain_eq (S := S) (L := L) h hd
  refine ⟨⟨fun L hL => ⟨?_, ?_, ?_⟩, fun Ty hTy => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact typeSetOk_mono (fun x hx => (hD L x).1 hx) (hc1 L hL).1
  · exact typeSetOk_mono (fun x hx => appOf_mono h.1 hx) (hc1 L hL).2.1
  · refine cardsMeet_mono (fun x hx => ?_) (hc1 L hL).2.2
    simp only [exactCards, List.mem_filterMap] at hx ⊢
    obtain ⟨r, hr, he⟩ := hx; exact ⟨r, h.1 hr, he⟩
  · refine cardsMeet_mono (fun x hx => ?_) (hc2 Ty hTy)
    simp only [memberCardsOn, List.mem_filterMap] at hx ⊢
    obtain ⟨m, hm, he⟩ := hx; exact ⟨m, h.2 hm, he⟩
  · intro l hl hm s o hlk r hr D hDr hdesc; exact hdom l hl hm s o hlk r (h.1 hr) D hDr hdesc
  · intro l hl hm s o hlk r hr D hDr hdesc; exact hran l hl hm s o hlk r (h.1 hr) D hDr hdesc
  · intro r hr lo hi hc x hx
    exact hcard r (h.1 hr) lo hi hc x ((checked_congr (hD r.lt)).1 hx)
  · intro m hm; exact hmc m (h.2 hm)

/-! ### Refined types classify values -/

theorem predOf_some {S : List Element} {r : Id} {e : Element} {q : Pred} (h : predOf S r e = some q) :
    (e.type ∈ predicateLinkTypes ∨ e.type = extLinkType) ∧ e.subject? = some r := by
  unfold predOf at h
  split at h
  · rename_i s w hl
    have hs : e.subject? = some s := by simp [Element.subject?, hl]
    by_cases h0 : s ≠ r
    · rw [ite_eq_left h0] at h; cases h
    · rw [ite_eq_right h0] at h
      have hsr : s = r := Classical.not_not.1 h0
      subst hsr
      refine ⟨.inl ?_, hs⟩
      repeat' (split at h; · rename_i ht; simp [predicateLinkTypes, ht])
      cases h
  · rename_i s q' hl
    split at h
    · rename_i hc; exact ⟨.inr hc.2, by simp [Element.subject?, hl, hc.1]⟩
    · cases h
  · cases h

/-- A type with no `refines` Link carries no predicate when the refinements are well formed. -/
theorem predsHold_of_base {ext : ExtJudge} {S : List Element} {M k x : Id} {v : Value}
    (hR : Refinement S) (h0 : bases S x = []) : predsHold ext S M k x v := by
  have hp : preds S x = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro q hq
    simp only [preds, List.mem_filterMap] at hq
    obtain ⟨e, he, hq⟩ := hq
    obtain ⟨ht, hs⟩ := predOf_some hq
    have hx : x ∈ refSubjects S := mem_refSubjects.2 ⟨e, he, by rcases ht with h | h <;> simp [h], hs⟩
    obtain ⟨-, ⟨p, hb, -⟩, -⟩ := hR.1 x hx
    exact hb.1 h0
  refine ⟨by simp [hp], .inl ?_⟩
  simp [oneOfs, hp]

theorem bases_nil_of_prim {S : List Element} {x : Id} (hR : Refinement S) (hx : isPrimitive x = true) :
    bases S x = [] := by
  apply Classical.byContradiction; intro hne
  obtain ⟨b, hb⟩ := bases_ne_nil.1 hne
  have := (hR.1 x (refines_mem_refSubjects hb)).1
  rw [hx] at this; cases this

theorem isTerm_of_subject {S : List Element} {a : Id} (hR : Refinement S) (hne : bases S a ≠ []) :
    ∃ q, IsTerm S a q := by
  obtain ⟨b, hb⟩ := bases_ne_nil.1 hne
  obtain ⟨-, ⟨q, hq, -⟩, -⟩ := hR.1 a (refines_mem_refSubjects hb)
  exact ⟨q, hq⟩

/-- A type with a `refines` Link whose terminal is a Primitive has that Primitive as its base. -/
theorem isBase_of_subject {S : List Element} {a : Id} (hR : Refinement S) (hne : bases S a ≠ [])
    (hb : (baseOf S a).isSome = true) : ∃ q, IsBase S a q := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hb
  exact ⟨q, baseOf_eq_some.1 hq⟩

theorem isTerm_of_reaches {S : List Element} {a T p : Id}
    (hr : reachesRefines S a T) (hne : bases S a ≠ []) (hb : IsTerm S T p)
    (hq : ∃ q, IsTerm S a q) : IsTerm S a p := by
  obtain ⟨q, hq⟩ := hq
  have : p = q := hq.2.2.2 p (Reach.trans hr hb.2.1) hb.2.2.1
  subst this; exact hq

theorem isBase_of_reaches {S : List Element} {a T p : Id} (hR : Refinement S)
    (hr : reachesRefines S a T) (hb : IsBase S T p) : IsBase S a p := by
  rcases Reach.head hr with rfl | ⟨y, hy, _⟩
  · exact hb
  · obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2 ⟨y, hy⟩)
    have : p = q := hq.2.2.2 p (Reach.trans hr hb.2.2.1) hb.2.2.2.1
    subst this; exact isBase_iff.2 ⟨hq, hb.2.1⟩

theorem binds_link {S : List Element} {M p a : Id} (h : Binds S M p a) : ∃ l ∈ S, l.type = p := by
  obtain ⟨c, s, -, -, hb⟩ := h
  obtain ⟨l, hl, ht, -⟩ := bindingOf_some hb
  exact ⟨l, hl, ht⟩

theorem find_mem {S : List Element} {x : Id} {e : Element} (h : PS.find S x = some e) : e ∈ S :=
  List.mem_of_find?_eq_some h

theorem reach_of_base {S : List Element} {x y : Id} (h0 : bases S x = []) (h : reachesRefines S x y) :
    y = x := by
  rcases Reach.head h with rfl | ⟨z, hz, _⟩
  · rfl
  · have := mem_bases.2 hz; rw [h0] at this; cases this

theorem refined_core {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {T : Id}
    (hR : Refinement S) (hI : RefinedInstance S) (h : Typed ext S M k t T) :
    (∀ p, IsBase S T p → ∃ v, t = .val v ∧ primType v = p ∧
      ∀ r', reachesRefines S T r' → predsHold ext S M k r' v) ∧
    (∀ v, t = .val v → isPrimitive T = true → primType v = T) := by
  induction h with
  | declared hf _ =>
    exact ⟨fun p hp => absurd hp ((hI _ (find_mem hf)).2 p), fun v hv => by cases hv⟩
  | baseEl _ _ _ hb0 =>
    exact ⟨fun p hp => absurd hb0 hp.1, fun v hv => by cases hv⟩
  | @refinedEl x r e hf hrr hra _ _ _ =>
    refine ⟨fun p hp => ?_, fun v hv => by cases hv⟩
    obtain ⟨q, hq, hnp⟩ := refinedAtomB_iff.1 hra
    have := hp.2.2.2.2 q hq.2.1 hq.2.2.1
    subst this; rw [hp.2.1] at hnp; cases hnp
  | @sub t a T _ he ih =>
    refine ⟨fun p hp => ?_, fun v hv hprim => ?_⟩
    · have har := hR.2 a T he (.inr ⟨p, (isBase_iff.1 hp).1⟩)
      obtain ⟨v, ht, hpv, hpr⟩ := ih.1 p (isBase_of_reaches hR har hp)
      exact ⟨v, ht, hpv, fun r' hr' => hpr r' (Reach.trans har hr')⟩
    · have har := hR.2 a T he (.inl hprim)
      rcases Reach.head har with rfl | ⟨y, hy, _⟩
      · exact ih.2 v hv hprim
      · obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2 ⟨y, hy⟩)
        have hTq : T = q := hq.2.2.2 T har (bases_nil_of_prim hR hprim)
        subst hTq
        obtain ⟨v', ht', hpv', -⟩ := ih.1 T (isBase_iff.2 ⟨hq, hprim⟩)
        rw [hv] at ht'; cases ht'; exact hpv'
  | bound _ hb _ =>
    obtain ⟨l, hl, ht⟩ := binds_link hb
    refine ⟨fun p hp => absurd (ht ▸ hp) ((hI l hl).2 p), fun v _ hprim => ?_⟩
    have := (hI l hl).1; rw [ht, hprim] at this; cases this
  | @prim v =>
    refine ⟨fun p hp => ?_, fun v' hv _ => by cases hv; rfl⟩
    have := hp.1; rw [bases_nil_of_prim hR (isPrimitive_primType v)] at this; exact absurd rfl this
  | @refined v r hb _ _ hp ih =>
    refine ⟨fun p hrp => ?_, fun v' _ hprim => ?_⟩
    · have hbase : ∀ b ∈ bases S r, primType v = p ∧ ∀ r', reachesRefines S b r' → predsHold ext S M k r' v := by
        intro b hbm
        have hrb : reachesRefines S r b := .step .refl (mem_bases.1 hbm)
        by_cases h0 : bases S b = []
        · have hbp : b = p := hrp.2.2.2.2 b hrb h0
          refine ⟨?_, fun r' hr' => ?_⟩
          · rw [← hbp]; exact (ih b hbm).2 v rfl (hbp ▸ hrp.2.1)
          · rw [reach_of_base h0 hr']; exact predsHold_of_base hR h0
        · obtain ⟨q, hq⟩ := isTerm_of_subject hR h0
          have hqp : q = p := hrp.2.2.2.2 q (Reach.trans hrb hq.2.1) hq.2.2.1
          subst hqp
          obtain ⟨v', ht, hpv, hpr⟩ := (ih b hbm).1 q (isBase_iff.2 ⟨hq, hrp.2.1⟩)
          cases ht; exact ⟨hpv, hpr⟩
      obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hb
      refine ⟨v, rfl, (hbase b0 hb0).1, fun r' hr' => ?_⟩
      rcases Reach.head hr' with rfl | ⟨y, hy, hyr⟩
      · exact hp
      · exact (hbase y (mem_bases.2 hy)).2 r' hyr
    · have := bases_nil_of_prim hR hprim; exact absurd this hb

-- @tg: verifies:: [[openspec:typing#Refined values meet their predicates]] {level: proof}
/-- With no `refinement` or `refined-instance` violation, only Values have a
refined type, of its base primitive, meeting the predicates of every type on
its `refines` chain ([[tg.md/adr/0081-refined-value-types]]). -/
theorem refined_sound {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {r p : Id}
    (hr : RefinementsOk S) (hb : baseOf S r = some p) (h : Typed ext S M k t r) :
    ∃ v, t = .val v ∧ primType v = p ∧ ∀ r', reachesRefines S r r' → predsHold ext S M k r' v :=
  (refined_core hr.1 hr.2 h).1 p (baseOf_eq_some.1 hb)

-- @tg: verifies:: [[openspec:typing#Value refinement semantics]] {level: proof}
/-- With well-formed refinements, a Term that has a type has every type it refines, provided
no Parameter that `M` binds is a refined atom type (`bound` would skip its obligations). -/
theorem refined_sub {ext : ExtJudge} {S : List Element} {M k : Id} {t : Term} {r b : Id}
    (hr : RefinementsOk S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false)
    (h : Typed ext S M k t r) (hb : reachesRefines S r b) :
    Typed ext S M k t b := by
  obtain ⟨hR, hI⟩ := hr
  induction h generalizing b with
  | @declared x e hf hra =>
    rcases Reach.head hb with rfl | ⟨y, hy, _⟩
    · exact .declared hf hra
    · -- the declared type refines something: it is a refined type of a Primitive (excluded by
      -- `RefinedInstance`) or of an atom type (excluded by `hra`)
      obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2 ⟨y, hy⟩)
      by_cases hqp : isPrimitive q = true
      · exact absurd (isBase_iff.2 ⟨hq, hqp⟩) ((hI _ (find_mem hf)).2 q)
      · have : refinedAtomB S e.type = true :=
          refinedAtomB_iff.2 ⟨q, hq, by simpa using hqp⟩
        rw [hra] at this; cases this
  | @baseEl x b0 e hf hra hrb hb0 =>
    exact reach_of_base hb0 hb ▸ .baseEl hf hra hrb hb0
  | @refinedEl x r e hf hrr hra hall hobl ih =>
    rcases Reach.head hb with rfl | ⟨y, hy, hyb⟩
    · exact .refinedEl hf hrr hra hall hobl
    · exact ih y (mem_bases.2 hy) hyb
  | @sub t a T hta he ih =>
    rcases Reach.head hb with rfl | ⟨y, hy, _⟩
    · exact .sub hta he
    · obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2 ⟨y, hy⟩)
      exact ih (Reach.trans (hR.2 a T he (.inr ⟨q, hq⟩)) hb)
  | bound hta hbd _ =>
    rcases Reach.head hb with rfl | ⟨y, hy, _⟩
    · exact .bound hta hbd
    · obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2 ⟨y, hy⟩)
      obtain ⟨l, hl, ht⟩ := binds_link hbd
      by_cases hqp : isPrimitive q = true
      · exact absurd (ht ▸ isBase_iff.2 ⟨hq, hqp⟩) ((hI l hl).2 q)
      · have := refinedAtomB_iff.2 ⟨q, hq, by simpa using hqp⟩
        rw [hN _ _ hbd] at this; cases this
  | @prim v =>
    rcases Reach.head hb with rfl | ⟨y, hy, _⟩
    · exact .prim
    · have := bases_nil_of_prim hR (isPrimitive_primType v)
      have hm := mem_bases.2 hy; rw [this] at hm; cases hm
  | refined hne hna hall hp ih =>
    rcases Reach.head hb with rfl | ⟨y, hy, hyb⟩
    · exact .refined hne hna hall hp
    · exact ih y (mem_bases.2 hy) hyb

/-! ## External obligations (design D8) -/

/-- The Obligations met while typing `t` against `T` with carrier `k`: one per
External predicate of each refined type that a derivation of `T` uses: a type `s` with `T` in
its `sub_of` and Binding reach is a source, and every refined type on the `refines` chain of a
source is used (it is a base, which `refined` requires typed). Judged with `holdsAll`. -/
def termObligations (S : List Element) (M k : Id) : Term → Id → List Obligation
  | .val v, T =>
    let ts := valTypes holdsAll S M k v
    let srcs := ts.filter fun s => (typeReach S M s).contains T
    (ts.filter fun r => !(bases S r).isEmpty && srcs.any fun s => (reachRefines S s).contains r).flatMap
      fun r => (preds S r).filterMap fun
        | .external p mode => some ⟨p, mode, M, k, .val v, r⟩
        | _ => none
  | .ref x, T => match PS.find S x with
    | some e =>
      let ts := elemTypes holdsAll S M x e.type
      let srcs := ts.filter fun s => (typeReach S M s).contains T
      (ts.filter fun r => refinedAtomB S r && srcs.any fun s => (reachRefines S s).contains r).flatMap
        (elementObligations S M x)
    | none => []

/-- The Obligations the Members of the closed Context `M` raise by their own declared type: one per
External predicate of each refined atom type on the `refines` chain of an Element's type
([[openspec:certified-checking#Element obligations]]), with the Element as carrier and subject. -/
def memberObligations (S : List Element) (M : Id) : List Obligation :=
  (members S M).flatMap fun x => match PS.find S x with
    | some e =>
      if refinedAtomB S e.type then
        ((reachRefines S e.type).filter (refinedAtomB S)).flatMap (elementObligations S M x)
      else []
    | none => []

/-- The Obligations met by the `domain` and `range` rules of the closed Context
`M` (`card` and `member-card` type Members, which are Elements), and by its
Members' own refined atom types. Task 6.2's `deferred` collects them over the
affected closed Contexts. -/
def contextObligations (S : List Element) (M : Id) : List Obligation :=
  (((linkRulePairs S M (table S M)).flatMap fun p =>
    match p.1.link with
    | some (s, o) =>
      if PS.descends S p.1.type p.2.lt then
        (match domainOf p.2 with | some D => termObligations S M p.1.id (.ref s) D | none => []) ++
        (match rangeOf p.2 with | some D => termObligations S M p.1.id o D | none => [])
      else []
    | none => []) ++ memberObligations S M).eraseDups

/-! ## The whole judgment -/

def closedContexts (S : List Element) : List Id :=
  dedupIds (S.filterMap fun e => if e.type = P.conforms_to then
    match e.link with | some (m, .ref _) => some m | _ => none else none)

def signatures (S : List Element) : List Id :=
  dedupIds ((S.filter fun e => e.type == P.Signature).map (·.id))

/-- Every typing violation of `S`: each closed Context, each Signature and the
refinements, sorted. Task 6.2's `fullCheck` is this on the live set after a delta. -/
def allTypingViolations (ext : ExtJudge) (S : List Element) : List Violation :=
  sortViolations ((closedContexts S).flatMap (contextViolations ext S) ++
    (signatures S).flatMap (sigViolations S) ++ refinementViolations S)

/-! ## Checks

One `#guard` per scenario of `specs/typing` that this module decides, over the
scenario fixture `Fx.fixture` committed through the kernel. `scen given when`
replays the GIVEN commits, then the WHEN commit, and returns the typing
violations of both graphs as (rule, elements, Context): the GIVEN graph must
have none, and the WHEN graph's are the scenario's violation set ("the commit
succeeds" is `[]`). The affected-set and FastChecker scenarios are task 6.2's.
-/

namespace Fx
open Sc

abbrev V := String × List Nat × Option Nat

def vs (S : List Element) : List V :=
  (allTypingViolations holdsAll S).map fun v => (v.rule.name, v.elements.map (·.raw), v.context.map (·.raw))

def scen (g : List Delta) (w : Delta) : Option (List V × List V) :=
  match live g, live (g ++ [w]) with
  | some S0, some S1 => some (vs S0, vs S1)
  | _, _ => none

def ok (vs : List V) : Option (List V × List V) := some ([], vs)
def v (r : String) (es : List Nat) (ctx : Option Nat) : V := (r, es, ctx)

def int (i : Int) : Term := .val (.int i)
/-- team42 `conforms_to` Team, and team7 `conforms_to` Team. -/
def conf42 : Op := link 72000 team42 18 team42 (ref team)
def conf7 : Op := link 72001 team7 18 team7 (ref team)
/-- The rule `owner card 1..1` in Team. -/
def card11 : Op := link 72002 team 16 owner (str "1..1")
def agent := 72300
/-- The Binding Agent → `a` on team42's `conforms_to` Link. -/
def bind42 (id a : Nat) : Op := link id team42 agent 72000 (ref a)
def audited := 72200
def lease := 72201
/-- Audited and Lease, with Lease `sub_of` owns and Lease `sub_of` Audited, and
the rules `owner domain owns` (72204) and `owner domain Audited` (72205) in Team. -/
def twoDomains : List Op :=
  [atom audited lib 2, atom lease lib 2, link 72202 lib 12 lease (ref owns),
   link 72203 lib 12 lease (ref audited), link 72204 team 14 owner (ref owns),
   link 72205 team 14 owner (ref audited)]
def ageT := 72900
def adult := 72920
/-- Age `refines` Int. -/
def ageRefInt : List Op := [atom ageT lib 2, link 72901 lib 13 ageT (ref 22)]
def domOwns : Op := link 72600 team 14 owner (ref owns)

/-! ### Closed contexts are the only typed contexts -/

-- @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Open context accepts anything]] {level: unit}
#guard scen [[card11]] [atom 72100 team7 owns, link 72101 team7 owner 72100 (ref alice),
  link 72102 team7 owner 72100 (ref bob)] == ok []

-- @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Same data in a closed context is judged]] {level: unit}
#guard scen [[card11, conf42]] [atom 72100 team42 owns, link 72101 team42 owner 72100 (ref alice),
  link 72102 team42 owner 72100 (ref bob)] == ok [v "card" [72100, 72002] (some team42)]

-- @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Future-valid links count]] {level: unit}
#guard scen [[link 72003 team 14 name (ref person), link 72004 team 16 name (str "1..1"), conf42]]
  [atom 72110 team42 person, link 72111 team42 name 72110 (str "Carol"),
   link 72112 team42 name 72110 (str "C.") (some (.from_ 1000000))] ==
  ok [v "card" [72110, 72004] (some team42)]

-- @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#A Signature is judged while open]] {level: unit}
-- @tg: verifies:: [[openspec:typing#Foreign parameters#Parameter of another signature]] {level: unit}
#guard scen [[atom 72120 fleet 5]] [link 72121 team 15 owner (ref 72120)] ==
  ok [v "foreign-parameter" [72121, 72120] (some team)]

/-! ### Signature extension and rule applicability -/

-- @tg: verifies:: [[openspec:typing#Signature extension#Extended rules apply]] {level: unit}
#guard scen [[link 72130 org 15 owner (ref person), link 72131 lib 19 team (ref org), conf42]]
  [link 72132 team42 owner owns7 (ref r2d2)] == ok [v "range" [72132, 72130] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rule applicability#Two domains of one signature intersect]] {level: unit}
#guard scen [twoDomains ++ [conf42]] [link 72206 team42 owner owns7 (ref alice)] ==
  ok [v "domain" [72206, 72205] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rule applicability#Rules apply to sub-link-types]] {level: unit}
#guard scen [[card11, conf42]] [link 72210 team42 owner owns7 (ref alice),
  link 72211 team42 coOwner owns7 (ref alice)] == ok [v "card" [owns7, 72002] (some team42)]

/-! ### Adding rules only adds violations -/

-- @tg: verifies:: [[openspec:typing#Adding rules only adds violations#Extending adds the extended rules' violations]] {level: unit}
#guard scen [[link 72220 org 16 owner (str "1..1"), conf42, link 72221 team42 owner owns7 (ref alice),
  link 72222 team42 owner owns7 (ref bob)]] [link 72223 lib 19 team (ref org)] ==
  ok [v "card" [owns7, 72220] (some team42)]

-- @tg: verifies:: [[openspec:typing#Adding rules only adds violations#A domain rule narrows the card check]] {level: unit}
#guard scen [twoDomains ++ [card11, conf42]] [atom 72230 team42 owns] == ok []
-- without `owner domain Audited`, owns#9 is checked and fails
#guard scen [[domOwns, card11, conf42]] [atom 72230 team42 owns] == ok [v "card" [72230, 72002] (some team42)]

/-! ### Parameters and bindings -/

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Bound parameter resolves a rule]] {level: unit}
#guard scen [[atom agent team 5, link 72301 team 15 owner (ref agent), conf42, bind42 72302 person]]
  [link 72303 team42 owner owns7 (ref alice)] == ok []

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Closing without binding is rejected]] {level: unit}
#guard scen [[atom agent team 5, link 72301 team 15 owner (ref agent), link 72303 team42 owner owns7 (ref r2d2)]]
  [conf42] == ok [v "binding" [72000, agent] (some team42)]

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Two bindings of one parameter are rejected]] {level: unit}
#guard scen [[atom agent team 5]] [conf42, bind42 72302 person, bind42 72304 robot] ==
  ok [v "binding" [72000, agent, 72302, 72304] (some team42)]

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Binding to a parameter is rejected]] {level: unit}
#guard scen [[atom agent team 5, atom 72305 team 5]]
  [conf42, bind42 72302 72305, link 72306 team42 72305 72000 (ref person)] ==
  ok [v "binding" [72302, 72305] (some team42)]

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Binding added after closing is rejected]] {level: unit}
#guard scen [[conf42, atom 72310 fleet 5]] [link 72311 team42 72310 72000 (ref person)] ==
  ok [v "binding" [72311, person] (some team42)]

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Parameters are inherited through extension]] {level: unit}
#guard scen [[atom agent org 5, link 72301 org 15 owner (ref agent), link 72320 lib 19 team (ref org)]]
  [conf42, bind42 72302 person, link 72303 team42 owner owns7 (ref alice)] == ok []

-- @tg: verifies:: [[openspec:typing#Parameters and bindings#Disagreeing bindings across conformances are rejected]] {level: unit}
#guard scen [[link 72320 lib 19 team (ref org), atom agent org 5]]
  [link 72330 team42 18 team42 (ref org), link 72331 team42 agent 72330 (ref person),
   conf42, bind42 72332 robot] ==
  ok [v "binding" [agent, 72331, 72332] (some team42)]

/-! ### Derived typing -/

-- @tg: verifies:: [[openspec:typing#Derived typing#Subtype has the supertype]] {level: unit}
#guard (live []).map (fun S => [hr, team7, team42].all fun m =>
  typedB holdsAll S ⟨m⟩ ⟨bob⟩ (.ref ⟨bob⟩) ⟨person⟩) == some true

-- @tg: verifies:: [[openspec:typing#Derived typing#Parameter typing goes through the binding]] {level: unit}
#guard (live [[atom agent team 5, conf42, bind42 72302 person, conf7,
    link 72303 team7 agent 72001 (ref robot)]]).map (fun S =>
  (vs S, typedB holdsAll S ⟨team42⟩ ⟨alice⟩ (.ref ⟨alice⟩) ⟨agent⟩,
   typedB holdsAll S ⟨team7⟩ ⟨alice⟩ (.ref ⟨alice⟩) ⟨agent⟩)) == some ([], true, false)

-- @tg: verifies:: [[openspec:typing#Derived typing#Value has its primitive only]] {level: unit}
#guard (live []).map (fun S =>
  (typedB holdsAll S ⟨team42⟩ ⟨team42⟩ (int 1) P.Int_, typedB holdsAll S ⟨team42⟩ ⟨team42⟩ (int 1) P.Dec)) ==
  some (true, false)

/-! ### Rule conflicts -/

-- @tg: verifies:: [[openspec:typing#Rule conflicts#Extending with an incompatible cardinality]] {level: unit}
#guard scen [[link 72400 org 16 owner (str "2..3"), link 72401 team 16 owner (str "1..1")]]
  [link 72402 lib 19 team (ref org)] == ok [v "rule-conflict" [owner, 72400, 72401] (some team)]

/-- Team's `owner range Person`, Fleet's `owner range Robot`, team42 `conforms_to` Team. -/
def twoRanges : List Op :=
  [link 72410 team 15 owner (ref person), link 72411 fleet 15 owner (ref robot), conf42]
/-- Cyborg `sub_of` Person and Cyborg `sub_of` Robot. -/
def cyborg : List Op :=
  [atom 72413 lib 2, link 72414 lib 12 72413 (ref person), link 72415 lib 12 72413 (ref robot)]

-- co_owner `sub_of` owner, so both `range` rules apply to co_owner too and its own
-- applicable set conflicts ([[typing-rules#^rule-conflict]]: every live link type)
-- @tg: verifies:: [[openspec:typing#Rule conflicts#Conforming to incompatible signatures]] {level: unit}
#guard scen [twoRanges] [link 72412 team42 18 team42 (ref fleet)] ==
  ok [v "rule-conflict" [owner, 72410, 72411] (some team42),
      v "rule-conflict" [coOwner, 72410, 72411] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rule conflicts#A common subtype resolves the conflict]] {level: unit}
#guard scen [twoRanges ++ cyborg] [link 72412 team42 18 team42 (ref fleet)] == ok []

-- @tg: verifies:: [[openspec:typing#Rule conflicts#Retracting the common subtype raises the conflict]] {level: unit}
#guard scen [twoRanges ++ cyborg, [link 72412 team42 18 team42 (ref fleet)]] [retract 72415] ==
  ok [v "rule-conflict" [owner, 72410, 72411] (some team42),
      v "rule-conflict" [coOwner, 72410, 72411] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rule conflicts#Cardinalities on different link types do not conflict]] {level: unit}
#guard scen [[link 72420 team 16 owner (str "2..2"), link 72421 team 16 coOwner (str "0..1"), conf42]]
  [link 72422 team42 owner owns7 (ref alice), link 72423 team42 owner owns7 (ref bob)] == ok []

/-! ### Allowed member types -/

-- @tg: verifies:: [[openspec:typing#Allowed member types#Member of an unknown type]] {level: unit}
#guard scen [[conf42]] [atom 72500 team42 robot] == ok [v "allowed-type" [72500, robot] (some team42)]

-- @tg: verifies:: [[openspec:typing#Allowed member types#Subtype of a member type is allowed]] {level: unit}
#guard scen [[conf42]] [atom 72501 team42 employee] == ok []

-- @tg: verifies:: [[openspec:typing#Allowed member types#Element linked in from outside is judged]] {level: unit}
#guard scen [[conf42]] [link 72502 team42 11 team42 (ref r2d2)] ==
  ok [v "allowed-type" [r2d2, robot] (some team42)]

-- @tg: verifies:: [[openspec:typing#Allowed member types#Every conformance must allow the member]] {level: unit}
#guard scen [[conf42, link 72503 team42 18 team42 (ref audit)]] [atom 72504 team42 person] ==
  ok [v "allowed-type" [72504, person] (some team42)]

/-! ### Domain and range rules -/

-- @tg: verifies:: [[openspec:typing#Domain rule#Wrong subject type]] {level: unit}
#guard scen [[domOwns, conf42]] [link 72601 team42 owner alice (ref bob)] ==
  ok [v "domain" [72601, 72600] (some team42)]

-- @tg: verifies:: [[openspec:typing#Domain rule#Subject outside the context]] {level: unit}
#guard scen [[domOwns, conf42]] [link 72601 team42 owner owns7 (ref alice)] == ok []

-- @tg: verifies:: [[openspec:typing#Range rule#Value of the wrong primitive]] {level: unit}
#guard scen [[link 72610 team 15 name (ref 24), conf42]] [link 72611 team42 name alice (int 5)] ==
  ok [v "range" [72611, 72610] (some team42)]

-- @tg: verifies:: [[openspec:typing#Range rule#Refined range checks the value]] {level: unit}
#guard scen [[atom 72620 lib 2, link 72621 lib 13 72620 (ref 24),
    link 72622 lib 33 72620 (str "[a-z]+@[a-z]+\\.[a-z]+"), link 72623 team 15 email (ref 72620), conf42]]
  [link 72624 team42 email alice (str "a@b.cc"), link 72625 team42 email bob (str "not an email")] ==
  ok [v "range" [72625, 72623] (some team42)]

/-! ### Cardinality rules -/

-- @tg: verifies:: [[openspec:typing#Cardinality rule#Missing required link]] {level: unit}
#guard scen [[domOwns, card11, conf42]] [atom 72700 team42 owns] ==
  ok [v "card" [72700, 72002] (some team42)]

-- @tg: verifies:: [[openspec:typing#Cardinality rule#Only member links are counted]] {level: unit}
#guard scen [[card11, conf42, link 72701 team42 owner owns7 (ref alice)]] [link 72702 hr owner owns7 (ref bob)] ==
  ok []

-- @tg: verifies:: [[openspec:typing#Cardinality rule#Linking the second owner in breaks the count]] {level: unit}
#guard scen [[card11, conf42, link 72701 team42 owner owns7 (ref alice)], [link 72702 hr owner owns7 (ref bob)]]
  [link 72703 team42 11 team42 (ref 72702)] == ok [v "card" [owns7, 72002] (some team42)]

-- @tg: verifies:: [[openspec:typing#Cardinality rule#Retracting a member breaks a lower bound]] {level: unit}
#guard scen [[domOwns, card11, conf42, atom 72704 team42 owns, link 72705 team42 owner 72704 (ref alice)]]
  [retract alice] == ok [v "card" [72704, 72002] (some team42)]

-- @tg: verifies:: [[openspec:typing#Member cardinality#Too few members]] {level: unit}
#guard scen [[link 72800 team 16 teamPerson (str "1..*")]] [conf42] ==
  ok [v "member-card" [72800] (some team42)]

-- @tg: verifies:: [[openspec:typing#Member cardinality#Removing the last member]] {level: unit}
#guard scen [[link 72800 team 16 teamPerson (str "1..*")], [conf42, link 72801 team42 11 team42 (ref bob)]]
  [retract 72801] == ok [v "member-card" [72800] (some team42)]

/-! ### Refinements -/

-- @tg: verifies:: [[openspec:typing#Refinement predicates#Refinement is data]] {level: unit}
#guard (live [[atom ageT lib 2], [link 72901 lib 13 ageT (ref 22), link 72940 lib 29 ageT (int 0),
    link 72970 lib 30 ageT (int 150)]]).map (fun S => (vs S, (S.filter (·.subject? == some ⟨ageT⟩)).length)) ==
  some ([], 3)

-- @tg: verifies:: [[openspec:typing#Value refinement semantics#Range bounds are inclusive]] {level: unit}
#guard (live [ageRefInt ++ [link 72940 lib 29 ageT (int 0), link 72970 lib 30 ageT (int 150)]]).map (fun S =>
  (vs S, [0, 150, 151].map fun i => typedB holdsAll S ⟨hr⟩ ⟨hr⟩ (int i) ⟨ageT⟩)) == some ([], [true, true, false])

-- @tg: verifies:: [[openspec:typing#Value refinement semantics#Enumeration]] {level: unit}
#guard (live [[atom 72980 lib 2, link 72981 lib 13 72980 (ref 24), link 72982 lib 31 72980 (str "red"),
    link 72983 lib 31 72980 (str "green")]]).map (fun S =>
  (vs S, ["red", "blue"].map fun c => typedB holdsAll S ⟨hr⟩ ⟨hr⟩ (str c) ⟨72980⟩)) == some ([], [true, false])

-- @tg: verifies:: [[openspec:typing#Value refinement semantics#Length counts scalar values]] {level: unit}
#guard (live [[atom 72910 lib 2, link 72990 lib 13 72910 (ref 24), link 72991 lib 32 72910 (str "2..2")]]).map
  (fun S => (vs S, ["ab", "é1", "abc"].map fun c => typedB holdsAll S ⟨hr⟩ ⟨hr⟩ (str c) ⟨72910⟩)) ==
  some ([], [true, true, false])

/-- Age `refines` Int with `min_value` 0, and Adult `refines` Age with `min_value` 18. -/
def adultRefAge : List Op :=
  ageRefInt ++ [link 72940 lib 29 ageT (int 0), atom adult lib 2, link 72950 lib 13 adult (ref ageT),
    link 72951 lib 29 adult (int 18)]

-- @tg: verifies:: [[openspec:typing#Value refinement semantics#Refinement of a refinement]] {level: unit}
#guard (live [adultRefAge]).map (fun S => (vs S, [20, -1].map fun i => typedB holdsAll S ⟨hr⟩ ⟨hr⟩ (int i) ⟨adult⟩)) ==
  some ([], [true, false])

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness#Bound of the wrong primitive]] {level: unit}
#guard scen [ageRefInt] [link 72902 lib 29 ageT (.val (Value.mkDec 5 1))] == ok [v "refinement" [ageT] none]

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness#Predicate without a base]] {level: unit}
#guard scen [[atom 72910 lib 2]] [link 72911 lib 33 72910 (str "[A-Z]+")] == ok [v "refinement" [72910] none]

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness#Refinement of an atom type]] {level: unit}
#guard scen [[atom adult lib 2, link 72921 lib 13 adult (ref person)]] [link 72922 lib 29 adult (int 18)] == ok [v "refinement" [adult] none]

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness#External predicate on a refined atom type]] {level: unit}
#guard scen [[atom adult lib 2, link 72921 lib 13 adult (ref person), atom 73210 lib 2]]
  [link 73211 lib 34 adult (ref 73210), link 73212 lib 40974 73211 (str "offline 1000000")] == ok []

-- @tg: verifies:: [[openspec:typing#Refinement well-formedness#Refinement cycle]] {level: unit}
#guard scen [[atom 72930 lib 2, atom 72931 lib 2, link 72932 lib 13 72931 (ref 24), link 72933 lib 13 72930 (ref 72931)]]
  [link 72934 lib 13 72931 (ref 72930)] == ok [v "refinement" [72930] none, v "refinement" [72931] none]

-- @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping into a refined type is rejected]] {level: unit}
#guard scen [ageRefInt ++ [link 72940 lib 29 ageT (int 18), atom 72941 lib 2, link 72942 lib 13 72941 (ref 22),
    link 72943 lib 30 72941 (int 19)]] [link 72944 lib 12 72941 (ref ageT)] ==
  ok [v "refinement" [72941] none]

-- @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping a refinement of the type is allowed]] {level: unit}
#guard scen [adultRefAge] [link 72952 lib 12 adult (ref ageT)] == ok []

-- A `sub_of` Link into a Primitive needs a refining subject too: Teen `refines` Str
-- `sub_of` Int would give Int values of type Str ([[typing-rules#^refinement]])
#guard scen [[atom 72941 lib 2, link 72942 lib 13 72941 (ref 24)]] [link 72945 lib 12 72941 (ref 22)] ==
  ok [v "refinement" [72941] none]

-- @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping into a primitive is rejected]] {level: unit}
#guard scen [] [link 72946 lib 12 person (ref 24)] == ok [v "refinement" [person] none]

-- @tg: verifies:: [[openspec:typing#Refined types classify values#Atom of a refined type is rejected]] {level: unit}
#guard scen [ageRefInt] [atom 72960 hr ageT] == ok [v "refined-instance" [72960, ageT] none]

-- @tg: verifies:: [[openspec:typing#Refined types classify values#Refining a type that has instances is rejected]] {level: unit}
#guard scen [[atom 72910 lib 2, atom 72961 hr 72910]] [link 72962 lib 13 72910 (ref 24)] ==
  ok [v "refined-instance" [72961, 72910] none]

-- @tg: verifies:: [[openspec:typing#Refined values meet their predicates#Refined range admits values only]] {level: unit}
#guard scen [ageRefInt ++ [link 72940 lib 29 ageT (int 0), link 72963 team 15 age (ref ageT), conf42]]
  [link 72964 team42 age alice (int 30), link 72965 team42 age bob (ref alice)] ==
  ok [v "range" [72965, 72963] (some team42)]

/-! ### Closing, opening and rebinding -/

-- @tg: verifies:: [[openspec:typing#Closing and opening a context#Closing a context with bad data is rejected]] {level: unit}
#guard scen [[card11, atom 73000 team7 owns, link 73001 team7 owner 73000 (ref alice),
  link 73002 team7 owner 73000 (ref bob)]] [conf7] == ok [v "card" [73000, 72002] (some team7)]

-- @tg: verifies:: [[openspec:typing#Closing and opening a context#Opening a context]] {level: unit}
#guard scen [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72000] == ok [] &&
  (live [[atom agent team 5], [conf42, bind42 72302 person], [retract 72000]]).map
    (fun S => S.any (·.id == ⟨72302⟩)) == some false

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Rebinding to an incompatible type]] {level: unit}
#guard scen [[atom agent team 5, link 72301 team 15 owner (ref agent)], [conf42, bind42 72302 person],
  [link 72303 team42 owner owns7 (ref alice)]] [retract 72302, bind42 72304 robot] ==
  ok [v "range" [72303, 72301] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding is rejected]] {level: unit}
#guard scen [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302] ==
  ok [v "binding" [72000, agent] (some team42)]

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding with the conformance is accepted]] {level: unit}
#guard scen [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302, retract 72000] == ok []

/-! ### Typing violations -/

-- @tg: verifies:: [[openspec:typing#Typing violations#One violation per rule link]] {level: unit}
#guard scen [[link 73100 org 15 owner (ref person), atom agent team 5, link 73101 team 15 owner (ref agent),
    link 73102 lib 19 team (ref org)], [conf42, bind42 72302 person]] [link 73103 team42 owner owns7 (ref r2d2)] ==
  ok [v "range" [73103, 73100] (some team42), v "range" [73103, 73101] (some team42)]

-- every typing violation has source `checker "fast"` and a typing rule id
#guard (live [twoRanges, [link 72412 team42 18 team42 (ref fleet)]]).map (fun S =>
  (allTypingViolations holdsAll S).all fun v => v.source == .checker "fast" &&
    match v.rule with | .typing _ => true | .kernel _ => false | .tx _ => false) == some true

/-! ### External refinements without an ElpiChecker (design D8)

M1 stores no External predicate, so this view is built by hand: the live set
after Email `refines` Str, `email range Email` in Team, team42 `conforms_to`
Team and an email Link from alice to Str "x", plus an `external` Link (the
reserved id 34) from Email to the checking predicate validEmail with the mode
Str `commit 100`. -/

def validEmail := 73200
def emailT := 72620
def emailLink := 72624

def mkEl (id home type : Nat) (link : Option (Id × Term)) : Element :=
  ⟨⟨id⟩, ⟨home⟩, ⟨type⟩, link, Interval.always, preludeTx⟩

def extView : Option (List Element) :=
  (live [[atom emailT lib 2, link 72621 lib 13 emailT (ref 24), link 72623 team 15 email (ref emailT), conf42],
         [link emailLink team42 email alice (str "x")]]).map fun S =>
    S ++ [mkEl validEmail lib 2 none, mkEl 73201 lib extLinkType.raw (some (⟨emailT⟩, .ref ⟨validEmail⟩)),
          mkEl 73202 lib modeLinkType.raw (some (⟨73201⟩, str "commit 100"))]

-- @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#External predicate is deferred, not judged]] {level: unit}
#guard extView.map (fun S =>
  (contextViolations holdsAll S ⟨team42⟩, allTypingViolations holdsAll S, contextObligations S ⟨team42⟩)) ==
  some ([], [], [⟨⟨validEmail⟩, .commit 100, ⟨team42⟩, ⟨emailLink⟩, str "x", ⟨emailT⟩⟩])
-- judged with `holdsNone`, the External predicate fails and the `range` rule reports
#guard extView.map (fun S => (contextViolations holdsNone S ⟨team42⟩).map (·.elements.map (·.raw))) ==
  some [[emailLink, 72623]]

/-- `extView` with a second External refinement of Str, Code (72630, predicate
73203), that the `range` rule does not name: "x" is typed as Code too, but
Code does not reach Email, so it meets no Obligation (add-typing task 10.5). -/
def extView2 : Option (List Element) :=
  (live [[atom emailT lib 2, link 72621 lib 13 emailT (ref 24), link 72623 team 15 email (ref emailT), conf42,
          atom 72630 lib 2, link 72631 lib 13 72630 (ref 24)],
         [link emailLink team42 email alice (str "x")]]).map fun S =>
    S ++ [mkEl validEmail lib 2 none, mkEl 73201 lib extLinkType.raw (some (⟨emailT⟩, .ref ⟨validEmail⟩)),
          mkEl 73202 lib modeLinkType.raw (some (⟨73201⟩, str "commit 100")),
          mkEl 73203 lib 2 none, mkEl 73204 lib extLinkType.raw (some (⟨72630⟩, .ref ⟨73203⟩)),
          mkEl 73205 lib modeLinkType.raw (some (⟨73204⟩, str "commit 100"))]

#guard extView2.map (fun S =>
  (allTypingViolations holdsAll S, contextObligations S ⟨team42⟩)) ==
  some ([], [⟨⟨validEmail⟩, .commit 100, ⟨team42⟩, ⟨emailLink⟩, str "x", ⟨emailT⟩⟩])

/-! ### Refined atom types (add-certified-checking 1.5)

Audited (72700) `refines` Report (72701), an atom type that is not a Primitive, with the External
predicate fullAudit (72702) in mode `offline 1000000`, and Report `sub_of` the allowed type person;
report9 (72703) has declared type Audited and is a Member of the closed Context team42. -/
def auditedView : Option (List Element) :=
  (live [[atom 72700 lib 2, atom 72701 lib 2, link 72704 lib 13 72700 (ref 72701), link 72708 lib 12 72701 (ref person), conf42],
         [atom 72703 lib 72700, link 72705 lib 11 team42 (ref 72703)]]).map fun S =>
    S ++ [mkEl 72702 lib 2 none, mkEl 72706 lib extLinkType.raw (some (⟨72700⟩, .ref ⟨72702⟩)),
          mkEl 72707 lib modeLinkType.raw (some (⟨72706⟩, str "offline 1000000"))]

-- @tg: verifies:: [[openspec:certified-checking#Element refinements#External predicate on an atom type]] {level: unit}
-- @tg: verifies:: [[openspec:typing#Refined types classify values#Element of a refined atom type is allowed]] {level: unit}
#guard auditedView.map (fun S => allTypingViolations holdsAll S) == some []

-- @tg: verifies:: [[openspec:certified-checking#Element obligations#Element of a refined atom type raises an obligation]] {level: unit}
-- @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#Element of a refined atom type is deferred]] {level: unit}
#guard auditedView.map (fun S => contextObligations S ⟨team42⟩) ==
  some [⟨⟨72702⟩, .offline 1000000, ⟨team42⟩, ⟨72703⟩, .ref ⟨72703⟩, ⟨72700⟩⟩]

-- the Element has the base Report whatever the predicate answers, and Audited only when it holds
#guard auditedView.map (fun S =>
  (typedB holdsNone S ⟨team42⟩ ⟨72703⟩ (.ref ⟨72703⟩) ⟨72701⟩,
   typedB holdsNone S ⟨team42⟩ ⟨72703⟩ (.ref ⟨72703⟩) ⟨72700⟩,
   typedB holdsAll S ⟨team42⟩ ⟨72703⟩ (.ref ⟨72703⟩) ⟨72700⟩)) == some (true, false, true)

-- @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#External predicates are stored]] {level: unit}
#guard isPreludeId extLinkType && prelude.any (fun e => e.id == extLinkType && e.type == P.LinkType && e.link.isNone)

end Fx

end Typing
end Metastrudel
