import Metastrudel.Frontend.Sparql.Guarded

/-!
# A typing of flags and fillers

`add-query-frontends-proofs` 1.4. The property `translate_guarded` states. A definition gets a
layout (`Sig`): each argument position holds a real value, a flag, or a value that is real when
the flag of its label is `true`. A clause is guarded (`ClauseG`) when its variables can be split
into real values, flags and maybe-fillers such that a maybe-filler reaches a Match, a typing
atom, a comparison or a real position of a Call only with its flag tested for `true` in the same
body, and the head keeps the promise of the layout. A program is guarded (`Guarded`) when every
predicate has a layout and every clause keeps every layout of its predicate.

`Guarded.lean` has a check that computes the layouts, for the tests.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

/-- What a position of a definition holds. `opt l` is a real value when flag `l` is `true`. -/
inductive Pos
  | real
  | flag (l : Nat)
  | opt (l : Nat)
  deriving DecidableEq, Repr

abbrev Sig := List Pos

/-- Every maybe-filler position has its flag beside it. -/
def Sig.Wf (σ : Sig) : Prop := ∀ l, Pos.opt l ∈ σ → Pos.flag l ∈ σ

/-- What a variable of a clause holds. -/
inductive VKind
  | real
  | flag
  | opt
  deriving DecidableEq, Repr

/-- The layouts of the predicates. -/
abbrev Sigs := Id → Sig → Prop

/-- The body tests flag `b` for `true`. -/
def Tested (gs : List Goal) (b : Nat) : Prop := (.call Eval.Builtin.eq [.var b, tt] : Goal) ∈ flatPos gs

/-- A Call of the body gives `x` together with its flag `b`. -/
def Carries (S : Sigs) (gs : List Goal) (b x : Nat) : Prop :=
  ∃ p σ args l, (.call p args : Goal) ∈ flatPos gs ∧ S p σ ∧
    (Pos.flag l, (.var b : QTerm)) ∈ σ.zip args ∧ (Pos.opt l, (.var x : QTerm)) ∈ σ.zip args

/-- `x` holds a real value in every solution of the body. -/
def RealIn (S : Sigs) (κ : Nat → VKind) (gs : List Goal) (x : Nat) : Prop :=
  κ x = .real ∨ (κ x = .opt ∧ ∃ b, Tested gs b ∧ Carries S gs b x)

/-- A constant, or a variable that satisfies `R`. -/
def Usable (R : Nat → Prop) : QTerm → Prop
  | .var x => R x
  | .const _ | .val _ => True
  | _ => False

def FlagTerm (κ : Nat → VKind) (t : QTerm) : Prop := t = tt ∨ t = ff ∨ ∃ b, t = .var b ∧ κ b = .flag

/-- An argument of a Call fits its position. A maybe-filler goes only where the callee expects
one, beside a flag. -/
def ArgOk (κ : Nat → VKind) (T R : Nat → Prop) (zs : List (Pos × QTerm)) : Pos × QTerm → Prop
  | (.real, t) => Usable R t
  | (.flag _, t) => FlagTerm κ t
  | (.opt l, t) => ∀ t', (Pos.flag l, t') ∈ zs → (t' = tt ∧ Usable R t) ∨
      ∃ b, t' = .var b ∧ ((∃ x, t = .var x ∧ κ x = .opt) ∨ (T b ∧ Usable R t))

def ArgsOk (S : Sigs) (κ : Nat → VKind) (T R : Nat → Prop) (p : Id) (args : List QTerm) : Prop :=
  ∃ σ, S p σ ∧ σ.length = args.length ∧ ∀ z ∈ σ.zip args, ArgOk κ T R (σ.zip args) z

/-- A Call: a builtin takes real values, or tests a flag; a definition takes what its layout says. -/
def CallG (S : Sigs) (κ : Nat → VKind) (T R : Nat → Prop) (p : Id) (args : List QTerm) : Prop :=
  if p.raw < 2 ^ 127 then
    (∃ b v, p = Eval.Builtin.eq ∧ args = [.var b, .val (.bool v)] ∧ κ b = .flag) ∨ ∀ t ∈ args, Usable R t
  else ArgsOk S κ T R p args

def GoalOk (S : Sigs) (κ : Nat → VKind) (T R : Nat → Prop) : Goal → Prop
  | .match_ m => ∀ x ∈ slotsVars [m.id, m.home, m.ty, m.subject, m.object], R x
  | .call p args => CallG S κ T R p args
  | .not b => ∀ g ∈ b, ∃ p args, g = .call p args ∧ CallG S κ T R p args
  | .within s _ => ∀ x ∈ slotVars s, R x
  | _ => False

/-- The goals `gs` are guarded, with the flag tests and Calls of `base`. -/
def On (S : Sigs) (κ : Nat → VKind) (base gs : List Goal) : Prop :=
  ∀ g ∈ flatPos gs, GoalOk S κ (Tested base) (RealIn S κ base) g

/-- A head argument keeps the promise of its position. -/
def HeadArg (S : Sigs) (κ : Nat → VKind) (body : List Goal) (zs : List (Pos × QTerm)) : Pos × QTerm → Prop
  | (.real, t) => t ≠ ff ∧ Usable (RealIn S κ body) t
  | (.flag _, t) => FlagTerm κ t
  | (.opt l, t) => ∀ t', (Pos.flag l, t') ∈ zs → (t' = tt ∧ Usable (RealIn S κ body) t) ∨ t' = ff ∨
      ∃ b x, t' = .var b ∧ t = .var x ∧ κ x = .opt ∧ Carries S body b x

/-- A clause keeps the layout `σ`. -/
def ClauseG (S : Sigs) (σ : Sig) (args : List QTerm) (body : List Goal) : Prop :=
  ∃ κ, σ.length = args.length ∧ (∀ z ∈ σ.zip args, HeadArg S κ body (σ.zip args) z) ∧ On S κ body body

/-- A filler reaches a Match, a typing atom, a comparison or a real position of a Call only with
its flag tested, in every clause, for some layout of the predicates that all clauses keep. -/
def GuardedBy (S : Sigs) (cs : List Clause) : Prop :=
  (∀ p σ, S p σ → σ.Wf) ∧ (∀ c ∈ cs, ∃ σ, S c.pred σ) ∧
    ∀ c ∈ cs, ∀ σ, S c.pred σ → ClauseG S σ c.args c.body

/-! ## Goals in a scope or not -/

theorem flatPos_cons (g : Goal) (gs : List Goal) : flatPos (g :: gs) = flatPos [g] ++ flatPos gs := by
  cases g <;> simp [flatPos]

theorem flatPos_append : ∀ a b : List Goal, flatPos (a ++ b) = flatPos a ++ flatPos b
  | [], b => by simp [flatPos]
  | g :: a, b => by rw [List.cons_append, flatPos_cons, flatPos_append a b, flatPos_cons g a, List.append_assoc]

theorem mem_flatPos (x : Goal) : ∀ gs : List Goal, x ∈ flatPos gs ↔ ∃ g ∈ gs, x ∈ flatPos [g]
  | [] => by simp [flatPos]
  | g :: gs => by rw [flatPos_cons, List.mem_append, mem_flatPos x gs]; simp

theorem orderGoals_mem' (gs : List Goal) (g : Goal) : g ∈ orderGoals gs ↔ g ∈ gs := by
  have : goalRank g = 0 ∨ goalRank g = 1 ∨ goalRank g = 2 := by
    cases g <;> simp [goalRank]
    split <;> simp
  simp only [orderGoals, List.mem_append, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h; rcases this with e | e | e <;> simp [h, e]

theorem flatPos_order (gs : List Goal) (x : Goal) : x ∈ flatPos (orderGoals gs) ↔ x ∈ flatPos gs := by
  rw [mem_flatPos, mem_flatPos x gs]; simp only [orderGoals_mem']

theorem flatPos_within (s : Slot) (gs : List Goal) : flatPos [.within s gs] = .within s [] :: flatPos gs := by
  simp [flatPos]

def goalVs : Goal → List Nat
  | .match_ m => slotsVars [m.id, m.home, m.ty, m.subject, m.object]
  | .call _ args => args.flatMap termVars
  | .not b => b.flatMap fun | .call _ args => args.flatMap termVars | _ => []
  | .within s _ => slotVars s
  | _ => []

/-- The variables of the goals, in scopes and under negations too. -/
def gvars (gs : List Goal) : List Nat := (flatPos gs).flatMap goalVs

theorem mem_gvars {gs : List Goal} {x : Nat} : x ∈ gvars gs ↔ ∃ g ∈ flatPos gs, x ∈ goalVs g := List.mem_flatMap

theorem gvars_append (a b : List Goal) : gvars (a ++ b) = gvars a ++ gvars b := by simp [gvars, flatPos_append]

theorem gvars_order (gs : List Goal) (x : Nat) : x ∈ gvars (orderGoals gs) ↔ x ∈ gvars gs := by
  simp only [mem_gvars, flatPos_order]

/-! ## Moving goals to a larger body -/

theorem Tested.mono {a b : List Goal} (h : ∀ g ∈ flatPos a, g ∈ flatPos b) {f : Nat} (t : Tested a f) : Tested b f := h _ t

theorem Carries.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {a b : List Goal} (h : ∀ g ∈ flatPos a, g ∈ flatPos b)
    {f x : Nat} : Carries S a f x → Carries S' b f x
  | ⟨p, σ, args, l, h1, h2, h3, h4⟩ => ⟨p, σ, args, l, h _ h1, hS _ _ h2, h3, h4⟩

theorem RealIn.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {a b : List Goal} (h : ∀ g ∈ flatPos a, g ∈ flatPos b)
    {κ κ' : Nat → VKind} {x : Nat} (hk : κ' x = κ x) (r : RealIn S κ a x) : RealIn S' κ' b x := by
  rcases r with r | ⟨r, f, t, c⟩
  · exact Or.inl (hk.trans r)
  · exact Or.inr ⟨hk.trans r, f, t.mono h, c.mono hS h⟩

theorem Usable.mono {R R' : Nat → Prop} : ∀ {t : QTerm}, (∀ x ∈ termVars t, R x → R' x) → Usable R t → Usable R' t
  | .var x, h, r => h x (by simp [termVars]) r
  | .const _, _, _ | .val _, _, _ => trivial

theorem FlagTerm.congr {κ κ' : Nat → VKind} {t : QTerm} (h : ∀ x ∈ termVars t, κ' x = κ x) (f : FlagTerm κ t) : FlagTerm κ' t := by
  rcases f with f | f | ⟨b, rfl, k⟩
  · exact Or.inl f
  · exact Or.inr (Or.inl f)
  · exact Or.inr (Or.inr ⟨b, rfl, (h b (by simp [termVars])).trans k⟩)

theorem CallG.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {κ κ' : Nat → VKind} {T T' R R' : Nat → Prop}
    (hT : ∀ b, T b → T' b) {p : Id} {args : List QTerm} (hR : ∀ x ∈ args.flatMap termVars, R x → R' x)
    (hk : ∀ x ∈ args.flatMap termVars, κ' x = κ x) (h : CallG S κ T R p args) : CallG S' κ' T' R' p args := by
  have sub : ∀ t ∈ args, ∀ x ∈ termVars t, x ∈ args.flatMap termVars := fun t ht x hx => List.mem_flatMap.mpr ⟨t, ht, hx⟩
  unfold CallG at h ⊢
  split at h
  · rename_i hp
    rw [if_pos hp]
    refine h.imp ?_ fun h t ht => (h t ht).mono fun x hx => hR x (sub t ht x hx)
    rintro ⟨b, v, h1, rfl, h3⟩
    exact ⟨b, v, h1, rfl, (hk b (by simp [termVars])).trans h3⟩
  · rename_i hp
    rw [if_neg hp]
    obtain ⟨σ, h1, h2, h3⟩ := h
    refine ⟨σ, hS _ _ h1, h2, fun z hz => ?_⟩
    have hm : z.2 ∈ args := (List.of_mem_zip hz).2
    have := h3 z hz
    obtain ⟨k, t⟩ := z
    have uu : Usable R t → Usable R' t := fun u => u.mono fun x hx => hR x (sub t hm x hx)
    cases k with
    | real => exact uu this
    | flag l => exact FlagTerm.congr (fun x hx => hk x (sub t hm x hx)) this
    | opt l =>
      intro t' ht'
      rcases this t' ht' with ⟨a, u⟩ | ⟨b, a, u⟩
      · exact Or.inl ⟨a, uu u⟩
      · refine Or.inr ⟨b, a, u.imp ?_ fun u => ⟨hT b u.1, uu u.2⟩⟩
        rintro ⟨x, rfl, k⟩
        exact ⟨x, rfl, (hk x (sub _ hm x (by simp [termVars]))).trans k⟩

theorem GoalOk.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {κ κ' : Nat → VKind} {T T' R R' : Nat → Prop}
    (hT : ∀ b, T b → T' b) {g : Goal} (hR : ∀ x ∈ goalVs g, R x → R' x) (hk : ∀ x ∈ goalVs g, κ' x = κ x)
    (h : GoalOk S κ T R g) : GoalOk S' κ' T' R' g := by
  cases g with
  | match_ m => exact fun x hx => hR x hx (h x hx)
  | call p args => exact CallG.mono hS hT hR hk h
  | not b =>
    intro g hg
    obtain ⟨p, args, rfl, h⟩ := h g hg
    have sub : ∀ x ∈ args.flatMap termVars, x ∈ goalVs (.not b) := fun x hx => List.mem_flatMap.mpr ⟨_, hg, hx⟩
    exact ⟨p, args, rfl, CallG.mono hS hT (fun x hx => hR x (sub x hx)) (fun x hx => hk x (sub x hx)) h⟩
  | within s b => exact fun x hx => hR x hx (h x hx)
  | or _ _ => exact h
  | pi _ _ => exact h
  | sigma _ _ => exact h
  | hyp _ _ => exact h

/-- Goals stay guarded in a larger body, with more layouts, and with kinds that agree on them. -/
theorem On.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {κ κ' : Nat → VKind} {a b gs : List Goal}
    (hb : ∀ g ∈ flatPos a, g ∈ flatPos b) (hk : ∀ x ∈ gvars gs, κ' x = κ x) (h : On S κ a gs) : On S' κ' b gs := fun g hg =>
  (h g hg).mono hS (fun _ => Tested.mono hb) (fun x hx => RealIn.mono hS hb (hk x (mem_gvars.mpr ⟨g, hg, hx⟩)))
    fun x hx => hk x (mem_gvars.mpr ⟨g, hg, hx⟩)

theorem On.append {S : Sigs} {κ : Nat → VKind} {b x y : List Goal} (hx : On S κ b x) (hy : On S κ b y) : On S κ b (x ++ y) := by
  intro g hg
  rw [flatPos_append] at hg
  exact (List.mem_append.mp hg).elim (hx g) (hy g)

theorem On.nil {S : Sigs} {κ : Nat → VKind} {b : List Goal} : On S κ b [] := by intro g hg; simp [flatPos] at hg

/-- The order of the goals does not matter. -/
theorem On.order {S : Sigs} {κ : Nat → VKind} {gs : List Goal} (h : On S κ gs gs) : On S κ (orderGoals gs) (orderGoals gs) :=
  fun g hg => (h.mono (S' := S) (κ' := κ) (fun _ _ h => h) (fun g hg => (flatPos_order gs g).mpr hg) (fun _ _ => rfl))
    g ((flatPos_order gs g).mp hg)

theorem HeadArg.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {κ : Nat → VKind} {a b : List Goal}
    (hb : ∀ g ∈ flatPos a, g ∈ flatPos b) {zs : List (Pos × QTerm)} {z : Pos × QTerm} (h : HeadArg S κ a zs z) :
    HeadArg S' κ b zs z := by
  obtain ⟨k, t⟩ := z
  have uu : Usable (RealIn S κ a) t → Usable (RealIn S' κ b) t := fun u => u.mono fun x _ => RealIn.mono hS hb rfl
  cases k with
  | real => exact ⟨h.1, uu h.2⟩
  | flag l => exact h
  | opt l =>
    intro t' ht'
    rcases h t' ht' with ⟨a, u⟩ | a | ⟨b, x, h1, h2, h3, h4⟩
    · exact Or.inl ⟨a, uu u⟩
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨b, x, h1, h2, h3, h4.mono hS hb⟩)

theorem ClauseG.mono {S S' : Sigs} (hS : ∀ p σ, S p σ → S' p σ) {σ : Sig} {args : List QTerm} {body : List Goal} :
    ClauseG S σ args body → ClauseG S' σ args body
  | ⟨κ, h1, h2, h3⟩ => ⟨κ, h1, fun z hz => (h2 z hz).mono hS fun _ h => h, h3.mono hS (fun _ h => h) fun _ _ => rfl⟩

end Metastrudel.Frontend.Sparql
