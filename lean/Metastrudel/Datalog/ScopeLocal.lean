import Metastrudel.Datalog.Semantics

/-!
# `answers_scope_local`: answers read only the scopes they reach

Task 1.1 of `add-reasoning-proofs`. The scopes a goal reads are `ctx m`, the scope of every
`M |- G` and of every `of S X T` with a non-`here` scope, in the body of a clause that is
reached from the goal through Calls. `scopesReached` is that set, as a predicate: the first
statement (a list built from the Calls alone) left out a scope that only a Match reads, which
made the theorem false.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

/-! ## The scopes a body reads -/

/-- The scopes `M |- G` can evaluate G in: `here` is the current scope, a scope variable names any
scope of `vars`. -/
def DTerm.targets (vars : List Scope) (s : Scope) : DTerm → List Scope
  | .here => [s]
  | .ref x => [.ctx x]
  | .var _ => vars
  | .val _ => []

mutual
/-- Every scope a literal reads when evaluated in `s`: the targets of `M |- G` (a scope
variable reaches every scope of `vars`) and of `of S X T`, and what the nested goals read in
those. -/
def Lit.scopes (vars : List Scope) (s : Scope) : Lit → List Scope
  | .match_ _ => []
  | .cmp _ _ _ => []
  | .call p args =>
    if p = Eval.Builtin.of then
      match args with
      | .ref x :: _ => [.ctx x]
      | .var _ :: _ => vars
      | _ => []
    else []
  | .neg b => Lit.scopesL vars s b
  | .or l r => Lit.scopesL vars s l ++ Lit.scopesL vars s r
  | .scoped m b => m.targets vars s ++ (m.targets vars s).flatMap fun s' => Lit.scopesL vars s' b
def Lit.scopesL (vars : List Scope) (s : Scope) : List Lit → List Scope
  | [] => []
  | l :: ls => Lit.scopes vars s l ++ Lit.scopesL vars s ls
end

/-- The clauses evaluation reaches: the goal in scope `ctx m`, and every clause of a predicate a
reached clause Calls, in the scope of the Call (a scope variable reaches every scope of `vars`). -/
inductive ClauseAt (P : List DClause) (goal : DClause) (vars : List Scope) (m : Id) : Scope → DClause → Prop
  | root : ClauseAt P goal vars m (.ctx m) goal
  | call {s : Scope} {c : DClause} {s' : Scope} {p : Id} {c' : DClause} :
      ClauseAt P goal vars m s c → (s', p) ∈ Lit.demandsL (fun _ => true) vars s c.body →
      c' ∈ P → c'.head = p → ClauseAt P goal vars m s' c'

/-- The scopes answers in `ctx m` can read: `ctx m`, the scope of each reached clause, and the
scopes the body of each reached clause reads (design D2 of `add-reasoning`; `ctxs` lists the
Contexts a scope variable can name). -/
def scopesReached (P : List DClause) (goal : DClause) (ctxs : List Id) (m : Id) (s : Scope) : Prop :=
  s = .ctx m ∨ ∃ s0 c, ClauseAt P goal (ctxs.map Scope.ctx) m s0 c ∧
    (s = s0 ∨ s ∈ Lit.scopesL (ctxs.map Scope.ctx) s0 c.body)

/-! ## Two views that agree on a set of scopes -/

/-- The reads of an evaluation: the `sub_of` closure, and for each scope of `R` whether it is a
Context, its members and `of` in it. -/
structure ViewAgree (V V' : List Element) (R : Scope → Prop) : Prop where
  supers : ∀ x y, y ∈ PS.supers V x ↔ y ∈ PS.supers V' x
  ctx : ∀ s, R s → isContextB V s = isContextB V' s
  mem : ∀ s, R s → ∀ e, (e ∈ V ∧ inScope V s e.id = true) ↔ (e ∈ V' ∧ inScope V' s e.id = true)
  ofb : ∀ s, R s → ∀ x t, ofBV V s x t = ofBV V' s x t

namespace ScopeProof

variable {V V' : List Element} {R : Scope → Prop}

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- `of` in a scope no view calls a Context reads the same. -/
theorem ofBV_xv (h : ViewAgree V V' R) (s : Scope)
    (hs : isContextB V s = true ∨ isContextB V' s = true → R s) (x : Term) (t : Id) :
    ofBV V s x t = ofBV V' s x t := by
  by_cases hc : isContextB V s = true ∨ isContextB V' s = true
  · exact h.ofb s (hs hc) x t
  · simp only [not_or, Bool.not_eq_true] at hc
    simp [ofBV, hc.1, hc.2]

theorem factsV_xv (h : ViewAgree V V' R) {s : Scope} (hs : R s) (m : DMatch) (e : Element) :
    e ∈ factsV V s m ↔ e ∈ factsV V' s m := by
  simp only [factsV, List.mem_filter, Bool.and_eq_true]
  have := h.mem s hs e
  constructor
  · rintro ⟨he, hi, hm⟩; exact ⟨this.1 ⟨he, hi⟩ |>.1, (this.1 ⟨he, hi⟩).2, hm⟩
  · rintro ⟨he, hi, hm⟩; exact ⟨this.2 ⟨he, hi⟩ |>.1, (this.2 ⟨he, hi⟩).2, hm⟩

theorem matchEl_xv (h : ViewAgree V V' R) (s : Scope) (σ : Subst) (m : DMatch) (e : Element)
    (σ' : Subst) : σ' ∈ matchEl V s σ m e ↔ σ' ∈ matchEl V' s σ m e := by
  unfold matchEl
  simp only
  generalize (do
    let σ ← optBind s σ m.id (Term.ref e.id)
    let σ ← optBind s σ m.home (Term.ref e.home)
    match e.link with
    | none => if m.subject.isNone && m.object.isNone then some σ else none
    | some (sub, ob) => do
      let σ ← optBind s σ m.subject (Term.ref sub)
      optBind s σ m.object ob : Option Subst) = base
  cases base with
  | none => exact Iff.rfl
  | some σ0 =>
    simp only
    split
    · cases hty : m.ty with
      | none => exact Iff.rfl
      | some x =>
        simp only [List.mem_filterMap]
        constructor
        · rintro ⟨t, ht, hb⟩; exact ⟨t, (h.supers _ _).1 ht, hb⟩
        · rintro ⟨t, ht, hb⟩; exact ⟨t, (h.supers _ _).2 ht, hb⟩
    · exact Iff.rfl

/-- `of S X T` reads `ofBV` in the scope `S` names, which the Context-or-not check bounds. -/
theorem evalOf_xv (hA : ViewAgree V V' R) (E E' : Env) (hV : E.V = V) (hV' : E'.V = V')
    (hd : E'.dom = E.dom) (s : Scope) (hs : R s) (σ : Subst) (args : List DTerm)
    (hx : ∀ x, args.head? = some (DTerm.ref x) → R (Scope.ctx x))
    (hv : ∀ i, args.head? = some (DTerm.var i) → ∀ m,
      (isContextB V (Scope.ctx m) = true ∨ isContextB V' (Scope.ctx m) = true) → R (Scope.ctx m)) :
    evalOf E s σ args = evalOf E' s σ args := by
  have htc : ∀ s σ x, termCands E' s σ x = termCands E s σ x := by
    intro s σ x; simp [termCands, hd]
  unfold evalOf
  split
  · rename_i sc x t
    simp only [htc]
    have key : ∀ q : Scope × Subst, (isContextB V q.1 = true ∨ isContextB V' q.1 = true → R q.1) →
        ((termCands E s q.2 x).flatMap fun (xt, σ2) =>
          (termCands E s σ2 t).filterMap fun (tt, σ3) => match tt with
            | .ref ty => if ofBV E.V q.1 xt ty then some σ3 else none
            | .val _ => none) =
        ((termCands E s q.2 x).flatMap fun (xt, σ2) =>
          (termCands E s σ2 t).filterMap fun (tt, σ3) => match tt with
            | .ref ty => if ofBV E'.V q.1 xt ty then some σ3 else none
            | .val _ => none) := by
      intro q hq
      apply flatMap_congr'
      intro _ _
      apply filterMap_congr'
      rintro ⟨tt, σ3⟩ _
      cases tt with
      | ref ty => simp only [hV, hV', ofBV_xv hA q.1 hq]
      | val _ => rfl
    cases sc with
    | here =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact key (s, σ) (fun _ => hs)
    | ref x0 =>
      simp only [termCands, DTerm.get, List.filterMap_cons, List.filterMap_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact key (.ctx x0, σ) (fun _ => hx x0 rfl)
    | var i =>
      apply flatMap_congr'
      intro q hq
      simp only [List.mem_filterMap] at hq
      obtain ⟨⟨u, σ1⟩, hu, hq⟩ := hq
      cases u with
      | ref m0 =>
        simp only [Option.some.injEq] at hq
        subst hq
        exact key _ (fun h => hv i rfl m0 h)
      | val _ => simp at hq
    | val v =>
      simp [termCands, DTerm.get]
  · rfl

theorem scopeOf_mem (vars : List Scope) (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) →
      Scope.ctx m ∈ vars) {s s' : Scope} {σ : Subst} {m : DTerm} (h : scopeOf s σ m = some s')
    (hc : isContextB V s' = true ∨ isContextB V' s' = true) : s' ∈ m.targets vars s := by
  cases m with
  | here => simp only [scopeOf, Option.some.injEq] at h; subst h; simp [DTerm.targets]
  | ref x => simp only [scopeOf, Option.some.injEq] at h; subst h; simp [DTerm.targets]
  | val _ => simp [scopeOf] at h
  | var i =>
    simp only [scopeOf] at h
    cases hσ : σ i with
    | none => simp [hσ] at h
    | some t =>
      cases t with
      | val _ => simp [hσ] at h
      | ref m' =>
        simp only [hσ, Option.some.injEq] at h
        subst h
        exact hcov m' hc

mutual
theorem evalLit_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (E E' : Env) (hV : E.V = V) (hV' : E'.V = V') (hd : E'.dom = E.dom) (hp : E'.pos = E.pos)
    (hn : E'.neg = E.neg) (b : Bool) (s : Scope) (hs : R s) :
    ∀ (σ : Subst) (l : Lit), (∀ s' ∈ Lit.scopes vars s l, R s') →
      ∀ σ', σ' ∈ evalLit E b s σ l ↔ σ' ∈ evalLit E' b s σ l
  | σ, .match_ m, _, σ' => by
    simp only [evalLit, List.mem_flatMap, hV, hV']
    constructor
    · rintro ⟨e, he, hm⟩; exact ⟨e, (factsV_xv hA hs m e).1 he, (matchEl_xv hA s σ m e σ').1 hm⟩
    · rintro ⟨e, he, hm⟩; exact ⟨e, (factsV_xv hA hs m e).2 he, (matchEl_xv hA s σ m e σ').2 hm⟩
  | σ, .call p args, hR, σ' => by
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true]
      rw [evalOf_xv hA E E' hV hV' hd s hs σ args]
      · intro x hx
        apply hR
        cases args with
        | nil => simp at hx
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hx
          subst hx
          simp [Lit.scopes, hof]
      · intro i hi m hm
        apply hR
        cases args with
        | nil => simp at hi
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hi
          subst hi
          simp only [Lit.scopes, hof, ite_true]
          exact hcov m hm
    · simp only [evalLit, hof, ite_false, hp, hn]
  | σ, .cmp op a c, _, σ' => by simp only [evalLit]
  | σ, .neg body, hR, σ' => by
    have hemp := isEmpty_congr (evalLits_xv hA vars hcov E E' hV hV' hd hp hn true s hs σ body hR)
    simp only [evalLit, hemp]
  | σ, .or l r, hR, σ' => by
    simp only [evalLit, List.mem_append]
    rw [evalLits_xv hA vars hcov E E' hV hV' hd hp hn b s hs σ l
        (fun x hx => hR x (by simp only [Lit.scopes, List.mem_append]; exact Or.inl hx)) σ',
      evalLits_xv hA vars hcov E E' hV hV' hd hp hn b s hs σ r
        (fun x hx => hR x (by simp only [Lit.scopes, List.mem_append]; exact Or.inr hx)) σ']
  | σ, .scoped m body, hR, σ' => by
    simp only [evalLit, hV, hV']
    cases hsc : scopeOf s σ m with
    | none => exact Iff.rfl
    | some s' =>
      simp only
      by_cases hc : isContextB V s' = true ∨ isContextB V' s' = true
      · have hmem := scopeOf_mem vars hcov hsc hc
        have hRs' : R s' := hR s' (by simp only [Lit.scopes, List.mem_append]; exact Or.inl hmem)
        rw [← hA.ctx s' hRs']
        by_cases hcv : isContextB V s' = true
        · simp only [hcv, ite_true]
          exact evalLits_xv hA vars hcov E E' hV hV' hd hp hn b s' hRs' σ body
            (fun x hx => hR x (by
              simp only [Lit.scopes, List.mem_append, List.mem_flatMap]
              exact Or.inr ⟨s', hmem, hx⟩)) σ'
        · simp only [hcv]; exact Iff.rfl
      · simp only [not_or, Bool.not_eq_true] at hc
        simp only [hc.1, hc.2]; exact Iff.rfl
theorem evalLits_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (E E' : Env) (hV : E.V = V) (hV' : E'.V = V') (hd : E'.dom = E.dom) (hp : E'.pos = E.pos)
    (hn : E'.neg = E.neg) (b : Bool) (s : Scope) (hs : R s) :
    ∀ (σ : Subst) (ls : List Lit), (∀ s' ∈ Lit.scopesL vars s ls, R s') →
      ∀ σ', σ' ∈ evalLits E b s σ ls ↔ σ' ∈ evalLits E' b s σ ls
  | σ, [], _, σ' => Iff.rfl
  | σ, l :: ls, hR, σ' => by
    simp only [evalLits, List.mem_flatMap]
    have h1 : ∀ s' ∈ Lit.scopes vars s l, R s' :=
      fun x hx => hR x (by simp only [Lit.scopesL, List.mem_append]; exact Or.inl hx)
    have h2 : ∀ s' ∈ Lit.scopesL vars s ls, R s' :=
      fun x hx => hR x (by simp only [Lit.scopesL, List.mem_append]; exact Or.inr hx)
    constructor
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_xv hA vars hcov E E' hV hV' hd hp hn b s hs σ l h1 τ).mp hτ,
        (evalLits_xv hA vars hcov E E' hV hV' hd hp hn b s hs τ ls h2 σ').mp hr⟩
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_xv hA vars hcov E E' hV hV' hd hp hn b s hs σ l h1 τ).mpr hτ,
        (evalLits_xv hA vars hcov E E' hV hV' hd hp hn b s hs τ ls h2 σ').mpr hr⟩
end

theorem evalClause_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (E E' : Env) (hV : E.V = V) (hV' : E'.V = V') (hd : E'.dom = E.dom) (hp : E'.pos = E.pos)
    (hn : E'.neg = E.neg) (s : Scope) (hs : R s) (c : DClause)
    (hR : ∀ s' ∈ Lit.scopesL vars s c.body, R s') (ts : List Term) :
    ts ∈ evalClause E s c ↔ ts ∈ evalClause E' s c := by
  unfold evalClause
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_xv hA vars hcov E E' hV hV' hd hp hn false s hs _ c.body hR σ).mp hσ, hm⟩
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_xv hA vars hcov E E' hV hV' hd hp hn false s hs _ c.body hR σ).mpr hσ, hm⟩

theorem ViewAgree.symm (h : ViewAgree V V' R) : ViewAgree V' V R where
  supers x y := (h.supers x y).symm
  ctx s hs := (h.ctx s hs).symm
  mem s hs e := (h.mem s hs e).symm
  ofb s hs x t := (h.ofb s hs x t).symm

/-! ### The Contexts of a view -/

theorem mem_tail_universe {W : List Element} {s : Scope} :
    s ∈ (scopeUniverse W).tail ↔ ∃ c, s = Scope.ctx c ∧ PS.isContext W c = true := by
  simp only [scopeUniverse, List.tail_cons, List.mem_map, List.mem_eraseDups, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨e, ⟨he, hc⟩, rfl⟩, rfl⟩
    exact ⟨e.id, rfl, by simpa using hc⟩
  · rintro ⟨c, rfl, hc⟩
    obtain ⟨e, he, rfl⟩ := AdomProof.isContext_mem hc
    exact ⟨e.id, ⟨e, ⟨he, by simpa using hc⟩, rfl⟩, rfl⟩

/-! ### Demands -/

mutual
theorem demands_mono {keep keep' : Scope → Bool} {vars vars' : List Scope}
    (hk : ∀ x, keep x = true → keep' x = true) (hv : ∀ x ∈ vars, x ∈ vars') (s : Scope) :
    ∀ (l : Lit) (d : Scope × Id), d ∈ Lit.demands keep vars s l → d ∈ Lit.demands keep' vars' s l
  | .match_ _, d, h => by simp [Lit.demands] at h
  | .cmp _ _ _, d, h => by simp [Lit.demands] at h
  | .call p _, d, h => by simpa only [Lit.demands] using h
  | .neg b, d, h => by
    simp only [Lit.demands] at h ⊢; exact demandsL_mono hk hv s b d h
  | .or l r, d, h => by
    simp only [Lit.demands, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (demandsL_mono hk hv s l d h)
    · exact Or.inr (demandsL_mono hk hv s r d h)
  | .scoped m b, d, h => by
    simp only [Lit.demands, List.mem_flatMap, List.mem_filter] at h ⊢
    obtain ⟨s', ⟨hm, hkk⟩, hd⟩ := h
    refine ⟨s', ⟨?_, hk s' hkk⟩, demandsL_mono hk hv s' b d hd⟩
    cases m <;> simp_all
theorem demandsL_mono {keep keep' : Scope → Bool} {vars vars' : List Scope}
    (hk : ∀ x, keep x = true → keep' x = true) (hv : ∀ x ∈ vars, x ∈ vars') (s : Scope) :
    ∀ (ls : List Lit) (d : Scope × Id), d ∈ Lit.demandsL keep vars s ls → d ∈ Lit.demandsL keep' vars' s ls
  | [], d, h => by simp [Lit.demandsL] at h
  | l :: ls, d, h => by
    simp only [Lit.demandsL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (demands_mono hk hv s l d h)
    · exact Or.inr (demandsL_mono hk hv s ls d h)
end

mutual
theorem demands_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (s : Scope) (hs : R s) :
    ∀ (l : Lit), (∀ x ∈ Lit.scopes vars s l, R x) → ∀ d : Scope × Id,
      d ∈ Lit.demands (isContextB V) (scopeUniverse V).tail s l →
      d ∈ Lit.demands (isContextB V') (scopeUniverse V').tail s l
  | .match_ _, _, d, h => by simp [Lit.demands] at h
  | .cmp _ _ _, _, d, h => by simp [Lit.demands] at h
  | .call p _, _, d, h => by simpa only [Lit.demands] using h
  | .neg b, hR, d, h => by
    simp only [Lit.demands] at h ⊢
    exact demandsL_xv hA vars hcov s hs b hR d h
  | .or l r, hR, d, h => by
    simp only [Lit.demands, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (demandsL_xv hA vars hcov s hs l
        (fun x hx => hR x (by simp only [Lit.scopes, List.mem_append]; exact Or.inl hx)) d h)
    · exact Or.inr (demandsL_xv hA vars hcov s hs r
        (fun x hx => hR x (by simp only [Lit.scopes, List.mem_append]; exact Or.inr hx)) d h)
  | .scoped m b, hR, d, h => by
    simp only [Lit.demands, List.mem_flatMap, List.mem_filter] at h ⊢
    obtain ⟨s', ⟨hm, hkk⟩, hd⟩ := h
    have hT : s' ∈ m.targets vars s := by
      cases m with
      | here => simpa [DTerm.targets] using hm
      | ref x => simpa [DTerm.targets] using hm
      | val _ => simp at hm
      | var i =>
        obtain ⟨c, rfl, hc⟩ := mem_tail_universe.1 hm
        exact hcov c (Or.inl (by simpa [isContextB] using hc))
    have hRs' : R s' := hR s' (by simp only [Lit.scopes, List.mem_append]; exact Or.inl hT)
    have hkk' : isContextB V' s' = true := (hA.ctx s' hRs') ▸ hkk
    refine ⟨s', ⟨?_, hkk'⟩, demandsL_xv hA vars hcov s' hRs' b (fun x hx => hR x (by
      simp only [Lit.scopes, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨s', hT, hx⟩)) d hd⟩
    cases m with
    | here => simpa using hm
    | ref x => simpa using hm
    | val _ => simp at hm
    | var i =>
      obtain ⟨c, rfl, hc⟩ := mem_tail_universe.1 hm
      exact mem_tail_universe.2 ⟨c, rfl, by simpa [isContextB] using hkk'⟩
theorem demandsL_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (s : Scope) (hs : R s) :
    ∀ (ls : List Lit), (∀ x ∈ Lit.scopesL vars s ls, R x) → ∀ d : Scope × Id,
      d ∈ Lit.demandsL (isContextB V) (scopeUniverse V).tail s ls →
      d ∈ Lit.demandsL (isContextB V') (scopeUniverse V').tail s ls
  | [], _, d, h => by simp [Lit.demandsL] at h
  | l :: ls, hR, d, h => by
    simp only [Lit.demandsL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (demands_xv hA vars hcov s hs l
        (fun x hx => hR x (by simp only [Lit.scopesL, List.mem_append]; exact Or.inl hx)) d h)
    · exact Or.inr (demandsL_xv hA vars hcov s hs ls
        (fun x hx => hR x (by simp only [Lit.scopesL, List.mem_append]; exact Or.inr hx)) d h)
end

/-! ### The demanded pairs, as the least set closed under demands -/

/-- The pairs the goal demands in `s0`, as the least set containing the Calls of the goal's body
and closed under the Calls of the clauses of every pair it holds. -/
inductive GenD (P : List DClause) (W : List Element) (s0 : Scope) (goal : DClause) :
    Scope × Id → Prop
  | seed {d : Scope × Id} :
      d ∈ Lit.demandsL (isContextB W) (scopeUniverse W).tail s0 goal.body → GenD P W s0 goal d
  | step {s : Scope} {p : Id} {c : DClause} {d : Scope × Id} :
      GenD P W s0 goal (s, p) → c ∈ P → c.head = p →
      d ∈ Lit.demandsL (isContextB W) (scopeUniverse W).tail s c.body → GenD P W s0 goal d

theorem demandClose_gen (P : List DClause) (W : List Element) (s0 : Scope) (goal : DClause) :
    ∀ (n : Nat) (D : List (Scope × Id)), (∀ d ∈ D, GenD P W s0 goal d) →
      ∀ d ∈ demandClose P (isContextB W) (scopeUniverse W).tail n D, GenD P W s0 goal d
  | 0, D, h, d, hd => h d hd
  | n + 1, D, h, d, hd => by
    simp only [demandClose] at hd
    split at hd
    · exact h d hd
    · refine demandClose_gen P W s0 goal n _ ?_ d hd
      intro e he
      simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_filter] at he
      rcases he with he | ⟨⟨s, p⟩, hsp, c, ⟨hc, hh⟩, hde⟩
      · exact h e he
      · exact GenD.step (h _ hsp) hc (by simpa using hh) hde

theorem demandClose_sup (P : List DClause) (keep : Scope → Bool) (vars : List Scope) :
    ∀ (n : Nat) (D : List (Scope × Id)), ∀ d ∈ D, d ∈ demandClose P keep vars n D
  | 0, D, d, hd => hd
  | n + 1, D, d, hd => by
    simp only [demandClose]
    split
    · exact hd
    · apply demandClose_sup P keep vars n
      simp only [List.mem_eraseDups, List.mem_append]
      exact Or.inl hd

theorem demanded_iff (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause)
    (hs : isContextB (view g a) s = true) (d : Scope × Id) :
    d ∈ demanded P g a s goal ↔ GenD P (view g a) s goal d := by
  constructor
  · intro hd
    unfold demanded at hd
    exact demandClose_gen P (view g a) s goal _ _ (fun e he => GenD.seed (by
      simpa only [List.mem_eraseDups] using he)) d hd
  · intro h
    obtain ⟨_, hdc, _⟩ := ClosureProof.demanded_closure P g a s goal hs
    induction h with
    | seed hd =>
      unfold demanded
      exact demandClose_sup _ _ _ _ _ _ (by simpa only [List.mem_eraseDups] using hd)
    | step _ hc hh hd ih => exact hdc _ ih _ hc hh _ hd

theorem genD_clauseAt {P : List DClause} {W : List Element} {goal : DClause} {m : Id} {vars : List Scope}
    (hW : ∀ c, isContextB W (.ctx c) = true → Scope.ctx c ∈ vars) :
    ∀ d, GenD P W (.ctx m) goal d → ∀ c ∈ P, c.head = d.2 → ClauseAt P goal vars m d.1 c := by
  have hv : ∀ x ∈ (scopeUniverse W).tail, x ∈ vars := by
    intro x hx
    obtain ⟨c, rfl, hc⟩ := mem_tail_universe.1 hx
    exact hW c (by simpa [isContextB] using hc)
  have hmono : ∀ s l d, d ∈ Lit.demandsL (isContextB W) (scopeUniverse W).tail s l →
      d ∈ Lit.demandsL (fun _ => true) vars s l := fun s l d h =>
    demandsL_mono (fun _ _ => rfl) hv s l d h
  intro d h
  induction h with
  | seed hd => exact fun c hc hh => ClauseAt.call ClauseAt.root (hmono _ _ _ hd) hc hh
  | step h1 hc hh hd ih =>
    exact fun c' hc' hh' => ClauseAt.call (ih _ hc hh) (hmono _ _ _ hd) hc' hh'

theorem genD_xv (hA : ViewAgree V V' R) {P : List DClause} {goal : DClause} {m : Id} (vars : List Scope)
    (hcov : ∀ c, (isContextB V (.ctx c) = true ∨ isContextB V' (.ctx c) = true) → Scope.ctx c ∈ vars)
    (hCl : ∀ s c, ClauseAt P goal vars m s c → R s ∧ ∀ x ∈ Lit.scopesL vars s c.body, R x) :
    ∀ d, GenD P V (.ctx m) goal d → GenD P V' (.ctx m) goal d := by
  intro d h
  induction h with
  | seed hd =>
    obtain ⟨hs, hR⟩ := hCl _ _ (ClauseAt.root (P := P) (goal := goal) (vars := vars) (m := m))
    exact GenD.seed (demandsL_xv hA vars hcov _ hs _ hR _ hd)
  | @step s p c d h1 hc hh hd ih =>
    have hcl := genD_clauseAt (m := m) (vars := vars) (fun c hc => hcov c (Or.inl hc)) _ h1 c hc hh
    obtain ⟨hs, hR⟩ := hCl _ _ hcl
    exact GenD.step ih hc hh (demandsL_xv hA vars hcov s hs _ hR _ hd)

/-! ### One immediate-consequence step reads the same in both views -/

theorem tpOn_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (P : List DClause) {dom dom' : List Term} (hd : dom' = dom) {D D' : List (Scope × Id)}
    (hD : ∀ d, d ∈ D ↔ d ∈ D')
    (hDcl : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 → R d.1 ∧ ∀ x ∈ Lit.scopesL vars d.1 c.body, R x)
    (ps : List Id) (lower I : FactSet) (f : Scope × Id × List Term) :
    f ∈ tpOn (clausesOn ps P) V dom (pairsOn ps D) lower I ↔
      f ∈ tpOn (clausesOn ps P) V' dom' (pairsOn ps D') lower I := by
  subst hd
  simp only [tpOn, List.mem_flatMap, List.mem_map, List.mem_filter, clausesOn, pairsOn]
  have key : ∀ (d : Scope × Id), d ∈ D → ∀ c ∈ P, c.head = d.2 → ∀ t,
      t ∈ evalClause ⟨V, dom', I, lower⟩ d.1 c ↔ t ∈ evalClause ⟨V', dom', I, lower⟩ d.1 c := by
    intro d hd c hc hh t
    obtain ⟨hs, hR⟩ := hDcl d hd c hc hh
    exact evalClause_xv hA vars hcov ⟨V, dom', I, lower⟩ ⟨V', dom', I, lower⟩ rfl rfl rfl rfl rfl d.1 hs c hR t
  constructor
  · rintro ⟨d, ⟨hd0, hdp⟩, c, ⟨⟨hcP, hcp⟩, hh⟩, t, ht, rfl⟩
    have hh' : c.head = d.2 := by simpa using hh
    exact ⟨d, ⟨(hD d).1 hd0, hdp⟩, c, ⟨⟨hcP, hcp⟩, hh⟩, t, (key d hd0 c hcP hh' t).1 ht, rfl⟩
  · rintro ⟨d, ⟨hd0, hdp⟩, c, ⟨⟨hcP, hcp⟩, hh⟩, t, ht, rfl⟩
    have hh' : c.head = d.2 := by simpa using hh
    have hd1 := (hD d).2 hd0
    exact ⟨d, ⟨hd1, hdp⟩, c, ⟨⟨hcP, hcp⟩, hh⟩, t, (key d hd1 c hcP hh' t).2 ht, rfl⟩

theorem naiveWith_xv (hA : ViewAgree V V' R) (vars : List Scope)
    (hcov : ∀ m, (isContextB V (.ctx m) = true ∨ isContextB V' (.ctx m) = true) → Scope.ctx m ∈ vars)
    (P : List DClause) (g g' : Graph) (a a' : AsOf) (hV : view g a = V) (hV' : view g' a' = V')
    (h2 : adom P (view g' a') = adom P (view g a)) {D D' : List (Scope × Id)}
    (hD : ∀ d, d ∈ D ↔ d ∈ D')
    (hDcl : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 → R d.1 ∧ ∀ x ∈ Lit.scopesL vars d.1 c.body, R x)
    (fuel : Nat) : naiveWith P g a D fuel = naiveWith P g' a' D' fuel := by
  subst hV
  subst hV'
  unfold naiveWith
  cases stratify P with
  | error e => rfl
  | ok S =>
    simp only
    congr 1
    funext lower st
    congr 2
    apply PermProof.iter_congr
    intro J
    apply PermProof.normFacts_congr
    intro x
    simp only [List.mem_append]
    rw [h2]
    exact or_congr Iff.rfl (tpOn_xv hA vars hcov P rfl hD hDcl _ lower (lower ++ J) x)

end ScopeProof

open ScopeProof in
-- @tg: verifies:: [[openspec:reasoning#Rule sets read the caller's scope]] {level: proof}
-- @tg: verifies:: [[openspec:reasoning#Rules and facts are read from one view]] {level: proof}
/-- Answers in scope `ctx m` depend only on, for each scope reached from it, whether it is a
Context, its members (as Elements) and `of` in it; plus the `sub_of` closure (read by closure
Matches over the whole view, as in M3) and the active domain (which `of` enumerates for an unbound
argument). `ctxs` lists the Contexts of both views, which a scope variable can name. -/
theorem answers_scope_local (P : List DClause) (g g' : Graph) (a a' : AsOf) (m : Id) (goal : DClause)
    (ctxs : List Id) :
    (∀ c, PS.isContext (view g a) c = true ∨ PS.isContext (view g' a') c = true → c ∈ ctxs) →
    adom P (view g a) = adom P (view g' a') →
    (∀ x y, y ∈ PS.supers (view g a) x ↔ y ∈ PS.supers (view g' a') x) →
    (∀ s, scopesReached P goal ctxs m s →
      isContextB (view g a) s = isContextB (view g' a') s ∧
      (∀ e, (e ∈ view g a ∧ inScope (view g a) s e.id = true) ↔
        (e ∈ view g' a' ∧ inScope (view g' a') s e.id = true)) ∧
      ∀ x t, ofB g a s x t = ofB g' a' s x t) →
    answers P g a (.ctx m) goal = answers P g' a' (.ctx m) goal := by
  intro h1 h2 h3 h4
  have hA : ViewAgree (view g a) (view g' a') (scopesReached P goal ctxs m) :=
    ⟨h3, fun s hs => (h4 s hs).1, fun s hs => (h4 s hs).2.1, fun s hs => (h4 s hs).2.2⟩
  have hcov : ∀ c, (isContextB (view g a) (.ctx c) = true ∨ isContextB (view g' a') (.ctx c) = true) → Scope.ctx c ∈ (ctxs.map Scope.ctx) := by
    intro c hc
    exact List.mem_map.2 ⟨c, h1 c hc, rfl⟩
  have hCl : ∀ s c, ClauseAt P goal (ctxs.map Scope.ctx) m s c → scopesReached P goal ctxs m s ∧
      ∀ x ∈ Lit.scopesL (ctxs.map Scope.ctx) s c.body, scopesReached P goal ctxs m x :=
    fun s c h => ⟨Or.inr ⟨s, c, h, Or.inl rfl⟩, fun x hx => Or.inr ⟨s, c, h, Or.inr hx⟩⟩
  have hroot : scopesReached P goal ctxs m (.ctx m) := Or.inl rfl
  have hctx := (h4 _ hroot).1
  unfold answers
  by_cases hc : isContextB (view g a) (.ctx m) = true
  · have hc' : isContextB (view g' a') (.ctx m) = true := hctx ▸ hc
    simp only [hc, hc', ite_true]
    -- the demanded pairs agree
    have hmem : ∀ d, d ∈ demanded P g a (.ctx m) goal ↔ d ∈ demanded P g' a' (.ctx m) goal := by
      intro d
      rw [demanded_iff P g a _ goal hc, demanded_iff P g' a' _ goal hc']
      constructor
      · exact genD_xv hA (ctxs.map Scope.ctx) hcov hCl d
      · exact genD_xv (ScopeProof.ViewAgree.symm hA) (ctxs.map Scope.ctx) (fun c h => hcov c h.symm) hCl d
    have hDcl : ∀ d ∈ demanded P g a (.ctx m) goal, ∀ c ∈ P, c.head = d.2 →
        scopesReached P goal ctxs m d.1 ∧ ∀ x ∈ Lit.scopesL (ctxs.map Scope.ctx) d.1 c.body, scopesReached P goal ctxs m x := by
      intro d hd c hcP hh
      exact hCl _ _ (genD_clauseAt (fun c hc => hcov c (Or.inl hc)) d ((demanded_iff P g a _ goal hc d).1 hd) c hcP hh)
    obtain ⟨n1, n2, -⟩ := PermProof.demanded_perm (List.Perm.refl P) g a (.ctx m) goal
    obtain ⟨n1', n2', -⟩ := PermProof.demanded_perm (List.Perm.refl P) g' a' (.ctx m) goal
    have hperm : (demanded P g a (.ctx m) goal).Perm (demanded P g' a' (.ctx m) goal) :=
      (List.perm_ext_iff_of_nodup n1 n1').2 hmem
    have hfuel : naiveFuel P g a (demanded P g a (.ctx m) goal) =
        naiveFuel P g' a' (demanded P g' a' (.ctx m) goal) := by
      unfold naiveFuel
      rw [← h2]
      exact hperm.foldl_eq' (fun _ _ _ _ _ => by omega) 0
    have hM : naive P g a (demanded P g a (.ctx m) goal) = naive P g' a' (demanded P g' a' (.ctx m) goal) := by
      unfold naive
      rw [hfuel]
      exact naiveWith_xv hA (ctxs.map Scope.ctx) hcov P g g' a a' rfl rfl h2.symm hmem hDcl _
    rw [hM]
    apply PermProof.normTuples_congr
    intro ts
    exact evalClause_xv hA (ctxs.map Scope.ctx) hcov ⟨(view g a), adom P (view g a), _, _⟩ ⟨(view g' a'), adom P (view g' a'), _, _⟩ rfl rfl h2.symm rfl rfl
      (.ctx m) hroot goal (hCl _ _ ClauseAt.root).2 ts
  · have hc' : ¬ isContextB (view g' a') (.ctx m) = true := hctx ▸ hc
    have hf : isContextB (view g a) (.ctx m) = false := by simpa using hc
    have hf' : isContextB (view g' a') (.ctx m) = false := by simpa using hc'
    simp only [hf, hf', Bool.false_eq_true, ite_false]

end Metastrudel.Datalog
