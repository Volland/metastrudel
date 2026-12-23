import Metastrudel.Datalog.Semantics
import Metastrudel.Frontend.Sparql.OkAfter

/-!
# What a safe clause body says, without its order

`evalLits` runs a body from left to right and threads a substitution. `Lit.Sat` says what a
literal means under a substitution that is already there, and `mem_evalLits` that the two
agree on a body that passes `Lit.okAfterL`: the results of the run are the substitutions of
exactly the body's variables that satisfy every literal. So the order of a safe body's
literals does not matter for its answers, only for its safety.
-/
namespace Metastrudel.Datalog
namespace SatProof

open Metastrudel.Eval (Subst)
open AdomProof

def Le (σ τ : Subst) : Prop := ∀ i t, σ i = some t → τ i = some t

/-- `σ` binds exactly the variables of `B`. -/
def Dm (σ : Subst) (B : List Nat) : Prop := ∀ i, (σ i).isSome = true ↔ i ∈ B

/-- `ρ` on the variables of `B` only. -/
def restr (ρ : Subst) (B : List Nat) : Subst := fun i => if i ∈ B then ρ i else none

theorem Le.refl (σ : Subst) : Le σ σ := fun _ _ h => h
theorem Le.trans {a b c : Subst} (h : Le a b) (h' : Le b c) : Le a c := fun i t hi => h' i t (h i t hi)

theorem restr_congr (ρ : Subst) {B B' : List Nat} (h : ∀ i, i ∈ B ↔ i ∈ B') : restr ρ B = restr ρ B' := by
  funext i; simp only [restr, h i]

theorem restr_eq {σ ρ : Subst} {B : List Nat} (hd : Dm σ B) (hl : Le σ ρ) : restr ρ B = σ := by
  funext i
  unfold restr
  split
  · rename_i h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hd i).2 h)
    rw [ht, hl i t ht]
  · rename_i h
    cases hs : σ i with
    | none => rfl
    | some t => exact (h ((hd i).1 (by simp [hs]))).elim

/-! ## The meaning of a literal -/

def optSat (s : Scope) (τ : Subst) (o : Option DTerm) (t : Term) : Prop := ∀ x, o = some x → x.get s τ = some t

def MatchSat (V : List Element) (s : Scope) (τ : Subst) (m : DMatch) (e : Element) : Prop :=
  optSat s τ m.id (.ref e.id) ∧ optSat s τ m.home (.ref e.home) ∧
  (match e.link with
    | none => m.subject = none ∧ m.object = none
    | some (sub, ob) => optSat s τ m.subject (.ref sub) ∧ optSat s τ m.object ob) ∧
  (if m.withSubtypes then ∀ x, m.ty = some x → ∃ t ∈ PS.supers V e.type, x.get s τ = some (.ref t)
    else optSat s τ m.ty (.ref e.type))

/-- `of S X T`: `ofBV` in the scope S names. -/
def OfSat (V : List Element) (s : Scope) (τ : Subst) : List DTerm → Prop
  | [sc, x, t] => ∃ s' xt ty,
      (match sc with
        | .here => s' = s
        | sc => ∃ m, sc.get s τ = some (.ref m) ∧ s' = .ctx m) ∧
      x.get s τ = some xt ∧ t.get s τ = some (.ref ty) ∧ ofBV V s' xt ty = true
  | _ => False

mutual
def Lit.Sat (E : Env) (b : Bool) (s : Scope) (τ : Subst) : Lit → Prop
  | .match_ m => ∃ e ∈ factsV E.V s m, MatchSat E.V s τ m e
  | .call p args =>
    if p = Eval.Builtin.of then OfSat E.V s τ args
    else ∃ ts, (s, p, ts) ∈ (if b then E.neg else E.pos) ∧ args.mapM (·.get s τ) = some ts
  | .cmp op x y => ∃ t u, x.get s τ = some t ∧ y.get s τ = some u ∧ Eval.cmp op t u = true
  | .neg body => ¬ Lit.SatL E true s τ body
  | .or l r => Lit.SatL E b s τ l ∨ Lit.SatL E b s τ r
  | .scoped m body => ∃ s', scopeOf s τ m = some s' ∧ isContextB E.V s' = true ∧ Lit.SatL E b s' τ body
def Lit.SatL (E : Env) (b : Bool) (s : Scope) (τ : Subst) : List Lit → Prop
  | [] => True
  | l :: ls => Lit.Sat E b s τ l ∧ Lit.SatL E b s τ ls
end

theorem satL_iff {E : Env} {b : Bool} {s : Scope} {τ : Subst} : ∀ {ls : List Lit},
    Lit.SatL E b s τ ls ↔ ∀ l ∈ ls, Lit.Sat E b s τ l
  | [] => by simp [Lit.SatL]
  | l :: ls => by simp [Lit.SatL, satL_iff (ls := ls)]

theorem satL_append {E : Env} {b : Bool} {s : Scope} {τ : Subst} (l r : List Lit) :
    Lit.SatL E b s τ (l ++ r) ↔ Lit.SatL E b s τ l ∧ Lit.SatL E b s τ r := by
  simp only [satL_iff, List.mem_append, or_imp, forall_and]

/-! ## It reads only the literal's variables -/

theorem get_congr {s : Scope} {σ τ : Subst} {x : DTerm} (h : ∀ i ∈ x.vars, σ i = τ i) : x.get s σ = x.get s τ := by
  cases x <;> simp_all [DTerm.get, DTerm.vars]

theorem optSat_congr {s : Scope} {σ τ : Subst} {o : Option DTerm} {t : Term} (h : ∀ i ∈ optVars o, σ i = τ i) :
    optSat s σ o t ↔ optSat s τ o t := by
  cases o with
  | none => simp [optSat]
  | some x => simp only [optSat, Option.some.injEq, forall_eq']; rw [get_congr (by simpa [optVars] using h)]

theorem mapM_congr {s : Scope} {σ τ : Subst} : ∀ {args : List DTerm}, (∀ i ∈ args.flatMap DTerm.vars, σ i = τ i) →
    args.mapM (·.get s σ) = args.mapM (·.get s τ)
  | [], _ => rfl
  | x :: xs, h => by
    have h1 : x.get s σ = x.get s τ := get_congr fun i hi => h i (by simp [hi])
    have h2 := mapM_congr (s := s) (args := xs) fun i hi => h i (by
      simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hi)
    simp only [List.mapM_cons, h1, h2]

theorem scopeOf_congr {s : Scope} {σ τ : Subst} {m : DTerm} (h : ∀ i ∈ m.vars, σ i = τ i) : scopeOf s σ m = scopeOf s τ m := by
  cases m <;> simp_all [scopeOf, DTerm.vars]

theorem ofSat_congr {V : List Element} {s : Scope} {σ τ : Subst} {args : List DTerm}
    (h : ∀ i ∈ args.flatMap DTerm.vars, σ i = τ i) : OfSat V s σ args ↔ OfSat V s τ args := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact Iff.rfl
  | [sc, x, t] =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at h
    have h1 : sc.get s σ = sc.get s τ := get_congr fun i hi => h i (Or.inl hi)
    have h2 : x.get s σ = x.get s τ := get_congr fun i hi => h i (Or.inr (Or.inl hi))
    have h3 : t.get s σ = t.get s τ := get_congr fun i hi => h i (Or.inr (Or.inr hi))
    cases sc <;> simp only [OfSat, h1, h2, h3]

mutual
theorem sat_congr {E : Env} {σ τ : Subst} : ∀ (l : Lit) (b : Bool) (s : Scope), (∀ i ∈ l.vars, σ i = τ i) →
    (Lit.Sat E b s σ l ↔ Lit.Sat E b s τ l)
  | .match_ m, b, s, h => by
    simp only [Lit.vars, DMatch.vars, List.mem_append] at h
    have h1 := fun t => optSat_congr (s := s) (t := t) (o := m.id) fun i hi => h i (by simp [hi])
    have h2 := fun t => optSat_congr (s := s) (t := t) (o := m.home) fun i hi => h i (by simp [hi])
    have h3 := fun t => optSat_congr (s := s) (t := t) (o := m.ty) fun i hi => h i (by simp [hi])
    have h4 := fun t => optSat_congr (s := s) (t := t) (o := m.subject) fun i hi => h i (by simp [hi])
    have h5 := fun t => optSat_congr (s := s) (t := t) (o := m.object) fun i hi => h i (by simp [hi])
    have h6 : ∀ x, m.ty = some x → x.get s σ = x.get s τ := fun x hx =>
      get_congr fun i hi => h i (by simp [hx, optVars, hi])
    simp only [Lit.Sat, MatchSat, h1, h2, h3, h4, h5]
    refine exists_congr fun e => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    split
    · exact forall_congr' fun x => forall_congr' fun hx => by rw [h6 x hx]
    · exact Iff.rfl
  | .call p args, b, s, h => by
    simp only [Lit.vars] at h
    simp only [Lit.Sat, ofSat_congr h, mapM_congr (s := s) h]
  | .cmp op x y, b, s, h => by
    simp only [Lit.vars, List.mem_append] at h
    have h1 : x.get s σ = x.get s τ := get_congr fun i hi => h i (Or.inl hi)
    have h2 : y.get s σ = y.get s τ := get_congr fun i hi => h i (Or.inr hi)
    simp only [Lit.Sat, h1, h2]
  | .neg body, b, s, h => by
    simp only [Lit.Sat]
    exact not_congr (satL_congr body true s (by simpa [Lit.vars] using h))
  | .or l r, b, s, h => by
    simp only [Lit.vars, List.mem_append] at h
    simp only [Lit.Sat]
    exact or_congr (satL_congr l b s fun i hi => h i (Or.inl hi)) (satL_congr r b s fun i hi => h i (Or.inr hi))
  | .scoped m body, b, s, h => by
    simp only [Lit.vars, List.mem_append] at h
    simp only [Lit.Sat, scopeOf_congr (s := s) (m := m) fun i hi => h i (Or.inl hi)]
    exact exists_congr fun s' => and_congr Iff.rfl (and_congr Iff.rfl (satL_congr body b s' fun i hi => h i (Or.inr hi)))
theorem satL_congr {E : Env} {σ τ : Subst} : ∀ (ls : List Lit) (b : Bool) (s : Scope), (∀ i ∈ Lit.varsL ls, σ i = τ i) →
    (Lit.SatL E b s σ ls ↔ Lit.SatL E b s τ ls)
  | [], _, _, _ => Iff.rfl
  | l :: ls, b, s, h => by
    simp only [Lit.varsL, List.mem_append] at h
    simp only [Lit.SatL]
    exact and_congr (sat_congr l b s fun i hi => h i (Or.inl hi)) (satL_congr ls b s fun i hi => h i (Or.inr hi))
end

/-! ## Binding -/

theorem get_le {s : Scope} {σ τ : Subst} {x : DTerm} {t : Term} (h : Le σ τ) (hg : x.get s σ = some t) :
    x.get s τ = some t := by
  cases x with
  | var i => exact h i t hg
  | _ => exact hg

/-- What binding with a substitution gives: an extension by `vs`. -/
structure Ext (σ σ' : Subst) (vs : List Nat) : Prop where
  le : Le σ σ'
  dm : ∀ i, (σ' i).isSome = true ↔ (σ i).isSome = true ∨ i ∈ vs

theorem Ext.nil (σ : Subst) : Ext σ σ [] := ⟨Le.refl σ, by simp⟩

theorem Ext.trans {a b c : Subst} {u v : List Nat} (h : Ext a b u) (h' : Ext b c v) : Ext a c (u ++ v) :=
  ⟨h.le.trans h'.le, fun i => by rw [h'.dm, h.dm, List.mem_append, or_assoc]⟩

theorem Ext.dmOf {σ σ' : Subst} {vs B : List Nat} (h : Ext σ σ' vs) (hd : Dm σ B) : Dm σ' (B ++ vs) := fun i => by
  rw [h.dm, hd i, List.mem_append]

theorem bindTo_sound {s : Scope} {σ σ' : Subst} {x : DTerm} {t : Term} (h : x.bindTo s σ t = some σ') :
    Ext σ σ' x.vars ∧ x.get s σ' = some t := by
  cases x with
  | var i =>
    simp only [DTerm.bindTo] at h
    cases hi : σ i with
    | none =>
      simp only [hi, Option.some.injEq] at h
      subst h
      refine ⟨⟨fun j u hj => ?_, fun j => ?_⟩, by simp [DTerm.get, Eval.Subst.set]⟩
      · have : j ≠ i := by rintro rfl; simp [hi] at hj
        simpa [Eval.Subst.set, this] using hj
      · by_cases hji : j = i <;> simp [Eval.Subst.set, DTerm.vars, hji]
    | some u =>
      simp only [hi] at h
      split at h
      · rename_i hu
        cases h
        refine ⟨⟨Le.refl σ, fun j => ?_⟩, by simp [DTerm.get, hi, hu]⟩
        simp only [DTerm.vars, List.mem_singleton]
        exact ⟨Or.inl, fun hj => hj.elim id (by rintro rfl; simp [hi])⟩
      · cases h
  | ref _ | val _ | here =>
    simp only [DTerm.bindTo] at h
    split at h
    · rename_i hg; cases h; exact ⟨Ext.nil σ, hg⟩
    · cases h

theorem restr_set {ρ : Subst} {B : List Nat} {i : Nat} {t : Term} (h : ρ i = some t) :
    (restr ρ B).set i t = restr ρ (B ++ [i]) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Eval.Subst.set, restr, h]
  · simp [Eval.Subst.set, restr, hj]

theorem bindTo_complete {s : Scope} {ρ : Subst} {B : List Nat} {x : DTerm} {t : Term} (h : x.get s ρ = some t) :
    x.bindTo s (restr ρ B) t = some (restr ρ (B ++ x.vars)) := by
  cases x with
  | var i =>
    have h' : ρ i = some t := h
    by_cases hi : i ∈ B
    · have : restr ρ B i = some t := by simp [restr, hi, h']
      simp only [DTerm.bindTo, this, ite_true, DTerm.vars, Option.some.injEq]
      exact restr_congr ρ fun j => by
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨Or.inl, fun hj => hj.elim id (by rintro rfl; exact hi)⟩
    · have : restr ρ B i = none := by simp [restr, hi]
      simp only [DTerm.bindTo, this, DTerm.vars, restr_set h']
  | ref _ | val _ | here =>
    simp only [DTerm.get] at h
    simp [DTerm.bindTo, DTerm.get, h, DTerm.vars]

theorem optBind_sound {s : Scope} {σ σ' : Subst} {o : Option DTerm} {t : Term} (h : optBind s σ o t = some σ') :
    Ext σ σ' (optVars o) ∧ optSat s σ' o t := by
  cases o with
  | none => cases h; exact ⟨Ext.nil σ, by simp [optSat]⟩
  | some x => obtain ⟨h1, h2⟩ := bindTo_sound h; exact ⟨h1, by simpa [optSat] using h2⟩

theorem optBind_complete {s : Scope} {ρ : Subst} {B : List Nat} {o : Option DTerm} {t : Term} (h : optSat s ρ o t) :
    optBind s (restr ρ B) o t = some (restr ρ (B ++ optVars o)) := by
  cases o with
  | none => simp [optBind, optVars]
  | some x => exact bindTo_complete (h x rfl)

theorem optSat_le {s : Scope} {σ τ : Subst} {o : Option DTerm} {t : Term} (h : Le σ τ) (hs : optSat s σ o t) : optSat s τ o t :=
  fun x hx => get_le h (hs x hx)

theorem bindArgs_sound {s : Scope} : ∀ {xs : List DTerm} {ts : List Term} {σ σ' : Subst}, bindArgs s xs ts σ = some σ' →
    Ext σ σ' (xs.flatMap DTerm.vars) ∧ xs.mapM (·.get s σ') = some ts
  | [], [], σ, σ', h => by cases h; exact ⟨Ext.nil σ, rfl⟩
  | x :: xs, t :: ts, σ, σ', h => by
    simp only [bindArgs, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    obtain ⟨e1, g1⟩ := bindTo_sound h1
    obtain ⟨e2, g2⟩ := bindArgs_sound h2
    refine ⟨by simpa using e1.trans e2, ?_⟩
    simp [List.mapM_cons, get_le e2.le g1, g2]
  | [], _ :: _, _, _, h => by simp [bindArgs] at h
  | _ :: _, [], _, _, h => by simp [bindArgs] at h

theorem bindArgs_complete {s : Scope} {ρ : Subst} : ∀ {xs : List DTerm} {ts : List Term} {B : List Nat},
    xs.mapM (·.get s ρ) = some ts → bindArgs s xs ts (restr ρ B) = some (restr ρ (B ++ xs.flatMap DTerm.vars))
  | [], ts, B, h => by
    simp only [List.mapM_nil] at h; cases h; simp [bindArgs]
  | x :: xs, ts, B, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨t, h1, ts', h2, rfl⟩ := h
    simp only [bindArgs, bindTo_complete h1, Option.bind_some, bindArgs_complete h2, List.flatMap_cons, List.append_assoc]

theorem Ext.of_iff {σ σ' : Subst} {u v : List Nat} (h : Ext σ σ' u) (hv : ∀ i, i ∈ u ↔ i ∈ v) : Ext σ σ' v :=
  ⟨h.le, fun i => by rw [h.dm, hv i]⟩

/-! ## A Match against one Element -/

/-- The part of `matchEl` before the type. -/
def baseOf (s : Scope) (σ : Subst) (m : DMatch) (e : Element) : Option Subst :=
  (optBind s σ m.id (.ref e.id)).bind fun σ => (optBind s σ m.home (.ref e.home)).bind fun σ =>
    match e.link with
    | none => if m.subject.isNone && m.object.isNone then some σ else none
    | some (sub, ob) => (optBind s σ m.subject (.ref sub)).bind fun σ => optBind s σ m.object ob

theorem matchEl_eq (V : List Element) (s : Scope) (σ : Subst) (m : DMatch) (e : Element) :
    matchEl V s σ m e = match baseOf s σ m e with
      | none => []
      | some σ =>
        if m.withSubtypes then
          match m.ty with
          | none => [σ]
          | some x => (PS.supers V e.type).filterMap fun t => x.bindTo s σ (.ref t)
        else (optBind s σ m.ty (.ref e.type)).toList := rfl

def BaseSat (s : Scope) (τ : Subst) (m : DMatch) (e : Element) : Prop :=
  optSat s τ m.id (.ref e.id) ∧ optSat s τ m.home (.ref e.home) ∧
  (match e.link with
    | none => m.subject = none ∧ m.object = none
    | some (sub, ob) => optSat s τ m.subject (.ref sub) ∧ optSat s τ m.object ob)

def baseVars (m : DMatch) : List Nat := optVars m.id ++ (optVars m.home ++ (optVars m.subject ++ optVars m.object))

theorem baseSat_le {s : Scope} {σ τ : Subst} {m : DMatch} {e : Element} (hl : Le σ τ) (h : BaseSat s σ m e) : BaseSat s τ m e := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨optSat_le hl h1, optSat_le hl h2, ?_⟩
  cases hk : e.link with
  | none => simpa [hk] using h3
  | some p => simp only [hk] at h3 ⊢; exact ⟨optSat_le hl h3.1, optSat_le hl h3.2⟩

theorem base_sound {s : Scope} {σ σ' : Subst} {m : DMatch} {e : Element} (h : baseOf s σ m e = some σ') :
    Ext σ σ' (baseVars m) ∧ BaseSat s σ' m e := by
  simp only [baseOf, Option.bind_eq_some_iff] at h
  obtain ⟨σ1, h1, σ2, h2, h3⟩ := h
  obtain ⟨e1, s1⟩ := optBind_sound h1
  obtain ⟨e2, s2⟩ := optBind_sound h2
  cases hk : e.link with
  | none =>
    simp only [hk] at h3
    split at h3
    · rename_i hn
      cases h3
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
      refine ⟨?_, optSat_le e2.le s1, s2, by simpa [hk] using hn⟩
      simpa [baseVars, hn.1, hn.2, optVars] using e1.trans e2
    · cases h3
  | some p =>
    obtain ⟨sub, ob⟩ := p
    simp only [hk, Option.bind_eq_some_iff] at h3
    obtain ⟨σ3, h3, h4⟩ := h3
    obtain ⟨e3, s3⟩ := optBind_sound h3
    obtain ⟨e4, s4⟩ := optBind_sound h4
    refine ⟨e1.trans (e2.trans (e3.trans e4)), optSat_le (e2.le.trans (e3.le.trans e4.le)) s1,
      optSat_le (e3.le.trans e4.le) s2, ?_⟩
    simp only [hk]
    exact ⟨optSat_le e4.le s3, s4⟩

theorem base_complete {s : Scope} {ρ : Subst} {B : List Nat} {m : DMatch} {e : Element} (h : BaseSat s ρ m e) :
    baseOf s (restr ρ B) m e = some (restr ρ (B ++ baseVars m)) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [baseOf, optBind_complete h1, optBind_complete h2, Option.bind_some]
  cases hk : e.link with
  | none =>
    simp only [hk] at h3
    simp [h3.1, h3.2, baseVars, optVars, List.append_assoc]
  | some p =>
    simp only [hk] at h3
    simp only [optBind_complete h3.1, optBind_complete h3.2, Option.bind_some, baseVars, List.append_assoc]

theorem matchVars_iff (m : DMatch) (i : Nat) : i ∈ baseVars m ++ optVars m.ty ↔ i ∈ m.vars := by
  simp only [baseVars, DMatch.vars, List.mem_append]
  constructor <;> (intro h; rcases h with h | h <;> simp_all [or_assoc]) <;> (rcases h with h | h | h | h <;> simp_all)

theorem matchSat_iff {V : List Element} {s : Scope} {τ : Subst} {m : DMatch} {e : Element} :
    MatchSat V s τ m e ↔ BaseSat s τ m e ∧
      (if m.withSubtypes then ∀ x, m.ty = some x → ∃ t ∈ PS.supers V e.type, x.get s τ = some (.ref t)
        else optSat s τ m.ty (.ref e.type)) := by
  simp only [MatchSat, BaseSat, and_assoc]

theorem matchEl_sound {V : List Element} {s : Scope} {σ σ' : Subst} {m : DMatch} {e : Element}
    (h : σ' ∈ matchEl V s σ m e) : Ext σ σ' m.vars ∧ MatchSat V s σ' m e := by
  rw [matchEl_eq] at h
  rw [matchSat_iff]
  cases hb : baseOf s σ m e with
  | none => simp [hb] at h
  | some σ1 =>
    obtain ⟨e1, s1⟩ := base_sound hb
    simp only [hb] at h
    split at h
    · rename_i hw
      simp only [hw, ite_true]
      cases ht : m.ty with
      | none =>
        simp only [ht, List.mem_singleton] at h
        subst h
        exact ⟨e1.of_iff fun i => by rw [← matchVars_iff]; simp [ht, optVars], s1, by simp⟩
      | some x =>
        simp only [ht, List.mem_filterMap] at h
        obtain ⟨t, hts, hbt⟩ := h
        obtain ⟨e2, g⟩ := bindTo_sound hbt
        refine ⟨(e1.trans e2).of_iff fun i => by rw [← matchVars_iff]; simp [ht, optVars], baseSat_le e2.le s1, ?_⟩
        intro y hy; cases hy; exact ⟨t, hts, g⟩
    · rename_i hw
      simp only [Option.mem_toList] at h
      obtain ⟨e2, g⟩ := optBind_sound h
      refine ⟨(e1.trans e2).of_iff fun i => matchVars_iff m i, baseSat_le e2.le s1, ?_⟩
      simp only [hw]; exact g

theorem matchEl_complete {V : List Element} {s : Scope} {ρ : Subst} {B : List Nat} {m : DMatch} {e : Element}
    (h : MatchSat V s ρ m e) : restr ρ (B ++ m.vars) ∈ matchEl V s (restr ρ B) m e := by
  rw [matchSat_iff] at h
  obtain ⟨hb, ht⟩ := h
  have hr : restr ρ (B ++ m.vars) = restr ρ ((B ++ baseVars m) ++ optVars m.ty) :=
    restr_congr ρ fun i => by
      have := matchVars_iff m i
      simp only [List.append_assoc, List.mem_append] at this ⊢
      exact or_congr Iff.rfl this.symm
  rw [matchEl_eq, base_complete hb, hr]
  simp only
  split
  · rename_i hw
    simp only [hw, ite_true] at ht
    cases hty : m.ty with
    | none => simp [optVars]
    | some x =>
      obtain ⟨t, hts, hg⟩ := ht x hty
      simp only [List.mem_filterMap, optVars]
      exact ⟨t, hts, bindTo_complete hg⟩
  · rename_i hw
    simp only [hw] at ht
    simp only [optBind_complete (B := B ++ baseVars m) ht, Option.mem_toList]

/-! ## The typing Call -/

theorem termCands_sound {E : Env} {s : Scope} {σ σ' : Subst} {x : DTerm} {t : Term} (h : (t, σ') ∈ termCands E s σ x) :
    Ext σ σ' x.vars ∧ x.get s σ' = some t := by
  cases hg : x.get s σ with
  | some u =>
    simp only [termCands, hg, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨Le.refl _, fun i => ⟨Or.inl, fun hi => hi.elim id fun hi => ?_⟩⟩, hg⟩
    cases x <;> simp_all [DTerm.vars, DTerm.get]
  | none =>
    cases x with
    | var i =>
      simp only [termCands, hg, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨u, _, rfl, rfl⟩ := h
      exact bindTo_sound (x := .var i) (by simp only [DTerm.get] at hg; simp [DTerm.bindTo, hg])
    | _ => simp [termCands, hg] at h

theorem termCands_complete {E : Env} {s : Scope} {ρ : Subst} {B : List Nat} {x : DTerm} {t : Term}
    (hd : TermsIn E.dom ρ) (h : x.get s ρ = some t) :
    (t, restr ρ (B ++ x.vars)) ∈ termCands E s (restr ρ B) x := by
  have hb := bindTo_complete (B := B) h
  cases hg : x.get s (restr ρ B) with
  | some u =>
    obtain ⟨e, g⟩ := bindTo_sound hb
    have hu : u = t := by have := get_le e.le hg; rw [g] at this; exact (Option.some.inj this).symm
    subst hu
    have : restr ρ (B ++ x.vars) = restr ρ B := by
      cases x with
      | var i =>
        simp only [DTerm.get] at hg
        simp only [DTerm.bindTo, hg, ite_true, Option.some.injEq] at hb
        exact hb.symm
      | _ => simp [DTerm.vars]
    simp only [termCands, hg, this, List.mem_singleton]
  | none =>
    cases x with
    | var i =>
      have hi : ρ i = some t := h
      simp only [termCands, hg, List.mem_map, Prod.mk.injEq]
      exact ⟨t, hd i t hi, rfl, restr_set hi⟩
    | ref _ | val _ => simp [DTerm.get] at hg
    | here => simp only [DTerm.get] at hg h; rw [hg] at h; cases h

theorem evalOf_sound {E : Env} {s : Scope} {σ σ' : Subst} {args : List DTerm} (h : σ' ∈ evalOf E s σ args) :
    Ext σ σ' (args.flatMap DTerm.vars) ∧ OfSat E.V s σ' args := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [evalOf] at h
  | [sc, x, t] =>
    simp only [evalOf, List.mem_flatMap, List.mem_filterMap, Prod.exists] at h
    obtain ⟨s', σ1, h1, xt, σ2, h2, tt, σ3, h3, h4⟩ := h
    obtain ⟨e2, g2⟩ := termCands_sound h2
    obtain ⟨e3, g3⟩ := termCands_sound h3
    cases tt with
    | val _ => simp at h4
    | ref ty =>
      simp only at h4
      split at h4
      · rename_i hof
        cases h4
        have hsc : Ext σ σ1 sc.vars ∧ (match sc with
            | .here => s' = s
            | sc => ∃ m, sc.get s σ1 = some (.ref m) ∧ s' = .ctx m) := by
          cases sc with
          | here =>
            simp only [List.mem_singleton, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨Ext.nil _, rfl⟩
          | var _ | ref _ | val _ =>
            simp only [List.mem_filterMap, Prod.exists] at h1
            obtain ⟨u, τ, hu, hm⟩ := h1
            obtain ⟨e1, g1⟩ := termCands_sound hu
            cases u with
            | val _ => simp at hm
            | ref m => simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; exact ⟨e1, m, g1, rfl⟩
        refine ⟨by simpa using hsc.1.trans (e2.trans e3), s', xt, ty, ?_, get_le e3.le g2, g3, hof⟩
        have hle := e2.le.trans e3.le
        have h5 := hsc.2
        cases sc with
        | here => exact h5
        | var _ | ref _ | val _ => obtain ⟨m, hm, hs⟩ := h5; exact ⟨m, get_le hle hm, hs⟩
      · cases h4

theorem evalOf_complete {E : Env} {s : Scope} {ρ : Subst} {B : List Nat} {args : List DTerm} (hd : TermsIn E.dom ρ)
    (h : OfSat E.V s ρ args) : restr ρ (B ++ args.flatMap DTerm.vars) ∈ evalOf E s (restr ρ B) args := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [OfSat] at h
  | [sc, x, t] =>
    simp only [OfSat] at h
    obtain ⟨s', xt, ty, hsc, hx, ht, hof⟩ := h
    simp only [evalOf, List.mem_flatMap, List.mem_filterMap, Prod.exists]
    refine ⟨s', restr ρ (B ++ sc.vars), ?_, xt, restr ρ ((B ++ sc.vars) ++ x.vars), termCands_complete hd hx,
      .ref ty, _, termCands_complete hd ht, ?_⟩
    · cases sc with
      | here => simp only at hsc; subst hsc; simp [DTerm.vars]
      | var _ | ref _ | val _ =>
        obtain ⟨m, hm, rfl⟩ := hsc
        simp only [List.mem_filterMap, Prod.exists]
        exact ⟨.ref m, _, termCands_complete hd hm, rfl⟩
    · simp [hof, List.append_assoc]

/-! ## The binding check -/

mutual
theorem okAfter_vars : ∀ (l : Lit) (B B' : List Nat), Lit.okAfter B l = some B' →
    (∀ i ∈ B, i ∈ B') ∧ ∀ i ∈ l.vars, i ∈ B'
  | .match_ m, B, B', h => by
    simp only [Lit.okAfter, Option.some.injEq] at h; subst h
    exact ⟨fun i hi => List.mem_append_left _ hi, fun i hi => List.mem_append_right _ hi⟩
  | .call p as, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · cases h
    · cases h; exact ⟨fun i hi => List.mem_append_left _ hi, fun i hi => List.mem_append_right _ hi⟩
  | .cmp _ x y, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hv; cases h
      exact ⟨fun _ hi => hi, fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 hv i hi)⟩
    · cases h
  | .neg body, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hv; cases h
      rw [Bool.and_eq_true] at hv
      exact ⟨fun _ hi => hi, fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 hv.2 i hi)⟩
    · cases h
  | .or _ _, B, B', h => by simp [Lit.okAfter] at h
  | .scoped m body, B, B', h => by
    simp only [Lit.okAfter] at h
    split at h
    · rename_i hv
      obtain ⟨h1, h2⟩ := okAfterL_vars body B B' h
      refine ⟨h1, fun i hi => ?_⟩
      simp only [Lit.vars, List.mem_append] at hi
      exact hi.elim (fun hi => h1 i (List.contains_iff_mem.1 (List.all_eq_true.1 hv i hi))) (h2 i)
    · cases h
theorem okAfterL_vars : ∀ (ls : List Lit) (B B' : List Nat), Lit.okAfterL B ls = some B' →
    (∀ i ∈ B, i ∈ B') ∧ ∀ i ∈ Lit.varsL ls, i ∈ B'
  | [], B, B', h => by
    simp only [Lit.okAfterL, Option.some.injEq] at h; subst h
    exact ⟨fun _ hi => hi, by simp [Lit.varsL]⟩
  | l :: ls, B, B', h => by
    simp only [Lit.okAfterL] at h
    cases hl : Lit.okAfter B l with
    | none => simp [hl] at h
    | some B1 =>
      simp only [hl] at h
      obtain ⟨a1, a2⟩ := okAfter_vars l B B1 hl
      obtain ⟨b1, b2⟩ := okAfterL_vars ls B1 B' h
      refine ⟨fun i hi => b1 i (a1 i hi), fun i hi => ?_⟩
      simp only [Lit.varsL, List.mem_append] at hi
      exact hi.elim (fun hi => b1 i (a2 i hi)) (b2 i)
end

theorem of_bound {p : Id} {as : List DTerm} {B : List Nat} (h : ∀ i ∈ as.flatMap DTerm.vars, i ∈ B) :
    Lit.okAfter B (.call p as) = some (B ++ as.flatMap DTerm.vars) := by
  have : (as.flatMap DTerm.vars).all B.contains = true := by
    rw [List.all_eq_true]; intro i hi; exact List.contains_iff_mem.2 (h i hi)
  simp only [Lit.okAfter, this]; simp

theorem okAfterL_pos : ∀ (ls : List Lit) (B : List Nat), ls.all Lit.isPos = true → (∀ i ∈ Lit.varsL ls, i ∈ B) →
    ∃ B', Lit.okAfterL B ls = some B'
  | [], B, _, _ => ⟨B, rfl⟩
  | l :: ls, B, h, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Lit.varsL, List.mem_append] at hv
    cases l with
    | match_ m => simpa [Lit.okAfterL, Lit.okAfter] using okAfterL_pos ls _ h.2 fun i hi => List.mem_append_left _ (hv i (Or.inr hi))
    | call p as =>
      simp only [Lit.okAfterL, of_bound (p := p) fun i hi => hv i (Or.inl hi)]
      exact okAfterL_pos ls _ h.2 fun i hi => List.mem_append_left _ (hv i (Or.inr hi))
    | _ => simp [Lit.isPos] at h

/-- Positive literals over bound variables bind nothing new. -/
theorem okAfterL_sub : ∀ (ls : List Lit) (B B' : List Nat), ls.all Lit.isPos = true → Lit.okAfterL B ls = some B' →
    (∀ i ∈ Lit.varsL ls, i ∈ B) → ∀ i ∈ B', i ∈ B
  | [], B, B', _, h, _, i, hi => by simp only [Lit.okAfterL, Option.some.injEq] at h; subst h; exact hi
  | l :: ls, B, B', hp, h, hv, i, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [Lit.varsL, List.mem_append] at hv
    have go : ∀ vs, (∀ j ∈ vs, j ∈ B) → Lit.okAfterL (B ++ vs) ls = some B' → i ∈ B := by
      intro vs hvs h'
      have := okAfterL_sub ls (B ++ vs) B' hp.2 h' (fun j hj => List.mem_append_left _ (hv j (Or.inr hj))) i hi
      exact (List.mem_append.1 this).elim id (hvs i)
    cases l with
    | match_ m => exact go m.vars (fun j hj => hv j (Or.inl hj)) (by simpa [Lit.okAfterL, Lit.okAfter] using h)
    | call p as =>
      refine go (as.flatMap DTerm.vars) (fun j hj => hv j (Or.inl hj)) ?_
      simpa only [Lit.okAfterL, of_bound (p := p) fun j hj => hv j (Or.inl hj)] using h
    | _ => simp [Lit.isPos] at hp

/-! ## The run and the meaning agree -/

theorem get_isSome {s : Scope} {σ τ : Subst} {x : DTerm} {t : Term} (hle : Le σ τ) (hv : ∀ i ∈ x.vars, (σ i).isSome = true)
    (hg : x.get s τ = some t) : x.get s σ = some t := by
  cases x with
  | var i =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hv i (by simp [DTerm.vars]))
    have : τ i = some t := hg
    rw [hle i u hu] at this
    exact hu.trans this
  | _ => exact hg

theorem restr_le (ρ : Subst) (B : List Nat) : Le (restr ρ B) ρ := fun i t h => by
  simp only [restr] at h; split at h <;> simp_all

theorem restr_dm {ρ : Subst} {B : List Nat} (h : ∀ i ∈ B, (ρ i).isSome = true) : Dm (restr ρ B) B := fun i => by
  simp only [restr]
  split
  · rename_i hi; exact ⟨fun _ => hi, fun _ => h i hi⟩
  · rename_i hi; simp [hi]

theorem restr_termsIn {D : List Term} {ρ : Subst} {B : List Nat} (h : TermsIn D ρ) : TermsIn D (restr ρ B) :=
  fun i t hi => h i t (restr_le ρ B i t hi)

theorem scopeOf_le {s s' : Scope} {σ τ : Subst} {m : DTerm} (hl : Le σ τ) (h : scopeOf s σ m = some s') :
    scopeOf s τ m = some s' := by
  cases m with
  | var i =>
    simp only [scopeOf] at h ⊢
    split at h
    · rename_i x hx; rw [hl i _ hx]; exact h
    · cases h
  | _ => exact h

theorem scopeOf_restr {s : Scope} {ρ : Subst} {B : List Nat} {m : DTerm} (hv : ∀ i ∈ m.vars, i ∈ B) :
    scopeOf s (restr ρ B) m = scopeOf s ρ m :=
  scopeOf_congr fun i hi => by simp [restr, hv i hi]

mutual
theorem evalLit_sat {E : Env} (hE : EOK E.dom E) : ∀ (l : Lit) (b : Bool) (s : Scope) (B B' : List Nat),
    ScopeOK E.dom s → (∀ u ∈ Lit.consts l, u ∈ E.dom) → Lit.okAfter B l = some B' →
    (∀ σ σ', Dm σ B → TermsIn E.dom σ → σ' ∈ evalLit E b s σ l → Le σ σ' ∧ Dm σ' B' ∧ Lit.Sat E b s σ' l) ∧
    (∀ ρ, (∀ i ∈ B', (ρ i).isSome = true) → TermsIn E.dom ρ → Lit.Sat E b s ρ l →
      restr ρ B' ∈ evalLit E b s (restr ρ B) l)
  | .match_ m, b, s, B, B', _, _, hB => by
    simp only [Lit.okAfter, Option.some.injEq] at hB; subst hB
    simp only [evalLit, List.mem_flatMap, Lit.Sat]
    constructor
    · rintro σ σ' hd _ ⟨e, he, h⟩
      obtain ⟨h1, h2⟩ := matchEl_sound h
      exact ⟨h1.le, h1.dmOf hd, e, he, h2⟩
    · rintro ρ _ _ ⟨e, he, h⟩
      exact ⟨e, he, matchEl_complete h⟩
  | .call p args, b, s, B, B', _, _, hB => by
    have hB : B ++ args.flatMap DTerm.vars = B' := by
      simp only [Lit.okAfter] at hB
      split at hB
      · cases hB
      · exact Option.some.inj hB
    subst hB
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true, Lit.Sat]
      constructor
      · intro σ σ' hd _ h
        obtain ⟨h1, h2⟩ := evalOf_sound h
        exact ⟨h1.le, h1.dmOf hd, h2⟩
      · intro ρ _ ht h; exact evalOf_complete ht h
    · simp only [evalLit, hof, ite_false, List.mem_filterMap, List.mem_filter, decide_eq_true_eq, Lit.Sat]
      constructor
      · rintro σ σ' hd _ ⟨⟨s1, p1, ts⟩, ⟨hf, rfl, rfl⟩, h⟩
        obtain ⟨h1, h2⟩ := bindArgs_sound h
        exact ⟨h1.le, h1.dmOf hd, ts, hf, h2⟩
      · rintro ρ _ _ ⟨ts, hf, h⟩
        exact ⟨(s, p, ts), ⟨hf, rfl, rfl⟩, bindArgs_complete h⟩
  | .cmp op x y, b, s, B, B', _, _, hB => by
    simp only [Lit.okAfter] at hB
    split at hB
    · rename_i hv
      cases hB
      have hv' : ∀ i ∈ x.vars ++ y.vars, i ∈ B := fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 hv i hi)
      simp only [evalLit, Lit.Sat]
      constructor
      · intro σ σ' hd _ h
        have hx : ∃ t, x.get s σ = some t ∨ x.get s σ = none ∧ x.vars = [] := by
          cases x with
          | var i =>
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hd i).2 (hv' i (by simp [DTerm.vars])))
            exact ⟨t, Or.inl ht⟩
          | ref r => exact ⟨.ref r, Or.inl rfl⟩
          | val v => exact ⟨.val v, Or.inl rfl⟩
          | here => cases s with
            | all => exact ⟨default, Or.inr ⟨rfl, rfl⟩⟩
            | ctx m => exact ⟨.ref m, Or.inl rfl⟩
        have hy : ∃ t, y.get s σ = some t ∨ y.get s σ = none ∧ y.vars = [] := by
          cases y with
          | var i =>
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hd i).2 (hv' i (by simp [DTerm.vars])))
            exact ⟨t, Or.inl ht⟩
          | ref r => exact ⟨.ref r, Or.inl rfl⟩
          | val v => exact ⟨.val v, Or.inl rfl⟩
          | here => cases s with
            | all => exact ⟨default, Or.inr ⟨rfl, rfl⟩⟩
            | ctx m => exact ⟨.ref m, Or.inl rfl⟩
        obtain ⟨t, hx⟩ := hx
        obtain ⟨u, hy⟩ := hy
        rcases hx with hx | ⟨hx, hx0⟩ <;> rcases hy with hy | ⟨hy, hy0⟩
        · simp only [cmpLit, hx, hy] at h
          split at h
          · rename_i hc; simp only [List.mem_singleton] at h; subst h
            exact ⟨Le.refl _, hd, t, u, hx, hy, hc⟩
          · simp at h
        · simp only [cmpLit, hx, hy] at h
          cases y <;> cases op <;> simp_all [DTerm.vars]
        · simp only [cmpLit, hx, hy] at h
          cases x <;> cases op <;> simp_all [DTerm.vars]
        · simp [cmpLit, hx, hy] at h
      · rintro ρ hb _ ⟨t, u, hx, hy, hc⟩
        have hdm := restr_dm hb
        have hx' := get_isSome (restr_le ρ B) (fun i hi => (hdm i).2 (hv' i (List.mem_append_left _ hi))) hx
        have hy' := get_isSome (restr_le ρ B) (fun i hi => (hdm i).2 (hv' i (List.mem_append_right _ hi))) hy
        simp [cmpLit, hx', hy', hc]
    · cases hB
  | .neg body, b, s, B, B', hs, hc, hB => by
    simp only [Lit.okAfter] at hB
    split at hB
    · rename_i hv
      cases hB
      rw [Bool.and_eq_true] at hv
      have hvb : ∀ i ∈ Lit.varsL body, i ∈ B := fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 hv.2 i hi)
      obtain ⟨B1, hB1⟩ := okAfterL_pos body B hv.1 hvb
      have ih := evalLits_sat hE body true s B B1 hs (by simpa [Lit.consts] using hc) hB1
      have hsub := (okAfterL_vars body B B1 hB1).1
      simp only [evalLit, Lit.Sat]
      constructor
      · intro σ σ' hd ht h
        split at h
        · rename_i he
          simp only [List.mem_singleton] at h; subst h
          refine ⟨Le.refl _, hd, fun hsat => ?_⟩
          -- an assignment of the body's variables is one of `σ`'s, so the run is not empty
          have hB1' : ∀ i, i ∈ B1 → i ∈ B := okAfterL_sub body B B1 hv.1 hB1 hvb
          have hm := ih.2 σ' (fun i hi => (hd i).2 (hB1' i hi)) ht hsat
          rw [restr_eq hd (Le.refl σ')] at hm
          rw [List.isEmpty_iff] at he
          rw [he] at hm; cases hm
        · simp at h
      · intro ρ hb ht hns
        have hdm := restr_dm hb
        split
        · simp
        · rename_i he
          exfalso
          obtain ⟨σ', hσ'⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using he)
          obtain ⟨hle, _, hsat⟩ := ih.1 _ σ' hdm (restr_termsIn ht) hσ'
          apply hns
          refine (satL_congr body true s fun i hi => ?_).1 hsat
          have hiB := hvb i hi
          obtain ⟨t, hti⟩ := Option.isSome_iff_exists.1 (hb i hiB)
          rw [hti]
          exact hle i t (by simp [restr, hiB, hti])
    · cases hB
  | .or _ _, b, s, B, B', _, _, hB => by simp [Lit.okAfter] at hB
  | .scoped m body, b, s, B, B', hs, hc, hB => by
    simp only [Lit.okAfter] at hB
    split at hB
    · rename_i hv
      have hvm : ∀ i ∈ m.vars, i ∈ B := fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 hv i hi)
      have hcm : ∀ u ∈ m.consts, u ∈ E.dom := fun u hu => hc u (by simp only [Lit.consts, List.mem_append]; exact Or.inl hu)
      have hcb : ∀ u ∈ Lit.constsL body, u ∈ E.dom := fun u hu => hc u (by simp only [Lit.consts, List.mem_append]; exact Or.inr hu)
      simp only [evalLit, Lit.Sat]
      constructor
      · intro σ σ' hd ht h
        split at h
        · rename_i s' hs'
          split at h
          · rename_i hctx
            obtain ⟨h1, h2, h3⟩ := (evalLits_sat hE body b s' B B' (scopeOf_ok ht hs hcm hs') hcb hB).1 σ σ' hd ht h
            exact ⟨h1, h2, s', scopeOf_le h1 hs', hctx, h3⟩
          · simp at h
        · simp at h
      · rintro ρ hb ht ⟨s', hs', hctx, h⟩
        rw [scopeOf_restr hvm, hs']
        simp only [hctx, ite_true]
        exact (evalLits_sat hE body b s' B B' (scopeOf_ok ht hs hcm hs') hcb hB).2 ρ hb ht h
    · cases hB
theorem evalLits_sat {E : Env} (hE : EOK E.dom E) : ∀ (ls : List Lit) (b : Bool) (s : Scope) (B B' : List Nat),
    ScopeOK E.dom s → (∀ u ∈ Lit.constsL ls, u ∈ E.dom) → Lit.okAfterL B ls = some B' →
    (∀ σ σ', Dm σ B → TermsIn E.dom σ → σ' ∈ evalLits E b s σ ls → Le σ σ' ∧ Dm σ' B' ∧ Lit.SatL E b s σ' ls) ∧
    (∀ ρ, (∀ i ∈ B', (ρ i).isSome = true) → TermsIn E.dom ρ → Lit.SatL E b s ρ ls →
      restr ρ B' ∈ evalLits E b s (restr ρ B) ls)
  | [], b, s, B, B', _, _, hB => by
    simp only [Lit.okAfterL, Option.some.injEq] at hB; subst hB
    simp only [evalLits, List.mem_singleton, Lit.SatL]
    exact ⟨fun σ σ' hd _ h => by subst h; exact ⟨Le.refl _, hd, trivial⟩, fun _ _ _ _ => trivial⟩
  | l :: ls, b, s, B, B', hs, hc, hB => by
    simp only [Lit.okAfterL] at hB
    cases hl : Lit.okAfter B l with
    | none => simp [hl] at hB
    | some B1 =>
      simp only [hl] at hB
      have hc1 : ∀ u ∈ Lit.consts l, u ∈ E.dom := fun u hu => hc u (by simp only [Lit.constsL, List.mem_append]; exact Or.inl hu)
      have hc2 : ∀ u ∈ Lit.constsL ls, u ∈ E.dom := fun u hu => hc u (by simp only [Lit.constsL, List.mem_append]; exact Or.inr hu)
      have i1 := evalLit_sat hE l b s B B1 hs hc1 hl
      have i2 := evalLits_sat hE ls b s B1 B' hs hc2 hB
      have hv1 := okAfter_vars l B B1 hl
      have hv2 := okAfterL_vars ls B1 B' hB
      simp only [evalLits, List.mem_flatMap, Lit.SatL]
      constructor
      · rintro σ σ' hd ht ⟨σ1, h1, h2⟩
        obtain ⟨a1, a2, a3⟩ := i1.1 σ σ1 hd ht h1
        obtain ⟨b1, b2, b3⟩ := i2.1 σ1 σ' a2 (evalLit_ok hE b hs ht l hc1 σ1 h1) h2
        refine ⟨a1.trans b1, b2, (sat_congr l b s fun i hi => ?_).1 a3, b3⟩
        obtain ⟨t, hti⟩ := Option.isSome_iff_exists.1 ((a2 i).2 (hv1.2 i hi))
        rw [hti, b1 i t hti]
      · rintro ρ hb ht ⟨h1, h2⟩
        exact ⟨_, i1.2 ρ (fun i hi => hb i (hv2.1 i hi)) ht h1, i2.2 ρ hb ht h2⟩
end

/-! ## Clauses -/

/-- A valuation of every variable, as a substitution. -/
def tot (ρ : Nat → Term) : Subst := fun i => some (ρ i)

mutual
/-- The variables a literal takes from the view or from the facts: those of a Match and of a Call
of a predicate, not those of `of`, whose free variables range over the whole active domain. -/
def _root_.Metastrudel.Datalog.Lit.grounds : Lit → List Nat
  | .match_ m => m.vars
  | .call p as => if p = Eval.Builtin.of then [] else as.flatMap DTerm.vars
  | .scoped _ body => Lit.groundsL body
  | _ => []
def _root_.Metastrudel.Datalog.Lit.groundsL : List Lit → List Nat
  | [] => []
  | l :: ls => Lit.grounds l ++ Lit.groundsL ls
end

theorem opt_ground {D : List Term} {s : Scope} {τ : Subst} {o : Option DTerm} {t u : Term} {i : Nat}
    (h : optSat s τ o t) (ht : t ∈ D) (hi : i ∈ optVars o) (hu : τ i = some u) : u ∈ D := by
  cases o with
  | none => simp [optVars] at hi
  | some x =>
    cases x with
    | var j =>
      simp only [optVars, DTerm.vars, List.mem_singleton] at hi; subst hi
      have := h _ rfl
      simp only [DTerm.get, hu, Option.some.injEq] at this; subst this; exact ht
    | _ => simp [optVars, DTerm.vars] at hi

theorem mapM_ground {s : Scope} {τ : Subst} {u : Term} {i : Nat} (hu : τ i = some u) :
    ∀ {xs : List DTerm} {ts : List Term}, xs.mapM (·.get s τ) = some ts → i ∈ xs.flatMap DTerm.vars → u ∈ ts
  | [], _, _, hi => by simp at hi
  | x :: xs, ts, h, hi => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨t, h1, ts', h2, rfl⟩ := h
    simp only [List.flatMap_cons, List.mem_append] at hi
    rcases hi with hi | hi
    · cases x with
      | var j =>
        simp only [DTerm.vars, List.mem_singleton] at hi; subst hi
        simp only [DTerm.get, hu, Option.some.injEq] at h1; simp [h1]
      | _ => simp [DTerm.vars] at hi
    · exact List.mem_cons_of_mem _ (mapM_ground hu h2 hi)

mutual
/-- What a satisfied literal grounds is in the active domain. -/
theorem sat_ground {E : Env} (hE : EOK E.dom E) {τ : Subst} : ∀ (l : Lit) (b : Bool) (s : Scope), Lit.Sat E b s τ l →
    ∀ i ∈ Lit.grounds l, ∀ u, τ i = some u → u ∈ E.dom
  | .match_ m, b, s, h, i, hi, u, hu => by
    simp only [Lit.Sat] at h
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    have heV := factsV_mem he
    have hel := fun t ht => hE.v.el e heV t ht
    simp only [Lit.grounds, DMatch.vars, List.mem_append] at hi
    rcases hi with (((hi | hi) | hi) | hi) | hi
    · exact opt_ground h1 (hel _ (by simp [elTerms])) hi hu
    · exact opt_ground h2 (hel _ (by simp [elTerms])) hi hu
    · split at h4
      · cases hty : m.ty with
        | none => simp [hty, optVars] at hi
        | some x =>
          obtain ⟨t, hts, hg⟩ := h4 x hty
          exact opt_ground (o := some x) (s := s) (t := .ref t) (fun y hy => by cases hy; exact hg)
            (hE.v.sup e heV t hts) (hty ▸ hi) hu
      · exact opt_ground h4 (hel _ (by simp [elTerms])) hi hu
    · cases hk : e.link with
      | none => simp only [hk] at h3; simp [h3.1, optVars] at hi
      | some p => simp only [hk] at h3; exact opt_ground h3.1 (hel _ (by simp [elTerms, hk])) hi hu
    · cases hk : e.link with
      | none => simp only [hk] at h3; simp [h3.2, optVars] at hi
      | some p => simp only [hk] at h3; exact opt_ground h3.2 (hel _ (by simp [elTerms, hk])) hi hu
  | .call p args, b, s, h, i, hi, u, hu => by
    simp only [Lit.grounds] at hi
    split at hi
    · simp at hi
    · rename_i hof
      simp only [Lit.Sat, hof, ite_false] at h
      obtain ⟨ts, hf, hm⟩ := h
      have := mapM_ground hu hm hi
      cases b
      · exact hE.pos _ (by simpa using hf) u this
      · exact hE.neg _ (by simpa using hf) u this
  | .scoped m body, b, s, h, i, hi, u, hu => by
    simp only [Lit.Sat] at h
    obtain ⟨s', _, _, h⟩ := h
    exact satL_ground hE body b s' h i (by simpa [Lit.grounds] using hi) u hu
  | .cmp _ _ _, _, _, _, i, hi, _, _ | .neg _, _, _, _, i, hi, _, _ | .or _ _, _, _, _, i, hi, _, _ => by
    simp [Lit.grounds] at hi
theorem satL_ground {E : Env} (hE : EOK E.dom E) {τ : Subst} : ∀ (ls : List Lit) (b : Bool) (s : Scope), Lit.SatL E b s τ ls →
    ∀ i ∈ Lit.groundsL ls, ∀ u, τ i = some u → u ∈ E.dom
  | [], _, _, _, i, hi, _, _ => by simp [Lit.groundsL] at hi
  | l :: ls, b, s, h, i, hi, u, hu => by
    simp only [Lit.groundsL, List.mem_append] at hi
    exact hi.elim (fun hi => sat_ground hE l b s h.1 i hi u hu) (fun hi => satL_ground hE ls b s h.2 i hi u hu)
end

mutual
/-- What the check binds comes from the view or the facts. -/
theorem okAfter_ground : ∀ (l : Lit) (B B' : List Nat), Lit.okAfter B l = some B' → ∀ i ∈ B', i ∈ B ∨ i ∈ Lit.grounds l
  | .match_ m, B, B', h, i, hi => by
    simp only [Lit.okAfter, Option.some.injEq] at h; subst h
    exact List.mem_append.1 hi
  | .call p as, B, B', h, i, hi => by
    simp only [Lit.okAfter] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      refine (List.mem_append.1 hi).elim Or.inl fun hi => ?_
      by_cases hp : p = Eval.Builtin.of
      · have : (as.flatMap DTerm.vars).all B.contains = true := by
          cases hb : (as.flatMap DTerm.vars).all B.contains with
          | true => rfl
          | false => exact (hn ⟨hp, hb⟩).elim
        exact Or.inl (List.contains_iff_mem.1 (List.all_eq_true.1 this i hi))
      · exact Or.inr (by simpa only [Lit.grounds, hp, ite_false] using hi)
  | .cmp _ x y, B, B', h, i, hi => by
    simp only [Lit.okAfter] at h; split at h <;> cases h; exact Or.inl hi
  | .neg body, B, B', h, i, hi => by
    simp only [Lit.okAfter] at h; split at h <;> cases h; exact Or.inl hi
  | .or _ _, B, B', h, _, _ => by simp [Lit.okAfter] at h
  | .scoped m body, B, B', h, i, hi => by
    simp only [Lit.okAfter] at h
    split at h
    · simpa only [Lit.grounds] using okAfterL_ground body B B' h i hi
    · cases h
theorem okAfterL_ground : ∀ (ls : List Lit) (B B' : List Nat), Lit.okAfterL B ls = some B' → ∀ i ∈ B', i ∈ B ∨ i ∈ Lit.groundsL ls
  | [], B, B', h, i, hi => by simp only [Lit.okAfterL, Option.some.injEq] at h; subst h; exact Or.inl hi
  | l :: ls, B, B', h, i, hi => by
    simp only [Lit.okAfterL] at h
    cases hl : Lit.okAfter B l with
    | none => simp [hl] at h
    | some B1 =>
      simp only [hl] at h
      simp only [Lit.groundsL, List.mem_append]
      rcases okAfterL_ground ls B1 B' h i hi with h1 | h1
      · exact (okAfter_ground l B B1 hl i h1).imp id Or.inl
      · exact Or.inr (Or.inr h1)
end

/-- The tuples of a safe clause: the values of its head under the valuations that satisfy its
body. -/
theorem mem_evalClause {E : Env} (hE : EOK E.dom E) {s : Scope} (hs : ScopeOK E.dom s) {c : DClause} {B : List Nat}
    (hc : ∀ u ∈ Lit.constsL c.body, u ∈ E.dom) (hB : Lit.okAfterL [] c.body = some B)
    (hv : ∀ i ∈ c.args.flatMap DTerm.vars, i ∈ B) (ts : List Term) :
    ts ∈ evalClause E s c ↔ ∃ ρ : Nat → Term, Lit.SatL E false s (tot ρ) c.body ∧ c.args.mapM (·.get s (tot ρ)) = some ts := by
  have hg : ∀ i ∈ B, i ∈ Lit.groundsL c.body := fun i hi => (okAfterL_ground c.body [] B hB i hi).resolve_left (by simp)
  have h0 : Dm (fun _ => none) [] := fun i => by simp
  have ht0 : TermsIn E.dom (fun _ => none) := fun i t h => by cases h
  have key := evalLits_sat hE c.body false s [] B hs hc hB
  simp only [evalClause, List.mem_filterMap]
  constructor
  · rintro ⟨σ, hσ, hm⟩
    obtain ⟨_, hd, hsat⟩ := key.1 _ σ h0 ht0 hσ
    refine ⟨fun i => (σ i).getD default, ?_, ?_⟩
    · refine (satL_congr c.body false s fun i hi => ?_).1 hsat
      obtain ⟨t, h⟩ := Option.isSome_iff_exists.1 ((hd i).2 ((okAfterL_vars c.body [] B hB).2 i hi))
      simp [tot, h]
    · rw [← hm]
      refine (mapM_congr fun i hi => ?_).symm
      obtain ⟨t, h⟩ := Option.isSome_iff_exists.1 ((hd i).2 (hv i hi))
      simp [tot, h]
  · rintro ⟨ρ, hsat, hm⟩
    have hagree : ∀ i ∈ B, tot ρ i = restr (tot ρ) B i := fun i hi => by simp [restr, hi]
    have hsat' := (satL_congr c.body false s fun i hi => hagree i ((okAfterL_vars c.body [] B hB).2 i hi)).1 hsat
    have hr := key.2 (restr (tot ρ) B) (fun i hi => by rw [← hagree i hi]; rfl) (fun i t h => by
      by_cases hi : i ∈ B
      · exact satL_ground hE c.body false s hsat' i (hg i hi) t h
      · simp [restr, hi] at h) hsat'
    have e1 : restr (restr (tot ρ) B) B = restr (tot ρ) B := by funext i; simp only [restr]; split <;> rfl
    have e2 : restr (restr (tot ρ) B) [] = fun _ => none := by funext i; simp [restr]
    rw [e1, e2] at hr
    exact ⟨_, hr, by rw [← hm]; exact (mapM_congr fun i hi => hagree i (hv i hi)).symm⟩

end SatProof
end Metastrudel.Datalog
