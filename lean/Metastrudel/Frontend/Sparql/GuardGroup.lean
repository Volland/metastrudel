import Metastrudel.Frontend.Sparql.GuardRun

/-!
# What a group's goals and environment promise

`add-query-frontends-proofs` 1.4. `FeOk`: an environment gives each source variable `true` or a
flag variable. `GI`: the goals so far are guarded where the environment holds, and carry each
maybe-unbound variable with its flag. `ClauseG.close` turns that into a guarded clause for any
head made from the environment, which is how the translator closes most definitions.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## Environments -/

structure FeOk (w : W) (fe : FEnv) : Prop where
  nd : (fe.map (·.1)).Nodup
  ent : ∀ p ∈ fe, ∃ x, Named w p.1 x ∧ (p.2 = tt ∨ ∃ b, p.2 = .var b ∧ Fr w b .flag)

theorem lookup_of_mem' {β : Type} (v : String) (x : β) : ∀ l : List (String × β), (l.map (·.1)).Nodup → (v, x) ∈ l →
    List.lookup v l = some x
  | [], _, h => by simp at h
  | (k, y) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [List.lookup]
    · have hne : (v == k) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨(v, x), h, rfl⟩)
      simp only [List.lookup, hne]
      exact lookup_of_mem' v x l hn.2 h

theorem has_iff {fe : FEnv} {v : String} : fe.has v = true ↔ ∃ f, List.lookup v fe = some f :=
  ⟨has_lookup, fun ⟨_, h⟩ => List.any_eq_true.mpr ⟨_, lookup_mem _ _ _ h, by simp⟩⟩

theorem has_false {fe : FEnv} {v : String} : fe.has v = false ↔ List.lookup v fe = none := by
  cases h : List.lookup v fe with
  | none =>
    simp only [iff_true]
    cases e : fe.has v with
    | false => rfl
    | true => obtain ⟨f, hf⟩ := has_iff.mp e; rw [h] at hf; cases hf
  | some f => simp [has_iff.mpr ⟨f, h⟩]

theorem FeOk.nil (w : W) : FeOk w [] := ⟨by simp, by simp⟩

theorem FeOk.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe : FEnv} (f : FeOk w fe) : FeOk w' fe :=
  ⟨f.nd, fun p hp => by
    obtain ⟨x, n, k⟩ := f.ent p hp
    exact ⟨x, n.le h, k.imp id fun ⟨b, e, k⟩ => ⟨b, e, k.le hw hw' h⟩⟩⟩

theorem FeOk.look {w : W} {fe : FEnv} (f : FeOk w fe) {v : String} {t : QTerm} (h : List.lookup v fe = some t) :
    ∃ x, Named w v x ∧ (t = tt ∨ ∃ b, t = .var b ∧ Fr w b .flag) := f.ent _ (lookup_mem _ _ _ h)

theorem FeOk.not_tt {w : W} {fe : FEnv} (f : FeOk w fe) {v : String} {t : QTerm} (h : List.lookup v fe = some t)
    (ht : (t == tt) = false) : ∃ x b, Named w v x ∧ t = .var b ∧ Fr w b .flag := by
  obtain ⟨x, n, rfl | ⟨b, e, k⟩⟩ := f.look h
  · simp at ht
  · exact ⟨x, b, n, e, k⟩

theorem FeOk.sub {w : W} {fe fe' : FEnv} (f : FeOk w fe) (h : fe'.Sublist fe) : FeOk w fe' :=
  ⟨f.nd.sublist (h.map _), fun p hp => f.ent p (h.subset hp)⟩

theorem FeOk.append {w : W} {a b : FEnv} (ha : FeOk w a) (hb : FeOk w b) (h : ∀ p ∈ b, a.has p.1 = false) : FeOk w (a ++ b) := by
  refine ⟨?_, fun p hp => (List.mem_append.mp hp).elim (ha.ent p) (hb.ent p)⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨ha.nd, hb.nd, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨q, hq, e⟩ := List.mem_map.mp hy
  have := h q hq
  rw [e, has_of_mem hx] at this; cases this

/-- `fe'` keeps what `fe` says. -/
def Ext (fe fe' : FEnv) : Prop := ∀ v f, List.lookup v fe = some f → List.lookup v fe' = some f

theorem Ext.refl (fe : FEnv) : Ext fe fe := fun _ _ h => h
theorem Ext.trans {a b c : FEnv} (h : Ext a b) (h' : Ext b c) : Ext a c := fun v f e => h' v f (h v f e)

theorem lookup_append' (v : String) : ∀ a b : FEnv, List.lookup v (a ++ b) = (List.lookup v a).or (List.lookup v b)
  | [], b => by simp [List.lookup]
  | (k, y) :: a, b => by
    simp only [List.cons_append, List.lookup]
    cases v == k with
    | true => simp
    | false => exact lookup_append' v a b

theorem Ext.append (a b : FEnv) : Ext a (a ++ b) := fun v f h => by rw [lookup_append', h]; rfl

theorem Ext.has {fe fe' : FEnv} (h : Ext fe fe') {v : String} (hv : fe.has v = true) : fe'.has v = true := by
  obtain ⟨f, e⟩ := has_iff.mp hv; exact has_iff.mpr ⟨f, h _ _ e⟩

/-! ## Variables in scope -/

/-- `x` exists, and if it belongs to a source variable, to one of `fe`. -/
def VarIn (w : W) (fe : FEnv) (x : Nat) : Prop := x < w.s.next ∧ ∀ v, Named w v x → fe.has v = true

def Vs (w : W) (fe : FEnv) (gs : List Goal) : Prop := ∀ x ∈ gvars gs, VarIn w fe x

theorem VarIn.le {w w' : W} (h : W.Le w w') {fe : FEnv} {x : Nat} (v : VarIn w fe x) : VarIn w' fe x :=
  ⟨Nat.lt_of_lt_of_le v.1 h.grows.next, fun u n => v.2 u (h.old _ _ n v.1)⟩

theorem VarIn.ext {w : W} {fe fe' : FEnv} (h : Ext fe fe') {x : Nat} (v : VarIn w fe x) : VarIn w fe' x :=
  ⟨v.1, fun u n => h.has (v.2 u n)⟩

theorem VarIn.fr {w : W} (hw : w.Ok) {fe : FEnv} {x : Nat} {k : VKind} (f : Fr w x k) : VarIn w fe x :=
  ⟨f.lt, fun v n => by have := (nm_iff hw).mpr n; rw [f.un] at this; cases this⟩

theorem VarIn.named {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x : Nat} (n : Named w v x) (h : fe.has v = true) :
    VarIn w fe x := ⟨hw.bnd _ _ n, fun u n' => by rw [hw.inj _ _ _ n' n]; exact h⟩

theorem Vs.append {w : W} {fe : FEnv} {a b : List Goal} (ha : Vs w fe a) (hb : Vs w fe b) : Vs w fe (a ++ b) := fun x hx => by
  rw [gvars_append] at hx; exact (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Vs.nil {w : W} {fe : FEnv} : Vs w fe [] := by intro x hx; simp [gvars, flatPos] at hx

theorem kap_ext {w : W} {fe fe' : FEnv} (hw : w.Ok) (h : Ext fe fe') {x : Nat} (hx : VarIn w fe x) :
    kap w fe' x = kap w fe x := by
  cases e : nm w.s x with
  | none => unfold kap; rw [e]
  | some v =>
    have n := (nm_iff hw).mp e
    obtain ⟨f, hf⟩ := has_iff.mp (hx.2 v n)
    rw [kap_named hw n, kap_named hw n, hf, h _ _ hf]

/-- Goals guarded in one world and environment are so in later ones. -/
theorem On.up {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe fe' : FEnv} (he : Ext fe fe') {a b gs : List Goal}
    (hv : Vs w fe gs) (hb : ∀ g ∈ flatPos a, g ∈ flatPos b) (o : On w.sig (kap w fe) a gs) : On w'.sig (kap w' fe') b gs :=
  o.mono h.sig hb fun x hx => (kap_ext hw' he ((hv x hx).le h)).trans (kap_le hw hw' h fe (hv x hx).1)

/-! ## Arguments made from an environment -/

theorem zip_fs {α β : Type} : ∀ zs : List (α × β), (zs.map (·.1)).zip (zs.map (·.2)) = zs
  | [] => rfl
  | z :: zs => by simp [zip_fs zs]

def valOf (s : TS) (v : String) : Nat := (List.lookup v s.vars).getD 0

/-- The positions and arguments of one entry of an environment. -/
def pairOf (s : TS) (p : String × QTerm) : List (Pos × QTerm) :=
  match p.2 with
  | .var b => [(.flag b, .var b), (.opt b, .var (valOf s p.1))]
  | _ => [(.real, .var (valOf s p.1))]

def pairs (s : TS) (fe : FEnv) : List (Pos × QTerm) := fe.flatMap (pairOf s)

theorem pairs_snd {w : W} {fe : FEnv} (h : FeOk w fe) : (pairs w.s fe).map (·.2) = fe.flatMap (argOf w.s) := by
  unfold pairs
  rw [List.map_flatMap]
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → (l.flatMap fun p => (pairOf w.s p).map (·.2)) = l.flatMap (argOf w.s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1
      obtain ⟨x, _, e | ⟨b, e, _⟩⟩ := h.ent p (hl p (by simp))
      · simp [pairOf, argOf, e, tt, valOf]
      · simp [pairOf, argOf, e, tt, valOf]
  exact this fe fun _ h => h

/-- Head or Call arguments that say what `fe` says. -/
def Fits (w : W) (fe : FEnv) (zs : List (Pos × QTerm)) : Prop := ∀ z ∈ zs, match z with
  | (.real, t) => ∃ v x, t = .var x ∧ Named w v x ∧ List.lookup v fe = some tt
  | (.flag l, t) => t = .var l ∧ Fr w l .flag
  | (.opt l, t) => (Pos.flag l, (.var l : QTerm)) ∈ zs ∧ ∃ v x, t = .var x ∧ Named w v x ∧ List.lookup v fe = some (.var l)

theorem Named.val {w : W} {v : String} {x : Nat} (n : Named w v x) : valOf w.s v = x := by
  unfold valOf; rw [show List.lookup v w.s.vars = some x from n]; rfl

theorem pairs_fits {w : W} {fe fe' : FEnv} (h : FeOk w fe) (he : ∀ p ∈ fe, List.lookup p.1 fe' = some p.2) :
    Fits w fe' (pairs w.s fe) := by
  intro z hz
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨x, n, e | ⟨b, e, k⟩⟩ := h.ent p hp
  · simp only [pairOf, e, tt, List.mem_singleton] at hz
    subst hz
    exact ⟨p.1, x, by rw [n.val], n, e ▸ he p hp⟩
  · have hm : (Pos.flag b, (.var b : QTerm)) ∈ pairs w.s fe := List.mem_flatMap.mpr ⟨p, hp, by simp [pairOf, e]⟩
    simp only [pairOf, e, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨rfl, k⟩
    · exact ⟨hm, p.1, x, by rw [n.val], n, e ▸ he p hp⟩

theorem FeOk.self {w : W} {fe : FEnv} (h : FeOk w fe) : ∀ p ∈ fe, List.lookup p.1 fe = some p.2 :=
  fun p hp => lookup_of_mem' p.1 p.2 _ h.nd hp

theorem Fits.wf {w : W} {fe : FEnv} {zs : List (Pos × QTerm)} (h : Fits w fe zs) : Sig.Wf (zs.map (·.1)) := by
  intro l hl
  obtain ⟨⟨k, t⟩, hz, e⟩ := List.mem_map.mp hl
  cases e
  exact List.mem_map.mpr ⟨_, (h _ hz).1, rfl⟩

/-- `callDef` with a layout that fits. -/
theorem callG_def {w : W} {κ : Nat → VKind} {T R : Nat → Prop} {j : Nat} {zs : List (Pos × QTerm)} (d : Def w j (zs.map (·.1)))
    (h : ∀ z ∈ zs, ArgOk κ T R zs z) : CallG w.sig κ T R (ph j) (zs.map (·.2)) := by
  have : ¬ (ph j).raw < 2 ^ 127 := by
    have : 2 ^ 136 ≤ (ph j).raw := by simp [ph, phBase]
    have h2 : (2 : Nat) ^ 127 ≤ 2 ^ 136 := by decide
    omega
  unfold CallG
  rw [if_neg this]
  exact ⟨_, d.sig, by simp, by rw [zip_fs]; exact h⟩

theorem Fits.args {w : W} (hw : w.Ok) {fe : FEnv} {zs : List (Pos × QTerm)} (h : Fits w fe zs) (T : Nat → Prop) {R : Nat → Prop}
    (hR : ∀ x, kap w fe x = .real → R x) : ∀ z ∈ zs, ArgOk (kap w fe) T R zs z := by
  intro z hz
  have := h z hz
  obtain ⟨k, t⟩ := z
  cases k with
  | real => obtain ⟨v, x, rfl, n, e⟩ := this; exact hR x (kap_tt hw n e)
  | flag l => obtain ⟨rfl, k⟩ := this; exact Or.inr (Or.inr ⟨l, rfl, kap_fr k⟩)
  | opt l =>
    obtain ⟨_, v, x, rfl, n, e⟩ := this
    intro t' ht'
    obtain ⟨rfl, _⟩ := h _ ht'
    exact Or.inr ⟨l, rfl, Or.inl ⟨x, rfl, kap_opt hw n e⟩⟩

theorem gvars_callDef (j : Nat) (args : List QTerm) : gvars [callDef j args] = args.flatMap termVars := by
  simp [gvars, flatPos, callDef, goalVs]

theorem flatPos_callDef (j : Nat) (args : List QTerm) : flatPos [callDef j args] = [callDef j args] := by simp [flatPos, callDef]

theorem Fits.on {w : W} (hw : w.Ok) {fe : FEnv} {zs : List (Pos × QTerm)} (h : Fits w fe zs) {j : Nat} (d : Def w j (zs.map (·.1)))
    (base : List Goal) : On w.sig (kap w fe) base [callDef j (zs.map (·.2))] := by
  intro g hg
  rw [flatPos_callDef, List.mem_singleton] at hg
  subst hg
  exact callG_def d (h.args hw _ fun x hx => Or.inl hx)

theorem Fits.vars {w : W} (hw : w.Ok) {fe : FEnv} {zs : List (Pos × QTerm)} (h : Fits w fe zs) :
    ∀ x ∈ (zs.map (·.2)).flatMap termVars, VarIn w fe x := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨k, t⟩, hz, rfl⟩ := List.mem_map.mp ht
  have := h _ hz
  cases k with
  | real =>
    obtain ⟨v, y, rfl, n, e⟩ := this
    simp [termVars] at hx; subst hx; exact VarIn.named hw n (has_iff.mpr ⟨_, e⟩)
  | flag l => obtain ⟨rfl, k⟩ := this; simp [termVars] at hx; subst hx; exact VarIn.fr hw k
  | opt l =>
    obtain ⟨_, v, y, rfl, n, e⟩ := this
    simp [termVars] at hx; subst hx; exact VarIn.named hw n (has_iff.mpr ⟨_, e⟩)

/-- A Call carries the maybe-fillers of its arguments. -/
theorem carries_def {w : W} {j : Nat} {zs : List (Pos × QTerm)} (d : Def w j (zs.map (·.1))) {l b x : Nat}
    (h1 : (Pos.flag l, (.var b : QTerm)) ∈ zs) (h2 : (Pos.opt l, (.var x : QTerm)) ∈ zs) {gs : List Goal}
    (hg : callDef j (zs.map (·.2)) ∈ flatPos gs) : Carries w.sig gs b x :=
  ⟨ph j, zs.map (fun z : Pos × QTerm => z.1), zs.map (fun z : Pos × QTerm => z.2), l, hg, d.sig, by rw [zip_fs]; exact h1, by rw [zip_fs]; exact h2⟩

/-- Every maybe-unbound variable of `fe` comes with its flag in `base`. -/
def Cov (w : W) (fe : FEnv) (base : List Goal) : Prop :=
  ∀ v b x, List.lookup v fe = some (.var b) → Named w v x → Carries w.sig base b x

theorem Cov.le {w w' : W} (hw : w.Ok) (h : W.Le w w') {fe : FEnv} (f : FeOk w fe) {a b : List Goal}
    (hb : ∀ g ∈ flatPos a, g ∈ flatPos b) (c : Cov w fe a) : Cov w' fe b := fun v f' x h1 h2 => by
  obtain ⟨y, n, _⟩ := f.look h1
  exact (c v f' x h1 (h.old _ _ h2 (by
    have := n.le h; unfold Named at this h2; rw [this] at h2; cases h2; exact hw.bnd _ _ n))).mono h.sig hb

theorem mem_pairs {w : W} {fe : FEnv} {v : String} {b x : Nat} (h : List.lookup v fe = some (.var b)) (n : Named w v x) :
    (Pos.flag b, (.var b : QTerm)) ∈ pairs w.s fe ∧ (Pos.opt b, (.var x : QTerm)) ∈ pairs w.s fe := by
  have := lookup_mem _ _ _ h
  exact ⟨List.mem_flatMap.mpr ⟨_, this, by simp [pairOf]⟩, List.mem_flatMap.mpr ⟨_, this, by simp [pairOf, n.val]⟩⟩

theorem cov_pairs {w : W} {fe : FEnv} {j : Nat} (d : Def w j ((pairs w.s fe).map (·.1))) {gs : List Goal}
    (hg : callDef j ((pairs w.s fe).map (·.2)) ∈ flatPos gs) : Cov w fe gs := fun v b x h n =>
  carries_def d (mem_pairs h n).1 (mem_pairs h n).2 hg

/-! ## Groups -/

/-- The goals `acc` of a group with environment `fe`; `pre` binds what comes from outside. -/
structure GI (w : W) (pre acc : List Goal) (fe : FEnv) : Prop where
  eo : FeOk w fe
  on : On w.sig (kap w fe) acc acc
  onp : On w.sig (kap w fe) pre pre
  vs : Vs w fe acc
  vsp : Vs w fe pre
  cov : ∀ v b x, List.lookup v fe = some (.var b) → Named w v x →
    (x ∈ gvars acc → Carries w.sig acc b x) ∧ (Carries w.sig acc b x ∨ Carries w.sig pre b x)

theorem GI.nil {w : W} : GI w [] [] [] := ⟨FeOk.nil w, On.nil, On.nil, Vs.nil, Vs.nil, by intro v b x h; simp at h⟩

theorem GI.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) :
    GI w' pre acc fe where
  eo := g.eo.le hw hw' h
  on := g.on.up hw hw' h (Ext.refl _) g.vs fun _ h => h
  onp := g.onp.up hw hw' h (Ext.refl _) g.vsp fun _ h => h
  vs := fun x hx => (g.vs x hx).le h
  vsp := fun x hx => (g.vsp x hx).le h
  cov := fun v b x h1 h2 => by
    obtain ⟨y, n, _⟩ := g.eo.look h1
    have e : y = x := by have := n.le h; unfold Named at this h2; rw [this] at h2; exact Option.some.inj h2
    subst e
    obtain ⟨c1, c2⟩ := g.cov v b y h1 n
    exact ⟨fun m => (c1 m).mono h.sig fun _ h => h, c2.imp (·.mono h.sig fun _ h => h) (·.mono h.sig fun _ h => h)⟩

/-! ## Which variables a group's goals bind -/

theorem gvars_cons (g : Goal) (gs : List Goal) : gvars (g :: gs) = gvars [g] ++ gvars gs := by
  rw [← gvars_append]; rfl

theorem lowerTerms_vars : ∀ (ts : List QTerm) (as : List DTerm), ts.mapM lowerTerm = .ok as →
    as.flatMap DTerm.vars = ts.flatMap termVars
  | [], as, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | t :: ts, as, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerTerm t with
    | error e => simp [h1] at h
    | ok a =>
      cases h2 : ts.mapM lowerTerm with
      | error e => simp [h1, h2] at h
      | ok as' =>
        simp only [h1, h2, Except.ok.injEq] at h
        subst h
        have hn : NoFn t := by cases t <;> first | trivial | simp [lowerTerm, throw, throwThe, MonadExceptOf.throw] at h1
        obtain ⟨d, e1, e2⟩ := lowerTerm_ok t hn
        rw [h1] at e1; cases e1
        simp [e2, lowerTerms_vars ts as' h2]

theorem callLit_okAfter (p : Id) (as : List DTerm) (B B' : List Nat) (h : Lit.okAfter B (callLit p as) = some B') :
    ∀ x ∈ B', x ∈ B ∨ x ∈ as.flatMap DTerm.vars := by
  have cmp : ∀ (op : Eval.CmpOp) (a b : DTerm), Lit.okAfter B (.cmp op a b) = some B' → ∀ x ∈ B', x ∈ B := by
    intro op a b h x hx
    simp only [Lit.okAfter] at h
    split at h
    · cases h; exact hx
    · cases h
  have call : Lit.okAfter B (.call p as) = some B' → ∀ x ∈ B', x ∈ B ∨ x ∈ as.flatMap DTerm.vars := by
    intro h x hx
    simp only [Lit.okAfter] at h
    split at h
    · cases h
    · cases h; exact List.mem_append.mp hx
  unfold callLit at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact call h
    | exact fun x hx => Or.inl (cmp _ _ _ h x hx)

mutual
theorem okAfter_goal : ∀ (g : Goal) (l : Lit) (B B' : List Nat), lowerGoal g = .ok l → Lit.okAfter B l = some B' →
    ∀ x ∈ B', x ∈ B ∨ x ∈ gvars [g]
  | .match_ m, l, B, B', h1, h2, x, hx => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at h1; subst h1
    simp only [Lit.okAfter, Option.some.injEq] at h2; subst h2
    rw [lowerMatch_vars] at hx
    simpa [gvars, flatPos, goalVs] using hx
  | .call p args, l, B, B', h1, h2, x, hx => by
    obtain ⟨as, h3, rfl⟩ := lowerCall_eq p args l (by simpa [lowerGoal] using h1)
    have := callLit_okAfter p as B B' h2 x hx
    rw [lowerTerms_vars _ _ h3] at this
    simpa [gvars, flatPos, goalVs] using this
  | .or a b, l, B, B', h1, h2, x, hx => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    · split at h1
      · cases h1
      · cases h1; simp [Lit.okAfter] at h2
  | .not b, l, B, B', h1, h2, x, hx => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    · cases h1
      simp only [Lit.okAfter] at h2
      split at h2
      · cases h2; exact Or.inl hx
      · cases h2
  | .pi _ _, l, B, B', h1, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h1
  | .sigma _ _, l, B, B', h1, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h1
  | .hyp _ _, l, B, B', h1, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h1
  | .within s b, l, B, B', h1, h2, x, hx => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    · rename_i ls hl
      cases h1
      simp only [Lit.okAfter] at h2
      split at h2
      · refine (okAfter_goals b ls B B' hl h2 x hx).imp id fun h => ?_
        unfold gvars; rw [flatPos_within, List.flatMap_cons]; exact List.mem_append_right _ h
      · cases h2
theorem okAfter_goals : ∀ (gs : List Goal) (ls : List Lit) (B B' : List Nat), lowerGoals gs = .ok ls → Lit.okAfterL B ls = some B' →
    ∀ x ∈ B', x ∈ B ∨ x ∈ gvars gs
  | [], ls, B, B', h1, h2, x, hx => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at h1; subst h1
    simp only [Lit.okAfterL, Option.some.injEq] at h2; subst h2; exact Or.inl hx
  | g :: gs, ls, B, B', h1, h2, x, hx => by
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    · rename_i l hl
      split at h1
      · cases h1
      · rename_i ls' hls
        cases h1
        simp only [Lit.okAfterL] at h2
        split at h2
        · cases h2
        · rename_i B1 hB
          rw [gvars_cons]
          rcases okAfter_goals gs ls' B1 B' hls h2 x hx with h | h
          · exact (okAfter_goal g l B B1 hl hB x h).imp id fun h => List.mem_append_left _ h
          · exact Or.inr (List.mem_append_right _ h)
end

theorem standsAlone_vars {args : List QTerm} {gs : List Goal} (h : standsAlone args gs = true) :
    ∀ x ∈ args.flatMap termVars, x ∈ gvars gs := by
  intro x hx
  unfold standsAlone at h
  split at h
  · rename_i ls hl
    split at h
    · rename_i B hB
      have : x ∈ B := by simpa using List.all_eq_true.mp h x hx
      exact (gvars_order gs x).mp ((okAfter_goals _ ls [] B hl hB x this).resolve_left (by simp))
    · cases h
  · cases h

/-- A head that fits `fe` over guarded goals that carry `fe` where the head needs it. -/
theorem ClauseG.head {w : W} (hw : w.Ok) {fe : FEnv} {zs : List (Pos × QTerm)} (hz : Fits w fe zs) {body : List Goal}
    (ho : On w.sig (kap w fe) body body)
    (hc : ∀ v b x, List.lookup v fe = some (.var b) → Named w v x → x ∈ (zs.map (·.2)).flatMap termVars → Carries w.sig body b x) :
    ClauseG w.sig (zs.map (·.1)) (zs.map (·.2)) body := by
  refine ⟨kap w fe, by simp, ?_, ho⟩
  rw [zip_fs]
  intro z hm
  have := hz z hm
  obtain ⟨k, t⟩ := z
  cases k with
  | real => obtain ⟨v, x, rfl, n, e⟩ := this; exact ⟨by simp [ff], Or.inl (kap_tt hw n e)⟩
  | flag l => obtain ⟨rfl, k⟩ := this; exact Or.inr (Or.inr ⟨l, rfl, kap_fr k⟩)
  | opt l =>
    obtain ⟨_, v, x, rfl, n, e⟩ := this
    intro t' ht'
    obtain ⟨rfl, _⟩ := hz _ ht'
    refine Or.inr (Or.inr ⟨l, x, rfl, rfl, kap_opt hw n e, hc v l x e n ?_⟩)
    exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, by simp [termVars]⟩

theorem Carries.order {S : Sigs} {gs : List Goal} {b x : Nat} (c : Carries S gs b x) : Carries S (orderGoals gs) b x :=
  c.mono (fun _ _ h => h) fun g hg => (flatPos_order gs g).mpr hg

/-- The definition a group is closed into, by its own goals or with those outside. -/
theorem GI.close {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) {zs : List (Pos × QTerm)}
    (hz : Fits w fe zs) :
    ClauseG w.sig (zs.map (·.1)) (zs.map (·.2)) (orderGoals (closeWith pre (zs.map (·.2)) acc)) := by
  unfold closeWith
  split
  · rename_i h
    exact ClauseG.head hw hz g.on.order fun v b x h1 h2 h3 => ((g.cov v b x h1 h2).1 (standsAlone_vars h x h3)).order
  · have l : ∀ y ∈ flatPos pre, y ∈ flatPos (pre ++ acc) := fun y hy => by rw [flatPos_append]; exact List.mem_append_left _ hy
    have r : ∀ y ∈ flatPos acc, y ∈ flatPos (pre ++ acc) := fun y hy => by rw [flatPos_append]; exact List.mem_append_right _ hy
    refine ClauseG.head hw hz (On.append (g.onp.mono (fun _ _ h => h) l fun _ _ => rfl) (g.on.mono (fun _ _ h => h) r fun _ _ => rfl)).order
      fun v b x h1 h2 _ => ?_
    exact ((g.cov v b x h1 h2).2.elim (·.mono (fun _ _ h => h) r) (·.mono (fun _ _ h => h) l)).order

/-- A finished group: its goals are guarded together with `pre`. -/
structure GR (w : W) (pre gs : List Goal) (fe : FEnv) : Prop where
  eo : FeOk w fe
  on : On w.sig (kap w fe) (pre ++ gs) gs
  vs : Vs w fe gs
  cov : Cov w fe (pre ++ gs)

theorem GR.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {pre acc : List Goal} {fe : FEnv} (g : GR w pre acc fe) :
    GR w' pre acc fe where
  eo := g.eo.le hw hw' h
  on := g.on.up hw hw' h (Ext.refl _) g.vs fun _ h => h
  vs := fun x hx => (g.vs x hx).le h
  cov := g.cov.le hw h g.eo fun _ h => h

theorem sub_right (a b : List Goal) : ∀ y ∈ flatPos b, y ∈ flatPos (a ++ b) := fun y hy => by
  rw [flatPos_append]; exact List.mem_append_right _ hy
theorem sub_left (a b : List Goal) : ∀ y ∈ flatPos a, y ∈ flatPos (a ++ b) := fun y hy => by
  rw [flatPos_append]; exact List.mem_append_left _ hy

theorem GI.done {w : W} {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) : GR w pre acc fe where
  eo := g.eo
  on := g.on.mono (fun _ _ h => h) (sub_right _ _) fun _ _ => rfl
  vs := g.vs
  cov := fun v b x h1 h2 => (g.cov v b x h1 h2).2.elim (·.mono (fun _ _ h => h) (sub_right _ _)) (·.mono (fun _ _ h => h) (sub_left _ _))

theorem GR.nilOn {w : W} {gs : List Goal} {fe : FEnv} (r : GR w [] gs fe) : On w.sig (kap w fe) gs gs := r.on

theorem Run.envArgs {w : W} (hw : w.Ok) {fe : FEnv} (h : FeOk w fe) :
    Run env w (envArgs fe) fun w1 a => w1 = w ∧ a = (pairs w.s fe).map (·.2) := by
  have e := envArgs_run fe w.s env fun p hp => by
    obtain ⟨x, n, _⟩ := h.ent p hp; unfold Named at n; simp [n]
  unfold Run
  rw [e]
  exact ⟨w.U, w.Sg, hw, W.Le.refl w, rfl, (pairs_snd h).symm⟩

end Metastrudel.Frontend.Sparql
