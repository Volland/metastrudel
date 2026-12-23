import Metastrudel.Frontend.Sparql.GuardGroup

/-!
# Filters, paths and triple patterns are guarded

`add-query-frontends-proofs` 1.4. A comparison of `T φ` or `F φ` stands beside the flag tests of
its variables, so `finishFilter` keeps a group guarded. A path and a triple pattern use real
values only.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## Reading the state -/

theorem Run.same {α : Type} {w : W} (hw : w.Ok) {m : TM α} {a : α} (h : (m.run env).run w.s = (a, w.s)) :
    Run env w m fun w1 b => w1 = w ∧ b = a := by
  unfold Run; rw [h]; exact ⟨w.U, w.Sg, hw, W.Le.refl w, rfl, rfl⟩

/-- The flag of value variable `i`. -/
def fl (s : TS) (fe : FEnv) (i : Nat) : Option QTerm := match nm s i with | some v => List.lookup v fe | none => none

theorem fl_some {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) {i : Nat} {f : QTerm} (h : fl w.s fe i = some f) :
    ∃ v, Named w v i ∧ List.lookup v fe = some f ∧ (f = tt ∨ ∃ b, f = .var b ∧ Fr w b .flag) := by
  unfold fl at h
  split at h
  · rename_i v e
    obtain ⟨_, _, k⟩ := hf.look h
    exact ⟨v, (nm_iff hw).mp e, h, k⟩
  · cases h

theorem flagOf_run' (fe : FEnv) (i : Nat) (s : TS) : ((flagOf fe i).run env).run s = (fl s fe i, s) := by
  rw [flagOf_run]; unfold fl nm; cases (s.vars.find? (·.2 == i)).map (·.1) <;> rfl

def opT (s : TS) (fe : FEnv) : Operand → QTerm
  | .var i => if (fl s fe i).isSome then .var i else ff
  | .term (.ref x) => .const x
  | .term (.val v) => .val v

theorem opTerm_run (fe : FEnv) (s : TS) : ∀ o : Operand, ((opTerm fe o).run env).run s = (opT s fe o, s)
  | .var i => by
    unfold opTerm opT
    simp only [run_bind, flagOf_run', run_pure]
  | .term (.ref x) => rfl
  | .term (.val v) => rfl

/-! ## Goals of a filter -/

theorem flatPos_call (p : Id) (args : List QTerm) : flatPos [.call p args] = [.call p args] := by simp [flatPos]

theorem gvars_call (p : Id) (args : List QTerm) : gvars [.call p args] = args.flatMap termVars := by simp [gvars, flatPos, goalVs]

theorem on_call {S : Sigs} {κ : Nat → VKind} {base : List Goal} {p : Id} {args : List QTerm}
    (h : CallG S κ (Tested base) (RealIn S κ base) p args) : On S κ base [.call p args] := by
  intro g hg; rw [flatPos_call, List.mem_singleton] at hg; subst hg; exact h

theorem on_failG {S : Sigs} {κ : Nat → VKind} {base : List Goal} : On S κ base [failG] := by
  refine on_call ?_
  unfold CallG
  rw [if_pos (by decide)]
  exact Or.inr (by simp)

theorem vs_failG {w : W} {fe : FEnv} : Vs w fe [failG] := by intro x hx; simp [failG, gvars_call] at hx

/-- What `kform` promises for the form `f` from `w` on, beside goals `base` that carry `fe`. -/
def KRun (env : Env) (w : W) (fe : FEnv) (bd : Option (Nat × List QTerm)) (f : KForm) : Prop :=
  ∀ w1, w1.Ok → W.Le w w1 → ∀ base, Cov w1 fe base →
    Run env w1 (kform fe bd f) fun w2 gs => On w2.sig (kap w2 fe) (base ++ gs) gs ∧ Vs w2 fe gs

theorem KRun.conj {w : W} {fe : FEnv} (hw : w.Ok) (hf : FeOk w fe) {bd : Option (Nat × List QTerm)} {a b : KForm} (ha : KRun env w fe bd a) (hb : KRun env w fe bd b) :
    KRun env w fe bd (.conj a b) := by
  intro w1 h1 le1 base hc
  unfold kform
  refine Run.bind (ha w1 h1 le1 base hc) fun w2 ga h2 le2 q2 => ?_
  refine Run.bind (hb w2 h2 (le1.trans le2) base (hc.le h1 le2 (hf.le hw h1 le1) fun _ h => h)) fun w3 gb h3 le3 q3 => Run.pure h3 _ ?_
  refine ⟨On.append (q2.1.up h2 h3 le3 (Ext.refl _) q2.2 ?_) (q3.1.mono (fun _ _ h => h) ?_ fun _ _ => rfl),
    Vs.append (fun x hx => (q2.2 x hx).le le3) q3.2⟩ <;>
  · intro g hg
    simp only [flatPos_append, List.mem_append] at hg ⊢
    rcases hg with hg | hg <;> simp [hg]

theorem KRun.top {w : W} {fe : FEnv} {bd : Option (Nat × List QTerm)} : KRun env w fe bd .top := by
  intro w1 h1 _ base _; unfold kform; exact Run.pure h1 _ ⟨On.nil, Vs.nil⟩

theorem KRun.bot {w : W} {fe : FEnv} {bd : Option (Nat × List QTerm)} : KRun env w fe bd .bot := by
  intro w1 h1 _ base _; unfold kform; exact Run.pure h1 _ ⟨on_failG, vs_failG⟩

/-- The goals of a flag test. -/
def flagGs (f : Option QTerm) (b : Bool) : List Goal :=
  match f with
  | none => if b then [failG] else []
  | some f => if f == tt then (if b then [] else [failG]) else [.call Eval.Builtin.eq [f, .val (.bool b)]]

theorem kflag_run (fe : FEnv) (i : Nat) (b : Bool) (s : TS) :
    ((kgoal fe (.flag i b)).run env).run s = (flagGs (fl s fe i) b, s) := by
  unfold kgoal flagGs
  simp only [run_bind, flagOf_run']
  cases fl s fe i with
  | none => rfl
  | some f => dsimp only; split <;> rfl

theorem flagGs_ok {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) (i : Nat) (b : Bool) (base : List Goal) :
    On w.sig (kap w fe) base (flagGs (fl w.s fe i) b) ∧ Vs w fe (flagGs (fl w.s fe i) b) := by
  cases h : fl w.s fe i with
  | none => cases b <;> simp [flagGs, On.nil, Vs.nil, on_failG, vs_failG]
  | some f =>
    obtain ⟨v, n, l, rfl | ⟨c, rfl, k⟩⟩ := fl_some hw hf h
    · cases b <;> simp [flagGs, On.nil, Vs.nil, on_failG, vs_failG]
    · simp only [flagGs, var_ne_tt, Bool.false_eq_true, if_false]
      refine ⟨on_call ?_, fun x hx => ?_⟩
      · unfold CallG; rw [if_pos (by decide)]; exact Or.inl ⟨c, b, rfl, rfl, kap_fr k⟩
      · simp [gvars_call, termVars] at hx; subst hx; exact VarIn.fr hw k

theorem KRun.flag {w : W} {fe : FEnv} (hw : w.Ok) (hf : FeOk w fe) {bd : Option (Nat × List QTerm)} (i : Nat) (b : Bool) :
    KRun env w fe bd (.goal (.flag i b)) := by
  intro w1 h1 le1 base _
  unfold kform
  refine (Run.same h1 (kflag_run fe i b w1.s)).post fun w2 gs _ _ q => ?_
  obtain ⟨rfl, rfl⟩ := q
  exact flagGs_ok h1 (hf.le hw h1 le1) i b _

/-- An operand is usable beside its flag test. -/
theorem opT_usable {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) (o : Operand) {base : List Goal} (hc : Cov w fe base)
    (ht : ∀ i, o = .var i → ∀ g ∈ flatPos (flagGs (fl w.s fe i) true), g ∈ flatPos base) :
    Usable (RealIn w.sig (kap w fe) base) (opT w.s fe o) ∧ ∀ x ∈ termVars (opT w.s fe o), VarIn w fe x := by
  cases o with
  | term t => cases t <;> exact ⟨trivial, by simp [opT, termVars]⟩
  | var i =>
    cases h : fl w.s fe i with
    | none => simp [opT, h, ff, Usable, termVars]
    | some f =>
      obtain ⟨v, n, l, k⟩ := fl_some hw hf h
      have hx : VarIn w fe i := VarIn.named hw n (has_iff.mpr ⟨_, l⟩)
      simp only [opT, h, Option.isSome_some, if_true, termVars, List.mem_singleton, forall_eq]
      refine ⟨?_, hx⟩
      rcases k with rfl | ⟨b, rfl, k⟩
      · exact Or.inl (kap_tt hw n l)
      · refine Or.inr ⟨kap_opt hw n l, b, ht i rfl _ ?_, hc v b i l n⟩
        simp [h, flagGs, var_ne_tt, flatPos, tt]

def guardGs (s : TS) (fe : FEnv) : Operand → List Goal
  | .var i => flagGs (fl s fe i) true
  | .term _ => []

theorem guard_run (fe : FEnv) (bd : Option (Nat × List QTerm)) (s : TS) : ∀ o : Operand,
    ((kform fe bd (guard o)).run env).run s = (guardGs s fe o, s)
  | .var i => by unfold guard kform; exact kflag_run fe i true s
  | .term _ => rfl

theorem guardGs_ok {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) (o : Operand) (base : List Goal) :
    On w.sig (kap w fe) base (guardGs w.s fe o) ∧ Vs w fe (guardGs w.s fe o) := by
  cases o with
  | var i => exact flagGs_ok hw hf i true base
  | term t => exact ⟨On.nil, Vs.nil⟩

theorem cmpId_builtin (op : Eval.CmpOp) : (cmpId op).raw < 2 ^ 127 := by cases op <;> decide

theorem KRun.cmp {w : W} {fe : FEnv} (hw : w.Ok) (hf : FeOk w fe) {bd : Option (Nat × List QTerm)} (a b x y : Operand)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (op : Eval.CmpOp) : KRun env w fe bd (guarded a b (.cmp op x y)) := by
  intro w1 h1 le1 base hc
  have hf1 := hf.le hw h1 le1
  have run : ((kform fe bd (guarded a b (.cmp op x y))).run env).run w1.s =
      ((guardGs w1.s fe a ++ guardGs w1.s fe b) ++ [.call (cmpId op) [opT w1.s fe x, opT w1.s fe y]], w1.s) := by
    have e1 : ((kform fe bd (.conj (guard a) (guard b))).run env).run w1.s = (guardGs w1.s fe a ++ guardGs w1.s fe b, w1.s) := by
      rw [kform]; simp only [run_bind, guard_run, run_pure]
    have e2 : ((kform fe bd (.goal (.cmp op x y))).run env).run w1.s =
        ([.call (cmpId op) [opT w1.s fe x, opT w1.s fe y]], w1.s) := by
      rw [kform, kgoal]; simp only [run_bind, opTerm_run, run_pure]
    unfold guarded
    rw [kform]
    simp only [run_bind, e1, e2, run_pure]
  refine (Run.same h1 run).post fun w2 gs _ _ q => ?_
  obtain ⟨rfl, rfl⟩ := q
  generalize hG : (guardGs w2.s fe a ++ guardGs w2.s fe b) ++ [.call (cmpId op) [opT w2.s fe x, opT w2.s fe y]] = G
  have c1 := hc.le h1 (W.Le.refl w2) hf1 (sub_left base G)
  have use : ∀ o, (o = a ∨ o = b) → Usable (RealIn w2.sig (kap w2 fe) (base ++ G)) (opT w2.s fe o) ∧
      ∀ x ∈ termVars (opT w2.s fe o), VarIn w2 fe x := by
    intro o ho
    refine opT_usable h1 hf1 o c1 fun i hi g hg => sub_right base G g ?_
    subst hi
    have : flagGs (fl w2.s fe i) true = guardGs w2.s fe (.var i) := rfl
    rw [this] at hg
    rw [← hG, flatPos_append, flatPos_append]
    rcases ho with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ hg)
    · exact List.mem_append_left _ (List.mem_append_right _ hg)
  have ha := guardGs_ok h1 hf1 a (base ++ G)
  have hb := guardGs_ok h1 hf1 b (base ++ G)
  have h3 : On w2.sig (kap w2 fe) (base ++ G) [.call (cmpId op) [opT w2.s fe x, opT w2.s fe y]] := by
    refine on_call ?_
    unfold CallG
    rw [if_pos (cmpId_builtin op)]
    refine Or.inr fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (use x hx).1
    · exact (use y hy).1
  have h4 : Vs w2 fe [.call (cmpId op) [opT w2.s fe x, opT w2.s fe y]] := by
    intro z hz
    simp only [gvars_call, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    exact hz.elim ((use x hx).2 z) ((use y hy).2 z)
  have o := (ha.1.append hb.1).append h3
  have v := (ha.2.append hb.2).append h4
  rw [hG] at o v
  exact ⟨o, v⟩

/-! ## Existence atoms -/

def realZs (args : List QTerm) : List (Pos × QTerm) := args.map fun t => (Pos.real, t)

theorem realZs_snd (args : List QTerm) : (realZs args).map (·.2) = args := by simp [realZs, Function.comp_def]

/-- Arguments that are always bound. -/
def Sure (w : W) (fe : FEnv) (args : List QTerm) : Prop :=
  ∀ t ∈ args, ∃ v x, t = .var x ∧ Named w v x ∧ List.lookup v fe = some tt

theorem Sure.fits {w : W} {fe : FEnv} {args : List QTerm} (h : Sure w fe args) : Fits w fe (realZs args) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  exact h t ht

theorem Sure.le {w w' : W} (h : W.Le w w') {fe fe' : FEnv} (he : ∀ v, List.lookup v fe = some tt → List.lookup v fe' = some tt)
    {args : List QTerm} (s : Sure w fe args) : Sure w' fe' args := fun t ht => by
  obtain ⟨v, x, e, n, l⟩ := s t ht; exact ⟨v, x, e, n.le h, he v l⟩

/-- Atom `j` is a Call over variables that are always bound. -/
def AtomG (w : W) (fe : FEnv) (j : Nat) : Prop :=
  ∃ k args, w.s.atoms[j]? = some (callDef k args) ∧ Def w k ((realZs args).map (·.1)) ∧ Sure w fe args

theorem AtomG.le {w w' : W} (h : W.Le w w') {fe : FEnv} {j : Nat} : AtomG w fe j → AtomG w' fe j := by
  rintro ⟨k, args, h1, h2, h3⟩
  refine ⟨k, args, ?_, h2.le h, h3.le h fun _ h => h⟩
  obtain ⟨r, hr⟩ := h.grows.atoms
  rw [← Array.getElem?_toList] at h1 ⊢
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h1
  rw [← hr, List.getElem?_append_left hlt]; exact h1

theorem AtomG.call {w : W} (hw : w.Ok) {fe : FEnv} {j : Nat} (h : AtomG w fe j) (base : List Goal) :
    (On w.sig (kap w fe) base [w.s.atoms.getD j failG] ∧ Vs w fe [w.s.atoms.getD j failG]) ∧
    (On w.sig (kap w fe) base [.not [w.s.atoms.getD j failG]] ∧ Vs w fe [.not [w.s.atoms.getD j failG]]) := by
  obtain ⟨k, args, h1, h2, h3⟩ := h
  rw [Array.getD_eq_getD_getElem?, h1, Option.getD_some]
  have f := h3.fits
  have o := f.on hw h2 base
  have v := f.vars hw
  rw [realZs_snd] at o v
  refine ⟨⟨o, fun x hx => v x (by rwa [gvars_callDef] at hx)⟩, fun g hg => ?_, fun x hx => v x (by simpa [gvars, flatPos, goalVs, callDef] using hx)⟩
  simp only [flatPos, List.mem_singleton] at hg
  subst hg
  intro g hg
  rw [List.mem_singleton] at hg; subst hg
  exact ⟨_, _, rfl, o (callDef k args) (by rw [flatPos_callDef]; simp)⟩

theorem KRun.call {w : W} {fe : FEnv} {bd : Option (Nat × List QTerm)} {j : Nat} (h : AtomG w fe j) :
    KRun env w fe bd (.goal (.call j)) ∧ KRun env w fe bd (.goal (.ncall j)) := by
  refine ⟨fun w1 h1 le1 base _ => ?_, fun w1 h1 le1 base _ => ?_⟩
  · have : ((kform fe bd (.goal (.call j))).run env).run w1.s = ([w1.s.atoms.getD j failG], w1.s) := rfl
    refine (Run.same h1 this).post fun w2 gs _ _ q => ?_
    obtain ⟨rfl, rfl⟩ := q
    exact ((h.le le1).call h1 _).1
  · have : ((kform fe bd (.goal (.ncall j))).run env).run w1.s = ([.not [w1.s.atoms.getD j failG]], w1.s) := rfl
    refine (Run.same h1 this).post fun w2 gs _ _ q => ?_
    obtain ⟨rfl, rfl⟩ := q
    exact ((h.le le1).call h1 _).2

/-! ## Disjunctions and whole filters -/

theorem pairs_le {w w' : W} (h : W.Le w w') {fe : FEnv} (hf : FeOk w fe) : pairs w'.s fe = pairs w.s fe := by
  unfold pairs
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → l.flatMap (pairOf w'.s) = l.flatMap (pairOf w.s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      obtain ⟨x, n, _⟩ := hf.ent p (hl p (by simp))
      unfold pairOf
      rw [n.val, (n.le h).val]
  exact this fe fun _ h => h

/-- The binder of a disjunction carries the environment. -/
def BindG (w : W) (fe : FEnv) (bd : Option (Nat × List QTerm)) : Prop :=
  ∀ bj l, bd = some (bj, l) → l = (pairs w.s fe).map (·.2) ∧ Def w bj ((pairs w.s fe).map (·.1))

theorem flatPos_defCons (j : Nat) (args : List QTerm) (gs : List Goal) :
    flatPos (callDef j args :: gs) = callDef j args :: flatPos gs := by simp [flatPos, callDef]

theorem KRun.disj {w : W} {fe : FEnv} (hw : w.Ok) (hf : FeOk w fe) {bd : Option (Nat × List QTerm)} (hb : BindG w fe bd)
    {a b : KForm} (ha : KRun env w fe bd a) (hb' : KRun env w fe bd b) : KRun env w fe bd (.disj a b) := by
  intro w1 h1 le1 base _
  unfold kform
  split
  · rename_i bj l
    obtain ⟨rfl, d⟩ := hb bj l rfl
    have cov : ∀ w2, w2.Ok → W.Le w w2 → Cov w2 fe [callDef bj ((pairs w.s fe).map (·.2))] := fun w2 _ le2 => by
      have := cov_pairs (w := w2) (fe := fe) (j := bj) (by rw [pairs_le le2 hf]; exact d.le le2)
        (gs := [callDef bj ((pairs w2.s fe).map (·.2))]) (by rw [flatPos_callDef]; simp)
      rwa [pairs_le le2 hf] at this
    refine Run.bind (ha w1 h1 le1 _ (cov w1 h1 le1)) fun w2 ga h2 le2 q2 => ?_
    have le12 := le1.trans le2
    refine Run.bind (hb' w2 h2 le12 _ (cov w2 h2 le12)) fun w3 gb h3 le3 q3 => ?_
    have le13 := le12.trans le3
    have hf3 := hf.le hw h3 le13
    have fit : Fits w3 fe (pairs w.s fe) := by rw [← pairs_le le13 hf]; exact pairs_fits hf3 hf3.self
    have clause : ∀ gs, On w3.sig (kap w3 fe) ([callDef bj ((pairs w.s fe).map (·.2))] ++ gs) gs →
        ClauseG w3.sig ((pairs w.s fe).map (·.1)) ((pairs w.s fe).map (·.2)) (callDef bj ((pairs w.s fe).map (·.2)) :: gs) := by
      intro gs ho
      refine ClauseG.head h3 fit ((fit.on h3 (d.le le13) _).append ho) fun v b x h1 h2 _ => ?_
      exact (cov w3 h3 le13 v b x h1 h2).mono (fun _ _ h => h) (sub_left [_] gs)
    refine Run.bind (Run.newDef h3 _ fit.wf _ _ fun c hc => ?_) fun w4 j h4 le4 d4 => Run.pure h4 _ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact clause ga (q2.1.up h2 h3 le3 (Ext.refl _) q2.2 fun _ h => h)
      · exact clause gb q3.1
    · have le14 := le13.trans le4
      have hf4 := hf.le hw h4 le14
      have fit4 : Fits w4 fe (pairs w.s fe) := by rw [← pairs_le le14 hf]; exact pairs_fits hf4 hf4.self
      exact ⟨fit4.on h4 d4 _, fun x hx => fit4.vars h4 x (by rwa [gvars_callDef] at hx)⟩
  · exact Run.pure h1 _ ⟨on_failG, vs_failG⟩

/-- Both Kleene forms of a filter are guarded. -/
theorem KRun.TF {w : W} {fe : FEnv} (hw : w.Ok) (hf : FeOk w fe) {bd : Option (Nat × List QTerm)} (hb : BindG w fe bd) :
    ∀ e : Frontend.Expr, e.atomsAll (AtomG w fe) → KRun env w fe bd (Frontend.T e) ∧ KRun env w fe bd (Frontend.F e)
  | .cmp op a b, _ => by
    cases op <;>
      exact ⟨KRun.cmp hw hf a b _ _ (by simp) (by simp) _, KRun.cmp hw hf a b _ _ (by simp) (by simp) _⟩
  | .bound i, _ => ⟨KRun.flag hw hf i true, KRun.flag hw hf i false⟩
  | .not e, h => (KRun.TF hw hf hb e h).symm
  | .and a b, h =>
    have ha := KRun.TF hw hf hb a h.1
    have hb' := KRun.TF hw hf hb b h.2
    ⟨KRun.conj hw hf ha.1 hb'.1, KRun.disj hw hf hb ha.2 hb'.2⟩
  | .or a b, h =>
    have ha := KRun.TF hw hf hb a h.1
    have hb' := KRun.TF hw hf hb b h.2
    ⟨KRun.disj hw hf hb ha.1 hb'.1, KRun.conj hw hf ha.2 hb'.2⟩
  | .lit true, _ => ⟨KRun.top, KRun.bot⟩
  | .lit false, _ => ⟨KRun.bot, KRun.top⟩
  | .atom _, h => KRun.call h

theorem finishFilter_guard {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (φ : Option Frontend.Expr)
    (ha : ∀ e, φ = some e → e.atomsAll (AtomG w fe)) :
    Run env w (finishFilter pre acc fe φ) fun w1 gs => GR w1 pre gs fe := by
  have hf := g.eo
  cases φ with
  | none => unfold finishFilter; exact Run.pure hw _ g.done
  | some e =>
    unfold finishFilter
    dsimp only
    split
    · refine Run.bind (Run.envArgs hw hf) fun w0 l _ _ q0 => ?_
      obtain ⟨rfl, rfl⟩ := q0
      have fit : Fits w0 fe (pairs w0.s fe) := pairs_fits hf hf.self
      refine Run.bind (Run.newDef hw _ fit.wf _ _ fun c hc => ?_) fun w1 b h1 le1 d1 => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact g.close hw fit
      · have hf1 := hf.le hw h1 le1
        have ep := pairs_le le1 hf
        have fit1 : Fits w1 fe (pairs w0.s fe) := by rw [← ep]; exact pairs_fits hf1 hf1.self
        have cov : Cov w1 fe [callDef b ((pairs w0.s fe).map (·.2))] := by
          have := cov_pairs (w := w1) (fe := fe) (j := b) (by rw [ep]; exact d1)
            (gs := [callDef b ((pairs w1.s fe).map (·.2))]) (by rw [flatPos_callDef]; simp)
          rwa [ep] at this
        have bd : BindG w1 fe (some (b, (pairs w0.s fe).map (·.2))) := by
          intro bj l h; cases h; rw [ep]; exact ⟨rfl, d1⟩
        have k := (KRun.TF (env := env) h1 hf1 bd e (atomsAll_mono (fun j => AtomG.le le1) e (ha e rfl))).1
        refine Run.bind (k w1 h1 (W.Le.refl _) _ cov) fun w2 gs h2 le2 q2 => Run.pure h2 _ ?_
        have o1 := (fit1.on h1 d1 [callDef b ((pairs w0.s fe).map (·.2))])
        have v1 : Vs w1 fe [callDef b ((pairs w0.s fe).map (·.2))] := fun x hx => fit1.vars h1 x (by rwa [gvars_callDef] at hx)
        exact {
          eo := hf1.le h1 h2 le2
          on := (On.append (x := [_]) (o1.up h1 h2 le2 (Ext.refl _) v1 (sub_left [_] gs)) q2.1).mono (fun _ _ h => h) (sub_right pre _) fun _ _ => rfl
          vs := Vs.append (a := [_]) (fun x hx => (v1 x hx).le le2) q2.2
          cov := (cov.le h1 le2 hf1 fun y hy => sub_right pre _ y (sub_left [_] gs y hy)) }
    · have k := (KRun.TF (env := env) hw hf (bd := none) (by intro _ _ h; cases h) e (ha e rfl)).1
      refine Run.bind (k w hw (W.Le.refl _) _ g.done.cov) fun w2 gs h2 le2 q2 => Run.pure h2 _ ?_
      have s : ∀ y ∈ flatPos (pre ++ acc), y ∈ flatPos (pre ++ (acc ++ gs)) := by rw [← List.append_assoc]; exact sub_left _ _
      exact {
        eo := hf.le hw h2 le2
        on := (g.done.on.up hw h2 le2 (Ext.refl _) g.vs s).append (by rw [← List.append_assoc]; exact q2.1)
        vs := Vs.append (fun x hx => (g.vs x hx).le le2) q2.2
        cov := g.done.cov.le hw le2 hf s }

end Metastrudel.Frontend.Sparql
