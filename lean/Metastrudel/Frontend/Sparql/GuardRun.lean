import Metastrudel.Frontend.Sparql.GuardType
import Metastrudel.Frontend.Sparql.CoverAll

/-!
# Running the translator with layouts

`add-query-frontends-proofs` 1.4. A world `W` is a translator state with two facts chosen as the
translator runs: the kind of each value variable that belongs to no source variable, and the
layout of each definition. `Run env w m Q` says that `m` run from `w` ends in a later world with
the same facts about what was there, where every definition keeps its layout and `Q` holds. What
is known of an earlier world stays true (`W.Le`), so the proofs go forward without a frame rule.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

/-! ## Worlds -/

/-- The source variable of a value variable. -/
def nm (s : TS) (x : Nat) : Option String := (s.vars.find? (·.2 == x)).map (·.1)

structure W where
  s : TS
  U : Nat → VKind
  Sg : Nat → Sig

def Named (w : W) (v : String) (x : Nat) : Prop := List.lookup v w.s.vars = some x

/-- Definition `j` has layout `σ`. -/
def Def (w : W) (j : Nat) (σ : Sig) : Prop := j < w.s.defs.size ∧ w.Sg j = σ

def W.sig (w : W) : Sigs := fun p σ => ∃ j, p = ph j ∧ Def w j σ

/-- The layouts of the definitions before `j`: what the clauses of definition `j` may call. -/
def W.sigTo (w : W) (j : Nat) : Sigs := fun p σ => ∃ k, k < j ∧ p = ph k ∧ Def w k σ

theorem W.sigTo_sig {w : W} {j : Nat} : ∀ p σ, w.sigTo j p σ → w.sig p σ := fun _ _ ⟨k, _, e, d⟩ => ⟨k, e, d⟩

structure W.Ok (w : W) : Prop where
  tab : TableOk w.s
  bnd : ∀ v x, Named w v x → x < w.s.next
  inj : ∀ v v' x, Named w v x → Named w v' x → v = v'
  defs : ∀ (j : Nat) (d : PDef), w.s.defs[j]? = some d → (w.Sg j).Wf ∧ ∀ c ∈ d.clauses, ClauseG (w.sigTo j) (w.Sg j) c.1 c.2

structure W.Le (w w' : W) : Prop where
  grows : Grows w.s w'.s
  kind : ∀ x < w.s.next, w'.U x = w.U x
  lay : ∀ j < w.s.defs.size, w'.Sg j = w.Sg j
  old : ∀ v x, Named w' v x → x < w.s.next → Named w v x

theorem W.Le.refl (w : W) : W.Le w w := ⟨Grows.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h⟩

theorem W.Le.size {w w' : W} (h : W.Le w w') : w.s.defs.size ≤ w'.s.defs.size := by
  simpa using h.grows.defs.length_le

theorem W.Le.trans {a b c : W} (h : W.Le a b) (h' : W.Le b c) : W.Le a c :=
  ⟨h.grows.trans h'.grows, fun x hx => (h'.kind x (Nat.lt_of_lt_of_le hx h.grows.next)).trans (h.kind x hx),
    fun j hj => (h'.lay j (Nat.lt_of_lt_of_le hj h.size)).trans (h.lay j hj),
    fun v x n hx => h.old v x (h'.old v x n (Nat.lt_of_lt_of_le hx h.grows.next)) hx⟩

theorem Named.le {w w' : W} (h : W.Le w w') {v : String} {x : Nat} (n : Named w v x) : Named w' v x :=
  lookup_of_prefix _ h.grows.vars n

theorem Def.le {w w' : W} (h : W.Le w w') {j : Nat} {σ : Sig} (d : Def w j σ) : Def w' j σ :=
  ⟨Nat.lt_of_lt_of_le d.1 h.size, (h.lay j d.1).trans d.2⟩

theorem W.Le.sig {w w' : W} (h : W.Le w w') : ∀ p σ, w.sig p σ → w'.sig p σ :=
  fun _ _ ⟨j, e, d⟩ => ⟨j, e, d.le h⟩

theorem Def.sig {w : W} {j : Nat} {σ : Sig} (d : Def w j σ) : w.sig (ph j) σ := ⟨j, rfl, d⟩

theorem nm_iff {w : W} (hw : w.Ok) {x : Nat} {v : String} : nm w.s x = some v ↔ Named w v x := by
  constructor
  · intro h
    cases hf : w.s.vars.find? (·.2 == x) with
    | none => simp [nm, hf] at h
    | some p =>
      simp only [nm, hf, Option.map_some, Option.some.injEq] at h
      have hp : p.2 = x := by simpa using List.find?_some hf
      have := lookup_of_mem p.1 p.2 _ hw.tab (List.mem_of_find?_eq_some hf)
      rw [← h, ← hp]; exact this
  · intro h
    cases hf : w.s.vars.find? (·.2 == x) with
    | none =>
      have := List.find?_eq_none.mp hf _ (lookup_mem _ _ _ h)
      simp at this
    | some p =>
      have hp : p.2 = x := by simpa using List.find?_some hf
      have := lookup_of_mem p.1 p.2 _ hw.tab (List.mem_of_find?_eq_some hf)
      rw [hp] at this
      simp only [nm, hf, Option.map_some, Option.some.injEq]
      exact hw.inj _ _ _ this h

theorem nm_le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {x : Nat} (hx : x < w.s.next) : nm w'.s x = nm w.s x := by
  cases e : nm w.s x with
  | some v => exact (nm_iff hw').mpr (((nm_iff hw).mp e).le h)
  | none =>
    cases e' : nm w'.s x with
    | none => rfl
    | some v => rw [(nm_iff hw).mpr (h.old _ _ ((nm_iff hw').mp e') hx)] at e; cases e

/-- `x` belongs to no source variable and has kind `k`. -/
structure Fr (w : W) (x : Nat) (k : VKind) : Prop where
  lt : x < w.s.next
  un : nm w.s x = none
  kd : w.U x = k

theorem Fr.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {x : Nat} {k : VKind} (f : Fr w x k) : Fr w' x k :=
  ⟨Nat.lt_of_lt_of_le f.lt h.grows.next, (nm_le hw hw' h f.lt).trans f.un, (h.kind x f.lt).trans f.kd⟩

/-- The kind of a value variable where the environment `fe` holds. -/
def kap (w : W) (fe : FEnv) (x : Nat) : VKind :=
  match nm w.s x with
  | some v => match List.lookup v fe with
    | some f => if f == tt then .real else .opt
    | none => .real
  | none => w.U x

theorem kap_le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') (fe : FEnv) {x : Nat} (hx : x < w.s.next) :
    kap w' fe x = kap w fe x := by
  unfold kap; rw [nm_le hw hw' h hx, h.kind x hx]

theorem kap_fr {w : W} {fe : FEnv} {x : Nat} {k : VKind} (f : Fr w x k) : kap w fe x = k := by
  unfold kap; rw [f.un]; exact f.kd

theorem kap_named {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x : Nat} (n : Named w v x) :
    kap w fe x = match List.lookup v fe with
      | some f => if f == tt then .real else .opt
      | none => .real := by
  unfold kap; rw [(nm_iff hw).mpr n]

theorem var_ne_tt (b : Nat) : ((.var b : QTerm) == tt) = false := by simp [tt]

theorem kap_tt {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x : Nat} (n : Named w v x) (h : List.lookup v fe = some tt) :
    kap w fe x = .real := by rw [kap_named hw n, h]; simp

theorem kap_none {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x : Nat} (n : Named w v x) (h : List.lookup v fe = none) :
    kap w fe x = .real := by rw [kap_named hw n, h]

theorem kap_opt {w : W} (hw : w.Ok) {fe : FEnv} {v : String} {x b : Nat} (n : Named w v x)
    (h : List.lookup v fe = some (.var b)) : kap w fe x = .opt := by rw [kap_named hw n, h]; simp [tt]

/-! ## Rules -/

def Run {α : Type} (env : Env) (w : W) (m : TM α) (Q : W → α → Prop) : Prop :=
  ∃ U Sg, (W.mk ((m.run env).run w.s).2 U Sg).Ok ∧ W.Le w ⟨((m.run env).run w.s).2, U, Sg⟩ ∧
    Q ⟨((m.run env).run w.s).2, U, Sg⟩ ((m.run env).run w.s).1

variable {env : Env}

theorem Run.pure {α : Type} {w : W} (hw : w.Ok) (a : α) {Q : W → α → Prop} (h : Q w a) : Run env w (pure a : TM α) Q :=
  ⟨w.U, w.Sg, hw, W.Le.refl w, h⟩

theorem Run.bind {α β : Type} {w : W} {m : TM α} {f : α → TM β} {Q : W → α → Prop} {R : W → β → Prop}
    (hm : Run env w m Q) (hf : ∀ w1 a, w1.Ok → W.Le w w1 → Q w1 a → Run env w1 (f a) R) : Run env w (m >>= f) R := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := hm
  obtain ⟨U', Sg', h4, h5, h6⟩ := hf _ _ h1 h2 h3
  exact ⟨U', Sg', h4, h2.trans h5, h6⟩

theorem Run.post {α : Type} {w : W} {m : TM α} {Q R : W → α → Prop} (hm : Run env w m Q)
    (h : ∀ w1 a, w1.Ok → W.Le w w1 → Q w1 a → R w1 a) : Run env w m R := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := hm
  exact ⟨U, Sg, h1, h2, h _ _ h1 h2 h3⟩

/-- A loop that never stops early, with what it has visited. -/
theorem Run.forIn {α β : Type} (f : α → β → TM (ForInStep β)) (I : List α → W → β → Prop) :
    ∀ (xs done : List α) (w : W) (b : β), w.Ok → I done w b →
      (∀ w1 d a b, w1.Ok → W.Le w w1 → (∃ r, done ++ xs = d ++ a :: r) → I d w1 b →
        Run env w1 (f a b) fun w2 r => ∃ b', r = .yield b' ∧ I (d ++ [a]) w2 b') →
      Run env w (ForIn.forIn xs b f) (I (done ++ xs))
  | [], done, w, b, hw, hi, _ => by rw [List.forIn_nil, List.append_nil]; exact Run.pure hw _ hi
  | a :: xs, done, w, b, hw, hi, h => by
    rw [List.forIn_cons]
    refine Run.bind (h w done a b hw (W.Le.refl w) ⟨xs, rfl⟩ hi) fun w1 r hw1 le hr => ?_
    obtain ⟨b', rfl, hi'⟩ := hr
    have := Run.forIn f I xs (done ++ [a]) w1 b' hw1 hi' fun w2 d x c h2 le2 hd hi2 =>
      h w2 d x c h2 (le.trans le2) (by simpa [List.append_assoc] using hd) hi2
    simpa [List.append_assoc] using this

theorem Run.mapM {α β : Type} (f : α → TM β) (I : List α → W → List β → Prop) :
    ∀ (xs done : List α) (w : W) (bs : List β), w.Ok → I done w bs →
      (∀ w1 d a bs, w1.Ok → W.Le w w1 → a ∈ xs → I d w1 bs → Run env w1 (f a) fun w2 b => I (d ++ [a]) w2 (bs ++ [b])) →
      Run env w (xs.mapM f) (fun w1 r => I (done ++ xs) w1 (bs ++ r))
  | [], done, w, bs, hw, hi, _ => by rw [List.mapM_nil]; exact Run.pure hw _ (by simpa using hi)
  | a :: xs, done, w, bs, hw, hi, h => by
    rw [List.mapM_cons]
    refine Run.bind (h w done a bs hw (W.Le.refl w) (by simp) hi) fun w1 b hw1 le hr => ?_
    have := Run.mapM f I xs (done ++ [a]) w1 (bs ++ [b]) hw1 hr fun w2 d x c h2 le2 hd hi2 =>
      h w2 d x c h2 (le.trans le2) (List.mem_cons_of_mem _ hd) hi2
    exact Run.bind this fun w2 r hw2 _ hr => Run.pure hw2 _ (by simpa [List.append_assoc] using hr)

/-! ## Primitives -/

theorem Run.fresh {w : W} (hw : w.Ok) (k : VKind) : Run env w fresh fun w1 i => Fr w1 i k ∧ w.s.next ≤ i := by
  have sv : ∀ v x, Named w v x → x ≠ w.s.next := fun v x h => Nat.ne_of_lt (hw.bnd v x h)
  refine ⟨fun x => if x = w.s.next then k else w.U x, w.Sg, ⟨hw.tab, fun v x h => Nat.lt_succ_of_lt (hw.bnd v x h), hw.inj, hw.defs⟩,
    ⟨Preserves.fresh env w.s, fun x hx => by simp [Nat.ne_of_lt hx], fun _ _ => rfl, fun _ _ h _ => h⟩, ⟨Nat.lt_succ_self _, ?_, by simp [run_fresh]⟩, Nat.le_refl _⟩
  show nm w.s w.s.next = none
  cases e : nm w.s w.s.next with
  | none => rfl
  | some v => exact absurd rfl (sv _ _ ((nm_iff hw).mp e))

theorem Run.varOf {w : W} (hw : w.Ok) (v : String) : Run env w (varOf v) fun w1 x => Named w1 v x := by
  have g := pres_varOf v env w.s
  have r := varOf_run v env w.s
  have e : ((Sparql.varOf v).run env).run w.s = match List.lookup v w.s.vars with
      | some i => (i, w.s)
      | none => (w.s.next, { w.s with
          next := w.s.next + 1, vars := w.s.vars ++ [(v, w.s.next)],
          display := if isBlank v then w.s.display else w.s.display ++ [(w.s.next, v)] }) := by
    show (((get : TM TS) >>= _).run env).run w.s = _
    cases h : List.lookup v w.s.vars <;> simp only [run_bind, run_get, h] <;> rfl
  unfold Run
  rw [e] at g r ⊢
  cases h : List.lookup v w.s.vars with
  | some i => exact ⟨w.U, w.Sg, hw, W.Le.refl w, h⟩
  | none =>
    simp only [h] at g r ⊢
    have look : ∀ (u : String) (x : Nat), List.lookup u (w.s.vars ++ [(v, w.s.next)]) = some x →
        List.lookup u w.s.vars = some x ∨ (u = v ∧ x = w.s.next) := by
      intro u x hu
      cases hl : List.lookup u w.s.vars with
      | some y =>
        rw [lookup_of_prefix u (List.prefix_append _ _) hl] at hu
        exact Or.inl hu
      | none =>
        by_cases huv : u = v
        · subst huv
          rw [lookup_append_none u _ _ hl] at hu
          exact Or.inr ⟨rfl, (Option.some.inj hu).symm⟩
        · exfalso
          have := lookup_mem _ _ _ hu
          rcases List.mem_append.mp this with m | m
          · exact not_mem_of_lookup_none _ _ hl (List.mem_map.mpr ⟨_, m, rfl⟩)
          · simp at m; exact huv m.1
    refine ⟨w.U, w.Sg, ⟨g.table hw.tab, fun u x hu => ?_, fun u u' x hu hu' => ?_, hw.defs⟩,
      ⟨g, fun _ _ => rfl, fun _ _ => rfl, fun u x hu hx => ?_⟩, r.1⟩
    · rcases look u x hu with hu | ⟨_, rfl⟩
      · exact Nat.lt_succ_of_lt (hw.bnd _ _ hu)
      · exact Nat.lt_succ_self _
    · rcases look u x hu with k | ⟨e1, e2⟩ <;> rcases look u' _ hu' with k' | ⟨e3, e4⟩
      · exact hw.inj _ _ _ k k'
      · have := hw.bnd _ _ k; omega
      · have := hw.bnd _ _ k'; omega
      · exact e1.trans e3.symm
    · rcases look u x hu with hu | ⟨_, rfl⟩
      · exact hu
      · exact absurd hx (Nat.lt_irrefl _)

theorem Run.iriId {w : W} (hw : w.Ok) (i : String) : Run env w (iriId i) fun _ _ => True := by
  unfold Sparql.iriId
  refine Run.bind (Q := fun _ _ => True) (m := (read : TM Env)) ⟨w.U, w.Sg, hw, W.Le.refl w, trivial⟩ fun w1 e hw1 _ _ => ?_
  split <;> exact Run.pure hw1 _ trivial

/-- A new definition gets the layout `σ` when its clauses keep it. -/
theorem Run.newDef {w : W} (hw : w.Ok) (σ : Sig) (hσ : σ.Wf) (cs : List (List QTerm × List Goal)) (n : Nat)
    (h : ∀ c ∈ cs, ClauseG w.sig σ c.1 c.2) : Run env w (newDef cs n) fun w1 j => Def w1 j σ := by
  let w' : W := ⟨((Sparql.newDef cs n).run env |>.run w.s).2, w.U, fun j => if j = w.s.defs.size then σ else w.Sg j⟩
  have hs : w'.s.defs = w.s.defs.push ⟨cs, n⟩ := rfl
  have le : W.Le w w' := ⟨Preserves.newDef cs n env w.s, fun _ _ => rfl,
    fun j hj => by show (if _ then _ else _) = _; rw [if_neg (Nat.ne_of_lt hj)], fun _ _ h _ => h⟩
  refine ⟨w'.U, w'.Sg, ⟨hw.tab, hw.bnd, hw.inj, fun j d hd => ?_⟩, le, ?_, ?_⟩
  · have hd : (w.s.defs.push ⟨cs, n⟩)[j]? = some d := hd
    rw [Array.getElem?_push] at hd
    split at hd
    · rename_i e
      cases hd
      have e' : w'.Sg j = σ := if_pos e
      show (w'.Sg j).Wf ∧ ∀ c ∈ cs, ClauseG (w'.sigTo j) (w'.Sg j) c.1 c.2
      rw [e']
      exact ⟨hσ, fun c hc => (h c hc).mono fun p τ ⟨k, hk, d⟩ => ⟨k, e ▸ d.1, hk, d.le le⟩⟩
    · rename_i e
      obtain ⟨h1, h2⟩ := hw.defs j d hd
      have e' : w'.Sg j = w.Sg j := if_neg e
      show (w'.Sg j).Wf ∧ ∀ c ∈ d.clauses, ClauseG (w'.sigTo j) (w'.Sg j) c.1 c.2
      rw [e']
      exact ⟨h1, fun c hc => (h2 c hc).mono fun p τ ⟨k, hj, hk, d⟩ => ⟨k, hj, hk, d.le le⟩⟩
  · show w.s.defs.size < (w.s.defs.push _).size
    simp
  · exact if_pos rfl

end Metastrudel.Frontend.Sparql
