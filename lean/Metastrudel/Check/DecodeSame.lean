import Metastrudel.Codec

/-!
# Decoding depends on the Elements it reads, not on the size of the graph

Task 2.2 of `prove-checker-invariants`. The recursive decoders take fuel from the length of the
Element list, so two lists with the same clauses do not decode alike by definition. `Imp a b` says
that `b` succeeds with the value of `a` whenever `a` succeeds. One congruence step (`step`) gives
monotonicity in fuel and depth, the transfer between two contexts that read the same nodes, and,
since the set of nodes that decode within `n` steps grows with `n` and is fixed once it stops
growing, that `|g| + 1` steps are enough (`fuel_enough`).
-/
namespace Metastrudel.Query
namespace Same

def Imp {ε ε' α : Type} (a : Except ε α) (b : Except ε' α) : Prop := ∀ v, a = .ok v → b = .ok v

theorem Imp.refl {ε α : Type} (a : Except ε α) : Imp a a := fun _ h => h
theorem Imp.trans {ε ε' ε'' α : Type} {a : Except ε α} {b : Except ε' α} {c : Except ε'' α} (h : Imp a b)
    (h' : Imp b c) : Imp a c := fun v hv => h' v (h v hv)
theorem Imp.error {ε ε' α : Type} (e : ε) (b : Except ε' α) : Imp (.error e : Except ε α) b := fun _ h => by cases h
theorem Imp.throw {ε ε' α : Type} (e : ε) (b : Except ε' α) : Imp (throw e : Except ε α) b := fun _ h => by cases h

theorem Imp.bind {ε α β : Type} {a b : Except ε α} {f g : α → Except ε β} (h : Imp a b)
    (hf : ∀ x, Imp (f x) (g x)) : Imp (a >>= f) (b >>= g) := by
  intro v hv
  obtain ⟨x, hx, hfx⟩ := bind_eq_ok hv
  rw [h x hx]; exact hf x v hfx

theorem Imp.mapM {ε α β : Type} {f g : α → Except ε β} (h : ∀ x, Imp (f x) (g x)) :
    ∀ l : List α, Imp (l.mapM f) (l.mapM g)
  | [] => by simp only [List.mapM_nil]; exact Imp.refl _
  | a :: l => by
    simp only [List.mapM_cons]
    exact Imp.bind (h a) fun _ => Imp.bind (Imp.mapM h l) fun _ => Imp.refl _

/-- Two contexts read alike. -/
def ReadImp (c c' : Ctx) : Prop := ∀ p p' x ts, Imp (c.read p x ts) (c'.read p' x ts)

variable {c c' : Ctx}

theorem decVar_imp (h : ReadImp c c') (p p' x : Id) : Imp (decVar c p x) (decVar c' p' x) := by
  unfold decVar
  exact Imp.bind (h _ _ _ _) fun _ => Imp.refl _

theorem decSlot_imp (h : ReadImp c c') (p : Id) (b : Bool) : ∀ o, Imp (decSlot c p b o) (decSlot c' p b o)
  | .val v => by simp only [decSlot]; exact Imp.refl _
  | .ref y => by
    simp only [decSlot]
    exact Imp.bind (h _ _ _ _) fun _ => Imp.refl _

theorem decOptSlot_imp (h : ReadImp c c') (x t : Id) (b : Bool) (es : List KeyEntry) :
    Imp (decOptSlot c x t b es) (decOptSlot c' x t b es) := by
  unfold decOptSlot
  refine Imp.bind (Imp.refl _) fun o => ?_
  cases o with
  | none => exact Imp.refl _
  | some o => exact Imp.bind (decSlot_imp h _ _ _) fun _ => Imp.refl _

theorem decMatch_imp (h : ReadImp c c') (x : Id) (es : List KeyEntry) : Imp (decMatch c x es) (decMatch c' x es) := by
  unfold decMatch
  refine Imp.bind (decOptSlot_imp h _ _ _ _) fun ty => Imp.bind (decOptSlot_imp h _ _ _ _) fun isa => ?_
  split
  · exact Imp.throw _ _
  · refine Imp.bind (Imp.refl _) fun o => ?_
    have J : ∀ shape : Option Shape, Imp
        (do
          let i ← decOptSlot c x Q.id_ false es
          let ho ← decOptSlot c x Q.home_ false es
          let su ← decOptSlot c x Q.subject false es
          let ob ← decOptSlot c x Q.object true es
          pure ({ id := i, home := ho, ty := ty.or isa, subject := su, object := ob,
                  withSubtypes := isa.isSome, shape := shape } : MatchPat))
        (do
          let i ← decOptSlot c' x Q.id_ false es
          let ho ← decOptSlot c' x Q.home_ false es
          let su ← decOptSlot c' x Q.subject false es
          let ob ← decOptSlot c' x Q.object true es
          pure ({ id := i, home := ho, ty := ty.or isa, subject := su, object := ob,
                  withSubtypes := isa.isSome, shape := shape } : MatchPat)) := fun shape =>
      Imp.bind (decOptSlot_imp h _ _ _ _) fun _ => Imp.bind (decOptSlot_imp h _ _ _ _) fun _ =>
        Imp.bind (decOptSlot_imp h _ _ _ _) fun _ => Imp.bind (decOptSlot_imp h _ _ _ _) fun _ => Imp.refl _
    rcases o with _ | s | v
    · exact Imp.bind (Imp.refl _) J
    · dsimp only
      split
      · exact Imp.bind (Imp.refl _) J
      split
      · exact Imp.bind (Imp.refl _) J
      · exact Imp.bind (Imp.refl _) J
    · exact Imp.bind (Imp.refl _) J

/-- Everything that decodes in `c` with fuel `f` and depth `d` decodes in `c'` with `f'` and `d'`. -/
structure H (c c' : Ctx) (f d f' d' : Nat) : Prop where
  term : ∀ p p' t, Imp (decTerm c f d p t) (decTerm c' f' d' p' t)
  goal : ∀ p p' x, Imp (decGoal c f d p x) (decGoal c' f' d' p' x)
  clause : ∀ p p' x t, (t = Q.Clause ∨ t = Q.HypClause) → Imp (decClauseNode c f d p x t) (decClauseNode c' f' d' p' x t)

theorem H.trans {c'' : Ctx} {f d f' d' f'' d''} (h : H c c' f d f' d') (h' : H c' c'' f' d' f'' d'') :
    H c c'' f d f'' d'' :=
  ⟨fun p _ t => (h.term p p t).trans (h'.term _ _ _), fun p _ x => (h.goal p p x).trans (h'.goal _ _ _),
   fun p _ x t ht => (h.clause p p x t ht).trans (h'.clause _ _ _ _ ht)⟩

theorem H.zero (d f' d' : Nat) : H c c' 0 d f' d' :=
  ⟨fun _ _ _ => by rw [decTerm]; exact Imp.throw _ _, fun _ _ _ => by rw [decGoal]; exact Imp.throw _ _,
   fun _ _ _ _ _ => by rw [decClauseNode]; exact Imp.throw _ _⟩

theorem H.zero_d (f f' d' : Nat) : H c c' f 0 f' d' := by
  cases f with
  | zero => exact H.zero _ _ _
  | succ f =>
    exact ⟨fun _ _ _ => by rw [decTerm]; exact Imp.throw _ _, fun _ _ _ => by rw [decGoal]; exact Imp.throw _ _,
      fun _ _ _ _ _ => by rw [decClauseNode]; exact Imp.throw _ _⟩

/-- One round of decoding. -/
theorem step (hr : ReadImp c c') {f d f' d' : Nat} (h : H c c' f d f' d') : H c c' (f + 1) (d + 1) (f' + 1) (d' + 1) := by
  refine ⟨fun p p' t => ?_, fun p p' x => ?_, fun p p' x t _ => ?_⟩
  · cases t with
    | val v =>
      simp only [decTerm]; split
      · exact Imp.refl _
      · exact Imp.throw _ _
    | ref x =>
      simp only [decTerm]
      refine Imp.bind (hr _ _ _ _) fun ⟨t, es⟩ => ?_
      dsimp only
      split
      · exact Imp.refl _
      split
      · exact Imp.refl _
      split
      · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ =>
          Imp.bind (Imp.mapM (fun _ => h.term _ _ _) _) fun _ => Imp.refl _
      · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (decVar_imp hr _ _ _) fun _ =>
          Imp.bind (Imp.refl _) fun _ => Imp.bind (h.term _ _ _) fun _ => Imp.refl _
  · simp only [decGoal]
    have hgs : ∀ (y : Id) (os : List Metastrudel.Term),
        Imp (os.mapM fun o => do decGoal c f d y (← refOf y o)) (os.mapM fun o => do decGoal c' f' d' y (← refOf y o)) :=
      fun y os => Imp.mapM (fun _ => Imp.bind (Imp.refl _) fun _ => h.goal _ _ _) os
    refine Imp.bind (hr _ _ _ _) fun ⟨t, es⟩ => ?_
    dsimp only
    split
    · exact Imp.bind (decMatch_imp hr _ _) fun _ => Imp.refl _
    split
    · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ =>
        Imp.bind (Imp.mapM (fun _ => h.term _ _ _) _) fun _ => Imp.refl _
    split
    · refine Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ =>
        Imp.bind (Imp.refl _) fun _ => ?_
      refine Imp.bind (hr _ _ _ _) fun _ => Imp.bind (hr _ _ _ _) fun _ => ?_
      exact Imp.bind (Imp.refl _) fun _ => Imp.bind (hgs _ _) fun _ => Imp.bind (Imp.refl _) fun _ =>
        Imp.bind (hgs _ _) fun _ => Imp.refl _
    refine Imp.bind (Imp.refl _) fun _ => Imp.bind (hgs _ _) fun _ => ?_
    split
    · exact Imp.refl _
    split
    · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (decVar_imp hr _ _ _) fun _ => Imp.refl _
    split
    · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (decVar_imp hr _ _ _) fun _ => Imp.refl _
    split
    · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.mapM (fun _ => Imp.bind (Imp.refl _) fun _ => h.clause _ _ _ _ (.inr rfl)) _)
        fun _ => Imp.refl _
    · exact Imp.bind (Imp.refl _) fun _ => Imp.bind (decSlot_imp hr _ _ _) fun _ => Imp.refl _
  · simp only [decClauseNode]
    refine Imp.bind (hr _ _ _ _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => ?_
    refine Imp.bind (hr _ _ _ _) fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ => ?_
    refine Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.mapM (fun _ => h.term _ _ _) _) fun _ => ?_
    exact Imp.bind (Imp.refl _) fun _ =>
      Imp.bind (Imp.mapM (fun _ => Imp.bind (Imp.refl _) fun _ => h.goal _ _ _) _) fun _ => Imp.refl _

/-- More fuel and more depth keep every success. -/
theorem mono (hr : ReadImp c c') : ∀ {f d f' d' : Nat}, f ≤ f' → d ≤ d' → H c c' f d f' d'
  | 0, _, _, _, _, _ => H.zero _ _ _
  | _ + 1, 0, _, _, _, _ => H.zero_d _ _ _
  | f + 1, d + 1, f' + 1, d' + 1, hf, hd => step hr (mono hr (by omega) (by omega))

/-- Fuel and depth shrink together, so only the smaller one counts. -/
theorem to_min (hr : ReadImp c c') : ∀ f d : Nat, H c c' f d (min f d) (min f d)
  | 0, _ => H.zero _ _ _
  | _ + 1, 0 => H.zero_d _ _ _
  | f + 1, d + 1 => by
    rw [show min (f + 1) (d + 1) = min f d + 1 by omega]; exact step hr (to_min hr f d)

/-! ## Enough fuel -/

theorem readImp_self (c : Ctx) : ReadImp c c := by
  intro p p' x ts v h
  unfold Ctx.read readNode at h ⊢
  cases hf : findEl c.g x with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; dsimp only at h ⊢
    by_cases ht : ts.contains e.type = true
    · rw [if_pos ht] at h ⊢; exact h
    · rw [if_neg ht] at h; cases h

theorem read_type {c : Ctx} {p x : Id} {ts : List Id} {v : Id × List KeyEntry} (h : c.read p x ts = .ok v) :
    ∃ e, findEl c.g x = some e ∧ e.type ∈ ts := by
  unfold Ctx.read readNode at h
  cases hf : findEl c.g x with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; dsimp only at h
    by_cases ht : ts.contains e.type = true
    · exact ⟨e, rfl, List.contains_iff_mem.1 ht⟩
    · rw [if_neg ht] at h; cases h

/-- The three kinds of recursive node, with the clause type. -/
inductive Kind | term | goal | clause (t : Id)

def Kind.types : Kind → List Id
  | .term => [Q.Var, Q.Const, Q.App, Q.Lam]
  | .goal => goalTypes
  | .clause t => [t]

/-- `x` decodes as a node of kind `k` with fuel and depth `n`. -/
def Dec (c : Ctx) (n : Nat) : Kind → Id → Prop
  | .term, x => ∃ p v, decTerm c n n p (.ref x) = .ok v
  | .goal, x => ∃ p v, decGoal c n n p x = .ok v
  | .clause t, x => (t = Q.Clause ∨ t = Q.HypClause) ∧ ∃ p v, decClauseNode c n n p x t = .ok v

theorem Dec.typed {c : Ctx} : ∀ {n : Nat} {k : Kind} {x : Id}, Dec c n k x → ∃ e, findEl c.g x = some e ∧ e.type ∈ k.types
  | 0, .term, _, ⟨_, _, h⟩ => by rw [decTerm] at h; cases h
  | 0, .goal, _, ⟨_, _, h⟩ => by rw [decGoal] at h; cases h
  | 0, .clause _, _, ⟨_, _, _, h⟩ => by rw [decClauseNode] at h; cases h
  | _ + 1, .term, _, ⟨_, _, h⟩ => by
    simp only [decTerm] at h; obtain ⟨_, h, -⟩ := bind_eq_ok h; exact read_type h
  | _ + 1, .goal, _, ⟨_, _, h⟩ => by
    simp only [decGoal] at h; obtain ⟨_, h, -⟩ := bind_eq_ok h; exact read_type h
  | _ + 1, .clause _, _, ⟨_, _, _, h⟩ => by
    simp only [decClauseNode] at h; obtain ⟨_, h, -⟩ := bind_eq_ok h; exact read_type h

theorem Dec.mono {c : Ctx} {n m : Nat} (hnm : n ≤ m) {k : Kind} {x : Id} (h : Dec c n k x) : Dec c m k x := by
  have hm := Same.mono (readImp_self c) hnm hnm
  cases k with
  | term => obtain ⟨p, v, h⟩ := h; exact ⟨p, v, hm.term p p _ v h⟩
  | goal => obtain ⟨p, v, h⟩ := h; exact ⟨p, v, hm.goal p p _ v h⟩
  | clause t => obtain ⟨ht, p, v, h⟩ := h; exact ⟨ht, p, v, hm.clause p p _ _ ht v h⟩

/-- An Element has at most one kind. -/
theorem kind_unique {k k' : Kind} (hk : ∀ t, k = .clause t → t = Q.Clause ∨ t = Q.HypClause)
    (hk' : ∀ t, k' = .clause t → t = Q.Clause ∨ t = Q.HypClause) {t : Id} (h : t ∈ k.types) (h' : t ∈ k'.types) :
    k = k' := by
  have d1 : ∀ t ∈ ([Q.Var, Q.Const, Q.App, Q.Lam] : List Id), t ∉ goalTypes ∧ t ≠ Q.Clause ∧ t ≠ Q.HypClause := by decide
  have d2 : ∀ t ∈ goalTypes, t ≠ Q.Clause ∧ t ≠ Q.HypClause := by decide
  cases k <;> cases k' <;> simp only [Kind.types] at h h'
  · rfl
  · exact absurd h' (d1 t h).1
  · rename_i u; have hu := hk' u rfl; simp only [List.mem_singleton] at h'; subst h'
    exact absurd hu (by have := d1 t h; simp [this.2])
  · exact absurd h (d1 t h').1
  · rfl
  · rename_i u; have hu := hk' u rfl; simp only [List.mem_singleton] at h'; subst h'
    exact absurd hu (by have := d2 t h; simp [this])
  · rename_i u; have hu := hk u rfl; simp only [List.mem_singleton] at h; subst h
    exact absurd hu (by have := d1 t h'; simp [this.2])
  · rename_i u; have hu := hk u rfl; simp only [List.mem_singleton] at h; subst h
    exact absurd hu (by have := d2 t h'; simp [this])
  · simp only [List.mem_singleton] at h h'; rw [← h, ← h']

/-- If every node that decodes with `n + 1` decodes with `n`, whatever its kind there, then
decoding with `n + 1` gives nothing new. -/
theorem stable_of {c : Ctx} {n : Nat} (hn : 1 ≤ n)
    (h : ∀ k x, Dec c (n + 1) k x → ∃ k', Dec c n k' x) : H c c (n + 1) (n + 1) n n := by
  have hm := Same.mono (readImp_self c) (Nat.le_succ n) (Nat.le_succ n)
  have hs := Same.mono (readImp_self c) (Nat.le_refl n) (Nat.le_refl n)
  have same : ∀ k x, Dec c (n + 1) k x → Dec c n k x := by
    intro k x hd
    obtain ⟨k', hd'⟩ := h k x hd
    obtain ⟨e, he, ht⟩ := hd.typed
    obtain ⟨e', he', ht'⟩ := hd'.typed
    rw [he] at he'; cases he'
    have : k = k' := kind_unique (fun t hk => by subst hk; exact hd.1) (fun t hk => by subst hk; exact hd'.1) ht ht'
    exact this ▸ hd'
  refine ⟨fun p p' t v hv => ?_, fun p p' x v hv => ?_, fun p p' x t ht v hv => ?_⟩
  · cases t with
    | val w =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [decTerm] at hv ⊢
      split at hv
      · rename_i hb; rw [if_pos hb]; exact hv
      · cases hv
    | ref x =>
      obtain ⟨p0, v', h'⟩ := same .term x ⟨p, v, hv⟩
      have h1 := hm.term p0 p _ v' h'
      rw [hv] at h1; cases h1
      exact hs.term p0 p' _ v h'
  · obtain ⟨p0, v', h'⟩ := same .goal x ⟨p, v, hv⟩
    have h1 := hm.goal p0 p _ v' h'
    rw [hv] at h1; cases h1
    exact hs.goal p0 p' _ v h'
  · obtain ⟨-, p0, v', h'⟩ := same (.clause t) x ⟨ht, p, v, hv⟩
    have h1 := hm.clause p0 p _ _ ht v' h'
    rw [hv] at h1; cases h1
    exact hs.clause p0 p' _ _ ht v h'

open Classical in
/-- The Elements that decode with fuel and depth `n`. -/
noncomputable def good (c : Ctx) (n : Nat) : List Element := c.g.filter fun e => decide (∃ k, Dec c n k e.id)

theorem exists_stable (c : Ctx) : ∃ n, 1 ≤ n ∧ n ≤ c.g.length + 1 ∧ H c c (n + 1) (n + 1) n n := by
  classical
  refine Classical.byContradiction fun hno => ?_
  have grow : ∀ n, 1 ≤ n → n ≤ c.g.length + 1 → (good c n).length < (good c (n + 1)).length := by
    intro n h1 h2
    have hw : ∃ k x, Dec c (n + 1) k x ∧ ¬ ∃ k', Dec c n k' x := by
      refine Classical.byContradiction fun hw => hno ⟨n, h1, h2, stable_of h1 fun k x hd => ?_⟩
      exact Classical.byContradiction fun hk => hw ⟨k, x, hd, hk⟩
    obtain ⟨k, x, hd, hnd⟩ := hw
    obtain ⟨e, he, -⟩ := hd.typed
    have hem : e ∈ c.g := List.mem_of_find?_eq_some he
    have hid : e.id = x := by simpa using List.find?_some he
    have hsub : good c n = (good c (n + 1)).filter fun e => decide (∃ k, Dec c n k e.id) := by
      unfold good
      rw [List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      by_cases h : ∃ k, Dec c n k e.id
      · have h' : ∃ k, Dec c (n + 1) k e.id := h.imp fun _ h => h.mono (Nat.le_succ n)
        simp [h, h']
      · simp [h]
    rw [hsub, List.length_filter_lt_length_iff_exists]
    exact ⟨e, List.mem_filter.2 ⟨hem, by rw [hid]; simpa using ⟨k, hd⟩⟩, by rw [hid]; simpa using hnd⟩
  have count : ∀ n, n ≤ c.g.length + 1 → n ≤ (good c (n + 1)).length := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih => intro hn; have h1 := ih (by omega); have h2 := grow (n + 1) (by omega) hn; omega
  have h1 := count (c.g.length + 1) (Nat.le_refl _)
  have h2 : (good c (c.g.length + 1 + 1)).length ≤ c.g.length := List.length_filter_le _ _
  omega

/-- `|g| + 1` fuel decodes whatever any fuel decodes. -/
theorem fuel_enough (c : Ctx) (f d : Nat) : H c c f d (c.g.length + 1) d := by
  have hr := readImp_self c
  obtain ⟨n, h1, h2, hst⟩ := exists_stable c
  have one : ∀ j, H c c (n + j + 1) (n + j + 1) (n + j) (n + j) := by
    intro j
    induction j with
    | zero => exact hst
    | succ j ih => exact step hr ih
  have all : ∀ j, H c c (n + j) (n + j) n n := by
    intro j
    induction j with
    | zero => exact Same.mono hr (Nat.le_refl _) (Nat.le_refl _)
    | succ j ih => exact (one j).trans ih
  have hm := to_min hr f d
  by_cases hle : min f d ≤ c.g.length + 1
  · exact hm.trans (Same.mono hr hle (Nat.min_le_right _ _))
  · have := all (min f d - n)
    rw [show n + (min f d - n) = min f d by omega] at this
    exact hm.trans (this.trans (Same.mono hr h2 (by omega)))

/-- Two contexts that read alike decode alike, each with the fuel its own list gives. -/
theorem decode_same {c c' : Ctx} (hr : ReadImp c c') (d : Nat) :
    H c c' (c.g.length + 1) d (c'.g.length + 1) d :=
  (Same.mono hr (Nat.le_refl _) (Nat.le_refl _)).trans (fuel_enough c' _ d)

/-! ## Two lists that agree on one home -/

/-- `V` and `V'` hold the same Elements of the home `h`, and the same Links on each of them. -/
structure Rd (h : Id) (V V' : List Element) : Prop where
  fwd : ∀ x e, findEl V x = some e → e.home = h → findEl V' x = some e
  bwd : ∀ x e, findEl V' x = some e → e.home = h → findEl V x = some e
  own : ∀ q : Element → Bool, V.filter (fun e => e.home == h && q e) = V'.filter (fun e => e.home == h && q e)
  subj : ∀ e ∈ V, e.home = h → ∀ q : Element → Bool,
    V.filter (fun s => s.subject? == some e.id && q s) = V'.filter (fun s => s.subject? == some e.id && q s)

theorem Imp.mapM_mem {ε ε' α β : Type} {f : α → Except ε β} {g : α → Except ε' β} :
    ∀ l : List α, (∀ x ∈ l, Imp (f x) (g x)) → Imp (l.mapM f) (l.mapM g)
  | [], _ => by
    intro v h; simp only [List.mapM_nil] at h ⊢; cases h; rfl
  | a :: l, h => by
    intro v hv
    simp only [List.mapM_cons] at hv ⊢
    obtain ⟨b, hb, hv⟩ := bind_eq_ok hv
    obtain ⟨bs, hbs, hv⟩ := bind_eq_ok hv
    rw [h a List.mem_cons_self b hb, Imp.mapM_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx)) bs hbs]
    cases hv; rfl

theorem Imp.toOption_eq {ε ε' α : Type} {a : Except ε α} {b : Except ε' α} (h : Imp a b) (h' : Imp b a) :
    a.toOption = b.toOption := by
  cases a with
  | ok v => rw [h v rfl]; rfl
  | error e =>
    cases b with
    | ok v => cases h' v rfl
    | error e' => rfl

/-- What a node that reads is. -/
theorem readNode_ok {H : Bytes → Bytes} {h : Id} {g : List Element} {p x : Id} {ts : List Id}
    {v : Id × List KeyEntry} (hv : readNode H h g p x ts = .ok v) :
    ∃ e, findEl g x = some e ∧ e.home = h ∧ e.link.isNone = true ∧ ts.contains e.type = true := by
  unfold readNode at hv
  cases hf : findEl g x with
  | none => rw [hf] at hv; cases hv
  | some e =>
    rw [hf] at hv; dsimp only at hv
    by_cases ht : ts.contains e.type = true
    · rw [if_pos ht] at hv
      by_cases hh : (e.home == h && e.link.isNone) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hh
        exact ⟨e, rfl, hh.1, hh.2, ht⟩
      · rw [if_neg hh] at hv; cases hv
    · rw [if_neg ht] at hv; cases hv

variable {h : Id} {V V' : List Element} {H : Bytes → Bytes}

theorem readNode_imp (hr : Rd h V V') (p p' x : Id) (ts : List Id) :
    Imp (readNode H h V p x ts) (readNode H h V' p' x ts) := by
  intro v hv
  obtain ⟨e, hf, hh, hn, ht⟩ := readNode_ok hv
  have hf' := hr.fwd x e hf hh
  have hem : e ∈ V := List.mem_of_find?_eq_some hf
  have hid : e.id = x := by simpa using List.find?_some hf
  unfold readNode at hv ⊢
  rw [hf] at hv; rw [hf']
  dsimp only at hv ⊢
  have hhn : (e.home == h && e.link.isNone) = true := by simp [hh, hn]
  rw [if_pos ht, if_pos hhn] at hv ⊢
  have hfil := hr.subj e hem hh fun l => (qMarks e.type).contains l.type
  rw [hid] at hfil
  rw [← hfil]
  revert v
  refine Imp.bind (Imp.mapM_mem _ fun l hl => ?_) fun _ => Imp.refl _
  have hlV : l ∈ V := (List.mem_filter.1 (mem_firstById hl)).1
  cases hlk : l.link with
  | none => exact Imp.throw _ _
  | some q =>
    obtain ⟨s, o⟩ := q
    dsimp only
    by_cases hlh : l.home = h
    · have : readSubs H h x V l = readSubs H h x V' l := by
        unfold readSubs; rw [hr.subj l hlV hlh fun s => (qMarks l.type).contains s.type]
      rw [this]; exact Imp.refl _
    · intro v hv
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      have : ∀ b : Bool, ¬ (l.home == h && b) = true := by simp [hlh]
      rw [if_neg (this _)] at hv; cases hv

theorem Rd.symm (hu : ∀ e ∈ V', findEl V' e.id = some e) (hr : Rd h V V') : Rd h V' V :=
  ⟨hr.bwd, hr.fwd, fun q => (hr.own q).symm, fun e he hh q =>
    (hr.subj e (List.mem_of_find?_eq_some (hr.bwd _ e (hu e he) hh)) hh q).symm⟩

theorem readLocal_imp (hr : Rd h V V') (x : Id) : Imp (readLocal H h V x) (readLocal H h V' x) := by
  have rest : ∀ e : Element, Imp
      (do
        let (t, es) ← readNode H h V x x [Q.Pred, Q.Sym]
        let n ← strOf x (← one x Q.symbol es)
        if t == Q.Pred then return some (.pred n (← natOf x (← one x Q.arity es)))
        else return some (.sym n) : Except CodecError (Option Local))
      (do
        let (t, es) ← readNode H h V' x x [Q.Pred, Q.Sym]
        let n ← strOf x (← one x Q.symbol es)
        if t == Q.Pred then return some (.pred n (← natOf x (← one x Q.arity es)))
        else return some (.sym n)) := fun _ => Imp.bind (readNode_imp hr _ _ _ _) fun _ => Imp.refl _
  unfold readLocal
  cases hf : findEl V x with
  | some e =>
    by_cases hh : e.home = h
    · rw [hr.fwd x e hf hh]; dsimp only
      split
      · exact rest e
      · exact Imp.refl _
    · have : (e.home == h && e.link.isNone && (e.type == Q.Pred || e.type == Q.Sym)) = false := by simp [hh]
      dsimp only; rw [this]
      cases hf' : findEl V' x with
      | none => exact Imp.refl _
      | some e' =>
        have hh' : e'.home ≠ h := fun hh' => by
          have := hr.bwd x e' hf' hh'; rw [hf] at this; cases this; exact hh hh'
        have : (e'.home == h && e'.link.isNone && (e'.type == Q.Pred || e'.type == Q.Sym)) = false := by simp [hh']
        dsimp only; rw [this]; exact Imp.refl _
  | none =>
    cases hf' : findEl V' x with
    | none => exact Imp.refl _
    | some e' =>
      have hh' : e'.home ≠ h := fun hh' => by
        have := hr.bwd x e' hf' hh'; rw [hf] at this; cases this
      have : (e'.home == h && e'.link.isNone && (e'.type == Q.Pred || e'.type == Q.Sym)) = false := by simp [hh']
      dsimp only; rw [this]; exact Imp.refl _

theorem Imp.filterMapM {ε α β : Type} {f g : α → Except ε (Option β)} (h : ∀ x, Imp (f x) (g x)) :
    ∀ l : List α, Imp (l.filterMapM f) (l.filterMapM g)
  | [] => by simp only [List.filterMapM_nil]; exact Imp.refl _
  | a :: l => by
    simp only [List.filterMapM_cons]
    refine Imp.bind (h a) fun o => ?_
    cases o with
    | none => exact Imp.filterMapM h l
    | some b => exact Imp.bind (Imp.filterMapM h l) fun _ => Imp.refl _

theorem checkDecoded_imp (hr : Rd h V V') (root : Id) (q : Program) :
    Imp (checkDecoded H h root V q) (checkDecoded H h root V' q) := by
  have hl : Imp (localsOf H h V q) (localsOf H h V' q) := Imp.filterMapM (readLocal_imp hr) _
  intro v hv
  unfold checkDecoded at hv ⊢
  split at hv
  · cases hv
  · cases hls : localsOf H h V q with
    | error e => rw [hls] at hv; cases hv
    | ok ls => rw [hls] at hv; rw [hl ls hls]; exact hv

theorem decodeClause_imp (hr : Rd h V V') (x : Id) : Imp (decodeClause H h x V) (decodeClause H h x V') := by
  unfold decodeClause
  refine Imp.bind (fun v hv => ?_) fun cl => fun v hv => ?_
  · unfold decodeClauseWalk at hv ⊢
    cases hf : findEl V x with
    | none => rw [hf] at hv; cases hv
    | some e =>
      rw [hf] at hv; dsimp only at hv
      by_cases ht : (e.type == Q.Clause) = true
      · rw [if_pos ht] at hv
        have hh : e.home = h := by
          have hv := hv
          simp only [decClauseNode, maxDepth] at hv
          obtain ⟨w, hw, -⟩ := bind_eq_ok hv
          obtain ⟨e', hf', hh', -⟩ := readNode_ok hw
          dsimp only at hf' hh'
          rw [hf] at hf'; cases hf'; exact hh'
        rw [hr.fwd x e hf hh]; dsimp only
        rw [if_pos ht]
        exact (decode_same (c := ⟨H, h, V, x⟩) (c' := ⟨H, h, V', x⟩)
          (fun p p' y ts => readNode_imp hr p p' y ts) (maxDepth + 1)).clause _ _ _ _ (.inl rfl) v hv
      · rw [if_neg ht] at hv; cases hv
  · cases hc : checkDecoded H h x V ⟨[cl]⟩ with
    | error e => rw [hc] at hv; cases hv
    | ok w => rw [hc] at hv; rw [checkDecoded_imp hr x _ w hc]; exact hv

theorem clauseIds_eq (hr : Rd h V V') : clauseIds h V = clauseIds h V' := by
  have : ∀ W : List Element, (W.filter fun e => e.live && e.home == h && e.type == Q.Clause) =
      W.filter fun e => e.home == h && (e.live && e.type == Q.Clause) := fun W =>
    List.filter_congr fun e _ => by cases e.live <;> cases e.home == h <;> simp
  unfold clauseIds
  rw [this V, this V', hr.own]

theorem clausesOf_imp (hr : Rd h V V') (p : Id) : Imp (clausesOf H h p V) (clausesOf H h p V') := by
  have hm : Imp ((clauseIds h V).mapM fun x => decodeClause H h x V)
      ((clauseIds h V').mapM fun x => decodeClause H h x V') := by
    rw [clauseIds_eq hr]; exact Imp.mapM (decodeClause_imp hr) _
  intro v hv
  unfold clausesOf at hv ⊢
  cases hc : (clauseIds h V).mapM fun x => decodeClause H h x V with
  | error e => rw [hc] at hv; cases hv
  | ok w => rw [hc] at hv; rw [hm w hc]; exact hv

theorem clauseHead_imp (hr : Rd h V V') (x : Id) : ∀ v, clauseHead H h x V = some v → clauseHead H h x V' = some v := by
  intro v hv
  unfold clauseHead at hv ⊢
  have key := Imp.bind (readNode_imp (H := H) hr x x x [Q.Clause])
    (f := fun (r : Id × List KeyEntry) => do
      let hd ← refOf x (← one x Q.head r.2)
      let (_, hes) ← readNode H h V x hd [Q.Call]
      refOf hd (← one hd Q.pred hes))
    (g := fun (r : Id × List KeyEntry) => do
      let hd ← refOf x (← one x Q.head r.2)
      let (_, hes) ← readNode H h V' x hd [Q.Call]
      refOf hd (← one hd Q.pred hes))
    fun _ => Imp.bind (Imp.refl _) fun _ => Imp.bind (Imp.refl _) fun _ =>
      Imp.bind (readNode_imp hr _ _ _ _) fun _ => Imp.refl _
  have ho : ∀ {a : Except CodecError Id}, a.toOption = some v → a = .ok v := by
    intro a ha; cases a with
    | error e => cases ha
    | ok w => cases ha; rfl
  rw [key v (ho hv)]; rfl

theorem clauseHeads_eq (hr : Rd h V V') (hr' : Rd h V' V) : clauseHeads H h V = clauseHeads H h V' := by
  have : ∀ x, clauseHead H h x V = clauseHead H h x V' := fun x =>
    Option.ext fun v => ⟨clauseHead_imp hr x v, clauseHead_imp hr' x v⟩
  unfold clauseHeads
  rw [clauseIds_eq hr]; simp only [this]

end Same
end Metastrudel.Query
