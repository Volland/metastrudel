import Metastrudel.Frontend.Sparql.CoverOptional

/-!
# Coverage of a union

`add-query-frontends-proofs` 1.1. `unionCore_ok`: the definition of a union satisfies the
invariant and the group stays covered after its Call. Each branch is either a clause of its own
or, when it may leave a variable of the outside unbound, a definition with one clause per way to
bind those variables.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal)

/-! ## Rules -/

/-- `HoareS.forIn` with what was visited so far, for a loop that never stops early. -/
theorem HoareS.forInDone {α β : Type} {Inv : List α → TS → β → Prop} (f : α → β → TM (ForInStep β)) :
    ∀ (xs done : List α) (init : β), (∀ a ∈ xs, ∀ done b, HoareS (fun s => Inv done s b) (f a b)
        (fun s r => ∃ b', r = .yield b' ∧ Inv (done ++ [a]) s b')) →
      HoareS (fun s => Inv done s init) (ForIn.forIn xs init f) (Inv (done ++ xs))
  | [], done, init, _ => by rw [List.forIn_nil]; exact HoareS.pure _ fun _ h => by simpa using h
  | a :: xs, done, init, h => by
    rw [List.forIn_cons]
    refine HoareS.bind (h a (by simp) done init) fun r => ?_
    cases r with
    | done b => intro env s _ hp; obtain ⟨b', h1, _⟩ := hp; cases h1
    | yield b =>
      have := HoareS.forInDone f xs (done ++ [a]) b fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.append_assoc] at this
      exact this.pre fun s hp => by obtain ⟨b', h1, h2⟩ := hp; cases h1; exact h2

theorem HoareS.mapM {α β : Type} {F : TS → Prop} {R : α → β → Prop} (f : α → TM β) :
    ∀ xs : List α, (∀ a ∈ xs, HoareS F (f a) (fun s b => R a b ∧ F s)) →
      HoareS F (xs.mapM f) (fun s bs => (∀ b ∈ bs, ∃ a ∈ xs, R a b) ∧ F s)
  | [], _ => by rw [List.mapM_nil]; exact HoareS.pure _ fun s h => ⟨by simp, h⟩
  | a :: xs, h => by
    rw [List.mapM_cons]
    refine HoareS.bind (h a (by simp)) fun b => ?_
    intro env s hs hp
    have hm := HoareS.mapM f xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) env s hs hp.2
    refine ⟨hm.1, fun c hc => ?_, hm.2.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, by simp, hp.1⟩
    · obtain ⟨x, hx, hr⟩ := hm.2.1 c hc; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- What the precondition says of the first state may be used as a fact. -/
theorem HoareS.use {α : Type} {P : TS → Prop} {m : TM α} {Q : TS → α → Prop} (h : ∀ s, P s → HoareS P m Q) :
    HoareS P m Q := fun env s hs hp => h s hp env s hs hp

/-- `varOf` gives the value variable and keeps what is stable. -/
theorem HoareS.varOf' {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (v : String) :
    HoareS F (Sparql.varOf v) (fun s x => List.lookup v s.vars = some x ∧ F s) :=
  ((HoareS.varOf v).frame (pres_varOf v) hF).pre fun _ h => ⟨trivial, h⟩

theorem HoareS.newDef' {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t)
    (cs : List (List QTerm × List Goal)) (n : Nat) (h : ∀ s, F s → ∀ c ∈ cs, ClauseOk c) :
    HoareS F (Sparql.newDef cs n) (fun s _ => F s) := fun env s hs hf => HoareS.newDef hF cs n (h s hf) env s hs hf

theorem mem_tvars {ts : List QTerm} {t : QTerm} {v : Nat} (ht : t ∈ ts) (hv : v ∈ termVars t) : v ∈ tvars ts :=
  List.mem_flatMap.mpr ⟨t, ht, hv⟩

/-! ## Ways to bind maybe-unbound variables -/

theorem withFresh_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (fe : FEnv) :
    HoareS F (withFresh fe) (fun s ps => (∀ q ∈ ps, (q.1, q.2.2) ∈ fe) ∧ F s) := by
  unfold withFresh
  refine (HoareS.mapM (R := fun (p : String × QTerm) (q : String × Nat × QTerm) => (q.1, q.2.2) = p) _ fe
    fun p _ => ?_).post fun s ps h => ⟨fun q hq => ?_, h.2⟩
  · exact HoareS.bind (HoareS.fresh hF) fun x => HoareS.pure _ fun s h => ⟨rfl, h⟩
  · obtain ⟨p, hp, e⟩ := h.1 q hq; exact e ▸ hp

theorem presence_ok : ∀ (ps : List (String × Nat × QTerm)), ∀ c ∈ presence ps,
    (∀ p ∈ c.1, ∃ f, (p.1, p.2, f) ∈ ps) ∧
    (∀ g ∈ c.2, ∃ q ∈ ps, ∃ b, (b = tt ∨ b = ff) ∧ g = .call Eval.Builtin.eq [q.2.2, b])
  | [], c, hc => by simp [presence] at hc; subst hc; simp
  | (v, x', f) :: ps, c, hc => by
    simp only [presence, List.mem_flatMap] at hc
    obtain ⟨⟨sub, gs⟩, hm, hc⟩ := hc
    obtain ⟨h1, h2⟩ := presence_ok ps _ hm
    have h1' : ∀ p ∈ sub, ∃ g, (p.1, p.2, g) ∈ (v, x', f) :: ps := fun p hp => by
      obtain ⟨g, hg⟩ := h1 p hp; exact ⟨g, List.mem_cons_of_mem _ hg⟩
    have h2' : ∀ b, (b = tt ∨ b = ff) → ∀ g ∈ (.call Eval.Builtin.eq [f, b] :: gs : List Goal),
        ∃ q ∈ (v, x', f) :: ps, ∃ b, (b = tt ∨ b = ff) ∧ g = .call Eval.Builtin.eq [q.2.2, b] := by
      intro b hb g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, b, hb, rfl⟩
      · obtain ⟨q, hq, r⟩ := h2 g hg; exact ⟨q, List.mem_cons_of_mem _ hq, r⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1', h2' tt (Or.inl rfl)⟩
    · refine ⟨fun p hp => ?_, h2' ff (Or.inr rfl)⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨f, List.mem_cons_self⟩
      · exact h1' p hp

/-- What `envArgsSub` gives: every flag, and the value variable of each entry not replaced. -/
def SubArgs (sub : List (String × Nat)) (fe : FEnv) (s : TS) (args : List QTerm) : Prop :=
  (∀ t ∈ args, NoFn t) ∧ ∀ p ∈ fe, ((p.2 == tt) = false → p.2 ∈ args) ∧
    (List.lookup p.1 sub = none → ∃ x, List.lookup p.1 s.vars = some x ∧ (.var x : QTerm) ∈ args)

theorem envArgsSub_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (sub : List (String × Nat)) (fe : FEnv)
    (hn : ∀ p ∈ fe, NoFn p.2) :
    HoareS F (envArgsSub sub fe) (fun s args => SubArgs sub fe s args ∧ F s) := by
  have grow : ∀ d out s t, Grows s t → (SubArgs sub d s out ∧ F s) → (SubArgs sub d t out ∧ F t) := by
    intro d out s t hg h
    refine ⟨⟨h.1.1, fun p hp => ⟨(h.1.2 p hp).1, fun e => ?_⟩⟩, hF _ _ hg h.2⟩
    obtain ⟨x, h1, h2⟩ := (h.1.2 p hp).2 e
    exact ⟨x, lookup_of_prefix _ hg.vars h1, h2⟩
  unfold envArgsSub
  refine HoareS.bind (Q := fun s args => SubArgs sub fe s args ∧ F s) ?_ fun out => HoareS.pure _ fun _ h => h
  refine HoareS.pre (HoareS.forInDone (Inv := fun d s out => SubArgs sub d s out ∧ F s) _ fe [] [] ?_)
    fun s h => And.intro ⟨by simp, by simp⟩ h
  intro p hp d out
  refine HoareS.bind (HoareS.varOf' (F := fun s => SubArgs sub d s out ∧ F s) (grow d out) p.1) fun x =>
    HoareS.pure _ fun s h => ⟨_, rfl, ⟨?_, ?_⟩, h.2.2⟩
  · intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact h.2.1.1 t ht
    · split at ht
      · simp at ht
      · simp at ht; subst ht; exact hn p hp
    · simp at ht; subst ht; trivial
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h1, h2⟩ := h.2.1.2 q hq
      refine ⟨fun e => ?_, fun e => ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (h1 e))
      · obtain ⟨y, h3, h4⟩ := h2 e
        exact ⟨y, h3, List.mem_append_left _ (List.mem_append_left _ h4)⟩
    · simp at hq; subst hq
      refine ⟨fun e => ?_, fun e => ⟨x, h.1, ?_⟩⟩
      · exact List.mem_append_left _ (List.mem_append_right _ (by simp [e]))
      · exact List.mem_append_right _ (by simp [e])

/-! ## The head of a branch -/

/-- `w` is the flag or the value of one of `newVs` in the branch environment `feR`. -/
def HeadVar (feR : FEnv) (newVs : List String) (s : TS) (w : Nat) : Prop :=
  ∃ v ∈ newVs, ∃ f, List.lookup v feR = some f ∧
    (((f == tt) = false ∧ w ∈ termVars f) ∨ List.lookup v s.vars = some w)

theorem HeadVar.grows {feR : FEnv} {newVs : List String} {s t : TS} {w : Nat} (hg : Grows s t)
    (h : HeadVar feR newVs s w) : HeadVar feR newVs t w := by
  obtain ⟨v, h1, f, h2, h3⟩ := h
  exact ⟨v, h1, f, h2, h3.imp id fun h => lookup_of_prefix _ hg.vars h⟩

def HeadOk (feR : FEnv) (newVs : List String) (sArgs : List QTerm) (s : TS) (hd : List QTerm) : Prop :=
  (∀ t ∈ hd, NoFn t) ∧ ∀ w ∈ tvars hd, w ∈ tvars sArgs ∨ HeadVar feR newVs s w

theorem HeadOk.add {feR : FEnv} {newVs : List String} {sArgs hd ts : List QTerm} {s : TS}
    (h : HeadOk feR newVs sArgs s hd) (h1 : ∀ t ∈ ts, NoFn t) (h2 : ∀ w ∈ tvars ts, HeadVar feR newVs s w) :
    HeadOk feR newVs sArgs s (hd ++ ts) := by
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (h.1 t) (h1 t), fun w hw => ?_⟩
  rw [tvars_append] at hw
  exact (List.mem_append.mp hw).elim (h.2 w) fun h => Or.inr (h2 w h)

theorem unionHead_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (feR : FEnv) (flagged newVs : List String)
    (sArgs : List QTerm) (hs : ∀ t ∈ sArgs, NoFn t) (hn : ∀ p ∈ feR, NoFn p.2)
    (hf : ∀ v ∈ newVs, flagged.contains v = false → (List.lookup v feR).isSome) :
    HoareS F (unionHead feR flagged newVs sArgs) (fun s hd => HeadOk feR newVs sArgs s hd ∧ F s) := by
  unfold unionHead
  refine HoareS.bind (Q := fun s hd => HeadOk feR newVs sArgs s hd ∧ F s) ?_ fun hd => HoareS.pure _ fun _ h => h
  refine HoareS.pre (HoareS.forIn (Inv := fun s hd => HeadOk feR newVs sArgs s hd ∧ F s) _ newVs sArgs ?_)
    fun s h => And.intro ⟨hs, fun w hw => Or.inl hw⟩ h
  intro v hv hd
  refine HoareS.bind (HoareS.varOf' (F := fun s => HeadOk feR newVs sArgs s hd ∧ F s)
    (fun s t hg h => ⟨⟨h.1.1, fun w hw => (h.1.2 w hw).imp id (HeadVar.grows hg)⟩, hF s t hg h.2⟩) v) fun x => ?_
  have val : ∀ {s : TS} {f : QTerm}, List.lookup v feR = some f → List.lookup v s.vars = some x →
      HeadVar feR newVs s x := fun h1 h2 => ⟨v, hv, _, h1, Or.inr h2⟩
  split
  · split
    · rename_i f hl
      refine HoareS.pure _ fun s h => ⟨h.2.1.add ?_ ?_, h.2.2⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · split
          · trivial
          · exact hn _ (lookup_mem _ _ _ hl)
        · trivial
      · intro w hw
        obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · split at hw
          · simp [tt, termVars] at hw
          · rename_i e; exact ⟨v, hv, f, hl, Or.inl ⟨by simpa using e, hw⟩⟩
        · simp [termVars] at hw; subst hw; exact val hl h.1
    · refine HoareS.pure _ fun s h => ⟨h.2.1.add ?_ ?_, h.2.2⟩
      · intro t ht; simp at ht; subst ht; trivial
      · intro w hw; simp [tvars, ff, termVars] at hw
  · rename_i hc
    obtain ⟨f, hl⟩ := Option.isSome_iff_exists.mp (hf v hv (by simpa using hc))
    refine HoareS.pure _ fun s h => ⟨h.2.1.add ?_ ?_, h.2.2⟩
    · intro t ht; simp at ht; subst ht; trivial
    · intro w hw; simp [tvars, termVars] at hw; subst hw; exact val hl h.1

/-- What the head of a branch reads is over the branch. -/
theorem HeadVar.bound {feR : FEnv} {newVs : List String} {s : TS} {V : List Nat} (he : EnvOk s feR V) {w : Nat}
    (h : HeadVar feR newVs s w) : w ∈ V := by
  obtain ⟨v, _, f, h1, h2⟩ := h
  obtain ⟨_, h3, x, h4, h5⟩ := he _ (lookup_mem _ _ _ h1)
  rcases h2 with h2 | h2
  · exact h3 h2.2
  · rw [h4] at h2; cases h2; exact h5

/-! ## The arguments of the Call -/

theorem unionArgs_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (fe : FEnv) (flagged newVs : List String)
    (sArgs : List QTerm) (U : List Nat) (hs : ∀ t ∈ sArgs, NoFn t) (he : ∀ s, F s → EnvOk s fe (U ++ tvars sArgs)) :
    HoareS F (unionArgs fe flagged newVs sArgs)
      (fun s r => ((∀ t ∈ r.1, NoFn t) ∧ EnvOk s r.2 (U ++ tvars r.1)) ∧ F s) := by
  unfold unionArgs
  have grow : ∀ (o : FEnv) (a : List QTerm) s t, Grows s t →
      (((∀ t ∈ a, NoFn t) ∧ EnvOk s o (U ++ tvars a)) ∧ F s) → (((∀ t ∈ a, NoFn t) ∧ EnvOk t o (U ++ tvars a)) ∧ F t) :=
    fun o a s t hg h => ⟨⟨h.1.1, h.1.2.grows hg⟩, hF _ _ hg h.2⟩
  -- one step: the arguments `ts` are added, and maybe an entry `(v, b)` over them
  have step : ∀ (o : FEnv) (a ts : List QTerm) (s : TS) (v : String) (x : Nat) (b : QTerm),
      ((∀ t ∈ a, NoFn t) ∧ EnvOk s o (U ++ tvars a)) → (∀ t ∈ ts, NoFn t) → List.lookup v s.vars = some x →
      x ∈ tvars ts → NoFn b → termVars b ⊆ tvars ts →
      ((∀ t ∈ a ++ ts, NoFn t) ∧ EnvOk s o (U ++ tvars (a ++ ts))) ∧ EnvOk s (o ++ [(v, b)]) (U ++ tvars (a ++ ts)) := by
    intro o a ts s v x b h h1 h2 h3 h4 h5
    have e : EnvOk s o (U ++ tvars (a ++ ts)) := h.2.mono fun w hw => by
      rw [tvars_append]; simp only [List.mem_append] at hw ⊢; exact hw.imp id Or.inl
    have sub : tvars ts ⊆ U ++ tvars (a ++ ts) := fun w hw => by
      rw [tvars_append]; exact List.mem_append_right _ (List.mem_append_right _ hw)
    refine ⟨⟨fun t ht => (List.mem_append.mp ht).elim (h.1 t) (h1 t), e⟩, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact e p hp
    · simp at hp; subst hp; exact ⟨h4, fun w hw => sub (h5 hw), x, h2, sub h3⟩
  refine HoareS.bind (Q := fun s (r : FEnv × List QTerm) => ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s)
    ?_ fun r => HoareS.pure _ fun _ h => h
  refine HoareS.pre (HoareS.forIn (Inv := fun s (r : FEnv × List QTerm) =>
    ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s) _ newVs (fe, sArgs) ?_)
    fun s h => And.intro ⟨hs, he s h⟩ h
  intro v _ r
  refine HoareS.bind (HoareS.varOf' (grow r.1 r.2) v) fun x => ?_
  have one : ∀ t ∈ [(.var x : QTerm)], NoFn t := by intro t ht; simp at ht; subst ht; trivial
  split
  · -- with a flag
    have fin : ∀ b : QTerm, HoareS (fun s => NoFn b ∧ List.lookup v s.vars = some x ∧
          ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s)
        (if (!fe.has v) = true then pure (ForInStep.yield (r.1 ++ [(v, b)], r.2 ++ [b, .var x]))
          else pure (ForInStep.yield (r.1, r.2 ++ [b, .var x])) : TM (ForInStep (FEnv × List QTerm)))
        (fun s q => ((∀ t ∈ (stepVal q).2, NoFn t) ∧ EnvOk s (stepVal q).1 (U ++ tvars (stepVal q).2)) ∧ F s) := by
      intro b
      have key := fun s (h : NoFn b ∧ List.lookup v s.vars = some x ∧
          ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s) =>
        step r.1 r.2 [b, .var x] s v x b h.2.2.1
          (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | exact h.1 | trivial) h.2.1
          (mem_tvars (t := .var x) (by simp) (by simp [termVars])) h.1 fun w hw => mem_tvars (t := b) (by simp) hw
      split
      · exact HoareS.pure _ fun s h => ⟨⟨(key s h).1.1, (key s h).2⟩, h.2.2.2⟩
      · exact HoareS.pure _ fun s h => ⟨(key s h).1, h.2.2.2⟩
    dsimp only
    split
    · rename_i f hl
      exact HoareS.bind (HoareS.pure f (Q := fun s b => NoFn b ∧ List.lookup v s.vars = some x ∧
        ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s)
        fun s h => ⟨(he s h.2.2 _ (lookup_mem _ _ _ hl)).1, h⟩) fin
    · refine HoareS.bind (HoareS.fresh fun s t hg h => And.intro (lookup_of_prefix _ hg.vars h.1) (grow _ _ s t hg h.2))
        fun y => HoareS.bind (HoareS.pure _ (Q := fun s b => NoFn b ∧ List.lookup v s.vars = some x ∧
        ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s) fun s h => ⟨trivial, h⟩) fin
  · have key := fun s (h : List.lookup v s.vars = some x ∧
          ((∀ t ∈ r.2, NoFn t) ∧ EnvOk s r.1 (U ++ tvars r.2)) ∧ F s) =>
        step r.1 r.2 [.var x] s v x tt h.2.1 one h.1
          (mem_tvars (t := .var x) (by simp) (by simp [termVars])) trivial (by simp [tt, termVars])
    dsimp only
    split
    · exact HoareS.pure _ fun s h => ⟨⟨(key s h).1.1, (key s h).2⟩, h.2.2⟩
    · exact HoareS.pure _ fun s h => ⟨(key s h).1, h.2.2⟩

theorem envArgs_hoare {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) {fe : FEnv} {V : List Nat}
    (he : ∀ s, F s → EnvOk s fe V) :
    HoareS F (envArgs fe) (fun s a => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V ∧ EnvOk s fe (tvars a)) ∧ F s) := by
  intro env s hs h
  rw [envArgs_run fe s env (he s h).known]
  exact ⟨hs, envArgs_ok (he s h), h⟩

/-! ## The clauses of a branch -/

/-- What `wrap` keeps: the variables goals bind, and their coverage once `acc` (which binds the
scope) is before them. -/
structure WrapOk (wrap : List Goal → List Goal) (acc : List Goal) : Prop where
  binds : ∀ gs, goalsBinds gs ⊆ goalsBinds (wrap gs)
  cover : ∀ P gs, goalsBinds acc ⊆ P → Cover P gs → Cover P (wrap gs)

theorem unionClauses_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (wrap : List Goal → List Goal)
    (distribute : Bool) (fe : FEnv) (pre acc : List Goal) (sArgs hd : List QTerm) (newVs : List String)
    (r : List Goal × FEnv) (hw : WrapOk wrap acc) (hp : Cover [] pre) (ha : Cover (goalsBinds pre) acc)
    (hpl : distribute = false → sArgs = [] ∧ ∀ gs, Cover (goalsBinds pre) gs → Cover (goalsBinds pre) (wrap gs))
    (hsub : tvars sArgs ⊆ goalsBinds pre ++ goalsBinds acc)
    (hnew : distribute = true → ∀ v ∈ newVs, fe.has v = false)
    (hr : ∀ s, F s → GroupOk pre s r) (hr0 : fe = [] ∨ ∀ s, F s → GroupOk [] s r) :
    HoareS (fun s => HeadOk r.2 newVs sArgs s hd ∧ F s) (unionClauses wrap distribute fe pre acc hd r)
      (fun s cs => (∀ c ∈ cs, ClauseOk c) ∧ F s) := by
  have hG : ∀ s t, Grows s t → (HeadOk r.2 newVs sArgs s hd ∧ F s) → (HeadOk r.2 newVs sArgs t hd ∧ F t) :=
    fun s t hg h => ⟨⟨h.1.1, fun w hw => (h.1.2 w hw).imp id (HeadVar.grows hg)⟩, hF s t hg h.2⟩
  have hv : ∀ s w, F s → HeadVar r.2 newVs s w → w ∈ goalsBinds pre ++ goalsBinds (wrap r.1) := fun s w h hh => by
    have := hh.bound (hr s h).env
    simp only [List.mem_append] at this ⊢
    exact this.imp id fun h => hw.binds _ h
  unfold unionClauses
  cases distribute with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true]
    obtain ⟨e, hc⟩ := hpl rfl
    refine HoareS.pure _ fun s h => ⟨fun c hc' => ?_, h.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; subst hc'
    refine ClauseOk.closeWith h.1.1 hp (hc _ (hr s h.2).cover) fun w hm => ?_
    rcases h.1.2 w hm with hh | hh
    · rw [e] at hh; simp [tvars] at hh
    · exact hv s w h.2 hh
  | true =>
    simp only [ite_true]
    split
    · refine HoareS.pure _ fun s h => ⟨fun c hc => ?_, h.2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine ClauseOk.closeWith h.1.1 hp (ha.append (hw.cover _ _ (by simp) ((hr s h.2).cover.mono (by simp)))) fun w hm => ?_
      rw [goalsBinds_append]
      rcases h.1.2 w hm with hh | hh
      · have := hsub hh; simp only [List.mem_append] at this ⊢; exact this.imp id Or.inl
      · have := hv s w h.2 hh; simp only [List.mem_append] at this ⊢; exact this.imp id Or.inr
    · rename_i hne
      have h0 : ∀ s, F s → GroupOk [] s r := by
        rcases hr0 with e | h
        · subst e; exact absurd (by simp [FEnv.has]) hne
        · exact h
      -- the branch as a definition
      refine HoareS.bind (envArgs_hoare (V := goalsBinds r.1) hG fun s h => by
        simpa [goalsBinds] using (h0 s h.2).env) fun rArgs => ?_
      refine HoareS.bind (HoareS.newDef' (F := fun s => ((∀ t ∈ rArgs, NoFn t) ∧ tvars rArgs ⊆ goalsBinds r.1 ∧
          EnvOk s r.2 (tvars rArgs)) ∧ HeadOk r.2 newVs sArgs s hd ∧ F s)
        (fun s t hg h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.grows hg⟩, hG s t hg h.2⟩) _ _ fun s h c hc => ?_) fun rj => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ClauseOk.of_cover h.1.1 (h0 s h.2.2).cover h.1.2.1
      refine HoareS.bind (withFresh_ok (F := fun s => HeadOk r.2 newVs sArgs s hd ∧ F s) hG _ |>.pre fun s h => h.2)
        fun ps => ?_
      intro env s hs h
      have hps := h.1
      suffices H : HoareS (fun s => HeadOk r.2 newVs sArgs s hd ∧ F s) (List.mapM _ (presence ps))
          (fun s cs => (∀ c ∈ cs, ClauseOk c) ∧ F s) from H env s hs h.2
      refine HoareS.post (Q := fun s cs => (∀ b ∈ cs, ∃ a ∈ presence ps, ClauseOk b) ∧
        HeadOk r.2 newVs sArgs s hd ∧ F s) (HoareS.mapM (R := fun _ c => ClauseOk c) _ (presence ps) fun c hc => ?_)
        fun s cs h => ⟨fun c hc => ?_, h.2.2⟩
      · obtain ⟨h1, h2⟩ := presence_ok ps c hc
        refine HoareS.use fun s h => ?_
        refine HoareS.bind (envArgsSub_ok hG c.1 r.2 fun p hp => ((hr s h.2).env p hp).1) fun args =>
          HoareS.pure _ fun s h => ⟨?_, h.2⟩
        obtain ⟨ha1, ha2⟩ := h.1
        have ba : tvars args ⊆ goalsBinds (wrap [callDef rj args]) := fun w hm =>
          hw.binds _ (by rw [binds_callDef]; exact hm)
        have ce : Each (goalsBinds pre ++ goalsBinds (acc ++ wrap [callDef rj args])) c.2 := by
          intro g hg
          obtain ⟨q, hq, b, hb, e⟩ := h2 g hg
          have hm := hps q hq
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
          have hf := (ha2 _ hm.1).1 hm.2.2
          have nb : NoFn b := by rcases hb with rfl | rfl <;> trivial
          have vb : termVars b = [] := by rcases hb with rfl | rfl <;> rfl
          subst e
          refine Cover.cmp _ (by decide) q.2.2 b (ha1 _ hf) nb fun w hv => ?_
          rw [vb, List.append_nil] at hv
          rw [goalsBinds_append]
          exact List.mem_append_right _ (List.mem_append_right _ (ba (mem_tvars hf hv)))
        refine ClauseOk.closeWith h.2.1.1 hp ((ha.append (hw.cover _ _ (by simp) (Cover.callDef _ rj args ha1))).append
          ce.cover) fun w hm => ?_
        rw [goalsBinds_append, goalsBinds_append]
        rcases h.2.1.2 w hm with hh | hh
        · have := hsub hh; simp only [List.mem_append] at this ⊢; exact this.imp id fun h => Or.inl (Or.inl h)
        · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (ba ?_)))
          obtain ⟨v, hv, f, hl, hh⟩ := hh
          obtain ⟨a1, a2⟩ := ha2 _ (lookup_mem _ _ _ hl)
          rcases hh with hh | hh
          · exact mem_tvars (a1 hh.1) hh.2
          · have none : List.lookup v c.1 = none := by
              cases hc' : List.lookup v c.1 with
              | none => rfl
              | some y =>
                obtain ⟨f', hf'⟩ := h1 _ (lookup_mem _ _ _ hc')
                have hm := hps _ hf'
                simp only [List.mem_filter, Bool.and_eq_true] at hm
                rw [hnew rfl v hv] at hm; exact absurd hm.2.1 (by simp)
            obtain ⟨x, h3, h4⟩ := a2 none
            rw [h3] at hh; cases hh
            exact mem_tvars h4 (by simp [termVars])
      · obtain ⟨_, _, h⟩ := h.1 c hc; exact h

/-! ## The union -/

theorem unionCore_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (wrap : List Goal → List Goal)
    {fe : FEnv} {pre acc : List Goal} {rs : List (List Goal × FEnv)} (hw : WrapOk wrap acc) (hp : Cover [] pre)
    (hwp : (∀ gs, Cover (goalsBinds pre) gs → Cover (goalsBinds pre) (wrap gs)) ∨
      ∃ r ∈ rs, ∃ v f, List.lookup v r.2 = some f ∧ (f == tt) = false ∧ fe.has v = true)
    (ha : ∀ s, F s → GroupOk pre s (acc, fe)) (hr : ∀ s, F s → ∀ r ∈ rs, GroupOk pre s r)
    (hr0 : fe = [] ∨ ∀ s, F s → ∀ r ∈ rs, GroupOk [] s r) :
    HoareS F (unionCore wrap fe pre acc rs) (fun s r => GroupOk pre s r ∧ F s) := by
  intro env s0 hs0 h00
  have hac := (ha s0 h00).cover
  suffices H : HoareS F (unionCore wrap fe pre acc rs) (fun s r => GroupOk pre s r ∧ F s) from H env s0 hs0 h00
  clear hs0 h00 env s0
  unfold unionCore
  dsimp only
  generalize hvs : (rs.flatMap fun r => r.2.map (·.1)).eraseDups = vs
  -- a variable of a branch is one of `vs`
  have inVs : ∀ r ∈ rs, ∀ v f, List.lookup v r.2 = some f → v ∈ vs := fun r hr v f hl => by
    rw [← hvs, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, lookup_mem _ _ _ hl, rfl⟩⟩
  generalize hd : (vs.any fun v => fe.has v && (unionFlagged rs vs).contains v) = d
  have hwp' : d = false → ∀ gs, Cover (goalsBinds pre) gs → Cover (goalsBinds pre) (wrap gs) := by
    intro e
    rcases hwp with h | ⟨r, hr, v, f, h1, h2, h3⟩
    · exact h
    · have hv := inVs r hr v f h1
      rw [e, List.any_eq_false] at hd
      refine absurd ?_ (hd v hv)
      have : v ∈ unionFlagged rs vs := by
        refine List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨r, hr, ?_⟩⟩
        rw [h1]; simp [h2]
      simp [h3, this]
  -- a variable without a flag is certain in every branch
  have hflag : ∀ (ws : List String), ws ⊆ vs → ∀ r ∈ rs, ∀ v ∈ ws, (unionFlagged rs vs).contains v = false →
      (List.lookup v r.2).isSome := by
    intro ws hws r hr v hv hc
    cases hl : List.lookup v r.2 with
    | some f => rfl
    | none =>
      have : v ∈ unionFlagged rs vs := List.mem_filter.mpr ⟨hws hv, List.any_eq_true.mpr ⟨r, hr, by rw [hl]⟩⟩
      simp [this] at hc
  generalize hn : (if d = true then vs.filter fun v => !fe.has v else vs) = newVs
  have hnv : newVs ⊆ vs := by
    rw [← hn]; split
    · exact fun v hv => (List.mem_filter.mp hv).1
    · exact fun v hv => hv
  have hnew : d = true → ∀ v ∈ newVs, fe.has v = false := fun e v hv => by
    rw [← hn, e] at hv; simp only [ite_true] at hv; simpa using (List.mem_filter.mp hv).2
  -- the rest, for the arguments `sArgs` that carry the outside
  have rest : ∀ sArgs : List QTerm, HoareS (fun s => ((∀ t ∈ sArgs, NoFn t) ∧ (d = false → sArgs = []) ∧
        tvars sArgs ⊆ goalsBinds pre ++ goalsBinds acc ∧
        EnvOk s fe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars sArgs)) ∧ F s)
      (do
        let (outerArgs, outFe) ← unionArgs fe (unionFlagged rs vs) newVs sArgs
        let mut cls : List (List QTerm × List Goal) := []
        for r in rs do
          let hd ← unionHead r.2 (unionFlagged rs vs) newVs sArgs
          cls := cls ++ (← unionClauses wrap d fe pre acc hd r)
        let j ← newDef cls outerArgs.length
        return ((if d = true then [] else acc) ++ [callDef j outerArgs], outFe) : TM (List Goal × FEnv))
      (fun s r => GroupOk pre s r ∧ F s) := by
    intro sArgs
    refine HoareS.use fun s0 h0 => ?_
    obtain ⟨⟨a1, a2, a3, _⟩, _⟩ := h0
    have hF' : ∀ s t, Grows s t → (EnvOk s fe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars sArgs) ∧ F s) →
        (EnvOk t fe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars sArgs) ∧ F t) :=
      fun s t hg h => ⟨h.1.grows hg, hF s t hg h.2⟩
    refine HoareS.bind ((unionArgs_ok hF' fe (unionFlagged rs vs) newVs sArgs _ a1 fun s h => h.1).pre
      fun s h => ⟨h.1.2.2.2, h.2⟩) fun q => ?_
    obtain ⟨outerArgs, outFe⟩ := q
    dsimp only
    have hE : ∀ s t, Grows s t →
        (((∀ t ∈ outerArgs, NoFn t) ∧ EnvOk s outFe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars outerArgs)) ∧ F s) →
        (((∀ t ∈ outerArgs, NoFn t) ∧ EnvOk t outFe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars outerArgs)) ∧ F t) :=
      fun s t hg h => ⟨⟨h.1.1, h.1.2.grows hg⟩, hF s t hg h.2⟩
    refine HoareS.bind (Q := fun s cls => (∀ c ∈ cls, ClauseOk c) ∧ ((∀ t ∈ outerArgs, NoFn t) ∧
      EnvOk s outFe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars outerArgs)) ∧ F s) ?_ fun cls => ?_
    · refine HoareS.pre (HoareS.forIn (Inv := fun s cls => (∀ c ∈ cls, ClauseOk c) ∧ ((∀ t ∈ outerArgs, NoFn t) ∧
        EnvOk s outFe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars outerArgs)) ∧ F s) _ rs [] ?_)
        fun s h => And.intro (by simp) ⟨h.1, h.2.2⟩
      intro r hrm cls
      have hK := fun s t hg (h : (∀ c ∈ cls, ClauseOk c) ∧ ((∀ t ∈ outerArgs, NoFn t) ∧
        EnvOk s outFe ((goalsBinds pre ++ if d = true then [] else goalsBinds acc) ++ tvars outerArgs)) ∧ F s) =>
        And.intro h.1 (hE s t hg h.2)
      refine HoareS.use fun s h => ?_
      have hnf : ∀ p ∈ r.2, NoFn p.2 := fun p hp => ((hr s h.2.2 r hrm).env p hp).1
      refine HoareS.bind (unionHead_ok hK r.2 (unionFlagged rs vs) newVs sArgs a1 hnf (hflag newVs hnv r hrm))
        fun hd => HoareS.bind (unionClauses_ok hK wrap d fe pre acc sArgs hd newVs r hw hp hac
          (fun e => ⟨a2 e, hwp' e⟩) a3 hnew (fun s h => hr s h.2.2 r hrm)
          (hr0.imp id fun h0 s h => h0 s h.2.2 r hrm)) fun cs => HoareS.pure _ fun s h => ⟨?_, h.2.2⟩
      intro c hc
      exact (List.mem_append.mp hc).elim (h.2.1 c) (h.1 c)
    · refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro h.1 (hE s t hg h.2)) _ _ fun s h => h.1)
        fun j => HoareS.pure _ fun s h => ⟨⟨?_, ?_⟩, h.2.2⟩
      · have c := Cover.callDef (goalsBinds pre ++ goalsBinds (if d = true then [] else acc)) j outerArgs h.2.1.1
        refine Cover.append ?_ c
        split
        · exact Cover.nil _
        · exact hac
      · refine h.2.1.2.mono fun v hv => ?_
        dsimp only
        rw [goalsBinds_append, binds_callDef]
        cases d <;> simpa [goalsBinds, or_assoc] using hv
  cases d with
  | true =>
    simp only [ite_true] at rest hn ⊢
    refine HoareS.bind (envArgs_hoare hF fun s h => (ha s h).env) fun sArgs => (rest sArgs).pre fun s h => ?_
    exact ⟨⟨h.1.1, by simp, h.1.2.1, h.1.2.2.mono (by simp)⟩, h.2⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at rest hn ⊢
    refine HoareS.bind (HoareS.pure (Q := fun s a => a = [] ∧ F s) _ fun s h => ⟨rfl, h⟩) fun sArgs =>
      (rest sArgs).pre fun s h => ?_
    obtain ⟨rfl, h⟩ := h
    exact ⟨⟨by simp, by simp, by simp [tvars], (ha s h).env.mono (by simp)⟩, h⟩

end Metastrudel.Frontend.Sparql
