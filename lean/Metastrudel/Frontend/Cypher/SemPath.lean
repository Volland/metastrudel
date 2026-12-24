import Metastrudel.Frontend.Cypher.GuardQuery
import Metastrudel.Frontend.Cypher.Ref
import Metastrudel.Frontend.Sparql.SemOptional

/-!
# Cypher path patterns mean what the reference says

Task 4.2 (add-query-frontends-proofs). `PathS` is the meaning of a path pattern: a node for the
head and a step to a further node for each relationship, with the relationships taken. The
translated goals hold of a valuation exactly when its variables read such a path (`path_sem`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)
open Metastrudel.Datalog.SatProof

/-- The context the reference evaluates in reads the view as the translator does. -/
structure CtxOk (V : List Element) (sc : Scope) (env : Sparql.Env) (labels : List Id) (c : Ref.Ctx) : Prop where
  nt : c.nt = env.nt
  supers : ∀ t, c.supers t = PS.supers V t
  pg : c.pg = pgProj V sc labels

variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {labels : List Id} {c : Ref.Ctx}

/-! ## Names -/

def Resolves (env : Sparql.Env) (s : String) : Prop := ∃ x, resolveIri env.nt s = .ok x

theorem Resolves.eq {s : String} (h : Resolves env s) : resolveIri env.nt s = .ok (idN env s) := by
  obtain ⟨x, h⟩ := h; unfold idN; rw [h]

theorem Resolves.ne {s : String} (h : Resolves env s) : idN env s ≠ Eval.Builtin.here := resolveIri_ne_here h.eq

theorem Resolves.nameOf (hc : CtxOk V sc env labels c) {s : String} (h : Resolves env s) : Ref.nameOf c s = some (idN env s) := by
  unfold Ref.nameOf; rw [hc.nt, h.eq]

def LitOk (l : LitForm) : Prop := ∃ v, cypherLiteral l = .ok v

theorem LitOk.litOf {l : LitForm} (h : LitOk l) : Ref.litOf l = some (cyLitValue l) := by
  obtain ⟨v, h⟩ := h; unfold Ref.litOf cyLitValue; rw [h]

/-- The names and literals of a property map. -/
def PropsOk (env : Sparql.Env) (ps : List PropEntry) : Prop := ∀ p ∈ ps, Resolves env p.key.name ∧ LitOk p.value

structure NodeNm (env : Sparql.Env) (labels : List Id) (n : NodePat) : Prop where
  labels : ∀ l ∈ n.labels, Resolves env l.name ∧ idN env l.name ∈ labels
  props : PropsOk env n.props

structure RelNm (env : Sparql.Env) (r : RelPat) : Prop where
  types : ∀ t ∈ r.types, Resolves env t.name
  props : PropsOk env r.props

structure PathNm (env : Sparql.Env) (labels : List Id) (p : PathPat) : Prop where
  head : NodeNm env labels p.head
  steps : ∀ q ∈ p.steps, RelNm env q.1 ∧ NodeNm env labels q.2

theorem names_run {α : Type} (nm : α → String) (g : α → Id → Goal) : ∀ (xs : List α) (gs : List Goal) (st : TS),
    ((forIn xs gs fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i])) : TM (List Goal)).run env).run st =
      (gs ++ xs.map fun a => g a (idN env (nm a)), st)
  | [], gs, st => by simp; rfl
  | x :: xs, gs, st => by
    rw [List.forIn_cons, run_bind, run_bind, nameId_eq]
    show ((forIn xs (gs ++ [g x (idN env (nm x))]) _ : TM (List Goal)).run env).run st = _
    rw [names_run nm g xs]; simp

theorem mapM_names : ∀ (xs : List Ident) (st : TS), ((xs.mapM (fun t : Ident => nameId t.name) : TM (List Id)).run env).run st =
    (xs.map fun t => idN env t.name, st)
  | [], st => rfl
  | x :: xs, st => by
    rw [List.mapM_cons, run_bind, nameId_eq, run_bind, mapM_names xs]; rfl

/-! ## The property graph -/

theorem mem_nodes {n : Id} : n ∈ (pgProj V sc labels).nodes ↔ ∃ e ∈ V, e.id = n ∧ e.isAtom = true ∧ Metastrudel.inScope V sc n = true := by
  simp only [pgProj, pgNodes, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨e, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨e, h1, rfl, h2, h3⟩
  · rintro ⟨e, h1, rfl, h2, h3⟩; exact ⟨e, ⟨h1, h2, h3⟩, rfl⟩

theorem mem_rels {r : Rel} : r ∈ (pgProj V sc labels).rels ↔ r.src ∈ (pgProj V sc labels).nodes ∧ r.dst ∈ (pgProj V sc labels).nodes ∧
    ∃ e ∈ V, Metastrudel.inScope V sc e.id = true ∧ e.link = some (r.src, .ref r.dst) ∧ r.id = e.id ∧ r.ty = e.type := by
  simp only [pgProj, pgRels, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hs
      split at h
      · rename_i sub ob hl
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          cases h; exact ⟨hc.1, hc.2, e, he, hs, hl, rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨h1, h2, e, he, hs, hl, e1, e2⟩
    refine ⟨e, he, ?_⟩
    rw [ite_eq_left hs, hl]
    dsimp only
    rw [ite_eq_left (by simp [h1, h2])]
    cases r; simp_all

theorem mem_props {x k : Id} {v : Value} : (x, k, v) ∈ (pgProj V sc labels).props ↔
    ∃ e ∈ V, Metastrudel.inScope V sc e.id = true ∧ e.link = some (x, .val v) ∧ k = e.type := by
  simp only [pgProj, pgProps, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hs
      split at h
      · rename_i sub v' hl; cases h; exact ⟨e, he, hs, hl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨e, he, hs, hl, rfl⟩
    exact ⟨e, he, by rw [ite_eq_left hs, hl]⟩

theorem lookup_labels {n : Id} : ∀ {l : List Id}, n ∈ l → (l.map fun n => (n, labels.filter fun k => ofBV V sc (.ref n) k)).lookup n =
    some (labels.filter fun k => ofBV V sc (.ref n) k)
  | [], h => by cases h
  | x :: l, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : n = x
    · subst e; simp
    · rw [show (n == x) = false by simpa using e]
      exact lookup_labels ((List.mem_cons.mp h).resolve_left e)

/-- The Value `v` is one of the property `k` of `x`. -/
def HasProp (c : Ref.Ctx) (x k : Id) (v : Value) : Prop := ∃ t, (x, t, v) ∈ c.pg.props ∧ Ref.readsAs c k t = true

theorem prop_sat (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) {k : Id} (hk : k ≠ Eval.Builtin.here)
    {ρ : Nat → Term} {x : Nat} {id : Id} (hx : ρ x = .ref id) {o : QTerm} (ho : Arg o) {v : Value} (hv : tval ρ o = .val v) :
    GSat V D sc ρ (linkGoal k (.var x) o) ↔ HasProp c id k v := by
  rw [linkGoal_sat hf hk (a := .var x) trivial ho]
  simp only [HasProp, hc.pg, mem_props, Ref.readsAs, hc.supers, List.contains_iff_mem, mem_linkTriples]
  constructor
  · rintro ⟨t, ⟨e, he, hs, hl, ht⟩, ty, hty, hm, h1, h2⟩
    rw [ht] at hty; cases hty
    rw [show tval ρ (.var x) = _ from hx] at h1; cases h1
    rw [hv] at h2; rw [← h2] at hl
    exact ⟨_, ⟨e, he, hs, hl, rfl⟩, hm⟩
  · rintro ⟨_, ⟨e, he, hs, hl, rfl⟩, hm⟩
    exact ⟨⟨id, .link e.type, .val v⟩, ⟨e, he, hs, hl, rfl⟩, _, rfl, hm, hx, hv⟩

/-! ## Nodes -/

theorem props_has (hc : CtxOk V sc env labels c) {ps : List PropEntry} (h : PropsOk env ps) (id : Id) :
    (ps.all fun p => match Ref.nameOf c p.key.name, Ref.litOf p.value with
      | some kid, some val => c.pg.props.any fun (e, t, v) => e == id && Ref.readsAs c kid t && v == val
      | _, _ => false) = true ↔ ∀ p ∈ ps, HasProp c id (idN env p.key.name) (cyLitValue p.value) := by
  rw [List.all_eq_true]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [(h p hp).1.nameOf hc, (h p hp).2.litOf]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, HasProp]
  constructor
  · rintro ⟨⟨e, t, v⟩, hm, ⟨rfl, h2⟩, rfl⟩; exact ⟨t, hm, h2⟩
  · rintro ⟨t, hm, h2⟩; exact ⟨_, hm, ⟨rfl, h2⟩, rfl⟩

theorem props_sat (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) {ps : List PropEntry} (h : PropsOk env ps)
    {ρ : Nat → Term} {x : Nat} {id : Id} (hx : ρ x = .ref id) :
    GSatL V D sc ρ (ps.map fun p => linkGoal (idN env p.key.name) (.var x) (.val (cyLitValue p.value))) ↔
      ∀ p ∈ ps, HasProp c id (idN env p.key.name) (cyLitValue p.value) := by
  rw [gsatL_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun p => imp_congr_right fun hp => prop_sat hf hc (h p hp).1.ne hx (o := .val _) trivial rfl

theorem atom_sat {ρ : Nat → Term} {x : Nat} : GSat V D sc ρ (atomGoal (.var x)) ↔ ∃ id, ρ x = .ref id ∧ id ∈ (pgProj V sc labels).nodes := by
  simp only [atomGoal, isVal, Bool.false_eq_true, ite_false, GSat, LeafSat, lowerMatch, Option.map_none, Option.map_some, MatchSat, optSat_none,
    true_and, factsV, List.mem_filter, Bool.and_eq_true, mem_nodes, end_opt (t := .var x) trivial, tval]
  constructor
  · rintro ⟨e, ⟨he, hs, ha⟩, h, _⟩; exact ⟨e.id, h, e, he, rfl, ha, hs⟩
  · rintro ⟨_, h, e, he, rfl, ha, hs⟩; exact ⟨e, ⟨he, hs, ha⟩, h, by split <;> simp⟩

theorem nodeHas_iff (hc : CtxOk V sc env labels c) {n : NodePat} (h : NodeNm env labels n) {id : Id} (hi : id ∈ c.pg.nodes) :
    Ref.nodeHas c n id = true ↔ (∀ l ∈ n.labels, ofBV V sc (.ref id) (idN env l.name) = true) ∧
      ∀ p ∈ n.props, HasProp c id (idN env p.key.name) (cyLitValue p.value) := by
  unfold Ref.nodeHas
  rw [Bool.and_eq_true]
  refine (and_congr Iff.rfl (props_has hc h.props id)).trans ?_
  rw [List.all_eq_true]
  refine and_congr_left fun _ => forall_congr' fun l => imp_congr_right fun hl => ?_
  rw [(h.labels l hl).1.nameOf hc]
  have : (c.pg.labels.lookup id) = some (labels.filter fun k => ofBV V sc (.ref id) k) := by
    rw [hc.pg] at hi ⊢; exact lookup_labels hi
  rw [this]
  simp [(h.labels l hl).2]

/-- The value a valuation gives a named variable. -/
def rd (w : W) (ρ : Nat → Term) (v : String) : Term := ρ (valOf w.s v)

theorem rd_named {w : W} {ρ : Nat → Term} {v : String} {x : Nat} (n : Named w v x) : rd w ρ v = ρ x := by unfold rd; rw [n.val]

theorem rd_le {w w' : W} (h : W.Le w w') {ρ : Nat → Term} {v : String} {x : Nat} (n : Named w v x) : rd w' ρ v = rd w ρ v := by
  rw [rd_named n, rd_named (n.le h)]

theorem node_sem (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) {n : NodePat} (h : NodeNm env labels n) {w : W} (hw : w.Ok) :
    Run env w (trNode n) fun w1 gs => ∃ x, Named w1 (nodeName n) x ∧
      ∀ ρ, GSatL V D sc ρ gs ↔ ∃ id, ρ x = .ref id ∧ id ∈ c.pg.nodes ∧ Ref.nodeHas c n id = true := by
  unfold trNode
  refine Run.bind (Run.varOf hw _) fun w1 x h1 _ hx => ?_
  refine Run.bind (Run.same h1 (names_run (fun l : Ident => l.name) (fun _ i => ofGoal (.var x) i) n.labels _ w1.s)) fun w2 g1 h2 _ e2 => ?_
  refine Run.bind (Run.same h2 (names_run (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value))) n.props _ w2.s))
    fun w3 g2 h3 _ e3 => Run.pure h3 _ ⟨x, by unfold Named at hx ⊢; rw [e3.1, e2.1]; exact hx, fun ρ => ?_⟩
  rw [e3.2, e2.2, gsatL_append, gsatL_append]
  simp only [GSatL, and_true, atom_sat (labels := labels), hc.pg]
  constructor
  · rintro ⟨⟨⟨id, hi, hn⟩, hl⟩, hp⟩
    refine ⟨id, hi, hn, (nodeHas_iff hc h (by rw [hc.pg]; exact hn)).mpr ⟨fun l hl' => ?_, (props_sat hf hc h.props hi).mp hp⟩⟩
    have := gsatL_iff.mp hl _ (List.mem_map.mpr ⟨l, hl', rfl⟩)
    rw [ofGoal_sat (a := .var x) trivial (h.labels l hl').1.ne] at this
    rw [show tval ρ (.var x) = _ from hi] at this; exact this
  · rintro ⟨id, hi, hn, hh⟩
    obtain ⟨hl, hp⟩ := (nodeHas_iff hc h (by rw [hc.pg]; exact hn)).mp hh
    refine ⟨⟨⟨id, hi, hn⟩, gsatL_iff.mpr fun g hg => ?_⟩, (props_sat hf hc h.props hi).mpr hp⟩
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hg
    rw [ofGoal_sat (a := .var x) trivial (h.labels l hl').1.ne, show tval ρ (.var x) = _ from hi]; exact hl l hl'

/-! ## Relationships -/

/-- The ends of a relationship in a direction of the pattern. -/
def Ends (d : Direction) (a b : Id) (r : Rel) : Prop := match d with
  | .out => r.src = a ∧ r.dst = b
  | .inc => r.dst = a ∧ r.src = b
  | .either => (r.src = a ∧ r.dst = b) ∨ (r.dst = a ∧ r.src = b)

theorem mem_steps {r : RelPat} {a b : Id} {rel : Rel} :
    (rel, b) ∈ Ref.stepsFrom c r a ↔ rel ∈ c.pg.rels ∧ Ref.relHas c r rel = true ∧ Ends r.dir a b rel := by
  unfold Ref.stepsFrom Ends
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, h⟩
    split at h
    · cases h
    · rename_i hh
      have hh : Ref.relHas c r q = true := by simpa using hh
      cases hd : r.dir <;> simp only [hd] at h ⊢
      · split at h
        · rename_i e; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hq, hh, by simpa using e, rfl⟩
        · cases h
      · split at h
        · rename_i e; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hq, hh, by simpa using e, rfl⟩
        · cases h
      · rcases List.mem_append.mp h with h | h
        · split at h
          · rename_i e; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hq, hh, Or.inl ⟨by simpa using e, rfl⟩⟩
          · cases h
        · split at h
          · rename_i e; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hq, hh, Or.inr ⟨by simp at e; exact e.1, rfl⟩⟩
          · cases h
  · rintro ⟨hq, hh, he⟩
    refine ⟨rel, hq, ?_⟩
    rw [ite_eq_right (by simp [hh])]
    cases hd : r.dir <;> simp only [hd] at he ⊢
    · obtain ⟨rfl, rfl⟩ := he; simp
    · obtain ⟨rfl, rfl⟩ := he; simp
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · by_cases e : rel.src = rel.dst
        · simp [e]
        · simp [e]

/-- One alternative of a relationship pattern: a Link between two atoms of the scope. -/
theorem relGoal_sat {ρ : Nat → Term} {x : Nat} {t : Option Id} (ht : ∀ i, t = some i → i ≠ Eval.Builtin.here)
    {ea eb : Nat × Id} (h1 : ρ ea.1 = .ref ea.2) (h2 : ρ eb.1 = .ref eb.2) (n1 : ea.2 ∈ (pgProj V sc labels).nodes) (n2 : eb.2 ∈ (pgProj V sc labels).nodes) :
    GSatL V D sc ρ [.match_ ⟨some (.var x), none, t.map .const, some (.var ea.1), some (.var eb.1), true, some .link⟩] ↔
      ∃ r ∈ (pgProj V sc labels).rels, ρ x = .ref r.id ∧ r.src = ea.2 ∧ r.dst = eb.2 ∧ ∀ i, t = some i → i ∈ PS.supers V r.ty := by
  have ty : ∀ e : Element, (∀ d, (t.map Slot.const).map lowerSlot = some d → ∃ u ∈ PS.supers V e.type, d.get sc (tot ρ) = some (.ref u)) ↔
      ∀ i, t = some i → i ∈ PS.supers V e.type := fun e => by
    cases t with
    | none => simp
    | some i =>
      have := ht i rfl
      simp only [Option.map_some, Option.some.injEq, forall_eq', lowerSlot, lowerConst, ite_eq_right this, DTerm.get, Term.ref.injEq]
      exact ⟨fun ⟨u, h, e⟩ => e ▸ h, fun h => ⟨i, h, rfl⟩⟩
  simp only [GSatL, and_true, GSat, LeafSat, lowerMatch, Option.map_none, Option.map_some, MatchSat, optSat_none, true_and, ite_true, factsV,
    List.mem_filter, Bool.and_eq_true, ty]
  simp only [show ∀ i : Nat, lowerSlot (.var i) = lowerSlot (slotOf (.var i)) from fun _ => rfl, end_opt (t := .var _) (show Arg (.var _) from trivial), tval, h1, h2]
  constructor
  · rintro ⟨e, ⟨he, hs, hl⟩, hx, hk, ht⟩
    cases hk' : e.link with
    | none => simp [Element.isLink, hk'] at hl
    | some k =>
      obtain ⟨sub, ob⟩ := k
      simp only [hk'] at hk
      obtain ⟨h3, h4⟩ := hk; cases h3; subst h4
      exact ⟨⟨e.id, e.type, ea.2, eb.2⟩, mem_rels.mpr ⟨n1, n2, e, he, hs, hk', rfl, rfl⟩, hx, rfl, rfl, ht⟩
  · rintro ⟨r, hr, hx, e1, e2, ht⟩
    obtain ⟨_, _, e, he, hs, hk, e3, e4⟩ := mem_rels.mp hr
    refine ⟨e, ⟨he, hs, by simp [Element.isLink, hk]⟩, by rw [hx, e3], ?_, e4 ▸ ht⟩
    simp [hk, e1, e2]

/-- A relationship has a type of the pattern. -/
def TypesOk (V : List Element) (env : Sparql.Env) (q : RelPat) (r : Rel) : Prop :=
  q.types = [] ∨ ∃ t ∈ q.types, idN env t.name ∈ PS.supers V r.ty

theorem relHas_iff (hc : CtxOk V sc env labels c) {q : RelPat} (h : RelNm env q) {r : Rel} :
    Ref.relHas c q r = true ↔ TypesOk V env q r ∧ ∀ p ∈ q.props, HasProp c r.id (idN env p.key.name) (cyLitValue p.value) := by
  unfold Ref.relHas TypesOk
  rw [Bool.and_eq_true]
  refine (and_congr Iff.rfl (props_has hc h.props r.id)).trans (and_congr_left fun _ => ?_)
  rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true]
  refine or_congr Iff.rfl (exists_congr fun t => and_congr_right fun ht => ?_)
  rw [(h.types t ht).nameOf hc]
  simp [Ref.readsAs, hc.supers]

theorem mem_relAlts {d : Direction} {a b : Nat} {tys : List Id} {t : Option Id} {e : Nat × Nat} :
    (t, e) ∈ relAlts d a b tys ↔ ((tys = [] ∧ t = none) ∨ ∃ i ∈ tys, t = some i) ∧ e ∈ relEnds d a b := by
  unfold relAlts
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  have e : t ∈ (if tys.isEmpty then [none] else tys.map some) ↔ (tys = [] ∧ t = none) ∨ ∃ i ∈ tys, t = some i := by
    cases tys with
    | nil => simp
    | cons i is => simp [eq_comm]
  rw [← e]
  constructor
  · rintro ⟨_, h, _, h', rfl, rfl⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨_, h, _, h', rfl, rfl⟩

/-- The Link goal of an alternative. -/
def altGoal (x : Nat) (p : Option Id × (Nat × Nat)) : Goal :=
  .match_ ⟨some (.var x), none, p.1.map .const, some (.var p.2.1), some (.var p.2.2), true, some .link⟩

theorem alts_sat {q : RelPat} (h : RelNm env q) {ρ : Nat → Term} {x a b : Nat} {ia ib : Id} (h1 : ρ a = .ref ia) (h2 : ρ b = .ref ib)
    (n1 : ia ∈ (pgProj V sc labels).nodes) (n2 : ib ∈ (pgProj V sc labels).nodes) :
    (∃ p ∈ relAlts q.dir a b (q.types.map fun t => idN env t.name), GSatL V D sc ρ [altGoal x p]) ↔
      ∃ r ∈ (pgProj V sc labels).rels, ρ x = .ref r.id ∧ Ends q.dir ia ib r ∧ TypesOk V env q r := by
  have ty : ∀ {t : Option Id}, ((q.types.map (fun t => idN env t.name) = [] ∧ t = none) ∨ ∃ i ∈ q.types.map fun t => idN env t.name, t = some i) →
      ∀ i, t = some i → i ≠ Eval.Builtin.here := by
    rintro t (⟨_, rfl⟩ | ⟨i, hi, rfl⟩) j hj
    · cases hj
    · cases hj; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi; exact (h.types u hu).ne
  constructor
  · rintro ⟨⟨t, e⟩, hp, hs⟩
    obtain ⟨ht, he⟩ := mem_relAlts.mp hp
    have tk : ∀ r : Rel, (∀ i, t = some i → i ∈ PS.supers V r.ty) → TypesOk V env q r := fun r hr => by
      rcases ht with ⟨hn, _⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl (by simpa using hn)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi; exact Or.inr ⟨u, hu, hr _ rfl⟩
    have fwd := (relGoal_sat (D := D) (x := x) (ty ht) (ea := (a, ia)) (eb := (b, ib)) h1 h2 n1 n2).mp
    have bwd := (relGoal_sat (D := D) (x := x) (ty ht) (ea := (b, ib)) (eb := (a, ia)) h2 h1 n2 n1).mp
    cases hd : q.dir <;> simp only [hd, relEnds, List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he; obtain ⟨r, hr, hx, e1, e2, e3⟩ := fwd hs; exact ⟨r, hr, hx, ⟨e1, e2⟩, tk r e3⟩
    · subst he; obtain ⟨r, hr, hx, e1, e2, e3⟩ := bwd hs; exact ⟨r, hr, hx, ⟨e2, e1⟩, tk r e3⟩
    · rcases he with rfl | rfl
      · obtain ⟨r, hr, hx, e1, e2, e3⟩ := fwd hs; exact ⟨r, hr, hx, Or.inl ⟨e1, e2⟩, tk r e3⟩
      · obtain ⟨r, hr, hx, e1, e2, e3⟩ := bwd hs; exact ⟨r, hr, hx, Or.inr ⟨e2, e1⟩, tk r e3⟩
  · rintro ⟨r, hr, hx, he, ht⟩
    obtain ⟨t, ht, ht'⟩ : ∃ t : Option Id, ((q.types.map (fun t => idN env t.name) = [] ∧ t = none) ∨ ∃ i ∈ q.types.map fun t => idN env t.name, t = some i) ∧
        ∀ i, t = some i → i ∈ PS.supers V r.ty := by
      rcases ht with ht | ⟨u, hu, ht⟩
      · exact ⟨none, Or.inl ⟨by simp [ht], rfl⟩, fun _ h => by cases h⟩
      · exact ⟨some _, Or.inr ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩, fun _ h => by cases h; exact ht⟩
    have fwd := (relGoal_sat (D := D) (x := x) (ty ht) (ea := (a, ia)) (eb := (b, ib)) h1 h2 n1 n2).mpr
    have bwd := (relGoal_sat (D := D) (x := x) (ty ht) (ea := (b, ib)) (eb := (a, ia)) h2 h1 n2 n1).mpr
    have F : r.src = ia ∧ r.dst = ib → (a, b) ∈ relEnds q.dir a b → ∃ p ∈ relAlts q.dir a b (q.types.map fun t => idN env t.name), GSatL V D sc ρ [altGoal x p] :=
      fun e m => ⟨(t, (a, b)), mem_relAlts.mpr ⟨ht, m⟩, fwd ⟨r, hr, hx, e.1, e.2, ht'⟩⟩
    have B : r.dst = ia ∧ r.src = ib → (b, a) ∈ relEnds q.dir a b → ∃ p ∈ relAlts q.dir a b (q.types.map fun t => idN env t.name), GSatL V D sc ρ [altGoal x p] :=
      fun e m => ⟨(t, (b, a)), mem_relAlts.mpr ⟨ht, m⟩, bwd ⟨r, hr, hx, e.2, e.1, ht'⟩⟩
    cases hd : q.dir <;> simp only [hd, Ends, relEnds] at he F B ⊢
    · exact F he (by simp)
    · exact B he (by simp)
    · exact he.elim (fun e => F e (by simp)) fun e => B e (by simp)

theorem rel_sem (hD : DefEq V D F) (hs : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    (fe : FEnv) {q : RelPat} (hq : RelNm env q) {a b : Nat} {w : W} (hw : w.Ok) (ha : RT w fe (.var a)) (hb : RT w fe (.var b))
    (h : List.lookup (relName q) fe = some tt) : Run env w (trRel q a b) fun w1 r => Named w1 (relName q) r.2 ∧ (w1.s.defs.toList <+: F →
      ∀ ρ ia ib, ρ a = .ref ia → ρ b = .ref ib → ia ∈ c.pg.nodes → ib ∈ c.pg.nodes →
        (GSatL V D sc ρ r.1 ↔ ∃ rel ∈ c.pg.rels, ρ r.2 = .ref rel.id ∧ Ends q.dir ia ib rel ∧ Ref.relHas c q rel = true)) := by
  unfold trRel
  refine Run.bind (Run.varOf hw _) fun w1 x h1 le1 hx => ?_
  refine Run.bind (Run.same h1 (mapM_names q.types w1.s)) fun w2 tys h2 le2 e2 => ?_
  obtain ⟨rfl, rfl⟩ := e2
  have R : ∀ w3, w3.Ok → W.Le w2 w3 → RT w3 fe (.var x) ∧ RT w3 fe (.var a) ∧ RT w3 fe (.var b) := fun w3 h3 l =>
    ⟨RT.named h3 (hx.le l) h, ha.le hw h3 (le1.trans l), hb.le hw h3 (le1.trans l)⟩
  -- the property goals after goals that mean the relationship
  have props : ∀ (gs : List Goal) (w3 : W), w3.Ok → W.Le w2 w3 →
      (w3.s.defs.toList <+: F → ∀ ρ ia ib, ρ a = .ref ia → ρ b = .ref ib → ia ∈ (pgProj V sc labels).nodes → ib ∈ (pgProj V sc labels).nodes →
        (GSatL V D sc ρ gs ↔ ∃ rel ∈ (pgProj V sc labels).rels, ρ x = .ref rel.id ∧ Ends q.dir ia ib rel ∧ TypesOk V env q rel)) →
      Run env w3 (do let r ← forIn q.props gs fun p r => do let i ← nameId p.key.name; pure (ForInStep.yield (r ++ [linkGoal i (.var x) (.val (cyLitValue p.value))]))
                     pure (r, x) : TM (List Goal × Nat)) fun w4 r => Named w4 (relName q) r.2 ∧ (w4.s.defs.toList <+: F →
        ∀ ρ ia ib, ρ a = .ref ia → ρ b = .ref ib → ia ∈ c.pg.nodes → ib ∈ c.pg.nodes →
        (GSatL V D sc ρ r.1 ↔ ∃ rel ∈ c.pg.rels, ρ r.2 = .ref rel.id ∧ Ends q.dir ia ib rel ∧ Ref.relHas c q rel = true)) := fun gs w3 h3 l m => by
    refine Run.bind (Run.same h3 (names_run (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value))) q.props gs w3.s))
      fun w4 g h4 _ e4 => ?_
    obtain ⟨rfl, rfl⟩ := e4
    refine Run.pure h4 _ ⟨hx.le l, fun hF ρ ia ib h1 h2 n1 n2 => ?_⟩
    rw [hc.pg] at n1 n2 ⊢
    dsimp only
    rw [gsatL_append, m hF ρ ia ib h1 h2 n1 n2]
    constructor
    · rintro ⟨⟨r, hr, hx, he, ht⟩, hp⟩
      exact ⟨r, hr, hx, he, (relHas_iff hc hq).mpr ⟨ht, (props_sat hf hc hq.props hx).mp hp⟩⟩
    · rintro ⟨r, hr, hx, he, hh⟩
      obtain ⟨ht, hp⟩ := (relHas_iff hc hq).mp hh
      exact ⟨⟨r, hr, hx, he, ht⟩, (props_sat hf hc hq.props hx).mpr hp⟩
  dsimp only
  have al := fun ρ ia ib h1 h2 n1 n2 => alts_sat (V := V) (D := D) (sc := sc) (labels := labels) hq (ρ := ρ) (x := x) (a := a) (b := b) (ia := ia) (ib := ib) h1 h2 n1 n2
  have ends := relAlts_ends (d := q.dir) (a := a) (b := b) (tys := q.types.map fun t => idN env t.name)
  generalize relAlts q.dir a b (q.types.map fun t => idN env t.name) = alts at al ends
  split
  · refine props _ w2 h2 (W.Le.refl _) fun _ ρ ia ib h1 h2 n1 n2 => ?_
    rw [← al ρ ia ib h1 h2 n1 n2]
    simp only [List.mem_singleton, exists_eq_left]; rfl
  · refine Run.bind (Run.newDefIs h2 ((realZs [.var x, .var a, .var b]).map (·.1)) (realZs_wf _) _ _ fun c hc => ?_) fun w3 j h3 le3 d =>
      props _ w3 h3 le3 fun hF ρ ia ib h1 h2 n1 n2 => ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨r1, r2, r3⟩ := R w2 h2 (W.Le.refl _)
      obtain ⟨e1, e2⟩ := ends p hp
      refine ClauseG.real (kap w2 fe) (fun t ht => ?_) ((relGoal_guard r1 ?_ ?_ p.1).any _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact ⟨by simp [ff], RT.usable (by assumption)⟩
      · rcases e1 with e | e <;> rw [e] <;> assumption
      · rcases e2 with e | e <;> rw [e] <;> assumption
    · have args : ∀ t ∈ [(.var x : QTerm), .var a, .var b], Arg t := by simp [Arg]
      simp only [GSatL, and_true]
      rw [callDef_sat hD hs (defs_look hF d.2) args (by
        intro c hc; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc; exact args)]
      constructor
      · rintro ⟨c, hc, ρ', k1, k2⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        simp only [List.map_cons, List.map_nil, tval, List.cons.injEq, and_true] at k2
        obtain ⟨e1, e2, e3⟩ := k2
        rw [← e1]; exact (al ρ' ia ib (e2.trans h1) (e3.trans h2) n1 n2).mp ⟨p, hp, k1⟩
      · intro k
        obtain ⟨p, hp, k⟩ := (al ρ ia ib h1 h2 n1 n2).mpr k
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ρ, k, rfl⟩

/-! ## Paths -/

/-- The steps of a path from node `a`, for the values `g` of the variables. -/
def StepsHold (c : Ref.Ctx) (g : String → Option Term) : Id → List (RelPat × NodePat) → Prop
  | _, [] => True
  | a, (r, n) :: rest => ∃ rel b, rel ∈ c.pg.rels ∧ Ref.relHas c r rel = true ∧ Ends r.dir a b rel ∧ b ∈ c.pg.nodes ∧ Ref.nodeHas c n b = true ∧
      g (relName r) = some (.ref rel.id) ∧ g (nodeName n) = some (.ref b) ∧ StepsHold c g b rest

def PathHolds (c : Ref.Ctx) (g : String → Option Term) (p : PathPat) : Prop :=
  ∃ h ∈ c.pg.nodes, Ref.nodeHas c p.head h = true ∧ g (nodeName p.head) = some (.ref h) ∧ StepsHold c g h p.steps

def relNames (p : PathPat) : List String := p.steps.map fun q => relName q.1

theorem StepsHold.congr {g g' : String → Option Term} : ∀ {ps : List (RelPat × NodePat)} {a : Id},
    (∀ q ∈ ps, g (relName q.1) = g' (relName q.1) ∧ g (nodeName q.2) = g' (nodeName q.2)) → StepsHold c g a ps → StepsHold c g' a ps
  | [], _, _, _ => trivial
  | (r, n) :: ps, a, h, ⟨rel, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
    obtain ⟨e1, e2⟩ := h (r, n) (by simp)
    exact ⟨rel, b, h1, h2, h3, h4, h5, e1 ▸ h6, e2 ▸ h7, StepsHold.congr (fun q hq => h q (by simp [hq])) h8⟩

/-- The last node of the steps. -/
def endOf (h : String) : List (RelPat × NodePat) → String
  | [] => h
  | q :: ps => endOf (nodeName q.2) ps

theorem endOf_append (h : String) : ∀ (ps : List (RelPat × NodePat)) (q : RelPat × NodePat), endOf h (ps ++ [q]) = nodeName q.2
  | [], _ => rfl
  | _ :: ps, q => endOf_append _ ps q

theorem StepsHold.end {g : String → Option Term} : ∀ {ps : List (RelPat × NodePat)} {a : Id} {h : String}, a ∈ c.pg.nodes → g h = some (.ref a) →
    StepsHold c g a ps → ∃ b ∈ c.pg.nodes, g (endOf h ps) = some (.ref b)
  | [], a, _, hn, hg, _ => ⟨a, hn, hg⟩
  | (r, n) :: ps, a, h, _, _, ⟨_, b, _, _, _, h4, _, _, h7, h8⟩ => StepsHold.end (ps := ps) h4 h7 h8

theorem StepsHold.snoc {g : String → Option Term} {r : RelPat} {n : NodePat} : ∀ {ps : List (RelPat × NodePat)} {a : Id} {h : String}, g h = some (.ref a) →
    (StepsHold c g a (ps ++ [(r, n)]) ↔ StepsHold c g a ps ∧ ∃ e, g (endOf h ps) = some (.ref e) ∧ StepsHold c g e [(r, n)])
  | [], a, h, hg => by
    simp only [List.nil_append, endOf]
    exact ⟨fun k => ⟨trivial, a, hg, k⟩, fun ⟨_, e, k1, k2⟩ => by rw [hg] at k1; cases k1; exact k2⟩
  | (r', n') :: ps, a, h, hg => by
    rw [List.cons_append]
    constructor
    · rintro ⟨rel, b, h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨k1, k2⟩ := (StepsHold.snoc (ps := ps) h7).mp h8
      exact ⟨⟨rel, b, h1, h2, h3, h4, h5, h6, h7, k1⟩, k2⟩
    · rintro ⟨⟨rel, b, h1, h2, h3, h4, h5, h6, h7, k1⟩, k2⟩
      exact ⟨rel, b, h1, h2, h3, h4, h5, h6, h7, (StepsHold.snoc (ps := ps) h7).mpr ⟨k1, k2⟩⟩

theorem path_sem (hD : DefEq V D F) (hs : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    (fe : FEnv) {p : PathPat} (hp : PathNm env labels p) {w : W} (hw : w.Ok) (h : ∀ v ∈ pathNames' p, List.lookup v fe = some tt) :
    Run env w (trPath p) fun w1 r => (∀ v ∈ pathNames' p, ∃ x, Named w1 v x) ∧ r.2 = (relNames p).map (valOf w1.s) ∧
      (w1.s.defs.toList <+: F → ∀ ρ, GSatL V D sc ρ r.1 ↔ PathHolds c (fun v => some (rd w1 ρ v)) p) := by
  unfold trPath
  refine Run.bind (Run.varOf hw _) fun w1 hx h1 _ nx => ?_
  have h0 : List.lookup (nodeName p.head) fe = some tt := h _ (by simp [pathNames'])
  refine Run.bind (node_sem hf hc hp.head h1) fun w2 gs h2 le2 ⟨hx', nx', m0⟩ => ?_
  have : hx' = hx := by have := nx.le le2; unfold Named at this nx'; rw [this] at nx'; exact (Option.some.inj nx').symm
  subst this
  dsimp only
  have key : ∀ d q r, p.steps = d ++ q :: r → List.lookup (relName q.1) fe = some tt ∧ List.lookup (nodeName q.2) fe = some tt := fun d q r e => by
    have : q ∈ p.steps := by rw [e]; simp
    exact ⟨h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, this, by simp⟩)), h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, this, by simp⟩))⟩
  refine Run.bind (Run.forIn _ (fun d w3 (st : List Goal × Nat × List Nat) => (∀ q ∈ d, ∃ x y, Named w3 (relName q.1) x ∧ Named w3 (nodeName q.2) y) ∧
    Named w3 (nodeName p.head) hx' ∧ Named w3 (endOf (nodeName p.head) d) st.2.1 ∧ List.lookup (endOf (nodeName p.head) d) fe = some tt ∧
    st.2.2 = d.map (fun q => valOf w3.s (relName q.1)) ∧ (w3.s.defs.toList <+: F → ∀ ρ, GSatL V D sc ρ st.1 ↔
      PathHolds c (fun v => some (rd w3 ρ v)) ⟨p.head, d⟩))
    p.steps [] w2 (gs, hx', []) h2 ⟨by simp, nx', nx', h0, rfl, fun _ ρ => ?_⟩ ?_)
    fun w3 st h3 _ q => Run.pure h3 _ ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [m0]; simp only [PathHolds, StepsHold, and_true, rd_named nx', Option.some.injEq]
    exact ⟨fun ⟨i, a, b, c⟩ => ⟨i, b, c, a⟩, fun ⟨i, b, c, a⟩ => ⟨i, a, b, c⟩⟩
  · rintro w3 d ⟨q, n⟩ ⟨g, prev, rels⟩ h3 _ ⟨r, hr⟩ ⟨i1, i2, i3, i4, i5, i6⟩
    have hr : p.steps = d ++ (q, n) :: r := by simpa using hr
    obtain ⟨k1, k2⟩ := key d (q, n) r hr
    obtain ⟨nq, nn⟩ := hp.steps (q, n) (by rw [hr]; simp)
    dsimp only at k1 k2 i1 i2 i3 i4 i5 i6 nq nn ⊢
    refine Run.bind (Run.varOf h3 _) fun w4 y h4 le4 ny => ?_
    refine Run.bind (rel_sem hD hs hf hc fe nq h4 (RT.named h4 (i3.le le4) i4) (RT.named h4 ny k2) k1) fun w5 rr h5 le5 q5 => ?_
    refine Run.bind (node_sem hf hc nn h5) fun w6 ng h6 le6 q6 => Run.pure h6 _ ⟨_, rfl, ?_⟩
    obtain ⟨y', ny', q6⟩ := q6
    obtain ⟨nr, q5⟩ := q5
    have l46 := le5.trans le6
    have l36 := le4.trans l46
    have : y' = y := by have := ny.le l46; unfold Named at this ny'; rw [this] at ny'; exact (Option.some.inj ny').symm
    subst this
    refine ⟨fun z hz => ?_, i2.le l36, by rw [endOf_append]; exact ny', by rw [endOf_append]; exact k2, ?_, fun hF ρ => ?_⟩
    · rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨x, y, n1, n2⟩ := i1 z hz; exact ⟨x, y, n1.le l36, n2.le l36⟩
      · rw [List.mem_singleton] at hz; subst hz; exact ⟨_, _, nr.le le6, ny'⟩
    · rw [i5, List.map_append]
      refine congr (congrArg _ ?_) ?_
      · refine List.map_inj_left.mpr fun z hz => ?_
        obtain ⟨x, _, n1, _⟩ := i1 z hz
        rw [n1.val, (n1.le l36).val]
      · simp [(nr.le le6).val]
    · have hF5 := le6.grows.defs.trans hF
      have hF3 := (le4.trans le5).grows.defs.trans hF5
      have cg : PathHolds c (fun v => some (rd w3 ρ v)) ⟨p.head, d⟩ ↔ PathHolds c (fun v => some (rd w6 ρ v)) ⟨p.head, d⟩ := by
        have e1 : ∀ q ∈ d, rd w6 ρ (relName q.1) = rd w3 ρ (relName q.1) ∧ rd w6 ρ (nodeName q.2) = rd w3 ρ (nodeName q.2) := fun q hq => by
          obtain ⟨x, y, n1, n2⟩ := i1 q hq; exact ⟨rd_le l36 n1, rd_le l36 n2⟩
        unfold PathHolds
        dsimp only
        rw [rd_le l36 i2]
        exact exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          ⟨StepsHold.congr fun q hq => ⟨by rw [(e1 q hq).1], by rw [(e1 q hq).2]⟩, StepsHold.congr fun q hq => ⟨by rw [(e1 q hq).1], by rw [(e1 q hq).2]⟩⟩
      dsimp only
      rw [gsatL_append, gsatL_append, i6 hF3 ρ, cg, q6 ρ]
      have r1 : rd w6 ρ (relName q) = ρ rr.2 := rd_named (nr.le le6)
      have r2 : rd w6 ρ (nodeName n) = ρ y' := rd_named ny'
      have r3 : rd w6 ρ (endOf (nodeName p.head) d) = ρ prev := rd_named (i3.le l36)
      constructor
      · rintro ⟨⟨⟨h, a1, a2, a3, a4⟩, b1⟩, i, c1, c2, c3⟩
        obtain ⟨e, he, hg⟩ := a4.end a1 a3
        have hg' : ρ prev = .ref e := by rw [← r3]; exact Option.some.inj hg
        obtain ⟨rel, d1, d2, d3, d4⟩ := (q5 hF5 ρ e i hg' c1 he c2).mp b1
        exact ⟨h, a1, a2, a3, (StepsHold.snoc a3).mpr ⟨a4, e, hg, rel, i, d1, d4, d3, c2, c3, congrArg some (r1.trans d2), congrArg some (r2.trans c1), trivial⟩⟩
      · rintro ⟨h, a1, a2, a3, a4⟩
        obtain ⟨a4, e, hg, rel, i, d1, d4, d3, c2, c3, d2, c1, _⟩ := (StepsHold.snoc a3).mp a4
        obtain ⟨e', he, hg'⟩ := a4.end a1 a3
        dsimp only at hg hg' d2 c1
        rw [hg] at hg'; cases hg'
        rw [r3] at hg; rw [r1] at d2; rw [r2] at c1
        have c1 := Option.some.inj c1
        exact ⟨⟨⟨h, a1, a2, a3, a4⟩, (q5 hF5 ρ e i (Option.some.inj hg) c1 he c2).mpr ⟨rel, d1, Option.some.inj d2, d3, d4⟩⟩, i, c1, c2, c3⟩
  · unfold pathNames' at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, q.2.1⟩
    · obtain ⟨z, hz, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨x, y, n1, n2⟩ := q.1 z (by simpa using hz)
      simp at hv; rcases hv with rfl | rfl
      · exact ⟨_, n1⟩
      · exact ⟨_, n2⟩
  · rw [q.2.2.2.2.1]; simp [relNames]
  · intro hF ρ; exact q.2.2.2.2.2 hF ρ

end Metastrudel.Frontend.Cypher
