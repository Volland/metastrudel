import Metastrudel.Check.Drain
import Metastrudel.CodecDecode

/-!
# One drain is enough

Task 2.4 of `prove-checker-invariants`: `drain_quiescent`. `Step` lists what is known of the live
Elements after a drain commit. From it, a new Verdict reads back as `newVerdict` and is complete, a
kept Verdict reads as before and stays complete, and every live Verdict is one of the two.
-/
namespace Metastrudel
namespace Check
namespace DP

open Typing Typing.Aff LF

/-! ## Lists -/

theorem mem_dedupAdj' {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ l → x ∈ dedupAdj l
  | [], _, h => by cases h
  | [_], _, h => h
  | a :: b :: rest, x, h => by
    simp only [dedupAdj]
    split
    · rename_i hab
      refine mem_dedupAdj' (b :: rest) x ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact hab ▸ List.mem_cons_self
      · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupAdj' (b :: rest) x h)

theorem mem_normalize {d : Delta} {op : Op} : op ∈ d.normalize ↔ op ∈ d := by
  unfold Delta.normalize
  exact ⟨fun h => (List.mergeSort_perm _ _).mem_iff.1 (mem_dedupAdj _ _ h),
    fun h => mem_dedupAdj' _ _ ((List.mergeSort_perm _ _).mem_iff.2 h)⟩

theorem filter_one {l : List Element} (hn : l.Nodup) {q : Element → Bool} {a : Element} (ha : a ∈ l) (hq : q a = true)
    (h : ∀ b ∈ l, q b = true → b = a) : (l.filter q).length = 1 := by
  have h1 : (l.filter q).length ≤ [a].length :=
    List.Nodup.length_le_of_subset (hn.filter q) fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx; simp [h x h1 h2]
  have h2 : 0 < (l.filter q).length := List.length_pos_of_mem (List.mem_filter.2 ⟨ha, hq⟩)
  simp only [List.length_singleton] at h1; omega

theorem of_filter_one {l : List Element} {q : Element → Bool} (h : (l.filter q).length = 1) :
    ∃ a ∈ l, q a = true ∧ ∀ b ∈ l, q b = true → b = a := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h
  have hm : a ∈ l.filter q := by rw [ha]; exact List.mem_cons_self
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
  refine ⟨a, h1, h2, fun b hb hq => ?_⟩
  have : b ∈ l.filter q := List.mem_filter.2 ⟨hb, hq⟩
  rw [ha] at this; simpa using this

theorem live_of {g : Graph} {e : Element} (h : e ∈ g.liveSet) : e.live = true := (List.mem_filter.1 h).2

theorem objOf_some {g : Graph} {x τ : Id} {b : Term} {e : Element} (he : e ∈ g.liveSet) (ht : e.type = τ)
    (hl : e.link = some (x, b))
    (hu : ∀ e' ∈ g.liveSet, e'.type = τ → e'.subject? = some x → e'.object? = some b) :
    objOf g.liveSet x τ = some b := by
  unfold objOf
  cases hf : g.liveSet.find? (fun e => e.live && e.type == τ && e.subject? == some x) with
  | none =>
    have := List.find?_eq_none.1 hf e he
    simp [live_of he, ht, Element.subject?, hl] at this
  | some e' =>
    have h1 := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact hu e' (List.mem_of_find?_eq_some hf) h1.1.2 h1.2

theorem objOf_none {g : Graph} {x τ : Id} (h : ∀ e ∈ g.liveSet, e.type = τ → e.subject? ≠ some x) :
    objOf g.liveSet x τ = none := by
  unfold objOf
  rw [List.find?_eq_none.2]; · rfl
  intro e he hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact h e he hq.1.2 hq.2

theorem objOf_link {g : Graph} {x τ : Id} {b : Term} (h : objOf g.liveSet x τ = some b) :
    ∃ e ∈ g.liveSet, e.type = τ ∧ e.link = some (x, b) := by
  unfold objOf at h
  cases hf : g.liveSet.find? (fun e => e.live && e.type == τ && e.subject? == some x) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    have h1 := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    refine ⟨e, List.mem_of_find?_eq_some hf, h1.1.2, ?_⟩
    have h2 := h1.2
    cases hl : e.link with
    | none => simp [Element.subject?, hl] at h2
    | some p =>
      obtain ⟨s, o⟩ := p
      simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at h2
      simp only [Option.bind_some, Element.object?, hl, Option.map_some, Option.some.injEq] at h
      rw [h2, h]

/-! ## What a drain writes -/

/-- The Links of a new Verdict: type and object. -/
def fields (v : Verdict) : List (Id × Term) :=
  [(Chk.carrier, .ref v.ob.carrier), (Chk.subject, v.ob.subject), (Chk.context, .ref v.ob.ctx),
   (Chk.refined, .ref v.ob.refined), (Chk.predicate, .ref v.ob.pred), (Chk.judgedAt, .val (.time v.judgedAt)),
   (Chk.outcome, strV v.outcome.name), (Chk.steps, .val (.int v.steps)), (Chk.stepLimit, .val (.int v.limit)),
   (Chk.engine, strV v.engine), (Chk.frameDigest, .val (.bytes v.frameDigest))]

theorem fields_types (v : Verdict) : (fields v).map (·.1) = requiredLinks := rfl

theorem fields_inj {v : Verdict} {p q : Id × Term} (hp : p ∈ fields v) (hq : q ∈ fields v) (h : p.1 = q.1) : p = q := by
  have key : ∀ l : List (Id × Term), (l.map (·.1)).Nodup → ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q := by
    intro l; induction l with
    | nil => intro _ p hp; cases hp
    | cons a l ih =>
      intro hn p hp q hq h
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hp with hpa | hp <;> rcases List.mem_cons.1 hq with hqa | hq
      · rw [hpa, hqa]
      · exact absurd (List.mem_map.2 ⟨q, hq, by rw [← h, hpa]⟩) hn.1
      · exact absurd (List.mem_map.2 ⟨p, hp, by rw [h, hqa]⟩) hn.1
      · exact ih hn.2 p hp q hq h
  exact key _ (by rw [fields_types]; decide) p hp q hq h

/-- `e` is the Atom, or one of the Links, of the Verdict `v`. -/
def Of (v : Verdict) (e : Element) : Prop :=
  e.home = ledger ∧ ((e.id = v.id ∧ e.type = Chk.Verdict ∧ e.link = none) ∨
    ∃ p ∈ fields v, e.id = vlinkId v.id p.1 ∧ e.type = p.1 ∧ e.link = some (v.id, p.2))

/-- The assert of the Link of `v` for one field. -/
def linkN (g : Graph) (v : Verdict) (p : Id × Term) : NewElement :=
  ⟨vlinkId v.id p.1, ledger, p.1, some (v.id, p.2),
    some (match p.2 with | .ref x => liveValid g.liveSet x | .val _ => ⟨Timestamp.min, none⟩)⟩

theorem verdictOps_eq (g : Graph) {v : Verdict} (hc : v.cert = none) (hn : v.note = none) :
    verdictOps g v = .assert ⟨v.id, ledger, Chk.Verdict, none, some ⟨Timestamp.min, none⟩⟩ ::
      (fields v).map fun p => .assert (linkN g v p) := by
  unfold verdictOps
  rw [hc, hn]
  simp only [List.append_nil]
  rfl

theorem of_ops {g : Graph} {v : Verdict} (hc : v.cert = none) (hn : v.note = none) {n : NewElement}
    (h : Op.assert n ∈ verdictOps g v) : n.home = ledger ∧ ((n.id = v.id ∧ n.type = Chk.Verdict ∧ n.link = none) ∨
      ∃ p ∈ fields v, n.id = vlinkId v.id p.1 ∧ n.type = p.1 ∧ n.link = some (v.id, p.2)) := by
  rw [verdictOps_eq g hc hn] at h
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨p, hp, h⟩ := List.mem_map.1 h
    cases h; exact ⟨rfl, .inr ⟨p, hp, rfl, rfl, rfl⟩⟩

theorem atom_op (g : Graph) {v : Verdict} (hc : v.cert = none) (hn : v.note = none) :
    ∃ n, Op.assert n ∈ verdictOps g v ∧ n.id = v.id ∧ n.home = ledger ∧ n.type = Chk.Verdict ∧ n.link = none :=
  ⟨_, by rw [verdictOps_eq g hc hn]; exact List.mem_cons_self, rfl, rfl, rfl, rfl⟩

theorem link_op (g : Graph) {v : Verdict} (hc : v.cert = none) (hn : v.note = none) {p : Id × Term} (hp : p ∈ fields v) :
    ∃ n, Op.assert n ∈ verdictOps g v ∧
      n.id = vlinkId v.id p.1 ∧ n.home = ledger ∧ n.type = p.1 ∧ n.link = some (v.id, p.2) :=
  ⟨linkN g v p, by rw [verdictOps_eq g hc hn]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp), rfl, rfl, rfl, rfl⟩

/-- The live Elements after a drain commit. -/
structure Step (J : Judge Frame) (g : Graph) (t : Timestamp) (g' : Graph) (C : List Id) : Prop where
  a : Side g.liveSet
  b : Side g'.liveSet
  live : ∀ e ∈ g.liveSet, ∀ s o, e.link = some (s, o) → PS.has g.liveSet s = true
  back : ∀ e ∈ g'.liveSet, (e ∈ g.liveSet ∧ e.id ∉ C) ∨ ∃ o ∈ pending g, Of (newVerdict J g t o) e
  keep : ∀ e ∈ g.liveSet, e.id ∉ C → e ∈ g'.liveSet
  atom : ∀ o ∈ pending g, ∃ e ∈ g'.liveSet, e.id = verdictId o t ∧ e.home = ledger ∧ e.type = Chk.Verdict ∧ e.link = none
  link : ∀ o ∈ pending g, ∀ p ∈ fields (newVerdict J g t o), ∃ e ∈ g'.liveSet, e.id = vlinkId (verdictId o t) p.1 ∧
    e.home = ledger ∧ e.type = p.1 ∧ e.link = some (verdictId o t, p.2)
  fresh : ∀ o ∈ pending g, ∀ e ∈ g.liveSet, e.id ≠ verdictId o t
  drop : ∀ e ∈ g.liveSet, e.type = Chk.Verdict → e.home = ledger → e.id ∉ (keptVerdicts g).map (·.id) → e.id ∈ C
  src : ∀ x ∈ C, (∃ e ∈ g.liveSet, e.id = x ∧ e.type = Chk.Verdict ∧ e.home = ledger ∧ x ∉ (keptVerdicts g).map (·.id)) ∨
    ∃ l ∈ g.liveSet, l.id = x ∧ ∃ s o, l.link = some (s, o) ∧ (s ∈ C ∨ ∃ y, o = .ref y ∧ y ∈ C)
  cled : ∀ x ∈ C, homedLedger g.liveSet x = true
  sim : Sim g.liveSet g'.liveSet

/-! ## Reading a new Verdict back -/

section Read
variable {J : Judge Frame} {g g' : Graph} {t : Timestamp} {C : List Id} (K : Step J g t g' C)
include K

theorem Step.uniq {a b : Element} (ha : a ∈ g'.liveSet) (hb : b ∈ g'.liveSet) (h : a.id = b.id) : a = b := by
  have h1 := K.b.find_self ha
  rw [h, K.b.find_self hb] at h1; exact (Option.some.inj h1).symm

theorem Step.uniqG {a b : Element} (ha : a ∈ g.liveSet) (hb : b ∈ g.liveSet) (h : a.id = b.id) : a = b := by
  have h1 := K.a.find_self ha
  rw [h, K.a.find_self hb] at h1; exact (Option.some.inj h1).symm

/-- A Link on a new Verdict is one of its fields. -/
theorem Step.new_link {o : Obligation} (ho : o ∈ pending g) {e : Element} (he : e ∈ g'.liveSet) {b : Term}
    (hl : e.link = some (verdictId o t, b)) : e.home = ledger ∧ (e.type, b) ∈ fields (newVerdict J g t o) := by
  rcases K.back e he with ⟨hG, -⟩ | ⟨o', -, hh, h⟩
  · obtain ⟨y, hy, hid⟩ := has_iff.1 (K.live e hG _ _ hl)
    exact absurd hid (K.fresh o ho y hy)
  · refine ⟨hh, ?_⟩
    rcases h with ⟨-, -, hn⟩ | ⟨p, hp, hid, hty, hlk⟩
    · rw [hn] at hl; cases hl
    · rw [hl] at hlk
      simp only [Option.some.injEq, Prod.mk.injEq] at hlk
      have hmem : p.1 ∈ (fields (newVerdict J g t o)).map (·.1) := by
        rw [fields_types, ← fields_types (newVerdict J g t o')]; exact List.mem_map_of_mem hp
      obtain ⟨p0, hp0, h0⟩ := List.mem_map.1 hmem
      obtain ⟨e0, he0, hid0, -, -, hl0⟩ := K.link o ho p0 hp0
      have : e0 = e := K.uniq he0 he (by rw [hid0, hid, h0, ← hlk.1])
      rw [this, hl] at hl0
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl0
      rw [hty, hl0, ← h0]; exact hp0

theorem Step.new_obj {o : Obligation} (ho : o ∈ pending g) {p : Id × Term} (hp : p ∈ fields (newVerdict J g t o)) :
    objOf g'.liveSet (verdictId o t) p.1 = some p.2 := by
  obtain ⟨e, he, -, -, hty, hl⟩ := K.link o ho p hp
  refine objOf_some he hty hl fun e' he' hty' hs => ?_
  cases hl' : e'.link with
  | none => simp [Element.subject?, hl'] at hs
  | some q =>
    obtain ⟨s, b⟩ := q
    simp only [Element.subject?, hl', Option.map_some, Option.some.injEq] at hs
    subst hs
    have := fields_inj (K.new_link ho he' hl').2 hp hty'
    simp [Element.object?, hl', ← this]

theorem Step.new_other {o : Obligation} (ho : o ∈ pending g) {τ : Id} (hτ : τ ∉ requiredLinks) {e : Element}
    (he : e ∈ g'.liveSet) (hty : e.type = τ) : e.subject? ≠ some (verdictId o t) := by
  intro hs
  cases hl : e.link with
  | none => simp [Element.subject?, hl] at hs
  | some q =>
    obtain ⟨s, b⟩ := q
    simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at hs
    subst hs
    have := List.mem_map_of_mem (f := (·.1)) (K.new_link ho he hl).2
    rw [fields_types] at this; exact hτ (hty ▸ this)

omit K in
theorem strOf_strV (s : String) : strOf? (some (strV s)) = some s := by
  unfold strOf? strV scalarString
  simp only [String.toUTF8_eq_toByteArray, Query.bytes_rt]
  exact Query.fromUTF8_toByteArray s

theorem Step.new_complete {o : Obligation} (ho : o ∈ pending g) : VerdictComplete g' (newVerdict J g t o) := by
  have hn : g'.liveSet.Nodup := Uniq.nodup K.b.u
  constructor
  · intro τ hτ
    rw [← fields_types (newVerdict J g t o)] at hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨e, he, hid, hh, hty, hl⟩ := K.link o ho p hp
    have hidv : (newVerdict J g t o).id = verdictId o t := rfl
    refine filter_one hn he (by simp [hty, hh, Element.subject?, hl, hidv]) fun e' he' hq => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    cases hl' : e'.link with
    | none => simp [Element.subject?, hl'] at hq
    | some q =>
      obtain ⟨s, b⟩ := q
      have hs : s = verdictId o t := by have h := hq.1.2; simp only [Element.subject?, hl', Option.map_some, Option.some.injEq] at h; exact h
      subst hs
      rcases K.back e' he' with ⟨hG, -⟩ | ⟨o', -, -, h⟩
      · obtain ⟨y, hy, hid⟩ := has_iff.1 (K.live e' hG _ _ hl')
        exact absurd hid (K.fresh o ho y hy)
      · rcases h with ⟨-, -, hn⟩ | ⟨p', -, hid', hty', hlk⟩
        · rw [hn] at hl'; cases hl'
        · rw [hl'] at hlk; simp only [Option.some.injEq, Prod.mk.injEq] at hlk
          exact K.uniq he' he (by rw [hid', hid, ← hty', hq.1.1, ← hlk.1])
  · intro τ hτ
    have hr : τ ∉ requiredLinks := by revert τ; decide
    have : (g'.liveSet.filter fun e => e.type == τ && e.subject? == some (newVerdict J g t o).id && e.home == ledger) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he hq
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      exact K.new_other ho hr he hq.1.1 hq.1.2
    unfold ledgerLinks; rw [this]; exact Nat.zero_le _

/-- A new Verdict reads back as it was written. -/
theorem Step.new_read {o : Obligation} (ho : o ∈ pending g) {e : Element} (hid : e.id = verdictId o t) :
    verdictOf? g'.liveSet e = some (newVerdict J g t o) := by
  have hoff : ∃ n, o.mode = .offline n := by
    have := (List.mem_filter.1 ho).2
    simp only [Bool.and_eq_true] at this
    unfold isOffline at this
    cases hm : o.mode with
    | offline n => exact ⟨n, rfl⟩
    | commit n => rw [hm] at this; cases this.1
  obtain ⟨n, hm⟩ := hoff
  have F := fun p hp => K.new_obj ho (p := p) hp
  have h1 := F (Chk.carrier, .ref o.carrier) (by simp [fields, newVerdict])
  have h2 := F (Chk.subject, o.subject) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := F (Chk.context, .ref o.ctx) (by simp [fields, newVerdict])
  have h4 := F (Chk.refined, .ref o.refined) (by simp [fields, newVerdict])
  have h5 := F (Chk.predicate, .ref o.pred) (by simp [fields, newVerdict])
  have h6 := F (Chk.judgedAt, .val (.time t)) (by simp [fields, newVerdict])
  have h7 := F (Chk.outcome, strV (toVOutcome (J (frame g o) o)).name) (by simp [fields, newVerdict])
  have h8 := F (Chk.steps, .val (.int 0)) (by simp [fields, newVerdict])
  have h9 := F (Chk.stepLimit, .val (.int n)) (by simp [fields, newVerdict, budgetOfOffline, hm])
  have h10 := F (Chk.engine, strV "lean-elpi") (by simp [fields, newVerdict])
  have h11 := F (Chk.frameDigest, .val (.bytes (frameDigest (frame g o)))) (by simp [fields, newVerdict])
  have h12 : objOf g'.liveSet (verdictId o t) Chk.certificate = none :=
    objOf_none fun e he hty => K.new_other ho (by decide) he hty
  have h13 : objOf g'.liveSet (verdictId o t) Chk.note = none :=
    objOf_none fun e he hty => K.new_other ho (by decide) he hty
  unfold verdictOf?
  rw [hid]
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  rw [strOf_strV, strOf_strV]
  have hob : (⟨o.pred, .offline n, o.ctx, o.carrier, o.subject, o.refined⟩ : Obligation) = o := by rw [← hm]
  simp [refOf?, natOf?, VOutcome.ofName_name, newVerdict, budgetOfOffline, hm, hob, strOf?]

/-! ## A kept Verdict stays as it was -/

/-- The refs of the required Links of a Verdict that reads are its obligation's. -/
theorem Step.required_out {v : Verdict} {e : Element} (hv : verdictOf? g.liveSet e = some v)
    (hc : homedLedger g.liveSet v.ob.carrier = false) (hs : Out g.liveSet v.ob.subject)
    (hx : homedLedger g.liveSet v.ob.ctx = false) (hr : homedLedger g.liveSet v.ob.refined = false)
    (hp : homedLedger g.liveSet v.ob.pred = false) :
    ∀ τ ∈ requiredLinks, ∃ a, objOf g.liveSet e.id τ = some a ∧ Out g.liveSet a := by
  have ref : ∀ {o : Option Term} {x : Id}, refOf? o = some x → o = some (.ref x) := by
    intro o x h; unfold refOf? at h; split at h
    · cases h; rfl
    · cases h
  have val : ∀ {o : Option Term} {β} {f : Option Term → Option β} {b : β}, f o = some b → f none = none →
      (∀ x, f (some (.ref x)) = none) → ∃ w, o = some (.val w) := by
    intro o β f b h h0 h1
    cases o with
    | none => rw [h0] at h; cases h
    | some a => cases a with
      | ref x => rw [h1] at h; cases h
      | val w => exact ⟨w, rfl⟩
  have outv : ∀ w, Out g.liveSet (.val w) := fun _ _ h => by cases h
  have outr : ∀ {x}, homedLedger g.liveSet x = false → Out g.liveSet (.ref x) := fun h y hy => by cases hy; exact h
  unfold verdictOf? at hv
  simp only [bind, Option.bind_eq_some_iff] at hv
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, hv⟩ := hv
  split at hv
  case h_2 => cases hv
  rename_i tj h6
  simp only [Option.bind_some, Option.bind_eq_some_iff] at hv
  obtain ⟨a7, ⟨a7', h7, -⟩, a8, h8, a9, h9, a10, h10, hv⟩ := hv
  split at hv
  case h_2 => cases hv
  rename_i td h11
  simp only [Option.bind_some, Option.some.injEq] at hv
  subst hv
  intro τ hτ
  simp only [requiredLinks, List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, ref h1, outr hc⟩
  · exact ⟨_, h2, hs⟩
  · exact ⟨_, ref h3, outr hx⟩
  · exact ⟨_, ref h4, outr hr⟩
  · exact ⟨_, ref h5, outr hp⟩
  · exact ⟨_, h6, outv _⟩
  · obtain ⟨w, h⟩ := val h7 rfl (fun _ => rfl); exact ⟨_, h, outv _⟩
  · obtain ⟨w, h⟩ := val h8 rfl (fun _ => rfl); exact ⟨_, h, outv _⟩
  · obtain ⟨w, h⟩ := val h9 rfl (fun _ => rfl); exact ⟨_, h, outv _⟩
  · obtain ⟨w, h⟩ := val h10 rfl (fun _ => rfl); exact ⟨_, h, outv _⟩
  · exact ⟨_, h11, outv _⟩

section Kept
variable {e : Element} (he : e ∈ g.liveSet) (hty : e.type = Chk.Verdict) (hh : e.home = ledger)
  (hk : e.id ∈ (keptVerdicts g).map (·.id))
include he hty hh hk

theorem Step.kept_noC : e.id ∉ C := by
  intro hC
  rcases K.src _ hC with ⟨-, -, -, -, -, hn⟩ | ⟨l, hl, hid, s, o, hlk, -⟩
  · exact hn hk
  · have := K.uniqG hl he hid
    subst this
    rcases ledgerShape_iff.1 (K.a.sh _ he hh) with ⟨hn, -⟩ | ⟨_, _, -, ht, -⟩
    · rw [hn] at hlk; cases hlk
    · rw [hty] at ht; exact absurd ht (by decide)

omit hk in
/-- A Link on a Verdict of the graph before is homed in the Ledger. -/
theorem Step.link_home {l : Element} (hl : l ∈ g.liveSet) (hs : l.subject? = some e.id) : l.home = ledger := by
  refine Classical.byContradiction fun hn => ?_
  cases hlk : l.link with
  | none => simp [Element.subject?, hlk] at hs
  | some p =>
    obtain ⟨s, o⟩ := p
    simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at hs
    have := (K.a.ends hl hn hlk).1
    rw [hs, homedLedger_iff.2 ⟨e, he, rfl, hh⟩] at this; cases this

omit hty hh hk in
/-- After the drain a Link on it is one from before. -/
theorem Step.link_back {l : Element} (hl : l ∈ g'.liveSet) (hs : l.subject? = some e.id) : l ∈ g.liveSet := by
  rcases K.back l hl with ⟨hG, -⟩ | ⟨o, ho, -, h⟩
  · exact hG
  · rcases h with ⟨-, -, hn⟩ | ⟨p, -, -, -, hlk⟩
    · simp [Element.subject?, hn] at hs
    · simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at hs
      exact absurd hs.symm (K.fresh o ho e he)

/-- A Link on it whose object is outside the Ledger stays. -/
theorem Step.link_stays {l : Element} (hl : l ∈ g.liveSet) {a : Term} (hlk : l.link = some (e.id, a))
    (ha : Out g.liveSet a) : l ∈ g'.liveSet := by
  refine K.keep l hl fun hC => ?_
  rcases K.src _ hC with ⟨l', hl', hid, hty', hh', -⟩ | ⟨l', hl', hid, s, o, hlk', h⟩
  · have := K.uniqG hl' hl hid
    subst this
    rcases ledgerShape_iff.1 (K.a.sh _ hl hh') with ⟨hn, -⟩ | ⟨_, _, -, ht, -⟩
    · rw [hn] at hlk; cases hlk
    · rw [hty'] at ht; exact absurd ht (by decide)
  · have := K.uniqG hl' hl hid
    subst this
    rw [hlk] at hlk'; cases hlk'
    rcases h with h | ⟨y, rfl, hy⟩
    · exact K.kept_noC he hty hh hk h
    · have := K.cled y hy
      rw [ha y rfl] at this; cases this

theorem Step.kept_required {τ : Id} (h1 : ledgerLinks g.liveSet e.id τ = 1) {a : Term}
    (ha : objOf g.liveSet e.id τ = some a) (hout : Out g.liveSet a) :
    objOf g'.liveSet e.id τ = some a ∧ ledgerLinks g'.liveSet e.id τ = 1 := by
  obtain ⟨l, hl, hlt, hlk⟩ := objOf_link ha
  have hs : l.subject? = some e.id := by simp [Element.subject?, hlk]
  obtain ⟨l0, -, -, hu⟩ := of_filter_one h1
  have hq : ∀ b ∈ g.liveSet, b.type = τ → b.subject? = some e.id → b = l := by
    intro b hb hbt hbs
    rw [hu b hb (by simp [hbt, hbs, K.link_home he hty hh hb hbs]), hu l hl (by simp [hlt, hs, K.link_home he hty hh hl hs])]
  have hl' := K.link_stays he hty hh hk hl hlk hout
  constructor
  · refine objOf_some hl' hlt hlk fun b hb hbt hbs => ?_
    rw [hq b (K.link_back he hb hbs) hbt hbs]; simp [Element.object?, hlk]
  · refine filter_one (Uniq.nodup K.b.u) hl' (by simp [hlt, hs, K.link_home he hty hh hl hs]) fun b hb hbq => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hbq
    exact hq b (K.link_back he hb hbq.1.2) hbq.1.1 hbq.1.2

theorem Step.kept_optional {τ : Id} (h1 : ledgerLinks g.liveSet e.id τ ≤ 1) :
    ledgerLinks g'.liveSet e.id τ ≤ 1 ∧ (objOf g'.liveSet e.id τ = objOf g.liveSet e.id τ ∨
      (objOf g'.liveSet e.id τ = none ∧ ∃ x, objOf g.liveSet e.id τ = some (.ref x))) := by
  constructor
  · refine Nat.le_trans ?_ h1
    refine List.Nodup.length_le_of_subset ((Uniq.nodup K.b.u).filter _) fun b hb => ?_
    obtain ⟨hb, hq⟩ := List.mem_filter.1 hb
    have hq' := hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq'
    exact List.mem_filter.2 ⟨K.link_back he hb hq'.1.2, hq⟩
  · cases ha : objOf g.liveSet e.id τ with
    | none =>
      left
      refine objOf_none fun b hb hbt hbs => ?_
      have hbG := K.link_back he hb hbs
      unfold objOf at ha
      cases hf : g.liveSet.find? (fun x => x.live && x.type == τ && x.subject? == some e.id) with
      | none =>
        have := List.find?_eq_none.1 hf b hbG
        simp [live_of hbG, hbt, hbs] at this
      | some x =>
        rw [hf] at ha
        have h2 := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        cases hl : x.link with
        | none => simp [Element.subject?, hl] at h2
        | some p => simp [Element.object?, hl] at ha
    | some a =>
      obtain ⟨l, hl, hlt, hlk⟩ := objOf_link ha
      have hs : l.subject? = some e.id := by simp [Element.subject?, hlk]
      have hq : ∀ b ∈ g.liveSet, b.type = τ → b.subject? = some e.id → b = l := by
        intro b hb hbt hbs
        have h0 : ∀ x ∈ g.liveSet, x.type = τ → x.subject? = some e.id →
            x ∈ g.liveSet.filter fun x => x.type == τ && x.subject? == some e.id && x.home == ledger :=
          fun x hx hxt hxs => List.mem_filter.2 ⟨hx, by simp [hxt, hxs, K.link_home he hty hh hx hxs]⟩
        have hm1 := h0 b hb hbt hbs
        have hm2 := h0 l hl hlt hs
        unfold ledgerLinks at h1
        generalize g.liveSet.filter _ = L at h1 hm1 hm2
        cases L with
        | nil => cases hm1
        | cons y L =>
          cases L with
          | nil => rw [List.mem_singleton.1 hm1, List.mem_singleton.1 hm2]
          | cons z L => simp at h1
      by_cases hin : l ∈ g'.liveSet
      · left
        refine objOf_some hin hlt hlk fun b hb hbt hbs => ?_
        rw [hq b (K.link_back he hb hbs) hbt hbs]; simp [Element.object?, hlk]
      · right
        refine ⟨objOf_none fun b hb hbt hbs => hin (hq b (K.link_back he hb hbs) hbt hbs ▸ hb), ?_⟩
        cases a with
        | ref x => exact ⟨x, rfl⟩
        | val w => exact absurd (K.link_stays he hty hh hk hl hlk fun x hx => by cases hx) hin

/-- A kept Verdict reads as before and is complete. -/
theorem Step.kept_read {v : Verdict} (hv : verdictOf? g.liveSet e = some v) (hvc : VerdictComplete g v)
    (hid : v.id = e.id)
    (hout : ∀ τ ∈ requiredLinks, ∃ a, objOf g.liveSet e.id τ = some a ∧ Out g.liveSet a) :
    verdictOf? g'.liveSet e = some v ∧ VerdictComplete g' v := by
  have hreq : ∀ τ ∈ requiredLinks, objOf g'.liveSet e.id τ = objOf g.liveSet e.id τ ∧ ledgerLinks g'.liveSet e.id τ = 1 := by
    intro τ hτ
    obtain ⟨a, ha, ho⟩ := hout τ hτ
    have := K.kept_required he hty hh hk (hid ▸ hvc.1 τ hτ) ha ho
    exact ⟨this.1.trans ha.symm, this.2⟩
  have hopt : ∀ τ ∈ optionalLinks, _ := fun τ hτ => K.kept_optional he hty hh hk (hid ▸ hvc.2 τ hτ)
  refine ⟨?_, fun τ hτ => hid ▸ (hreq τ hτ).2, fun τ hτ => hid ▸ (hopt τ hτ).1⟩
  have hnote : strOf? (objOf g'.liveSet e.id Chk.note) = strOf? (objOf g.liveSet e.id Chk.note) := by
    rcases (hopt Chk.note (by decide)).2 with h | ⟨h, x, h'⟩
    · rw [h]
    · rw [h, h']; rfl
  rw [← hv]
  unfold verdictOf?
  rw [(hreq Chk.carrier (by decide)).1, (hreq Chk.subject (by decide)).1, (hreq Chk.context (by decide)).1,
    (hreq Chk.refined (by decide)).1, (hreq Chk.predicate (by decide)).1, (hreq Chk.judgedAt (by decide)).1,
    (hreq Chk.outcome (by decide)).1, (hreq Chk.steps (by decide)).1, (hreq Chk.stepLimit (by decide)).1,
    (hreq Chk.engine (by decide)).1, (hreq Chk.frameDigest (by decide)).1, hnote]
  rcases (hopt Chk.certificate (by decide)).2 with h | ⟨h, x, h'⟩
  · rw [h]
  · rw [h, h']

end Kept

end Read

/-! ## What a live obligation names -/

theorem elObl_names {S : List Element} {M x r : Id} {o : Obligation} (h : o ∈ elementObligations S M x r) :
    o.carrier = x ∧ o.subject = .ref x ∧ ∃ e ∈ S, e.type = extLinkType ∧ e.link = some (o.refined, .ref o.pred) := by
  simp only [elementObligations, List.mem_filterMap] at h
  obtain ⟨p, hp, hp'⟩ := h
  split at hp'
  · cases hp'
    obtain ⟨e, he, h1, h2⟩ := external_link hp
    exact ⟨rfl, rfl, e, he, h1, h2⟩
  · cases hp'

theorem termObl_names {S : List Element} {M k T : Id} {t : Term} {o : Obligation} (h : o ∈ termObligations S M k t T) :
    (o.carrier = k ∨ o.subject = .ref o.carrier) ∧ o.subject = t ∧
      ∃ e ∈ S, e.type = extLinkType ∧ e.link = some (o.refined, .ref o.pred) := by
  cases t with
  | ref x =>
    simp only [termObligations] at h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨r, -, hr⟩ := h
      obtain ⟨h1, h2, h3⟩ := elObl_names hr
      exact ⟨.inr (by rw [h1, h2]), h2, h3⟩
    · cases h
  | val v =>
    simp only [termObligations, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨_, -, p, hp, hp'⟩ := h
    split at hp'
    · cases hp'
      obtain ⟨e, he, h1, h2⟩ := external_link hp
      exact ⟨.inl rfl, rfl, e, he, h1, h2⟩
    · cases hp'

/-- The carrier, the subject and the refined type of a live obligation are outside the Ledger. -/
theorem obligation_names {S : List Element} (A : Side S) {M : Id} (hM : M ≠ ledger) {o : Obligation}
    (h : o ∈ contextObligations S M) : homedLedger S o.carrier = false ∧ Out S o.subject ∧
      homedLedger S o.refined = false := by
  have ext : (∃ e ∈ S, e.type = extLinkType ∧ e.link = some (o.refined, .ref o.pred)) → homedLedger S o.refined = false := by
    rintro ⟨e, he, hty, hl⟩
    exact (A.ends he (fun hh => A.ne he hh (t := extLinkType) (by decide) hty) hl).1
  have tm : ∀ k t T, homedLedger S k = false → Out S t → o ∈ termObligations S M k t T →
      homedLedger S o.carrier = false ∧ Out S o.subject ∧ homedLedger S o.refined = false := by
    intro k t T hk ht h
    obtain ⟨h1, h2, h3⟩ := termObl_names h
    refine ⟨?_, h2 ▸ ht, ext h3⟩
    rcases h1 with h1 | h1
    · rw [h1]; exact hk
    · exact (h2 ▸ ht) _ h1
  simp only [contextObligations, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨p, hpm, hp⟩ | hm
  · have hl := mem_pairs hM hpm
    have hk : homedLedger S p.1.id = false := by
      rw [A.memberLinks_rs hM] at hl
      obtain ⟨he, hh⟩ := mem_rs.1 (List.mem_filter.1 hl).1
      exact A.client he hh
    split at hp
    · rename_i s ob hlk
      have ho := A.memberLink_out hM hl hlk
      split at hp
      · simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · split at hp
          · exact tm _ _ _ hk ho.1 hp
          · cases hp
        · split at hp
          · exact tm _ _ _ hk ho.2 hp
          · cases hp
      · cases hp
    · cases hp
  · simp only [memberObligations, List.mem_flatMap] at hm
    obtain ⟨x, hxm, hx⟩ := hm
    have hxo := A.members_out hM hxm
    split at hx
    · split at hx
      · simp only [List.mem_flatMap] at hx
        obtain ⟨r, -, hr⟩ := hx
        obtain ⟨h1, h2, h3⟩ := elObl_names hr
        exact ⟨by rw [h1]; exact hxo, by rw [h2]; intro y hy; cases hy; exact hxo, ext h3⟩
      · cases hx
    · cases hx

/-! ## The commit of a drain -/

theorem cascadeF_src {L : List Element} : ∀ n R, ∀ x ∈ cascadeF L n R, x ∈ R ∨
    ∃ l ∈ L, l.id = x ∧ ∃ s o, l.link = some (s, o) ∧ (s ∈ cascadeF L n R ∨ ∃ y, o = .ref y ∧ y ∈ cascadeF L n R)
  | 0, _, _, h => .inl h
  | n + 1, R, x, h => by
    simp only [cascadeF] at h ⊢
    split at h
    · exact .inl h
    · rename_i hne
      rw [if_neg hne]
      rcases cascadeF_src n _ x h with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inl hx
        · right
          have hx := (mem_dedupIds _ _).1 hx
          have sub : ∀ m (T : List Id), ∀ y ∈ T, y ∈ cascadeF L m T := by
            intro m; induction m with
            | zero => intro _ _ h; exact h
            | succ m ih =>
              intro T y hy; simp only [cascadeF]; split
              · exact hy
              · exact ih _ y (List.mem_append_left _ hy)
          unfold cascadeStep at hx
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          obtain ⟨hl, hc⟩ := List.mem_filter.1 hl
          refine ⟨l, hl, rfl, ?_⟩
          simp only [Bool.and_eq_true] at hc
          cases hlk : l.link with
          | none => rw [hlk] at hc; simp at hc
          | some p =>
            obtain ⟨s, o⟩ := p
            rw [hlk] at hc
            simp only [Bool.or_eq_true] at hc
            refine ⟨s, o, rfl, ?_⟩
            rcases hc.2 with hc | hc
            · exact .inl (sub _ _ _ (List.mem_append_left _ (List.contains_iff_mem.1 hc)))
            · cases o with
              | val v => cases hc
              | ref y =>
                simp only [Bool.and_eq_true] at hc
                exact .inr ⟨y, rfl, sub _ _ _ (List.mem_append_left _ (List.contains_iff_mem.1 hc.1))⟩
      · exact .inr hx

theorem cascadeF_sub {L : List Element} : ∀ n (R : List Id), ∀ x ∈ R, x ∈ cascadeF L n R
  | 0, _, _, h => h
  | n + 1, R, x, h => by
    simp only [cascadeF]; split
    · exact h
    · exact cascadeF_sub n _ x (List.mem_append_left _ h)

theorem mem_drain {J : Judge Frame} {g : Graph} {t : Timestamp} {op : Op} : op ∈ drain J g t ↔
    (∃ e ∈ g.liveSet, e.type = Chk.Verdict ∧ e.home = ledger ∧ e.id ∉ (keptVerdicts g).map (·.id) ∧ op = .retract e.id) ∨
      ∃ o ∈ pending g, op ∈ verdictOps g (newVerdict J g t o) := by
  unfold drain
  simp only
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr ⟨fun h => ?_, ?_⟩ Iff.rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    obtain ⟨he, hq⟩ := List.mem_filter.1 he
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Bool.not_eq_true'] at hq
    exact ⟨e, he, hq.1.1, hq.1.2, fun h => (by rw [List.contains_iff_mem.2 h] at hq; exact absurd hq.2 (by decide)), rfl⟩
  · rintro ⟨e, he, h1, h2, h3, rfl⟩
    refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨⟨h1, h2⟩, fun h => h3 (List.contains_iff_mem.1 h)⟩

theorem commit_mem {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hw : WF H g) (hc : commit H g d clock = .ok (g', r)) (e : Element) :
    e ∈ g'.liveSet ↔ (e ∈ g.liveSet ∧ e.id ∉ (mkCand H g d (txTime g clock)).C) ∨ e ∈ (mkCand H g d (txTime g clock)).N := by
  unfold commit at hc
  simp only at hc
  split at hc
  · cases hc
  · rename_i hall
    split at hc
    · rename_i hem
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hem
      rw [hem.1, hem.2, ← hc.1]; simp
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      have k := commit_K hw ((Rules.all_eq_nil_iff _).1 hall)
      rw [← hc.1]
      change e ∈ (mkCand H g d (txTime g clock)).P ↔ _
      rw [CI.mem_P' k]
      exact or_congr Iff.rfl ⟨fun h => h.1, fun h => ⟨h, k.nl e h⟩⟩

theorem N_of_assert {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp} {n : NewElement}
    (h : Op.assert n ∈ d.normalize) (hf : ∀ v ∈ g, v.id ≠ n.id) :
    ∃ e ∈ (mkCand H g d t).N, e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link := by
  have hnone : (g.liveSet.find? fun x => x.id == n.id) = none := by
    rw [List.find?_eq_none]; intro x hx hq
    exact hf x (List.mem_filter.1 hx).1 (by simpa using hq)
  simp only [mkCand, List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_filterMap]
  refine ⟨_, ⟨⟨n, ⟨_, h, rfl⟩, rfl⟩, ?_⟩, rfl, rfl, rfl, rfl⟩
  simp [hnone]

theorem step_of {H : Bytes → Bytes} {g g' : Graph} {J : Judge Frame} {t : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hi : LedgerIsolated g) (hs : LedgerShaped g)
    (hd : LedgerDelta g (drain J g t)) (hc : commit H g (drain J g t) t = .ok (g', r)) :
    Step J g t g' (mkCand H g (drain J g t) (txTime g t)).C := by
  have hw := (reachable_inv hr).1
  have hsim := sim_of_commit hr hi hs hd hc
  have hm := commit_mem hw hc
  have fresh : ∀ o ∈ pending g, ∀ n, Op.assert n ∈ verdictOps g (newVerdict J g t o) → ∀ v ∈ g, v.id ≠ n.id :=
    fun o ho n hn => (hd _ (mem_normalize.2 (mem_drain.2 (.inr ⟨o, ho, hn⟩)))).2.1
  have ex : ∀ o ∈ pending g, ∀ n, Op.assert n ∈ verdictOps g (newVerdict J g t o) →
      ∃ e ∈ g'.liveSet, e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link := by
    intro o ho n hn
    obtain ⟨e, he, h⟩ := N_of_assert (H := H) (t := txTime g t) (mem_normalize.2 (mem_drain.2 (.inr ⟨o, ho, hn⟩))) (fresh o ho n hn)
    exact ⟨e, (hm e).2 (.inr he), h⟩
  have hCdef : (mkCand H g (drain J g t) (txTime g t)).C =
      cascade g ((drain J g t).normalize.filterMap fun | .retract i => some i | .assert _ => none) := rfl
  refine ⟨hsim.a, hsim.b, fun e he s o hl => ?_, fun e he => ?_, fun e he hn => (hm e).2 (.inl ⟨he, hn⟩),
    fun o ho => ?_, fun o ho p hp => ?_, fun o ho e he => ?_, fun e he hty hh hk => ?_, fun x hx => ?_,
    C_ledger hi hd, hsim⟩
  · have h1 := hw.2.2.1 e he
    simp only [wfEl, Bool.and_eq_true, List.isEmpty_iff] at h1
    have hd := h1.1.1.1.1.2
    unfold Rules.danglingOf at hd
    rw [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hd
    simpa using hd.1 s (by cases o <;> simp [hl])
  · refine ((hm e).1 he).imp id fun hN => ?_
    obtain ⟨n, hn, h1, h2, h3, h4⟩ := mkCand_N_full hN
    rcases mem_drain.1 (mem_normalize.1 hn) with ⟨_, -, -, -, -, h⟩ | ⟨o, ho, hop⟩
    · cases h
    · refine ⟨o, ho, ?_⟩
      unfold Of; rw [h1, h2, h3, h4]; exact of_ops rfl rfl hop
  · obtain ⟨n, hn, h1, h2, h3, h4⟩ := atom_op g (v := newVerdict J g t o) rfl rfl
    obtain ⟨e, he, e1, e2, e3, e4⟩ := ex o ho n hn
    exact ⟨e, he, e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4⟩
  · obtain ⟨n, hn, h1, h2, h3, h4⟩ := link_op g (v := newVerdict J g t o) rfl rfl hp
    obtain ⟨e, he, e1, e2, e3, e4⟩ := ex o ho n hn
    exact ⟨e, he, e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4⟩
  · obtain ⟨n, hn, h1, -⟩ := atom_op g (v := newVerdict J g t o) rfl rfl
    rw [show verdictId o t = n.id from h1.symm]
    exact fresh o ho n hn e (List.mem_filter.1 he).1
  · rw [hCdef]
    unfold cascade
    refine (CascadeL.mem_sortIds _ _).2 (cascadeF_sub _ _ _ ((mem_dedupIds _ _).2 (List.mem_filter.2 ⟨?_, ?_⟩)))
    · exact List.mem_filterMap.2 ⟨_, mem_normalize.2 (mem_drain.2 (.inl ⟨e, he, hty, hh, hk, rfl⟩)), rfl⟩
    · exact List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp [live_of he]⟩
  · generalize hRe : ((drain J g t).normalize.filterMap fun | .retract i => some i | .assert _ => none) = Re at hCdef
    have hmem : ∀ y, y ∈ (mkCand H g (drain J g t) (txTime g t)).C ↔
        y ∈ cascadeF g.liveSet (g.liveSet.length + 1) (dedupIds (Re.filter g.isLive)) := fun y => by
      rw [hCdef]; unfold cascade; exact CascadeL.mem_sortIds _ _
    rcases cascadeF_src _ _ x ((hmem x).1 hx) with h | ⟨l, hl, hid, s, o, hlk, h⟩
    · left
      have h := (List.mem_filter.1 ((mem_dedupIds _ _).1 h)).1
      rw [← hRe] at h
      obtain ⟨op, hop, ho⟩ := List.mem_filterMap.1 h
      rcases mem_drain.1 (mem_normalize.1 hop) with ⟨e, he, h1, h2, h3, rfl⟩ | ⟨o, _, h'⟩
      · cases ho; exact ⟨e, he, rfl, h1, h2, h3⟩
      · cases op with
        | assert n => cases ho
        | retract i =>
          rw [verdictOps_eq g rfl rfl] at h'
          rcases List.mem_cons.1 h' with h' | h'
          · cases h'
          · obtain ⟨_, -, h'⟩ := List.mem_map.1 h'; cases h'
    · right
      exact ⟨l, hl, hid, s, o, hlk, h.imp (hmem s).2 fun ⟨y, hy, h⟩ => ⟨y, hy, (hmem y).2 h⟩⟩

/-! ## The kept Verdicts -/

theorem mem_live {g : Graph} {v : Verdict} (h : v ∈ liveVerdicts g) :
    ∃ e ∈ g.liveSet, e.type = Chk.Verdict ∧ e.home = ledger ∧ verdictOf? g.liveSet e = some v := by
  unfold liveVerdicts at h
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 h
  split at hf
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨e, he, hc.1, hc.2, hf⟩
  · cases hf

theorem live_mem {g : Graph} {v : Verdict} {e : Element} (he : e ∈ g.liveSet) (hty : e.type = Chk.Verdict)
    (hh : e.home = ledger) (h : verdictOf? g.liveSet e = some v) : v ∈ liveVerdicts g := by
  unfold liveVerdicts
  exact List.mem_filterMap.2 ⟨e, he, by simp [hty, hh, h]⟩

theorem read_id {L : List Element} {e : Element} {v : Verdict} (h : verdictOf? L e = some v) : v.id = e.id := by
  unfold verdictOf? at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
  split at h
  case h_2 => cases h
  simp only [Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
  split at h
  case h_2 => cases h
  simp only [Option.bind_some, Option.some.injEq] at h
  rw [← h]

/-- What makes a Verdict settle its obligation. -/
def Good (g : Graph) (v : Verdict) : Prop :=
  v ∈ liveVerdicts g ∧ VerdictComplete g v ∧ Current g v ∧ isOffline v.ob = true ∧ v.ob ∈ liveObligations g

theorem kept_good {g : Graph} {v : Verdict} (h : v ∈ keptVerdicts g) : Good g v := by
  unfold keptVerdicts at h
  have h := (List.mem_filter.1 h).1
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  simp only [Bool.and_eq_true] at h2
  exact ⟨h1, completeB_iff.1 h2.1.1.1, current_check_iff.1 h2.1.1.2, h2.1.2, List.contains_iff_mem.1 h2.2⟩

theorem good_kept {g : Graph} {v : Verdict} (h : Good g v) : ∃ w ∈ keptVerdicts g, w.ob = v.ob := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold keptVerdicts
  simp only
  generalize hok : (liveVerdicts g).filter (fun v =>
    completeB g v && current.check g v && isOffline v.ob && (liveObligations g).contains v.ob) = ok
  have hv : v ∈ ok := by
    rw [← hok]
    exact List.mem_filter.2 ⟨h1, by simp [completeB_iff.2 h2, current_check_iff.2 h3, h4, h5]⟩
  cases hf : ok.find? (·.ob == v.ob) with
  | none => have := List.find?_eq_none.1 hf v hv; simp at this
  | some w =>
    have hw : w.ob = v.ob := by simpa using List.find?_some hf
    exact ⟨w, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hf, by rw [hw, hf]; simp⟩, hw⟩

theorem kept_unique {g : Graph} {v w : Verdict} (hv : v ∈ keptVerdicts g) (hw : w ∈ keptVerdicts g) (h : v.ob = w.ob) :
    v.id = w.id := by
  unfold keptVerdicts at hv hw
  have h1 := (List.mem_filter.1 hv).2
  have h2 := (List.mem_filter.1 hw).2
  simp only [beq_iff_eq] at h1 h2
  rw [h, h2] at h1; exact (Option.some.inj h1).symm

theorem pending_iff {g : Graph} {o : Obligation} : o ∈ pending g ↔ o ∈ liveObligations g ∧ isOffline o = true ∧
    ¬ ∃ v, Good g v ∧ v.ob = o := by
  unfold pending
  rw [List.mem_filter]
  refine and_congr_right fun ho => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine and_congr_right fun hoff => ?_
  rw [← Bool.not_eq_true]
  refine not_congr ?_
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, hv, ⟨rfl, h2⟩, h3⟩
    exact ⟨v, ⟨hv, completeB_iff.1 h2, current_check_iff.1 h3, hoff, ho⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2, h3, -, -⟩, rfl⟩
    exact ⟨v, h1, ⟨rfl, completeB_iff.2 h2⟩, current_check_iff.2 h3⟩

end DP

open Typing DP LF

-- @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence]] {level: proof}
/-- After a drain commit, no obligation is pending, every live Verdict has a live obligation and a
complete Link set, and every live offline obligation has exactly one live Verdict. -/
theorem drain_quiescent {H : Bytes → Bytes} {g g' : Graph} {J : Judge Frame} {t : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hi : LedgerIsolated g) (hs : LedgerShaped g)
    (hd : LedgerDelta g (drain J g t))
    (hc : commit H g (drain J g t) t = .ok (g', r)) :
    pending g' = [] ∧
    (∀ v ∈ liveVerdicts g', v.ob ∈ liveObligations g' ∧ VerdictComplete g' v) ∧
    ∀ o ∈ liveObligations g', isOffline o = true → ∃ v, v ∈ liveVerdicts g' ∧ v.ob = o ∧
      ∀ v' ∈ liveVerdicts g', v'.ob = o → v' = v := by
  have K := step_of hr hi hs hd hc
  have hw := (reachable_inv hr).1
  have hob : ∀ {o}, o ∈ liveObligations g' ↔ o ∈ liveObligations g := K.sim.liveObligations_iff
  have hfr : ∀ o ∈ liveObligations g, frame g' o = frame g o := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := K.a.obligation_out hw ho
    exact ledger_commit_keeps_frames hr hi hs hd hc o h1 h2.1 h2.2 h3.1 h3.2
  -- a new Verdict
  have new : ∀ o ∈ pending g, Good g' (newVerdict J g t o) := by
    intro o ho
    obtain ⟨e, he, hid, hh, hty, -⟩ := K.atom o ho
    have hp := pending_iff.1 ho
    refine ⟨live_mem he hty hh (K.new_read ho hid), K.new_complete ho, ?_, hp.2.1, hob.2 hp.1⟩
    change frameDigest (frame g' o) = frameDigest (frame g o)
    rw [hfr o hp.1]
  -- a kept Verdict
  have kept : ∀ e ∈ g.liveSet, e.type = Chk.Verdict → e.home = ledger → ∀ v ∈ keptVerdicts g, v.id = e.id →
      verdictOf? g'.liveSet e = some v ∧ e ∈ g'.liveSet ∧ Good g' v := by
    intro e he hty hh v hv hid
    obtain ⟨h1, h2, h3, h4, h5⟩ := kept_good hv
    obtain ⟨e0, he0, -, -, hv0⟩ := mem_live h1
    have := K.uniqG he0 he (by rw [← read_id hv0, hid])
    subst this
    have hk : e0.id ∈ (keptVerdicts g).map (·.id) := List.mem_map.2 ⟨v, hv, hid⟩
    obtain ⟨o1, o2, o3⟩ := K.a.obligation_out hw h5
    obtain ⟨M, -, hcM⟩ := mem_liveObligations.1 h5
    have hM := mem_contextObligations_ctx hcM
    obtain ⟨n1, n2, n3⟩ := obligation_names K.a (hM ▸ o1) hcM
    obtain ⟨hrd, hcp⟩ := K.kept_read he hty hh hk hv0 h2 hid (K.required_out hv0 n1 n2 o2.2 n3 o3.2)
    have hin := K.keep e0 he (K.kept_noC he hty hh hk)
    refine ⟨hrd, hin, live_mem hin hty hh hrd, hcp, ?_, h4, hob.2 h5⟩
    unfold Current; rw [hfr _ h5]; exact h3
  -- there are no others
  have all : ∀ v ∈ liveVerdicts g', (∃ o ∈ pending g, v = newVerdict J g t o) ∨ v ∈ keptVerdicts g := by
    intro v hv
    obtain ⟨e, he, hty, hh, hrd⟩ := mem_live hv
    rcases K.back e he with ⟨hG, hC⟩ | ⟨o, ho, -, h⟩
    · right
      have hk : e.id ∈ (keptVerdicts g).map (·.id) := Classical.byContradiction fun hk => hC (K.drop e hG hty hh hk)
      obtain ⟨w, hw', hid⟩ := List.mem_map.1 hk
      have := (kept e hG hty hh w hw' hid).1
      rw [hrd] at this; cases this; exact hw'
    · left
      rcases h with ⟨hid, -, -⟩ | ⟨p, hp, -, hty', -⟩
      · have := K.new_read ho hid
        rw [hrd] at this; exact ⟨o, ho, Option.some.inj this⟩
      · have := List.mem_map_of_mem (f := (·.1)) hp
        rw [fields_types] at this
        rw [hty] at hty'
        exact absurd (hty' ▸ this) (by decide)
  have good : ∀ v ∈ liveVerdicts g', Good g' v := by
    intro v hv
    rcases all v hv with ⟨o, ho, rfl⟩ | hk
    · exact new o ho
    · obtain ⟨e, he, hty, hh, hrd⟩ := mem_live (kept_good hk).1
      exact (kept e he hty hh v hk (read_id hrd)).2.2
  have settled : ∀ o ∈ liveObligations g', isOffline o = true → ∃ v, Good g' v ∧ v.ob = o := by
    intro o ho hoff
    by_cases hp : o ∈ pending g
    · exact ⟨_, new o hp, rfl⟩
    · have : ∃ v, Good g v ∧ v.ob = o := Classical.byContradiction fun h => hp (pending_iff.2 ⟨hob.1 ho, hoff, h⟩)
      obtain ⟨v, hv, rfl⟩ := this
      obtain ⟨w, hw', hwo⟩ := good_kept hv
      obtain ⟨e, he, hty, hh, hrd⟩ := mem_live (kept_good hw').1
      exact ⟨w, (kept e he hty hh w hw' (read_id hrd)).2.2, hwo⟩
  refine ⟨?_, fun v hv => ⟨(good v hv).2.2.2.2, (good v hv).2.1⟩, fun o ho hoff => ?_⟩
  · rw [List.eq_nil_iff_forall_not_mem]; intro o ho
    obtain ⟨h1, h2, h3⟩ := pending_iff.1 ho
    exact h3 (settled o h1 h2)
  · obtain ⟨v, hv, hvo⟩ := settled o ho hoff
    refine ⟨v, hv.1, hvo, fun v' hv' hvo' => ?_⟩
    have clash : ∀ o ∈ pending g, ∀ w ∈ keptVerdicts g, w.ob ≠ o := fun o ho w hw' h =>
      (pending_iff.1 ho).2.2 ⟨w, kept_good hw', h⟩
    rcases all v hv.1 with ⟨a, ha, rfl⟩ | hk <;> rcases all v' hv' with ⟨b, hb, rfl⟩ | hk'
    · have : b = a := (show b = o from hvo').trans (show a = o from hvo).symm
      rw [this]
    · exact absurd (hvo'.trans hvo.symm) (clash a ha v' hk')
    · exact absurd (hvo.trans hvo'.symm) (clash b hb v hk)
    · have hid := kept_unique hk' hk (hvo'.trans hvo.symm)
      obtain ⟨e, he, hty, hh, hrd⟩ := mem_live (kept_good hk).1
      have h1 := (kept e he hty hh v hk (read_id hrd)).1
      have h2 := (kept e he hty hh v' hk' (hid.trans (read_id hrd))).1
      rw [h1] at h2; exact (Option.some.inj h2).symm

end Check
end Metastrudel
