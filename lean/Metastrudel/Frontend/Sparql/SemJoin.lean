import Metastrudel.Frontend.Sparql.SemFilter
import Metastrudel.Frontend.Sparql.GuardUnionCore

/-!
# Joining two groups of goals

Task 4.1 (add-query-frontends-proofs), part B. Goals translated apart may stand in one clause when
the only variables both use are source variables bound on both sides: then the solutions of both
together are the join (`GS.join`). A definition whose clauses hold of the rows of some solutions is
a group with these solutions (`GS.defs`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

/-! ## The variables of a group -/

/-- The goals use `x`, or it is a column or a flag of the environment. -/
def Uses (w : W) (gs : List Goal) (fe : FEnv) (x : Nat) : Prop :=
  x ∈ goalsV gs ∨ (∃ v, Named w v x ∧ fe.has v = true) ∨ ∃ v, List.lookup v fe = some (.var x)

/-- The variables both groups use are source variables of both. -/
def Sep (w : W) (a : List Goal) (fe : FEnv) (b : List Goal) (fe' : FEnv) : Prop :=
  ∀ x, Uses w a fe x → Uses w b fe' x → ∃ v, Named w v x ∧ fe.has v = true ∧ fe'.has v = true

theorem GI.uses {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) {x : Nat} (h : Uses w acc fe x) : VarIn w fe x := by
  rcases h with h | ⟨v, n, h⟩ | ⟨v, l⟩
  · exact g.vs x (on_goalsV g.on x h)
  · exact VarIn.named hw n h
  · obtain ⟨_, _, e | ⟨b, e, k⟩⟩ := g.eo.look l
    · simp [tt] at e
    · cases e; exact VarIn.fr hw k

section
variable {V : List Element} {D : Den} {F : List PDef} {s : Scope} {w : W} {fe fe' : FEnv}

/-- One valuation for both sides. -/
theorem Sep.glue {a b : List Goal} (hs : Sep w a fe b fe') {ρ ρ' : Nat → Term} {μ ν : Sol} (r : Rep w fe ρ μ) (r' : Rep w fe' ρ' ν)
    (h : ∀ v, fe.has v = true → fe'.has v = true → at_ μ v = at_ ν v) :
    ∃ τ : Nat → Term, (∀ x, Uses w a fe x → τ x = ρ x) ∧ ∀ x, Uses w b fe' x → τ x = ρ' x := by
  classical
  refine ⟨fun x => if Uses w a fe x then ρ x else ρ' x, fun x hx => ite_eq_left hx, fun x hx => ?_⟩
  dsimp only
  split
  · rename_i ha
    obtain ⟨v, n, h1, h2⟩ := hs x ha hx
    rw [r.val h1 n, r'.val h2 n]; simp only [hold, h v h1 h2]
  · rfl

theorem Rep.uses {gs : List Goal} {ρ τ : Nat → Term} {μ : Sol} (r : Rep w fe ρ μ) (h : ∀ x, Uses w gs fe x → τ x = ρ x) : Rep w fe τ μ :=
  r.congr (fun v x hv n => h x (Or.inr (Or.inl ⟨v, n, hv⟩))) fun v b l => h b (Or.inr (Or.inr ⟨v, l⟩))

theorem GSatL.uses {gs : List Goal} {ρ τ : Nat → Term} (h : ∀ x, Uses w gs fe x → τ x = ρ x) (hg : GSatL V D s ρ gs) : GSatL V D s τ gs :=
  (gsatL_congr gs s fun x hx => h x (Or.inl hx)).mpr hg

theorem Rep.same {ρ : Nat → Term} {μ ν : Sol} (r : Rep w fe ρ μ) (h : ∀ v, at_ ν v = at_ μ v) : Rep w fe ρ ν :=
  ⟨fun v hv => (h v).trans (r.out v hv), fun v f l => by
    obtain ⟨x, n, k1, k2⟩ := r.ent v f l
    exact ⟨x, n, by rw [k1]; simp only [hold, h], by rw [k2]; simp only [mark, h]⟩⟩

/-- What each entry of the joined environment is. -/
structure Both (fe fe' feO : FEnv) : Prop where
  sure : ∀ v, fe.has v = true → fe'.has v = true → List.lookup v fe = some tt ∧ List.lookup v fe' = some tt
  look : ∀ v f, List.lookup v feO = some f → List.lookup v fe = some f ∨ (fe.has v = false ∧ List.lookup v fe' = some f)
  none : ∀ v, feO.has v = false → fe.has v = false ∧ fe'.has v = false

theorem Rep.merge {feO : FEnv} (hb : Both fe fe' feO) {ρ : Nat → Term} {μ ν : Sol} (r : Rep w fe ρ μ) (r' : Rep w fe' ρ ν) : Rep w feO ρ (merge μ ν) := by
  refine ⟨fun v hv => ?_, fun v f l => ?_⟩
  · obtain ⟨h1, h2⟩ := hb.none v hv
    rw [at_merge, r.out v h1, r'.out v h2]; rfl
  · rcases hb.look v f l with l | ⟨h, l⟩
    · have e : at_ (Ref.merge μ ν) v = at_ μ v := by
        rw [at_merge]
        cases h : fe'.has v with
        | false => rw [r'.out v h, Option.or_none]
        | true =>
          obtain ⟨t, ht⟩ := r.sure (hb.sure v (has_iff.mpr ⟨_, l⟩) h).1
          rw [ht]; rfl
      obtain ⟨x, n, k1, k2⟩ := r.ent v f l
      exact ⟨x, n, by rw [k1]; simp only [hold, e], by rw [k2]; simp only [mark, e]⟩
    · have e : at_ (Ref.merge μ ν) v = at_ ν v := by rw [at_merge, r.out v h, Option.none_or]
      obtain ⟨x, n, k1, k2⟩ := r'.ent v f l
      exact ⟨x, n, by rw [k1]; simp only [hold, e], by rw [k2]; simp only [mark, e]⟩

/-- Solutions of both sides of one valuation are compatible. -/
theorem Rep.compat {ρ : Nat → Term} {μ ν : Sol} (hf : Fun μ) (hs : ∀ v, fe.has v = true → fe'.has v = true → List.lookup v fe = some tt ∧ List.lookup v fe' = some tt)
    (r : Rep w fe ρ μ) (r' : Rep w fe' ρ ν) : Ref.compat μ ν = true := by
  refine (compat_iff hf).mpr fun v t u h1 h2 => ?_
  have h3 : fe.has v = true := by
    cases h : fe.has v with
    | true => rfl
    | false => rw [r.out v h] at h1; cases h1
  have h4 : fe'.has v = true := by
    cases h : fe'.has v with
    | true => rfl
    | false => rw [r'.out v h] at h2; cases h2
  obtain ⟨x, n, k, _⟩ := r.ent v _ (hs v h3 h4).1
  have k' := r'.val h4 n
  rw [k] at k'; simpa [hold, h1, h2] using k'

theorem compat_eq {μ ν : Sol} (hf : Fun μ) (h : Ref.compat μ ν = true) {v : String} (h1 : ∃ t, at_ μ v = some t) (h2 : ∃ t, at_ ν v = some t) :
    at_ μ v = at_ ν v := by
  obtain ⟨t, h1⟩ := h1; obtain ⟨u, h2⟩ := h2
  rw [h1, h2, (compat_iff hf).mp h v t u h1 h2]

/-- The join, where the right side may depend on the left solution (the graph a variable names). -/
def joinD (G : List Sol) (T : Sol → List Sol) : List Sol := G.flatMap fun μ => ((T μ).filter (Ref.compat μ)).map (Ref.merge μ)

theorem mem_joinD {G : List Sol} {T : Sol → List Sol} {m : Sol} :
    m ∈ joinD G T ↔ ∃ μ ∈ G, ∃ ν ∈ T μ, Ref.compat μ ν = true ∧ m = Ref.merge μ ν := by
  simp only [joinD, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact exists_congr fun a => and_congr_right fun _ => ⟨fun ⟨b, ⟨h1, h2⟩, h3⟩ => ⟨b, h1, h2, h3.symm⟩, fun ⟨b, h1, h2, h3⟩ => ⟨b, ⟨h1, h2⟩, h3.symm⟩⟩

theorem joinD_const (G T : List Sol) : joinD G (fun _ => T) = joinS G T := rfl

/-- `wrap` evaluates the goals in the scope `sc μ`, and holds of nothing when that is no Context. -/
def WrapS (V : List Element) (D : Den) (s : Scope) (w : W) (fe : FEnv) (G : List Sol) (wrap : List Goal → List Goal) (sc : Sol → Scope) : Prop :=
  ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → ∀ gs, GSatL V D s ρ (wrap gs) ↔ isContextB V (sc μ) = true ∧ GSatL V D (sc μ) ρ gs

theorem WrapS.id (hs : isContextB V s = true) {G : List Sol} : WrapS V D s w fe G id fun _ => s :=
  fun _ _ _ _ _ => ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩

/-- The solutions of goals in a scope that may be no Context: then there are none. -/
def InS (V : List Element) (D : Den) (s : Scope) (w : W) (gs : List Goal) (fe : FEnv) (T : List Sol) : Prop :=
  (isContextB V s = true → GS V D s w gs fe T) ∧ (isContextB V s = false → T = [])

theorem InS.of {gs : List Goal} {T : List Sol} (h : InS V D s w gs fe T) {ν : Sol} (hν : ν ∈ T) : isContextB V s = true ∧ GS V D s w gs fe T := by
  cases hc : isContextB V s with
  | true => exact ⟨rfl, h.1 hc⟩
  | false => rw [h.2 hc] at hν; cases hν

theorem InS.le {w' : W} {gs : List Goal} {T : List Sol} (hl : W.Le w w') (h : InS V D s w gs fe T) : InS V D s w' gs fe T := ⟨fun k => (h.1 k).le hl, h.2⟩

theorem GS.inS {gs : List Goal} {T : List Sol} (hs : isContextB V s = true) (h : GS V D s w gs fe T) : InS V D s w gs fe T :=
  ⟨fun _ => h, fun k => by rw [hs] at k; cases k⟩

/-- **Goals of two groups in one clause** have the joined solutions. -/
theorem GS.join {a b : List Goal} {feO : FEnv} {G : List Sol} {T : Sol → List Sol} {wrap : List Goal → List Goal} {sc : Sol → Scope}
    (ha : GS V D s w a fe G) (hw : WrapS V D s w fe G wrap sc) (hb : ∀ μ ∈ G, InS V D (sc μ) w b fe' (T μ)) (hs : Sep w a fe b fe')
    (bo : Both fe fe' feO) : GS V D s w (a ++ wrap b) feO (joinD G T) where
  sound := fun ρ hρ => by
    rw [gsatL_append] at hρ
    obtain ⟨μ, hm, r⟩ := ha.sound ρ hρ.1
    obtain ⟨k1, k2⟩ := (hw μ hm ρ r b).mp hρ.2
    obtain ⟨ν, hn, r'⟩ := ((hb μ hm).1 k1).sound ρ k2
    exact ⟨_, mem_joinD.mpr ⟨μ, hm, ν, hn, Rep.compat (ha.func μ hm) bo.sure r r', rfl⟩, r.merge bo r'⟩
  compl := fun m h => by
    obtain ⟨μ, hm, ν, hn, c, rfl⟩ := mem_joinD.mp h
    obtain ⟨ρ, h1, r⟩ := ha.compl μ hm
    obtain ⟨ρ', h2, r'⟩ := ((hb μ hm).of hn).2.compl ν hn
    obtain ⟨τ, t1, t2⟩ := hs.glue r r' fun v e e' =>
      compat_eq (ha.func μ hm) c (r.sure (bo.sure v e e').1) (r'.sure (bo.sure v e e').2)
    have q := r.uses t1
    exact ⟨τ, (gsatL_append _ _).mpr ⟨h1.uses t1, (hw μ hm τ q b).mpr ⟨((hb μ hm).of hn).1, h2.uses t2⟩⟩, q.merge bo (r'.uses t2)⟩
  func := fun m h => by
    obtain ⟨μ, hm, ν, hn, _, rfl⟩ := mem_joinD.mp h
    exact (ha.func μ hm).merge (((hb μ hm).of hn).2.func ν hn)

/-- Only membership counts. -/
theorem GS.mem {gs : List Goal} {G G' : List Sol} (g : GS V D s w gs fe G) (h : ∀ μ, μ ∈ G' ↔ μ ∈ G) : GS V D s w gs fe G' where
  sound := fun ρ hρ => by obtain ⟨μ, hm, r⟩ := g.sound ρ hρ; exact ⟨μ, (h μ).mpr hm, r⟩
  compl := fun μ hm => g.compl μ ((h μ).mp hm)
  func := fun μ hm => g.func μ ((h μ).mp hm)

/-! ## A definition by clauses -/

/-- The clauses hold of the rows of the solutions `M`. -/
structure Rows (V : List Element) (D : Den) (s : Scope) (feO : FEnv) (cs : List (List QTerm × List Goal)) (M : Sol → Prop) : Prop where
  snd : ∀ c ∈ cs, ∀ ρ, GSatL V D s ρ c.2 → ∃ m, M m ∧ c.1.map (tval ρ) = rowOf feO m
  cpl : ∀ m, M m → ∃ c ∈ cs, ∃ ρ, GSatL V D s ρ c.2 ∧ c.1.map (tval ρ) = rowOf feO m

theorem Rows.nil {feO : FEnv} : Rows V D s feO [] fun _ => False := ⟨fun _ h => by simp at h, fun _ h => h.elim⟩

theorem Rows.append {feO : FEnv} {cs cs' : List (List QTerm × List Goal)} {M M' : Sol → Prop} (h : Rows V D s feO cs M) (h' : Rows V D s feO cs' M') :
    Rows V D s feO (cs ++ cs') fun m => M m ∨ M' m where
  snd := fun c hc ρ hρ => (List.mem_append.mp hc).elim
    (fun hc => by obtain ⟨m, k, e⟩ := h.snd c hc ρ hρ; exact ⟨m, Or.inl k, e⟩) fun hc => by obtain ⟨m, k, e⟩ := h'.snd c hc ρ hρ; exact ⟨m, Or.inr k, e⟩
  cpl := fun m hm => hm.elim
    (fun hm => by obtain ⟨c, hc, k⟩ := h.cpl m hm; exact ⟨c, List.mem_append_left _ hc, k⟩)
    fun hm => by obtain ⟨c, hc, k⟩ := h'.cpl m hm; exact ⟨c, List.mem_append_right _ hc, k⟩

theorem ulEnv_has {L : UL} {v : String} : (ulEnv L).has v = true ↔ ∃ e ∈ L, e.1 = v := by
  simp only [ulEnv, FEnv.has, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq]

/-- A valuation of `fe` extended by the variables of a union. -/
theorem rep_extend {w : W} (hw : w.Ok) {N : Nat} {fe0 fe : FEnv} {flagged : List String} {L : UL} (hL : ULOk w N fe0 flagged L) (hf : FeOk w fe)
    (hN : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    {ρ : Nat → Term} {μ m : Sol} (r : Rep w fe ρ μ) (hm : ∀ v, fe.has v = true → at_ m v = at_ μ v)
    (ho : ∀ v, (fe ++ ulEnv L).has v = false → at_ m v = none) (hc : ∀ e ∈ L, e.2.2 = none → ∃ t, at_ m e.1 = some t)  :
    ∃ ρ', Rep w (fe ++ ulEnv L) ρ' m := by
  classical
  let ρ' : Nat → Term := fun x => match nm w.s x with
    | some v => hold m v
    | none => if h : ∃ e ∈ L, e.2.2 = some x then mark m h.choose.1 else ρ x
  have nmd : ∀ {v x}, Named w v x → ρ' x = hold m v := fun n => by simp only [ρ', (nm_iff hw).mpr n]
  refine ⟨ρ', ho, fun v f l => ?_⟩
  rw [lookup_append'] at l
  cases l0 : List.lookup v fe with
  | some f' =>
    rw [l0] at l; cases l
    obtain ⟨x, n, k1, k2⟩ := r.ent v f l0
    have e := hm v (has_iff.mpr ⟨_, l0⟩)
    refine ⟨x, n, nmd n, ?_⟩
    rw [show mark m v = mark μ v by simp only [mark, e], ← k2]
    cases f with
    | var b =>
      show ρ' b = ρ b
      cases nb : nm w.s b with
      | some u =>
        obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hf.look l0
        · simp [tt] at e
        · cases e; rw [k.un] at nb; cases nb
      | none =>
        have : ¬ ∃ e ∈ L, e.2.2 = some b := fun ⟨e, he, hb⟩ => by
          have := (hL.flg e he b hb).2.2.1; have := hN v b l0; omega
        simp only [ρ', nb, dite_eq_right this]
    | _ => rfl
  | none =>
    rw [l0, Option.none_or] at l
    obtain ⟨e, he, e'⟩ := List.mem_map.mp (lookup_mem _ _ _ l)
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    refine ⟨e.2.1, hL.name e he, nmd (hL.name e he), ?_⟩
    cases hb : e.2.2 with
    | none => exact mark_tt.mpr (hc e he hb)
    | some b =>
      have h : ∃ e ∈ L, e.2.2 = some b := ⟨e, he, hb⟩
      show ρ' b = _
      simp only [ρ', (hL.flg e he b hb).2.1.un, dite_eq_left h]
      rw [hL.lab _ h.choose_spec.1 e he b h.choose_spec.2 hb]

/-- **The Call of a definition by clauses** has the solutions whose rows the clauses give. -/
theorem GS.defs (hD : DefEq V D F) (hs : isContextB V s = true) {feO : FEnv} (hf : FeOk w feO) {cs : List (List QTerm × List Goal)} {j n : Nat}
    (hj : F[j]? = some ⟨cs, n⟩) (harg : ∀ c ∈ cs, ∀ t ∈ c.1, Arg t) {G : List Sol} (h : Rows V D s feO cs (· ∈ G))
    (hr : ∀ μ ∈ G, ∃ ρ, Rep w feO ρ μ) (hfun : ∀ μ ∈ G, Fun μ) :
    GS V D s w [callDef j ((pairs w.s feO).map (·.2))] feO G := by
  have key : ∀ ρ, GSatL V D s ρ [callDef j ((pairs w.s feO).map (·.2))] ↔ ∃ μ ∈ G, ((pairs w.s feO).map (·.2)).map (tval ρ) = rowOf feO μ := by
    intro ρ
    simp only [GSatL, and_true]
    rw [callDef_sat hD hs hj (pairs_arg hf) harg]
    constructor
    · rintro ⟨c, hcm, ρ', h1, h2⟩
      obtain ⟨m, hm, e⟩ := h.snd c hcm ρ' h1
      exact ⟨m, hm, h2.symm.trans e⟩
    · rintro ⟨m, hm, e⟩
      obtain ⟨c, hcm, ρ', h1, h2⟩ := h.cpl m hm
      exact ⟨c, hcm, ρ', h1, h2.trans e.symm⟩
  refine ⟨fun ρ hρ => ?_, fun μ hm => ?_, hfun⟩
  · obtain ⟨μ, hm, e⟩ := (key ρ).mp hρ
    obtain ⟨_, r⟩ := hr μ hm
    exact ⟨μ, hm, row_rep hf r.out (fun v l => r.sure l) e⟩
  · obtain ⟨ρ, r⟩ := hr μ hm
    exact ⟨ρ, (key ρ).mpr ⟨μ, hm, rep_row hf r⟩, r⟩
end

end Metastrudel.Frontend.Sparql
