import Metastrudel.Frontend.Sparql.SemClause

/-!
# A union joins the left side with the solutions of its branches

Task 4.1 (add-query-frontends-proofs), part B. `UShape.sem`: what `unionCore` builds has the join
of the left solutions with those of every branch. It serves `UNION`, `GRAPH`, the patterns of an
`OPTIONAL`, and an element translated once per way to bind its variables.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

/-! ## Later worlds -/

theorem Named.old' {w w' : W} (le : W.Le w w') {fe : FEnv} (hf : FeOk w fe) {v : String} {x : Nat} (n : Named w' v x) (h : fe.has v = true) :
    Named w v x := by
  obtain ⟨f, l⟩ := has_iff.mp h
  obtain ⟨y, n', _⟩ := hf.look l
  have := n'.le le
  unfold Named at this n; rw [this] at n; cases n; exact n'

theorem Uses.old {w w' : W} (le : W.Le w w') {gs : List Goal} {fe : FEnv} (hf : FeOk w fe) {x : Nat} (h : Uses w' gs fe x) : Uses w gs fe x :=
  h.imp id fun h => h.imp (fun ⟨v, n, h⟩ => ⟨v, n.old' le hf h, h⟩) id

theorem Sep.le {w w' : W} (le : W.Le w w') {a b : List Goal} {fe fe' : FEnv} (hf : FeOk w fe) (hf' : FeOk w fe') (s : Sep w a fe b fe') :
    Sep w' a fe b fe' := fun x h h' => by
  obtain ⟨v, n, k⟩ := s x (h.old le hf) (h'.old le hf')
  exact ⟨v, n.le le, k⟩

theorem lookup_filter_not (fe : FEnv) (v : String) : ∀ l : FEnv, List.lookup v (l.filter fun p => !fe.has p.1) = if fe.has v then none else List.lookup v l
  | [] => by simp
  | (u, f) :: l => by
    have ih := lookup_filter_not fe v l
    rw [List.filter_cons]
    by_cases e : v = u
    · subst e
      cases h : fe.has v with
      | true => simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]; rw [ih, h]; rfl
      | false => simp [h]
    · split
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e]; exact ih
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e]; exact ih

theorem argsV_mem {args : List QTerm} (h : ∀ t ∈ args, Arg t) {x : Nat} (hx : x ∈ goalV (.call Eval.Builtin.eq args)) : ∃ t ∈ args, t = .var x := by
  simp only [goalV, List.mem_flatMap] at hx
  obtain ⟨t, ht, hx⟩ := hx
  refine ⟨t, ht, ?_⟩
  have := h t ht
  cases t with
  | var i => simp [termVars] at hx; rw [hx]
  | const _ => simp [termVars] at hx
  | val _ => simp [termVars] at hx
  | _ => exact this.elim

/-! ## The environment of a union -/

section
variable {w : W} {N : Nat} {fe : FEnv} {flagged : List String} {L : UL}

theorem ulEnv_fst (L : UL) : (ulEnv L).map (·.1) = L.map (·.1) := by simp [ulEnv, Function.comp]

theorem ulEnv_look (nd : (L.map (·.1)).Nodup) {e : String × Nat × Option Nat} (he : e ∈ L) : List.lookup e.1 (ulEnv L) = some (flagT e.2.2) :=
  lookup_of_mem' _ _ _ (by rw [ulEnv_fst]; exact nd) (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem ulEnv_ok (h : ULOk w N fe flagged L) (nd : (L.map (·.1)).Nodup) : FeOk w (ulEnv L) := by
  refine ⟨by rw [ulEnv_fst]; exact nd, fun p hp => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  refine ⟨e.2.1, h.name e he, ?_⟩
  cases ho : e.2.2 with
  | none => exact Or.inl rfl
  | some b => exact Or.inr ⟨b, rfl, (h.flg e he b ho).2.1⟩

theorem ulEnv_pairs (h : ULOk w N fe flagged L) : pairs w.s (ulEnv L) = L.flatMap outZ := by
  unfold pairs ulEnv
  rw [List.flatMap_map]
  have : ∀ l : UL, (∀ e ∈ l, e ∈ L) → l.flatMap (fun e => pairOf w.s (e.1, flagT e.2.2)) = l.flatMap outZ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      have n := h.name e (hl e (List.mem_cons_self ..))
      obtain ⟨v, x, o⟩ := e
      cases o <;> simp [pairOf, outZ, flagT, tt, n.val]
  exact this L fun _ h => h

theorem outF_new (h : ∀ e ∈ L, fe.has e.1 = false) : L.flatMap (outF fe) = ulEnv L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [outF, h e (List.mem_cons_self ..), ulEnv]
end

section
variable {V : List Element} {D : Den} {F : List PDef} {s : Scope} {w w4 : W} {fe : FEnv}

theorem Rows.congr {feO : FEnv} {cs : List (List QTerm × List Goal)} {M M' : Sol → Prop} (h : Rows V D s feO cs M) (e : ∀ m, M m ↔ M' m) : Rows V D s feO cs M' :=
  ⟨fun c hc ρ hρ => by obtain ⟨m, hm, k⟩ := h.snd c hc ρ hρ; exact ⟨m, (e m).mp hm, k⟩, fun m hm => h.cpl m ((e m).mpr hm)⟩

/-- The clauses of all branches together. -/
theorem Rows.all {feO : FEnv} {css : List (List (List QTerm × List Goal))} {Ts : List (Sol → List Sol)} {M : (Sol → List Sol) → Sol → Prop}
    (h : All2 (fun cs t => Rows V D s feO cs (M t)) css Ts) : Rows V D s feO css.flatten fun m => ∃ t ∈ Ts, M t m := by
  induction h with
  | nil => exact Rows.nil.congr fun m => by simp
  | snoc _ k ih =>
    rw [List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (ih.append k).congr fun m => by
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem hdZ_arg {feR : FEnv} (hr : FeOk w feR) (L : UL) : ∀ t ∈ (L.flatMap (hdZ feR)).map (·.2), Arg t := by
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  obtain ⟨⟨v, x, o⟩, _, hz⟩ := List.mem_flatMap.mp hz
  cases o with
  | none => simp only [hdZ, List.mem_singleton] at hz; subst hz; trivial
  | some b =>
    cases l : List.lookup v feR with
    | none => simp only [hdZ, l, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> trivial
    | some f =>
      simp only [hdZ, l, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · dsimp only; split
        · trivial
        · rcases hr.flag l with rfl | ⟨b, rfl⟩ <;> trivial
      · trivial

theorem ClausesAre.head {N : Nat} {wrap : List Goal → List Goal} {d : Bool} {acc : List Goal} {hd : List QTerm} {r : List Goal × FEnv}
    {cs : List (List QTerm × List Goal)} (c : ClausesAre N w wrap d fe acc hd r cs) : ∀ x ∈ cs, x.1 = hd := by
  rcases c with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · intro x hx; rw [List.mem_singleton] at hx; rw [hx]
  · intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

/-- **A union joins** the left solutions `G` with the solutions `T μ` of all branches. -/
theorem UShape.sem (hD : DefEq V D F) (hs : isContextB V s = true) (hw : w.Ok) (hw4 : w4.Ok) (le : W.Le w w4) {acc : List Goal}
    {rs : List (List Goal × FEnv)} (g : GI w [] acc fe) (gr : ∀ r ∈ rs, GR w [] r.1 r.2)
    (cl : ∀ r ∈ rs, ∀ v f, r.2.has v = true → List.lookup v fe = some f → f = tt)
    {wrap : List Goal → List Goal} {d : Bool} {L : UL} {flagged : List String} {cls : List (List QTerm × List Goal)} {j n : Nat} {q : List Goal × FEnv}
    (u : UShape w w4 wrap fe acc rs d L flagged cls j n q) (hF : w4.s.defs.toList <+: F) {G : List Sol} (ha : GS V D s w acc fe G)
    {sc : Sol → Scope} (hwr : WrapS V D s w fe G wrap sc) (hid : d = false → wrap = id ∧ ∀ μ ∈ G, sc μ = s)
    {Ts : List (Sol → List Sol)} (hb : All2 (fun r t => ∀ μ ∈ G, InS V D (sc μ) w r.1 r.2 (t μ)) rs Ts)
    (hsep : ∀ r ∈ rs, Sep w acc fe r.1 r.2) :
    GS V D s w4 q.1 q.2 (joinD G fun μ => Ts.flatMap fun t => t μ) := by
  have look : ∀ {j : Nat} {d : PDef}, w4.s.defs[j]? = some d → F[j]? = some d := fun {j d} h => by
    rw [← Array.getElem?_toList] at h
    obtain ⟨t, e⟩ := hF
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hf4 := g.eo.le hw hw4 le
  have ha4 := ha.le le
  have hwr4 : WrapS V D s w4 fe G wrap sc := fun μ hm ρ r => hwr μ hm ρ (by
    refine ⟨r.out, fun v f l => ?_⟩
    obtain ⟨x, n, k⟩ := r.ent v f l
    exact ⟨x, n.old' le g.eo (has_iff.mpr ⟨_, l⟩), k⟩)
  have below : ∀ x, Uses w4 acc fe x → x < w.s.next := fun x h => (g.uses hw (h.old le g.eo)).1
  -- what a branch says about its solutions
  have member : ∀ {μ ν}, μ ∈ G → ν ∈ (Ts.flatMap fun t => t μ) → ∃ r ∈ rs, ∃ T, ν ∈ T ∧ GS V D (sc μ) w r.1 r.2 T := by
    intro μ ν hm hν
    obtain ⟨t, ht, hν⟩ := List.mem_flatMap.mp hν
    obtain ⟨r, hr, k⟩ := hb.right t ht
    exact ⟨r, hr, _, hν, ((k μ hm).of hν).2⟩
  have outL : ∀ {μ ν}, μ ∈ G → ν ∈ (Ts.flatMap fun t => t μ) → ∀ v, (d = true → fe.has v = false) → (ulEnv L).has v = false → at_ ν v = none := by
    intro μ ν hm hν v h1 h2
    obtain ⟨r, hr, T, hν, k⟩ := member hm hν
    refine k.out hν ?_
    cases h : r.2.has v with
    | false => rfl
    | true =>
      rcases u.all r hr v h with ⟨hd, h'⟩ | ⟨e, he, rfl⟩
      · rw [h1 hd] at h'; cases h'
      · rw [ulEnv_has.mpr ⟨e, he, rfl⟩] at h2; cases h2
  have sureL : ∀ {μ ν}, μ ∈ G → ν ∈ (Ts.flatMap fun t => t μ) → ∀ e ∈ L, e.2.2 = none → ∃ t, at_ ν e.1 = some t := by
    intro μ ν hm hν e he ho
    obtain ⟨r, hr, T, hν, k⟩ := member hm hν
    exact k.certain hν _ (u.unf e he ho r hr)
  have funL : ∀ {μ ν}, μ ∈ G → ν ∈ (Ts.flatMap fun t => t μ) → Fun ν := by
    intro μ ν hm hν
    obtain ⟨r, hr, T, hν, k⟩ := member hm hν
    exact k.func ν hν
  have hu := u.ul
  have okL := ulEnv_ok hu u.nd
  have pL := ulEnv_pairs hu
  obtain ⟨css, ecls, hcss⟩ := u.cls
  have harg : ∀ c ∈ cls, ∀ t ∈ c.1, Arg t := by
    intro c hc t ht
    rw [ecls] at hc
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨r, hr, k⟩ := hcss.right cs hcs
    rw [k.head c hc] at ht
    rcases List.mem_append.mp ht with ht | ht
    · cases d with
      | false => simp at ht
      | true => exact pairs_arg hf4 t ht
    · exact hdZ_arg ((gr r hr).eo.le hw hw4 le) L t ht
  cases hd : d with
  | false =>
    obtain ⟨rfl, hsc⟩ := hid hd
    have zipped := hcss.zip hb
    -- the definition alone
    have call : ∀ μ ∈ G, GS V D s w4 [callDef j ((pairs w4.s (ulEnv L)).map (·.2))] (ulEnv L) (Ts.flatMap fun t => t μ) := by
      intro μ hm
      have rows : Rows V D s (ulEnv L) cls (· ∈ Ts.flatMap fun t => t μ) := by
        rw [ecls]
        refine (Rows.all (M := fun t m => m ∈ t μ) (zipped.imp fun cs t ⟨r, hr, c, k⟩ => ?_)).congr fun m => by simp only [List.mem_flatMap]
        have k := (k μ hm).le le
        rw [hsc μ hm] at k
        have k := k.1 hs
        rcases c with ⟨_, rfl⟩ | ⟨e, _⟩
        · simp only [hd, Bool.false_eq_true, ite_false, List.map_nil, List.nil_append]
          exact Rows.alone k hu fun e he ho => has_iff.mpr ⟨_, u.unf e he ho r hr⟩
        · rw [hd] at e; cases e
      refine GS.defs hD hs okL (look u.def_) harg rows (fun ν hν => ?_) fun ν hν => funL hm hν
      have := rep_extend hw4 (fe := []) hu ⟨by simp, by simp⟩ (by intro v b l; simp at l) (ρ := fun _ => filler) (μ := []) (m := ν)
        ⟨fun _ _ => rfl, by intro v f l; simp at l⟩ (by intro v h; simp [FEnv.has] at h)
        (fun v h => outL hm hν v (fun e => by rw [hd] at e; cases e) (by simpa using h)) fun e he ho => sureL hm hν e he ho
      simpa using this
    have eq : q.1 = acc ++ id [callDef j ((pairs w4.s (ulEnv L)).map (·.2))] := by
      rw [u.goals, pL]; simp [hd]
    rw [eq, u.env]
    refine GS.join ha4 (WrapS.id hs) (fun μ hm => (call μ hm).inS hs) (fun x h1 h2 => ?_) ⟨fun v h1 h2 => ?_, fun v f l => ?_, fun v h => ?_⟩
    · have lt := below x h1
      have : (∃ v, Named w4 v x ∧ (ulEnv L).has v = true) ∨ ∃ e ∈ L, e.2.2 = some x := by
        rcases h2 with h2 | h2 | ⟨v, l⟩
        · obtain ⟨t, ht, hx⟩ : ∃ t ∈ (L.flatMap outZ).map (·.2), t = .var x := by
            rw [pL] at h2
            simp only [callDef, goalsV, goalV, List.append_nil] at h2
            exact argsV_mem (fun t ht => by rw [← pL] at ht; exact pairs_arg okL t ht) h2
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
          obtain ⟨⟨v, y, o⟩, he, hz⟩ := List.mem_flatMap.mp hz
          cases o with
          | none =>
            simp only [outZ, List.mem_singleton] at hz; subst hz; cases hx
            exact Or.inl ⟨v, hu.name _ he, ulEnv_has.mpr ⟨_, he, rfl⟩⟩
          | some b =>
            simp only [outZ, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> cases hx
            · exact Or.inr ⟨_, he, rfl⟩
            · exact Or.inl ⟨v, hu.name _ he, ulEnv_has.mpr ⟨_, he, rfl⟩⟩
        · exact Or.inl h2
        · obtain ⟨e, he, e'⟩ := List.mem_map.mp (lookup_mem _ _ _ l)
          simp only [Prod.mk.injEq] at e'
          refine Or.inr ⟨e, he, ?_⟩
          cases ho : e.2.2 with
          | none => rw [ho] at e'; simp [flagT, tt] at e'
          | some b => rw [ho] at e'; simp only [flagT, Query.Term.var.injEq] at e'; rw [e'.2]
      rcases this with ⟨v, n, h⟩ | ⟨e, he, ho⟩
      · exact ⟨v, n, ((g.uses hw (h1.old le g.eo)).2 v (le.old v x n lt)), h⟩
      · have := (hu.flg e he x ho).2.2.1; omega
    · obtain ⟨e, he, rfl⟩ := ulEnv_has.mp h2
      obtain ⟨r, hr, hv⟩ := u.from_ e he
      obtain ⟨f, l⟩ := has_iff.mp h1
      refine ⟨by rw [l, cl r hr _ f hv l], ?_⟩
      rw [ulEnv_look u.nd he, u.sure hd e he h1]; rfl
    · rw [lookup_append'] at l
      cases l0 : List.lookup v fe with
      | some f' => rw [l0] at l; exact Or.inl l
      | none =>
        rw [l0, Option.none_or] at l
        obtain ⟨e, he, _, h⟩ := of_mem_outF (lookup_mem _ _ _ l)
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨has_false.mpr l0, ulEnv_look u.nd he⟩
    · rw [has_false, lookup_append'] at h
      cases l0 : List.lookup v fe with
      | some f' => rw [l0] at h; cases h
      | none =>
        refine ⟨has_false.mpr l0, ?_⟩
        cases h' : (ulEnv L).has v with
        | false => rfl
        | true =>
          obtain ⟨e, he, rfl⟩ := ulEnv_has.mp h'
          rw [l0, Option.none_or] at h
          have : (e.1, flagT e.2.2) ∈ L.flatMap (outF fe) := List.mem_flatMap.mpr ⟨e, he, by simp [outF, has_false.mpr l0]⟩
          obtain ⟨f, l⟩ := has_iff.mp (show FEnv.has (L.flatMap (outF fe)) e.1 = true from List.any_eq_true.mpr ⟨_, this, by simp⟩)
          rw [l] at h; cases h
  | true =>
    have hn := u.off hd
    have okO : FeOk w4 (fe ++ ulEnv L) := hf4.append okL fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hn e he
    have hN : ∀ v b, List.lookup v fe = some (.var b) → b < w.s.next := fun v b l => (g.uses hw (Or.inr (Or.inr ⟨v, l⟩))).1
    have rows : Rows V D s (fe ++ ulEnv L) cls (· ∈ joinD G fun μ => Ts.flatMap fun t => t μ) := by
      have each : All2 (fun cs t => Rows V D s (fe ++ ulEnv L) cs (· ∈ joinD G t)) css Ts := by
        refine (hcss.zip hb).imp fun cs t h => ?_
        obtain ⟨r, hr, c, k⟩ := h
        have hb4 : ∀ μ ∈ G, InS V D (sc μ) w4 r.1 r.2 (t μ) := fun μ hm => (k μ hm).le le
        have hr4 := (gr r hr).eo.le hw hw4 le
        have sep := (hsep r hr).le le g.eo (gr r hr).eo
        have unf : ∀ e ∈ L, e.2.2 = none → r.2.has e.1 = true := fun e he ho => has_iff.mpr ⟨_, u.unf e he ho r hr⟩
        simp only [hd, ite_true] at c
        rcases c with ⟨hm0, rfl⟩ | ⟨_, rj, _, ps, h1, h2, h3, rfl⟩
        · have tt2 : ∀ v f, fe.has v = true → List.lookup v r.2 = some f → f = tt := fun v f hv l => by
            simp only [maybeOf, ite_true, List.filter_eq_nil_iff] at hm0
            have := hm0 _ (lookup_mem _ _ _ l)
            simpa [hv] using this
          have lk : ∀ v, List.lookup v (fe ++ r.2.filter fun p => !fe.has p.1) = (List.lookup v fe).or (if fe.has v then none else List.lookup v r.2) := fun v => by
            rw [lookup_append', lookup_filter_not]
          have bo : Both fe r.2 (fe ++ r.2.filter fun p => !fe.has p.1) := by
            refine ⟨fun v e1 e2 => ?_, fun v f l => ?_, fun v h => ?_⟩
            · obtain ⟨f, l⟩ := has_iff.mp e1; obtain ⟨f', l'⟩ := has_iff.mp e2
              exact ⟨by rw [l, cl r hr v f e2 l], by rw [l', tt2 v f' e1 l']⟩
            · rw [lk] at l
              cases l0 : List.lookup v fe with
              | some f' => rw [l0] at l; exact Or.inl l
              | none => rw [l0, has_false.mpr l0] at l; exact Or.inr ⟨has_false.mpr l0, by simpa using l⟩
            · rw [has_false, lk] at h
              cases l0 : List.lookup v fe with
              | some f' => rw [l0] at h; cases h
              | none => rw [l0, has_false.mpr l0] at h; exact ⟨has_false.mpr l0, has_false.mpr (by simpa using h)⟩
          refine Rows.joined (GS.join ha4 hwr4 hb4 sep bo) hf4 bo (Ext.append _ _) (fun v f h l => by rw [lk, has_false.mp h, h]; simpa using l)
            hu hn (fun v h => ?_) unf
          cases h1 : fe.has v with
          | true => exact Or.inl rfl
          | false =>
            cases h2 : r.2.has v with
            | true => exact Or.inr rfl
            | false =>
              have : (fe ++ r.2.filter fun p => !fe.has p.1).has v = false := by
                rw [has_false, lk, has_false.mp h1, h1]; simpa using has_false.mp h2
              rw [this] at h; cases h
        · exact Rows.ways hD hw4 ha4 hwr4 hb4 sep hf4 hr4 (cl r hr) (by simp [maybeOf]) h1
            (fun p hp h => by have := below _ h; have := h2 p hp; omega) (look h3) hu hn unf
      rw [ecls]
      refine (Rows.all (M := fun t m => m ∈ joinD G t) each).congr fun m => ?_
      · simp only [mem_joinD, List.mem_flatMap]
        constructor
        · rintro ⟨t, ht, μ, hm, ν, hν, c⟩; exact ⟨μ, hm, ν, ⟨t, ht, hν⟩, c⟩
        · rintro ⟨μ, hm, ν, ⟨t, ht, hν⟩, c⟩; exact ⟨t, ht, μ, hm, ν, hν, c⟩
    have eq : q.1 = [callDef j ((pairs w4.s (fe ++ ulEnv L)).map (·.2))] := by
      rw [u.goals, ← pL]; simp [hd, pairs, List.flatMap_append]
    rw [eq, u.env, outF_new hn]
    refine GS.defs hD hs okO (look u.def_) harg rows (fun m hmJ => ?_) fun m hmJ => ?_
    · obtain ⟨μ, hm, ν, hν, _, rfl⟩ := mem_joinD.mp hmJ
      obtain ⟨ρ, _, r⟩ := ha4.compl μ hm
      refine rep_extend hw4 hu hf4 hN r (fun v hv => ?_) (fun v h => ?_) fun e he ho => ?_
      · rw [at_merge]
        obtain ⟨r', hr, T, hν, k⟩ := member hm hν
        cases h : r'.2.has v with
        | false => rw [k.out hν h, Option.or_none]
        | true =>
          obtain ⟨f, l⟩ := has_iff.mp hv
          have := cl r' hr v f h l; subst this
          obtain ⟨t, ht⟩ := r.sure l; rw [ht]; rfl
      · have h1 : fe.has v = false ∧ (ulEnv L).has v = false := by simpa [FEnv.has, List.any_append] using h
        rw [at_merge, r.out v h1.1, outL hm hν v (fun _ => h1.1) h1.2]; rfl
      · obtain ⟨t, ht⟩ := sureL hm hν e he ho
        rw [at_merge, r.out _ (hn e he), ht]; exact ⟨_, rfl⟩
    · obtain ⟨μ, hm, ν, hν, _, rfl⟩ := mem_joinD.mp hmJ
      exact (ha.func μ hm).merge (funL hm hν)
end

end Metastrudel.Frontend.Sparql
