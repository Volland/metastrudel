import Metastrudel.Frontend.Sparql.SemMinus

/-!
# `GRAPH` means what the reference says

Task 4.1 (add-query-frontends-proofs), part B. The group of a `GRAPH` is translated alone and read
in the Context the node names; its solutions join those of the group so far. A variable node ranges
over the Contexts that are members of the scope, the named graphs of the projection (`graph_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

section
variable {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id} {env : Sparql.Env}

/-- Only the values of the solutions count. -/
theorem GS.ext {s : Scope} {w : W} {gs : List Goal} {fe : FEnv} {G G' : List Sol} (g : GS V D s w gs fe G)
    (h1 : ∀ μ ∈ G, ∃ μ' ∈ G', ∀ v, at_ μ' v = at_ μ v) (h2 : ∀ μ' ∈ G', ∃ μ ∈ G, ∀ v, at_ μ' v = at_ μ v) (hf : ∀ μ ∈ G', Fun μ) :
    GS V D s w gs fe G' := by
  have rep : ∀ {ρ μ μ'}, (∀ v, at_ μ' v = at_ μ v) → Rep w fe ρ μ → Rep w fe ρ μ' := fun e r =>
    ⟨fun v h => by rw [e, r.out v h], fun v f l => by
      obtain ⟨x, n, k1, k2⟩ := r.ent v f l
      exact ⟨x, n, by rw [k1]; simp only [hold, e], by rw [k2]; simp only [mark, e]⟩⟩
  exact ⟨fun ρ hρ => by
      obtain ⟨μ, hm, r⟩ := g.sound ρ hρ
      obtain ⟨μ', hm', e⟩ := h1 μ hm
      exact ⟨μ', hm', rep e r⟩,
    fun μ' hm' => by
      obtain ⟨μ, hm, e⟩ := h2 μ' hm'
      obtain ⟨ρ, hρ, r⟩ := g.compl μ hm
      exact ⟨ρ, hρ, rep e r⟩, hf⟩

theorem mem_memberContexts {s : Scope} {x : Id} : x ∈ memberContexts V s ↔ PS.isContext V x = true ∧ Metastrudel.inScope V s x = true := by
  simp only [memberContexts, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨e, ⟨_, h⟩, rfl⟩; exact h
  · intro h
    obtain ⟨e, he, rfl⟩ := AdomProof.isContext_mem h.1
    exact ⟨e, ⟨he, h⟩, rfl⟩

theorem lookup_ids {α : Type} (f : Id → α) (x : Id) : ∀ l : List Id, (l.map fun i => (i, f i)).lookup x = if x ∈ l then some (f x) else none
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : x = i
    · subst e; simp
    · simp only [beq_eq_false_iff_ne.mpr e, lookup_ids f x l, List.mem_cons, e, false_or]

/-- `meta.context` is a type of the prelude, not the scope word `q.here`. -/
theorem metaContext_ne : metaContext ≠ Eval.Builtin.here := by
  have mem : ∀ p ∈ Query.shippedNames, p.1 = "meta.context" → p.2 ≠ Eval.Builtin.here := by
    intro p hp e
    simp only [Query.shippedNames, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨⟨x, n⟩, hm, rfl⟩ | ⟨⟨x, n⟩, _, rfl⟩) | ⟨⟨x, n⟩, hm, rfl⟩
    · have all : preludeNames.all (fun p => decide (p.1 ≠ Eval.Builtin.here)) = true := by decide
      simpa using List.all_eq_true.mp all _ (List.mem_filter.mp hm).1
    · have := congrArg (fun s : String => s.toList.head?) e
      simp [String.toList_append] at this
    · have all : builtinSpellings.all (fun p => decide (p.2 ≠ "meta.context")) = true := by decide
      have := List.all_eq_true.mp all _ hm
      exact absurd e (by simpa using this)
  unfold metaContext
  cases h : List.lookup "meta.context" Query.shippedNames with
  | none => simp only [Option.getD_none]; decide
  | some x => exact mem _ (lookup_mem _ _ _ h) rfl

/-- The Context a solution gives the variable. -/
def ctxOf (v : String) (μ : Sol) : Id := match at_ μ v with
  | some (.ref m) => m
  | _ => ⟨0⟩

theorem graph_sem {n : Nat} (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) (it : TSpec env n)
    (ih : AloneSem env V D F c classes n) {w : W} (hw : w.Ok) {nd : Node} {g : List Elt} {sp : Span} {mu : List String} {inG : Bool}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) (nm : NmElt env.nt classes inG (.graph nd g sp)) {acc : List Goal} {fe : FEnv}
    (gi : GI w [] acc fe) (hcl : Clear fe (scopeE (.graph nd g sp))) :
    Run env w (trElt (n + 1) fe acc (.graph nd g sp)) (ES V D F c classes inG w fe acc (.graph nd g sp)) := by
  simp only [NmElt] at nm
  obtain ⟨rfl, hnd, hg⟩ := nm
  refine (elt_graph_shape it hw hn ho gi hcl).post fun w3 r h3 le3 ⟨ep, sh⟩ => ⟨ep, fun hF sc hs G hG m hm => ?_⟩
  cases m with
  | zero => simp [evElt] at hm
  | succ m =>
  simp only [evElt] at hm
  obtain ⟨w1, w2, hd, slot, inner, feI, ⟨h1, h2⟩, ⟨le1, le2, le23⟩, gh, gO, x2, t, alt⟩ := sh
  obtain ⟨w2', e2, _, _, _, sem⟩ := (ih w1 g mu true h1 hn ho hg).at_ x2
  have low : KR (From w1.s.next) w2.s (inner, feI) := by have := (elts_alone n g w1.s env).2; rw [x2] at this; exact this
  have hF2 := le23.grows.defs.trans hF
  have inn : ∀ x, PS.isContext V x = true → GS V D (.ctx x) w2 inner feI (evalGroup m c (Metastrudel.Frontend.triples V (.ctx x) classes) g) := fun x hx =>
    (sem (by rw [e2]; exact hF2) (.ctx x) ⟨hx, by simp, by simp⟩ m (by omega)).world e2
  have hcO : Clear (addCertain fe (nodeVars nd)) (scopeE (.graph nd g sp)) := clear_addCertain hcl
  have sI : ∀ v, feI.has v = true → v ∈ scopeE (.graph nd g sp) := fun v hv => by
    have : v ∈ g.flatMap scopeE := (t.new v hv).resolve_left (by simp [FEnv.has])
    rw [show scopeE (.graph nd g sp) = nodeVars nd ++ inScope (patG g) by simp [scopeE, patElt, inScope, patG]]
    exact List.mem_append_right _ (by rw [patG_scope']; exact this)
  -- the group joined with the goals of the head
  have fin : ∀ (G' : List Sol) (cx : Sol → Id), GS V D sc w1 hd (addCertain fe (nodeVars nd)) G' →
      (∀ μ ∈ G', ∀ ρ, Rep w1 (addCertain fe (nodeVars nd)) ρ μ → scopeOf sc (SatProof.tot ρ) (lowerSlot slot) = some (.ctx (cx μ))) →
      GS V D sc w3 r.1 r.2 (joinD G' fun μ => if PS.isContext V (cx μ) = true then
        evalGroup m c (Metastrudel.Frontend.triples V (.ctx (cx μ)) classes) g else []) := by
    intro G' cx hG' hsl
    have ha := hG'.le le2
    have wr : WrapS V D sc w2 (addCertain fe (nodeVars nd)) G' (fun gs => [.within slot (orderGoals gs)]) fun μ => .ctx (cx μ) := fun μ hm ρ r gs => by
      have := hsl μ hm ρ ⟨r.out, fun v f l => by
        obtain ⟨x, n, k⟩ := r.ent v f l
        exact ⟨x, n.old' le2 gO.eo (has_iff.mpr ⟨_, l⟩), k⟩⟩
      simp only [GSatL, GSat, and_true, gsatL_order, this, Option.some.injEq, exists_eq_left']
    have ib : ∀ μ ∈ G', InS V D (.ctx (cx μ)) w2 inner feI (if PS.isContext V (cx μ) = true then
        evalGroup m c (Metastrudel.Frontend.triples V (.ctx (cx μ)) classes) g else []) := fun μ _ =>
      ⟨fun h => by rw [ite_eq_left (show PS.isContext V (cx μ) = true from h)]; exact inn _ h, fun h => by
        rw [ite_eq_right (by rw [show PS.isContext V (cx μ) = false from h]; simp)]⟩
    have sep : Sep w2 hd (addCertain fe (nodeVars nd)) inner feI :=
      Sep.later h1 h2 le2 gO.eo (fun _ h => gO.uses h1 h) (Nat.le_refl _) t.gr low
    rcases alt with ⟨rfl, er, tt2, xO, xI, sF⟩ | ⟨⟨v, f, hv, l, hne⟩, d, L, flagged, cls, j, k, u⟩
    · rw [er]
      refine GS.join (wrap := fun gs => [.within slot (orderGoals gs)]) ha wr ib sep ⟨fun v e1 e2 => ?_, sF, fun v h => ?_⟩
      · obtain ⟨f, l⟩ := has_iff.mp e1; obtain ⟨f', l'⟩ := has_iff.mp e2
        exact ⟨by rw [l, hcO v (sI v e2) f l], by rw [l', tt2 v f' e1 l']⟩
      · constructor
        · cases e : (addCertain fe (nodeVars nd)).has v with
          | false => rfl
          | true => obtain ⟨f, l⟩ := has_iff.mp e; rw [has_iff.mpr ⟨f, xO v f l⟩] at h; cases h
        · cases e : feI.has v with
          | false => rfl
          | true => obtain ⟨f, l⟩ := has_iff.mp e; rw [has_iff.mpr ⟨f, xI v f l⟩] at h; cases h
    · have := UShape.sem hD hs.ctx h2 h3 le23 (gO.le h1 h2 le2) (rs := [(inner, feI)]) (by simpa using t.gr)
        (by simpa using fun v f hv l => hcO v (sI v hv) f l) u hF ha wr (fun hd => by
          exfalso
          rcases u.all _ (List.mem_singleton.mpr rfl) v (has_iff.mpr ⟨_, l⟩) with ⟨h, _⟩ | ⟨e, he, rfl⟩
          · rw [hd] at h; cases h
          · have := u.unf e he (u.sure hd e he hv) _ (List.mem_singleton.mpr rfl)
            rw [l] at this; exact hne (Option.some.inj this))
        (Ts := [fun μ => if PS.isContext V (cx μ) = true then
          evalGroup m c (Metastrudel.Frontend.triples V (.ctx (cx μ)) classes) g else []])
        (All2.snoc (as := []) (bs := []) .nil ib) (by simpa using sep)
      simpa using this
  have nmd := hs.ds rfl
  cases nd with
  | lit l sp' =>
    obtain ⟨rfl, rfl⟩ := gh
    have := fin [] (fun _ => ⟨0⟩) ⟨fun ρ hρ => absurd ((gsatL_append _ _).mp hρ).2.1 (fail_sat hf), by simp, by simp⟩ (by simp)
    have ex : evalElt (m + 1) c (Metastrudel.Frontend.triples V sc classes) G (.graph (.lit l sp') g sp) = [] := by simp only [evalElt]
    rw [ex]; exact this
  | iri i sp' =>
    obtain ⟨x, hx⟩ := hnd
    obtain ⟨x', hr, rfl, rfl⟩ := gh
    rw [iriId_run hx] at hr
    obtain rfl : x = x' := congrArg Prod.fst hr
    have hne := resolveIri_ne_here hx
    have ex : evalElt (m + 1) c (Metastrudel.Frontend.triples V sc classes) G (.graph (.iri i sp') g sp) =
        if x ∈ memberContexts V sc then joinS G (evalGroup m c (Metastrudel.Frontend.triples V (.ctx x) classes) g) else [] := by
      simp only [evalElt, hc.nt, hx, nmd, rdfProj]
      rw [lookup_ids (fun i => Metastrudel.Frontend.triples V (.ctx i) classes)]
      by_cases h : x ∈ memberContexts V sc <;> simp [h]
    rw [ex]
    have key : ∀ ρ, GSatL V D sc ρ [elGoal (.const x)] ↔ ∃ e ∈ V, Metastrudel.inScope V sc e.id = true ∧ x = e.id := fun ρ => by
      simp only [GSatL, and_true, elGoal_sat hf (show Arg (.const x) from hne), tval, Term.ref.injEq]
    have sl : ∀ ρ, scopeOf sc (SatProof.tot ρ) (lowerSlot (.const x)) = some (.ctx x) := fun ρ => by
      simp only [lowerSlot, lowerConst, ite_eq_right hne, scopeOf]
    by_cases hin : ∃ e ∈ V, Metastrudel.inScope V sc e.id = true ∧ x = e.id
    · have h' := fin G (fun _ => x) ⟨fun ρ hρ => by
          obtain ⟨μ, hm, r⟩ := hG.sound ρ ((gsatL_append _ _).mp hρ).1; exact ⟨μ, hm, r.le le1⟩,
        fun μ hm => by obtain ⟨ρ, k, r⟩ := hG.compl μ hm; exact ⟨ρ, (gsatL_append _ _).mpr ⟨k, (key ρ).mpr hin⟩, r.le le1⟩, hG.func⟩ fun _ _ ρ _ => sl ρ
      rw [joinD_const] at h'
      refine h'.mem fun μ => ?_
      obtain ⟨e, _, h2, rfl⟩ := hin
      by_cases hx' : PS.isContext V e.id = true
      · simp only [mem_memberContexts, hx', h2, and_self, ite_true]
      · simp [mem_memberContexts, hx', joinS]
    · have h' := fin [] (fun _ => x) ⟨fun ρ hρ => absurd ((key ρ).mp ((gsatL_append _ _).mp hρ).2) hin, by simp, by simp⟩ (by simp)
      have : x ∉ memberContexts V sc := fun h => by
        rw [mem_memberContexts] at h
        obtain ⟨e, he, rfl⟩ := AdomProof.isContext_mem h.1
        exact hin ⟨e, he, h.2, rfl⟩
      rw [ite_eq_right this]
      exact h'
  | var v sp' =>
    obtain ⟨x, nx, rfl, rfl⟩ := gh
    -- the head reads a pattern over one triple per Context of the scope
    let g0 : List Triple := (V.filter fun e => Metastrudel.inScope V sc e.id && ofBV V sc (.ref e.id) metaContext).map fun e =>
      ⟨e.id, .typ, .val (.bool true)⟩
    have mem0 : ∀ t ∈ g0, ∃ e ∈ V, Metastrudel.inScope V sc e.id = true ∧ t.s = e.id := fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h1, h2⟩ := List.mem_filter.mp he
      simp only [Bool.and_eq_true] at h2
      exact ⟨e, h1, h2.1, rfl⟩
    have litT : litTerm (.bool true) = some (.val (.bool true)) := by decide
    have ax : Arg (.var x : QTerm) := trivial
    have mean : GoalsMean V D sc c g0 w.s.next w1 (.var v sp') (.a sp') (.lit (.bool true) sp') [elGoal (.var x), ofGoal (.var x) metaContext] := by
      intro ρ ν hr
      have e1 : at_ ν v = some (ρ x) := hr v (by simp [nodeVars]) x nx
      have k : ∀ ρ' : Nat → Term, ρ' x = ρ x → (GSatL V D sc ρ' [elGoal (.var x), ofGoal (.var x) metaContext] ↔
          TripleHolds c g0 ν (.var v sp') (.a sp') (.lit (.bool true) sp')) := fun ρ' hρ => by
        have hv : tval ρ' (.var x) = ρ x := hρ
        simp only [GSatL, and_true, elGoal_sat hf ax, ofGoal_sat ax metaContext_ne, hv, TripleHolds, nodeVal, litT]
        rw [show List.lookup v ν = some (ρ x) from e1]
        constructor
        · rintro ⟨⟨e, he, h1, h2⟩, h3⟩
          rw [h2] at h3
          exact ⟨⟨e.id, .typ, .val (.bool true)⟩, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [h1, h3]⟩, rfl⟩, rfl, by rw [h2], rfl⟩
        · rintro ⟨t, ht, _, h1, _⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
          obtain ⟨he, h2⟩ := List.mem_filter.mp he
          simp only [Bool.and_eq_true] at h2
          have := Option.some.inj h1
          exact ⟨⟨e, he, h2.1, this⟩, by rw [this]; exact h2.2⟩
      exact ⟨fun ⟨ρ', h1, h2⟩ => (k ρ' (h1 x (Or.inr ⟨v, nx⟩))).mp h2, fun h => ⟨ρ, fun _ _ => rfl, (k ρ rfl).mpr h⟩⟩
    have clv : Clear fe (nodeVars (.var v sp') ++ verbVars (.a sp') ++ nodeVars (.lit (.bool true) sp')) := fun u hu f l =>
      hcl u (by simp only [nodeVars, verbVars, List.append_nil, List.mem_singleton] at hu; subst hu; simp [scopeE, patElt, inScope, nodeVars]) f l
    have hG' := hG.triple hw h1 le1 gi.eo gi (Nat.le_refl _) clv (by simp only [nodeVars, verbVars, List.append_nil, List.mem_singleton]; rintro u rfl; exact ⟨x, nx⟩) mean
    have facts : ∀ {μ'}, μ' ∈ G.flatMap (fun μ => evalTriple c g0 μ (.var v sp') (.a sp') (.lit (.bool true) sp')) →
        ∃ μ ∈ G, Extends μ μ' [v] ∧ ∃ i, at_ μ' v = some (.ref i) ∧ Metastrudel.inScope V sc i = true := fun h => by
      obtain ⟨μ, hm, h⟩ := List.mem_flatMap.mp h
      obtain ⟨h1, t, ht, _, h2, _⟩ := evalTriple_sound h
      obtain ⟨e, _, h3, h4⟩ := mem0 t ht
      exact ⟨μ, hm, by simpa [nodeVars, verbVars] using h1, t.s, h2, by rw [h4]; exact h3⟩
    have ctx : ∀ {μ : Sol} {i : Id}, at_ μ v = some (.ref i) → ctxOf v μ = i := fun h => by simp only [ctxOf, h]
    have h' := fin _ (ctxOf v) (by simpa [nodeVars, verbVars] using hG') fun μ' hm ρ r => by
      obtain ⟨_, _, _, i, hi, _⟩ := facts hm
      have hv : (addCertain fe (nodeVars (.var v sp'))).has v = true := by
        cases h : (addCertain fe (nodeVars (.var v sp'))).has v with
        | true => rfl
        | false => rw [r.out v h] at hi; cases hi
      have := r.val hv nx
      simp only [hold, hi, Option.getD_some] at this
      simp only [lowerSlot, scopeOf, SatProof.tot, this, ctx hi]
    have ex : evalElt (m + 1) c (Metastrudel.Frontend.triples V sc classes) G (.graph (.var v sp') g sp) =
        joinS G ((memberContexts V sc).flatMap fun i =>
          (evalGroup m c (Metastrudel.Frontend.triples V (.ctx i) classes) g).filterMap fun ν => unify c ν (.var v default) (.ref i)) := by
      simp only [evalElt, nmd, rdfProj, List.flatMap_map]
    rw [ex]
    have uni : ∀ {ν ν' : Sol} {i : Id}, unify c ν (.var v default) (.ref i) = some ν' →
        at_ ν' v = some (.ref i) ∧ (∀ u, u ≠ v → at_ ν' u = at_ ν u) ∧ ∀ u y, at_ ν u = some y → at_ ν' u = some y := fun h => by
      obtain ⟨k1, k2, k3⟩ := unify_sound h
      exact ⟨k1, fun u hu => k3 u (by simpa [nodeVars] using hu), k2⟩
    refine h'.ext (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨μ', hm', ν, hν, hcp, rfl⟩ := mem_joinD.mp hq
      obtain ⟨μ, hm, ext, i, hi, hin⟩ := facts hm'
      rw [ctx hi] at hν
      have hctx : PS.isContext V i = true := by
        cases h : PS.isContext V i with
        | true => rfl
        | false => rw [h] at hν; simp at hν
      rw [ite_eq_left hctx] at hν
      have cp := (compat_iff (ext.func (hG.func μ hm))).mp hcp
      obtain ⟨ν', hν'⟩ : ∃ ν', unify c ν (.var v default) (.ref i) = some ν' := by
        simp only [unify]
        cases l : List.lookup v ν with
        | none => exact ⟨_, rfl⟩
        | some y => have := cp v _ y hi l; subst this; simp
      obtain ⟨k1, k2, k3⟩ := uni hν'
      have hμv : ∀ y, at_ μ v = some y → y = .ref i := fun y h => by have := ext.le v y h; rw [hi] at this; exact (Option.some.inj this).symm
      refine ⟨Ref.merge μ ν', mem_joinS.mpr ⟨μ, hm, ν', List.mem_flatMap.mpr ⟨i, mem_memberContexts.mpr ⟨hctx, hin⟩, List.mem_filterMap.mpr ⟨ν, hν, hν'⟩⟩,
        (compat_iff (hG.func μ hm)).mpr fun u y z a b => ?_, rfl⟩, fun u => ?_⟩
      · by_cases e : u = v
        · subst e; rw [k1] at b; rw [hμv y a]; exact Option.some.inj b
        · rw [k2 u e] at b; exact cp u y z (ext.le u y a) b
      · rw [at_merge, at_merge]
        by_cases e : u = v
        · subst e; rw [k1, hi]
          cases a : at_ μ u with
          | none => rfl
          | some y => rw [hμv y a]; rfl
        · rw [k2 u e, ext.same u (by simpa using e)]
    · obtain ⟨μ, hm, ν', hν, hcp, rfl⟩ := mem_joinS.mp hq
      obtain ⟨i, hi, hν⟩ := List.mem_flatMap.mp hν
      obtain ⟨ν, hν, hu⟩ := List.mem_filterMap.mp hν
      obtain ⟨hctx, hin⟩ := mem_memberContexts.mp hi
      obtain ⟨k1, k2, k3⟩ := uni hu
      have cp := (compat_iff (hG.func μ hm)).mp hcp
      have hμv : ∀ y, at_ μ v = some y → y = .ref i := fun y h => cp v y _ h k1
      have hall : at_ (Ref.merge μ ν') v = some (.ref i) := by
        rw [at_merge, k1]
        cases a : at_ μ v with
        | none => rfl
        | some y => rw [hμv y a]; rfl
      obtain ⟨e, he, rfl⟩ := AdomProof.isContext_mem hctx
      obtain ⟨μ', hm', le'⟩ := evalTriple_complete (c := c) (g := g0) (μ := μ) (ν := Ref.merge μ ν') (s := .var v sp') (vb := .a sp') (o := .lit (.bool true) sp')
        (fun u y h => by rw [at_merge, h]; rfl)
        ⟨⟨e.id, .typ, .val (.bool true)⟩, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hin, hs.typed rfl _ hctx hin]⟩, rfl⟩, rfl, hall, litT⟩
      have hm'' : μ' ∈ G.flatMap (fun μ => evalTriple c g0 μ (.var v sp') (.a sp') (.lit (.bool true) sp')) := List.mem_flatMap.mpr ⟨μ, hm, hm'⟩
      have ext : Extends μ μ' [v] := by simpa [nodeVars, verbVars] using (evalTriple_sound hm').1
      obtain ⟨_, _, _, i', hi', _⟩ := facts hm''
      have : i' = e.id := by have := le' v _ hi'; rw [hall] at this; cases this; rfl
      subst this
      refine ⟨Ref.merge μ' ν, mem_joinD.mpr ⟨μ', hm'', ν, by rw [ctx hi', ite_eq_left hctx]; exact hν,
        (compat_iff (ext.func (hG.func μ hm))).mpr fun u y z a b => ?_, rfl⟩, fun u => ?_⟩
      · by_cases h : u = v
        · subst h; rw [hi'] at a; have := k3 u z b; rw [k1] at this; rw [← Option.some.inj a, ← Option.some.inj this]
        · rw [ext.same u (by simpa using h)] at a; exact cp u y z a (by rw [k2 u h]; exact b)
      · by_cases h : u = v
        · subst h; rw [hall, at_merge, hi']; rfl
        · rw [at_merge, at_merge, k2 u h, ext.same u (by simpa using h)]
    · obtain ⟨μ, hm, ν', hν, _, rfl⟩ := mem_joinS.mp hq
      obtain ⟨i, hi, hν⟩ := List.mem_flatMap.mp hν
      obtain ⟨ν, hν, hu⟩ := List.mem_filterMap.mp hν
      exact (hG.func μ hm).merge ((unify_ext hu).func ((inn i (mem_memberContexts.mp hi).1).func ν hν))
end
end Metastrudel.Frontend.Sparql
