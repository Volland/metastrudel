import Metastrudel.Frontend.Sparql.SemSep
import Metastrudel.Frontend.Sparql.SemUnion
import Metastrudel.Frontend.Sparql.SemTriple
import Metastrudel.Frontend.Sparql.GuardElt

/-!
# Elements mean what the reference says: triple patterns and `UNION`

Task 4.1 (add-query-frontends-proofs), part B. `AloneSem n`: a group translated alone with fuel `n`
has the solutions of the reference, in every scope. From it, `UNION` joins the group so far with the
solutions of its branches (`union_sem`); a triple pattern needs nothing (`triple_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

/-! ## What the query must satisfy -/

mutual
/-- The names of a filter, an element and a group resolve, and no `GRAPH` is inside another
(`inG`: inside one already). -/
def NmE (nt : Query.NameTable) (cl : List Id) (inG : Bool) : Expr → Prop
  | .or a b | .and a b => NmE nt cl inG a ∧ NmE nt cl inG b
  | .not e => NmE nt cl inG e
  | .cmp _ a b _ => NodeOk nt a ∧ NodeOk nt b
  | .bound _ _ => True
  | .exists _ g _ => NmG nt cl inG g
def NmElt (nt : Query.NameTable) (cl : List Id) (inG : Bool) : Elt → Prop
  | .triple s p o => TripleOk nt cl s p o
  | .union gs => NmGs nt cl inG gs
  | .optional g _ | .minus g _ => NmG nt cl inG g
  | .graph nd g _ => inG = false ∧ NodeOk nt nd ∧ NmG nt cl true g
  | .filter e => NmE nt cl inG e
def NmG (nt : Query.NameTable) (cl : List Id) (inG : Bool) : List Elt → Prop
  | [] => True
  | e :: es => NmElt nt cl inG e ∧ NmG nt cl inG es
def NmGs (nt : Query.NameTable) (cl : List Id) (inG : Bool) : List (List Elt) → Prop
  | [] => True
  | g :: gs => NmG nt cl inG g ∧ NmGs nt cl inG gs
end

/-! ## Two readings of one run -/

section
variable {env : Sparql.Env}

/-- Facts of one run proved apart hold of one state. -/
theorem Run.both {α : Type} {w : W} {m : TM α} {Q R : W → α → Prop} (h : Run env w m Q) (h' : Run env w m R) :
    Run env w m fun w1 a => Q w1 a ∧ ∃ w2 : W, w2.s = w1.s ∧ w2.Ok ∧ W.Le w w2 ∧ R w2 a := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := h
  obtain ⟨U', Sg', k1, k2, k3⟩ := h'
  exact ⟨U, Sg, h1, h2, h3, ⟨_, U', Sg'⟩, rfl, k1, k2, k3⟩

variable {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id}

theorem Rep.world {w w' : W} (e : w.s = w'.s) {fe : FEnv} {ρ : Nat → Term} {μ : Sol} (r : Rep w fe ρ μ) : Rep w' fe ρ μ :=
  ⟨r.out, fun v f l => by obtain ⟨x, n, k⟩ := r.ent v f l; exact ⟨x, by unfold Named at n ⊢; rw [← e]; exact n, k⟩⟩

/-- Meaning reads the state only. -/
theorem GS.world {s : Scope} {w w' : W} (e : w.s = w'.s) {gs : List Goal} {fe : FEnv} {G : List Sol} (g : GS V D s w gs fe G) : GS V D s w' gs fe G where
  sound := fun ρ hρ => by obtain ⟨μ, hm, r⟩ := g.sound ρ hρ; exact ⟨μ, hm, r.world e⟩
  compl := fun μ hm => by obtain ⟨ρ, hρ, r⟩ := g.compl μ hm; exact ⟨ρ, hρ, r.world e⟩
  func := g.func

/-! ## Triple patterns -/

theorem triple_run (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) (n : Nat) {w : W} (hw : w.Ok) (fe : FEnv)
    (acc : List Goal) {s : Node} {p : Verb} {o : Node} (hn : TripleOk env.nt classes s p o) :
    Run env w (trElt (n + 1) fe acc (.triple s p o)) fun w1 r => ∃ N gs, w.s.next ≤ N ∧
      r = (acc ++ guards fe (nodeVars s ++ verbVars p ++ nodeVars o) ++ gs, addCertain fe (nodeVars s ++ verbVars p ++ nodeVars o)) ∧
      (∀ v ∈ nodeVars s ++ verbVars p ++ nodeVars o, ∃ x, Named w1 v x) ∧
      (w1.s.defs.toList <+: F → ∀ sc, isContextB V sc = true → GoalsMean V D sc c (Metastrudel.Frontend.triples V sc classes) N w1 s p o gs) := by
  obtain ⟨ns, no, np⟩ := hn
  have nms : ∀ {w1 : W} {n : Node} {t : QTerm}, nodeT w1 env.nt n t → ∀ v ∈ nodeVars n, ∃ x, Named w1 v x := by
    intro w1 n t h v hv
    cases n with
    | var u sp => simp only [nodeVars, List.mem_singleton] at hv; subst hv; obtain ⟨x, _, k⟩ := h; exact ⟨x, k⟩
    | _ => simp [nodeVars] at hv
  simp only [trElt]
  refine Run.bind (Run.nodeTerm hw s ns) fun w1 st h1 le1 hs => ?_
  refine Run.bind (Run.nodeTerm h1 o no) fun w2 ot h2 le2 ho => ?_
  have hs := hs.le le2
  have le02 := le1.trans le2
  have all : ∀ {w3 : W}, W.Le w2 w3 → (∀ v ∈ verbVars p, ∃ x, Named w3 v x) → ∀ v ∈ nodeVars s ++ verbVars p ++ nodeVars o, ∃ x, Named w3 v x := by
    intro w3 le3 h v hv
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact nms (hs.le le3) v hv
    · exact h v hv
    · exact nms (ho.le le3) v hv
  cases p with
  | a sp =>
    obtain ⟨i, sp', x, rfl, hx, hm⟩ := np
    dsimp only
    refine Run.bind (Run.same h2 (iriId_run hx w2.s)) fun w3 y h3 le3 q => Run.pure h3 _ ?_
    obtain rfl : y = x := q.2
    exact ⟨w.s.next, _, Nat.le_refl _, rfl, all le3 (by simp [verbVars]), fun _ sc _ => goals_typing hf hc (hs.le le3) hx hm⟩
  | var v sp =>
    dsimp only
    refine Run.bind (Run.varOf h2 v) fun w3 x h3 le3 nx => Run.pure h3 _ ?_
    exact ⟨w.s.next, _, Nat.le_refl _, rfl, all le3 (fun u hu => by simp only [verbVars, List.mem_singleton] at hu; subst hu; exact ⟨x, nx⟩),
      fun _ sc _ => goals_varPred hf hc (hs.le le3) (ho.le le3) nx⟩
  | path pa =>
    dsimp only
    have pr : Run env w2 (trPath pa st ot) fun _ _ => True := by
      have g := pres_trPath pa st ot env w2.s
      have rs : ∀ (n : Node) (t : QTerm), (∀ v ∈ nodeVars n, v ∈ nodeVars s ++ nodeVars o) → nodeT w2 env.nt n t →
          RT w2 (addCertain [] (nodeVars s ++ nodeVars o)) t := by
        intro n t hv h
        cases n with
        | var v sp => obtain ⟨x, rfl, n⟩ := h; exact RT.named h2 n (by rw [lookup_addCertain, if_pos (hv v (by simp [nodeVars]))]; rfl)
        | iri _ _ => obtain ⟨_, rfl, _⟩ := h; trivial
        | lit _ _ => obtain ⟨_, rfl, _⟩ := h; trivial
      exact (trPath_guard _ pa st ot w2 h2 (rs s st (fun v hv => List.mem_append_left _ hv) hs) (rs o ot (fun v hv => List.mem_append_right _ hv) ho)).post
        fun _ _ _ _ _ => trivial
    refine Run.bind pr.exact fun w3 gs h3 le3 q => Run.pure h3 _ ?_
    exact ⟨w2.s.next, _, le02.grows.next, rfl, all le3 (by simp [verbVars]), fun hF sc hsc => goals_path hD hf hsc hc h2 np hs ho q.2 hF⟩

/-- A scope a group may be read in: a Context, and outside a `GRAPH` (`inG` false) the scope whose
member Contexts are the named graphs of the dataset. -/
structure ScOk (V : List Element) (c : Ctx) (classes : List Id) (inG : Bool) (sc : Scope) : Prop where
  ctx : isContextB V sc = true
  ds : inG = false → c.ds.named = (rdfProj V sc classes).named
  typed : inG = false → ∀ x, PS.isContext V x = true → Metastrudel.inScope V sc x = true → ofBV V sc (.ref x) metaContext = true

/-- What an element promises, with its meaning in every scope it may be read in. -/
def ES (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (inG : Bool) (w : W) (fe : FEnv) (acc : List Goal) (e : Elt) (w1 : W) (r : List Goal × FEnv) : Prop :=
  EP w w1 [] fe (certE e) (scopeE e) r ∧ (w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w acc fe G →
    ∀ m, evElt e ≤ m → GS V D sc w1 r.1 r.2 (evalElt m c (Metastrudel.Frontend.triples V sc classes) G e))

theorem triple_sem (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) (n : Nat) {w : W} (hw : w.Ok) {fe : FEnv}
    {acc : List Goal} (gi : GI w [] acc fe) {s : Node} {p : Verb} {o : Node} (hn : TripleOk env.nt classes s p o) (cl : Clear fe (scopeE (.triple s p o))) {inG : Bool} :
    Run env w (trElt (n + 1) fe acc (.triple s p o)) (ES V D F c classes inG w fe acc (.triple s p o)) := by
  have es : scopeE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o := by simp [scopeE, patElt, inScope]
  have ec : certE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o := by simp [certE, patElt, Pat.certain]
  rw [es] at cl
  refine ((trElt_triple_guard n s p o hw gi cl).both (triple_run (F := F) (classes := classes) hD hf hc n hw fe acc hn)).post fun w1 r h1 le1 q => ?_
  obtain ⟨ep, w2, e2, h2, le2, N, gs, hN, rfl, nm, sem⟩ := q
  refine ⟨by rw [es, ec]; exact ep, fun hF sc hsc G hG m hm => ?_⟩
  have := hG.triple hw h2 le2 gi.eo gi hN cl nm (sem (by rw [e2]; exact hF) sc hsc.ctx)
  cases m with
  | zero => simp [evElt] at hm
  | succ m =>
    rw [guards_nil cl, List.append_nil]
    simpa only [evalElt] using this.world e2

/-! ## `UNION` -/

/-- A group translated alone has the reference's solutions, in every scope it may be read in. -/
def AloneSem (env : Sparql.Env) (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (n : Nat) : Prop :=
  ∀ (w : W) (es : List Elt) (mu : List String) (inG : Bool), w.Ok → needG es ≤ n → AbsOk mu (patG es) → NmG env.nt classes inG es →
    Run env w (trElts n [] [] es) fun w1 r => TP w w1 [] (es.flatMap certE) (es.flatMap scopeE) r ∧
      (w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ m, evL es + 1 ≤ m →
        GS V D sc w1 r.1 r.2 (evalGroup m c (Metastrudel.Frontend.triples V sc classes) es))

/-- A branch `r` of the group `g`. -/
structure Br (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (inG : Bool) (N : Nat) (w1 : W) (g : List Elt) (r : List Goal × FEnv) : Prop where
  gr : GR w1 [] r.1 r.2
  low : KR (From N) w1.s r
  cert : ∀ v ∈ g.flatMap certE, List.lookup v r.2 = some tt
  scope : ∀ v, r.2.has v = true → v ∈ g.flatMap scopeE
  sem : w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ m, evL g + 1 ≤ m →
    GS V D sc w1 r.1 r.2 (evalGroup m c (Metastrudel.Frontend.triples V sc classes) g)

theorem Br.le {inG : Bool} {N : Nat} {w1 w2 : W} (h1 : w1.Ok) (h2 : w2.Ok) (le : W.Le w1 w2) {g : List Elt} {r : List Goal × FEnv} (b : Br V D F c classes inG N w1 g r) :
    Br V D F c classes inG N w2 g r :=
  ⟨b.gr.le h1 h2 le, b.low.up le.grows, b.cert, b.scope, fun hF sc hsc m hm => (b.sem (le.grows.defs.trans hF) sc hsc m hm).le le⟩

theorem alone_br {n : Nat} (ih : AloneSem env V D F c classes n) {w : W} (hw : w.Ok) {es : List Elt} {mu : List String} {inG : Bool} (hn : needG es ≤ n)
    (ho : AbsOk mu (patG es)) (nm : NmG env.nt classes inG es) {N : Nat} (hN : N ≤ w.s.next) :
    Run env w (trElts n [] [] es) fun w1 r => Br V D F c classes inG N w1 es r :=
  ((ih w es mu inG hw hn ho nm).low (elts_alone n es w.s)).post fun w1 r _ _ ⟨⟨t, s⟩, l⟩ =>
    ⟨t.gr, ⟨fun g hg x hx => (l.1 g hg x hx).imp (Nat.le_trans hN) id, fun p hp x hx => (l.2 p hp x hx).imp (Nat.le_trans hN) id⟩,
      t.cert, fun v hv => (t.new v hv).resolve_left (by simp [FEnv.has]), s⟩

theorem NmGs.mem {nt : Query.NameTable} {inG : Bool} : ∀ {gs : List (List Elt)}, NmGs nt classes inG gs → ∀ g ∈ gs, NmG nt classes inG g
  | [], _, g, h => by simp at h
  | x :: gs, k, g, h => by
    unfold NmGs at k
    rcases List.mem_cons.mp h with rfl | h
    · exact k.1
    · exact NmGs.mem k.2 g h

/-- The groups of a union, each with fuel enough. -/
def fuels : List (List Elt) → Nat → List (List Elt × Nat)
  | [], _ => []
  | g :: gs, m => (g, m - 1) :: fuels gs (m - 1)

theorem fuels_fst : ∀ (gs : List (List Elt)) (m : Nat), (fuels gs m).map (·.1) = gs
  | [], _ => rfl
  | g :: gs, m => by simp [fuels, fuels_fst gs (m - 1)]

theorem fuels_ok : ∀ (gs : List (List Elt)) (m : Nat), evGs gs ≤ m → ∀ p ∈ fuels gs m, evL p.1 + 1 ≤ p.2
  | [], _, _, p, hp => by simp [fuels] at hp
  | g :: gs, m, h, p, hp => by
    unfold evGs at h
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact fuels_ok gs (m - 1) (by omega) p hp

theorem evalGroups_eq {g : List Triple} : ∀ (gs : List (List Elt)) (m : Nat), evGs gs ≤ m →
    evalGroups m c g gs = (fuels gs m).flatMap fun p => evalGroup p.2 c g p.1
  | [], m, _ => by cases m <;> simp [evalGroups, fuels]
  | x :: gs, m, h => by
    unfold evGs at h
    cases m with
    | zero => omega
    | succ m => rw [evalGroups, evalGroups_eq gs m (by omega)]; simp [fuels]

theorem All2.mapR {α β γ : Type} {R : α → γ → Prop} (f : β → γ) {as : List α} {bs : List β} (h : All2 (fun a b => R a (f b)) as bs) : All2 R as (bs.map f) := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih => rw [List.map_append]; exact .snoc ih h

theorem All2.mapL {α β γ : Type} {R : α → γ → Prop} (f : β → α) {l : List β} : ∀ {bs : List γ}, All2 R (l.map f) bs → All2 (fun a b => R (f a) b) l bs := by
  refine rev (P := fun l => ∀ {bs : List γ}, All2 R (l.map f) bs → All2 (fun a b => R (f a) b) l bs) (fun h => ?_) (fun l a ih _ h => ?_) l
  · generalize e : List.map f [] = l at h
    cases h with
    | nil => exact .nil
    | snoc _ _ => simp at e
  · rw [List.map_append] at h
    obtain ⟨cs, b, rfl, h1, h2⟩ := h.snoc_inv
    exact .snoc (ih h1) h2
where
  rev {β : Type} {P : List β → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := fun l => by
    have : ∀ l : List β, P l.reverse := fun l => by
      induction l with
      | nil => exact nil
      | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih
    simpa using this l.reverse

theorem All2.flip {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) : All2 (fun b a => R a b) bs as := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih => exact .snoc ih h

theorem union_sem {n : Nat} (hD : DefEq V D F) (ih : AloneSem env V D F c classes n) {w : W} (hw : w.Ok) {brs : List (List Elt)} {mu : List String} {inG : Bool}
    (hn : needGs brs ≤ n) (ho : ∀ g ∈ brs, AbsOk mu (patG g)) (nm : NmGs env.nt classes inG brs) {acc : List Goal} {fe : FEnv} (g : GI w [] acc fe)
    (hc : Clear fe (scopeE (.union brs))) :
    Run env w (trElt (n + 1) fe acc (.union brs)) (ES V D F c classes inG w fe acc (.union brs)) := by
  have ec : certE (.union brs) = (patU brs).certain := by simp [certE, patElt, Pat.certain]
  have es : scopeE (.union brs) = inScope (patU brs) := by simp [scopeE, patElt, inScope]
  simp only [trElt]
  refine Run.bind (Q := fun w1 (rs : List (List Goal × FEnv)) => All2 (Br V D F c classes inG w.s.next w1) brs rs) ?_ fun w1 rs h1 le1 q => ?_
  · refine Run.forIn _ (fun d w1 (rs : List (List Goal × FEnv)) => All2 (Br V D F c classes inG w.s.next w1) d rs) brs [] w _ hw .nil ?_
    intro w1 d br rs h1 le1 hd hi
    have hb : br ∈ brs := by obtain ⟨tl, h⟩ := hd; rw [show brs = [] ++ brs from rfl, h]; simp
    exact Run.bind (alone_br ih h1 (Nat.le_trans (needG_le hb) hn) (ho br hb) (nm.mem br hb) le1.grows.next) fun w2 r h2 le2 t =>
      Run.pure h2 _ ⟨_, rfl, .snoc (hi.imp fun _ _ b => b.le h1 h2 le2) t⟩
  · have of : ∀ r ∈ rs, ∃ b ∈ brs, Br V D F c classes inG w.s.next w1 b r := q.right
    have sc : ∀ r ∈ rs, ∀ v, r.2.has v = true → v ∈ scopeE (.union brs) := fun r hr v hv => by
      obtain ⟨b, hb, k⟩ := of r hr
      rw [es, mem_patU_scope]; exact ⟨b, hb, by rw [patG_scope']; exact k.scope v hv⟩
    have g1 := g.le hw h1 le1
    refine (unionCore_shape (w0 := w) (cert := certE (.union brs)) h1 le1.grows.next g1 (fun r hr => (of r hr).elim fun _ k => k.2.gr) ScopeOk.id
      (fun v hv => ?_) sc hc (fun v hv r hr => ?_)).post fun w2 r h2 le2 q2 => ?_
    · intro e; subst e
      rw [ec] at hv
      have := (mem_patU_cert v brs hv).1
      generalize e : ([] : List (List Goal × FEnv)) = l at q
      cases q with
      | nil => exact this rfl
      | snoc _ _ => simp at e
    · obtain ⟨b, hb, k⟩ := of r hr
      rw [ec] at hv
      exact k.cert v (by rw [← patG_cert]; exact (mem_patU_cert v brs hv).2 b hb)
    · obtain ⟨u, d, L, flagged, cls, j, nn, sh⟩ := q2
      refine ⟨u.toEP, fun hF s hs G hG m hm => ?_⟩
      cases m with
      | zero => simp [evElt] at hm
      | succ m =>
        simp only [evElt, Nat.add_le_add_iff_right] at hm
        have hF1 := le2.grows.defs.trans hF
        have q' : All2 (Br V D F c classes inG w.s.next w1) ((fuels brs m).map (·.1)) rs := by rw [fuels_fst]; exact q
        have hb := ((All2.mapL _ q').impMem fun p r hp (b : Br V D F c classes inG w.s.next w1 p.1 r) => b.sem hF1 s hs p.2 (fuels_ok brs m hm p hp)).flip
        have := UShape.sem hD hs.ctx h1 h2 le2 g1 (fun r hr => (of r hr).elim fun _ k => k.2.gr) (fun r hr v f hv l => hc v (sc r hr v hv) f l) sh hF (hG.le le1)
          (WrapS.id hs.ctx) (fun _ => ⟨rfl, fun _ _ => rfl⟩)
          (All2.mapR (fun (p : List Elt × Nat) => fun _ : Sol => evalGroup p.2 c (Metastrudel.Frontend.triples V s classes) p.1) (hb.imp fun _ _ k _ _ => GS.inS hs.ctx k))
          (fun r hr => (of r hr).elim fun _ k => Sep.later hw h1 le1 g.eo (fun _ h => g.uses hw h) (Nat.le_refl _) k.2.gr k.2.low)
        simp only [evalElt]
        rw [evalGroups_eq brs m hm, ← joinD_const]
        simpa only [List.flatMap_map] using this
end
end Metastrudel.Frontend.Sparql
