import Metastrudel.Frontend.Sparql.Low
import Metastrudel.Frontend.Sparql.SemJoin

/-!
# Groups translated one after the other are separate

Task 4.1 (add-query-frontends-proofs), part B. `Sep.later`: goals finished in a world `w`, and a
group whose variables are source variables or made after `w`, share only source variables that both
bind. `translator_low` gives the second condition for every group translated alone.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal)

/-- The variables made from `n` on. -/
def From (n : Nat) : Nat → Prop := fun x => n ≤ x

theorem GR.uses {w : W} (hw : w.Ok) {pre gs : List Goal} {fe : FEnv} (g : GR w pre gs fe) {x : Nat} (h : Uses w gs fe x) : VarIn w fe x := by
  rcases h with h | ⟨v, n, h⟩ | ⟨v, l⟩
  · exact g.vs x (on_goalsV g.on x h)
  · exact VarIn.named hw n h
  · obtain ⟨_, _, e | ⟨b, e, k⟩⟩ := g.eo.look l
    · simp [tt] at e
    · cases e; exact VarIn.fr hw k

/-- What earlier goals use, seen from a later world. -/
theorem Uses.back {w w' : W} (le : W.Le w w') {fe : FEnv} (hf : FeOk w fe) {gs : List Goal} {x : Nat} (h : Uses w' gs fe x) : Uses w gs fe x := by
  rcases h with h | ⟨v, n, h⟩ | h
  · exact Or.inl h
  · obtain ⟨f, l⟩ := has_iff.mp h
    obtain ⟨y, m, _⟩ := hf.look l
    have e := (m.le le).symm.trans n
    cases e
    exact Or.inr (Or.inl ⟨v, m, h⟩)
  · exact Or.inr (Or.inr h)

theorem Sep.later {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (le : W.Le w w') {acc : List Goal} {fe : FEnv} (hf : FeOk w fe)
    (h : ∀ x, Uses w acc fe x → VarIn w fe x) {n : Nat} (hn : w.s.next ≤ n) {r : List Goal × FEnv} (g : GR w' [] r.1 r.2) (k : KR (From n) w'.s r) :
    Sep w' acc fe r.1 r.2 := by
  intro x h1 h2
  have a := h x (h1.back le hf)
  have b := g.uses hw' h2
  have c : Kn (From n) w'.s x := by
    rcases h2 with h2 | ⟨v, n, _⟩ | ⟨v, l⟩
    · exact k.1.vars h2
    · exact Or.inr ⟨v, lookup_mem _ _ _ n⟩
    · exact k.2.look l x (by simp [termVars])
  rcases c with c | ⟨v, hv⟩
  · exact absurd (Nat.lt_of_lt_of_le a.1 hn) (Nat.not_lt.mpr c)
  · have nm := lookup_of_mem v x _ hw'.tab hv
    exact ⟨v, nm, (a.le le).2 v nm, b.2 v nm⟩

/-- A run with what `Lo` says of it. -/
theorem Run.low {env : Env} {α : Type} {w : W} {m : TM α} {Q : W → α → Prop} {R : TS → α → Prop} (h : Run env w m Q) (l : Lo w.s m R) :
    Run env w m fun w1 a => Q w1 a ∧ R w1.s a := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := h
  exact ⟨U, Sg, h1, h2, h3, (l env).2⟩

/-- A group translated alone uses source variables and new ones. -/
theorem elts_alone (n : Nat) (es : List Elt) (s : TS) : Lo s (trElts n [] [] es) fun t r => KR (From s.next) t r :=
  (translator_low (fun _ h => h) n).2.2 s [] [] es (Nat.le_refl _) KE.nil KG.nil

end Metastrudel.Frontend.Sparql
