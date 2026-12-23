import Metastrudel.Datalog

/-!
# The left-to-right binding check of a clause body

`Lit.okAfter B l` is `some B'` when the literal `l` is safe with the variables `B` bound
before it, and `B'` are the variables bound after it: a Match or a Call binds its variables,
except that the typing Call `of` needs them in `B`, since a free one would range over the whole
active domain;
a comparison needs all its variables in `B`; a negation of positive literals needs all its
variables in `B`; a scope needs its scope term bound and its body is checked in turn. The
translator uses it to decide whether the goals of a group stand alone (`standsAlone`), and
`OkWalk.lean` proves that a body that passes is ordered-safe.
-/
namespace Metastrudel.Datalog

def Lit.isPos : Lit → Bool
  | .match_ _ => true
  | .call _ _ => true
  | _ => false

mutual
def Lit.okAfter (B : List Nat) : Lit → Option (List Nat)
  | .match_ m => some (B ++ m.vars)
  | .call p as =>
    if p = Eval.Builtin.of ∧ (as.flatMap DTerm.vars).all B.contains = false then none
    else some (B ++ as.flatMap DTerm.vars)
  | .cmp _ x y => if (x.vars ++ y.vars).all B.contains then some B else none
  | .neg body => if body.all Lit.isPos && (Lit.varsL body).all B.contains then some B else none
  | .or _ _ => none
  | .scoped m body => if m.vars.all B.contains then Lit.okAfterL B body else none
def Lit.okAfterL (B : List Nat) : List Lit → Option (List Nat)
  | [] => some B
  | l :: ls =>
    match Lit.okAfter B l with
    | none => none
    | some B' => Lit.okAfterL B' ls
end

end Metastrudel.Datalog
