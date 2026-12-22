import Metastrudel.Frontend.Sparql.Translate
import Metastrudel.Frontend.Sparql.Print

/-!
# Lifting a Compiled query back to SPARQL

Task 3.4 (add-query-frontends, design D9). `lift` reads a `Compiled` query back as a SPARQL
AST. This first stage recognises the flat image of `translate`: one entry clause whose body is
a list of link patterns (`p S O`, `?p`), typing pairs (`el X`, `of q.here X C`) and comparisons
between operands, with certain (`true`) flags; everything else (auxiliary definitions, flags,
`GRAPH` scopes) is outside the stage and gives `none`. Ids are written as literal id IRIs,
which `resolveIri` reads back to the same Element; variables take the shape's column names,
other variables `v<k>`.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Slot MatchPat Goal Clause)

/-- A Value as the literal that denotes it, for the Values the SPARQL subset writes. -/
def liftValue : Value → Option LitForm
  | .bool b => some (.bool b)
  | .int i => some (.integer (toString i))
  | .str u => (String.fromUTF8? ⟨u.toArray⟩).map .string
  | _ => none

/-- Datalog variable ↦ the source name of its column. -/
abbrev LiftNames := List (Nat × String)

def varName (ns : LiftNames) (i : Nat) : String := (ns.lookup i).getD s!"v{i}"

def liftTerm (ns : LiftNames) : QTerm → Option Node
  | .var i => some (.var (varName ns i) default)
  | .const x => some (.iri (idIri x) default)
  | .val v => (liftValue v).map (.lit · default)
  | _ => none

def liftSlot (ns : LiftNames) : Slot → Option Node
  | .var i => some (.var (varName ns i) default)
  | .const x => some (.iri (idIri x) default)
  | .val v => (liftValue v).map (.lit · default)

def liftCmp (p : Id) : Option SrcCmp :=
  if p == Eval.Builtin.eq then some .eq else if p == Eval.Builtin.ne then some .ne
  else if p == Eval.Builtin.lt then some .lt else if p == Eval.Builtin.le then some .le
  else if p == Eval.Builtin.gt then some .gt else if p == Eval.Builtin.ge then some .ge
  else none

/-- The elements of a clause body, left to right; a typing pair is one triple and the
comparisons are filters. -/
def liftBody (ns : LiftNames) : List Goal → Option (List Elt)
  | [] => some []
  | .match_ ⟨some sx, none, none, none, none, false, none⟩ ::
      .call p [.const hr, tx, .const c] :: gs =>
    if p == Eval.Builtin.of && hr == Eval.Builtin.here then do
      let x ← liftSlot ns sx
      let y ← liftTerm ns tx
      if x == y then
        let rest ← liftBody ns gs
        some (.triple x (.a default) (.iri (idIri c) default) :: rest)
      else none
    else none
  | .match_ ⟨none, none, some (.const p), some s, some o, true, none⟩ :: gs => do
    let s' ← liftSlot ns s
    let o' ← liftSlot ns o
    let rest ← liftBody ns gs
    some (.triple s' (.path (.iri (idIri p) default)) o' :: rest)
  | .match_ ⟨none, none, some (.var p), some s, some o, false, some .link⟩ :: gs => do
    let s' ← liftSlot ns s
    let o' ← liftSlot ns o
    let rest ← liftBody ns gs
    some (.triple s' (.var (varName ns p) default) o' :: rest)
  | .call p [a, b] :: gs => do
    let op ← liftCmp p
    let a' ← liftTerm ns a
    let b' ← liftTerm ns b
    let rest ← liftBody ns gs
    some (.filter (.cmp op a' b' default) :: rest)
  | _ => none

/-- The columns' variables: argument `2i + 1` of the entry is the value of column `i`. -/
def liftNames (cols : List (Name × Nat)) (args : List QTerm) : Option LiftNames :=
  (cols.zipIdx.mapM fun ((n, _), i) =>
    match args[2 * i]?, args[2 * i + 1]? with
    | some (.val (.bool true)), some (.var k) => some (k, n)
    | _, _ => none)

def liftOrder (cols : List (Name × Nat)) (m : Modifiers) : Option (List OrderKey) :=
  m.order.mapM fun (i, d) => (cols[i]?).map fun (n, _) => ⟨n, d, default⟩

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The SPARQL query a Compiled query reads back as, when it is in the flat image. -/
def lift (c : Compiled) : Option Query :=
  match c.program.clauses with
  | [.mk p args body] => do
    if p != c.entry || args.length != 2 * c.shape.columns.length then none else
    let ns ← liftNames c.shape.columns args
    let elts ← liftBody ns body
    let ord ← liftOrder c.shape.columns c.modifiers
    let form := if c.shape.columns.isEmpty then Form.ask
      else Form.select false (some (c.shape.columns.map fun (n, _) => (n, default)))
    some { form, where_ := elts, order := ord, limit := c.modifiers.limit,
           offset := if c.modifiers.offset == 0 then none else some c.modifiers.offset }
  | _ => none

end Metastrudel.Frontend.Sparql
