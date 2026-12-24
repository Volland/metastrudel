import Metastrudel.Frontend.Sparql.Lift

/-!
# Reading a translated program back, definition by definition

Task 3.1 (add-query-frontends-proofs, design D9). `translate` turns every construct into named
definitions of a few shapes. `readQuery` recognises them from the entry down and writes the source
construct each one stands for, with the names of the variables handed down from the caller.

Some shapes have more than one reading: a nested group and an `EXISTS` may give one definition.
`Reading` fixes such choices, and `liftFor` accepts a reading only if it compiles to the very query
it was read from. So what `liftFor` returns is right by construction (`liftFor_sound`).
-/
namespace Metastrudel.Frontend.Sparql.Decompile

open Metastrudel.Frontend Metastrudel.Frontend.Sparql
open Metastrudel.Query (Slot Goal Clause)

/-- The clauses of one definition: head arguments and body. -/
abbrev Def := List (List QTerm × List Goal)

/-- The definitions of a program in the order they were made. -/
def defsOf (cs : List Clause) : List (Id × Def) :=
  cs.foldl (init := []) fun ds c => match c with
    | .mk p args body => match ds.getLast? with
      | some (q, d) => if p == q then ds.dropLast ++ [(p, d ++ [(args, body)])] else ds ++ [(p, [(args, body)])]
      | none => [(p, [(args, body)])]

mutual
/-- The Calls of a goal, at any depth. -/
def callsG : Goal → List (Id × List QTerm)
  | .call p args => [(p, args)]
  | .not b | .within _ b => callsL b
  | _ => []
def callsL : List Goal → List (Id × List QTerm)
  | [] => []
  | g :: gs => callsG g ++ callsL gs
end

/-- What reading needs to know of the program: the definitions, and which arguments are flags. -/
structure Prog where
  defs : List (Id × Def)
  flags : List (Id × List Bool)

/-- The flag variables of a body, by the flags of the definitions it Calls. -/
def flagVars (flags : List (Id × List Bool)) (body : List Goal) : List Nat :=
  (callsL body).flatMap fun (p, args) => match flags.lookup p with
    | some bs => (args.zip bs).filterMap fun (t, b) => match t with
      | Metastrudel.Query.Term.var i => if b then some i else none
      | _ => none
    | none => []

def progOf (cs : List Clause) : Prog :=
  let defs := defsOf cs
  let flags := defs.foldl (init := []) fun fl (p, d) =>
    let n := ((d.head?.map (·.1.length)).getD 0)
    fl ++ [(p, (List.range n).map fun i => d.any fun (c : List QTerm × List Goal) => match c.1[i]? with
      | some (Metastrudel.Query.Term.var k) => (flagVars fl c.2).contains k
      | some t => t == tt
      | none => false)]
  { defs, flags }

def Prog.def? (P : Prog) (p : Id) : Option Def := P.defs.lookup p
def Prog.idx (P : Prog) (p : Id) : Nat := (P.defs.findIdx? (·.1 == p)).getD 0
def Prog.one? (P : Prog) (p : Id) : Option (List QTerm × List Goal) := match P.def? p with
  | some [c] => some c
  | _ => none
def Prog.isFlag (P : Prog) (p : Id) (i : Nat) : Bool := ((P.flags.lookup p).getD [])[i]?.getD false

/-- How to read the shapes with more than one source. -/
structure Reading where
  /-- A definition of one clause at the end of a group is an `EXISTS`, and not a nested group. -/
  exists_ : Bool := true
  /-- A negated definition is a `MINUS` whenever it can be. -/
  minus : Bool := false
  /-- Goals that every branch of a union starts with stand before the union in the source. -/
  pull : Bool := true
  deriving Repr

/-- Value variables with their source names, and flag variables with the name they are the flag of. -/
structure Names where
  vals : List (Nat × String) := []
  flags : List (Nat × String) := []
  /-- Lists of variables in the order the group binds them. -/
  order : List (List String) := []

abbrev RM := StateT Nat Option

def freshName : RM String := fun n => some (s!"v{n}", n + 1)

mutual
def varsG : Goal → List Nat
  | .match_ m => slotsVars [m.id, m.home, m.ty, m.subject, m.object]
  | .call _ args => args.flatMap termVars
  | .not b => varsL b
  | .within s b => slotVars s ++ varsL b
  | _ => []
def varsL : List Goal → List Nat
  | [] => []
  | g :: gs => varsG g ++ varsL gs
end

/-- The first part of a definition of an optional part: its name for the rows on the left. -/
def optLeft? : Def → Option (Id × List QTerm × List Goal)
  | [(h, b), (h', [.call l _, .not [.call _ _]])] => if h == h' then none else some (l, h, b)
  | _ => none

/-- The variables a flag at position `i` of a Call belongs to: the next value, and for an optional
part every value that has no flag of its own. -/
def flagOwners (P : Prog) (p : Id) (args : List QTerm) (i : Nat) : List Nat :=
  let part := match (P.def? p).bind optLeft? with | some _ => (List.range i).all fun j => !P.isFlag p j || P.isFlag p (j + 1) == false | none => false
  let new := match P.def? p with | some [_, (h, _)] => h[i]? == some ff | _ => false
  ((List.range args.length).filter fun j => j > i && !P.isFlag p j && (j == i + 1 || part && new && !P.isFlag p (j - 1))).filterMap fun j =>
    match args[j]? with | some (Metastrudel.Query.Term.var k) => some k | _ => none

/-- Name every variable of a body, those of `known` as given. -/
def nameBody (P : Prog) (known : List (Nat × String)) (body : List Goal) (order : List (List String) := []) : RM Names := do
  let fv := flagVars P.flags body
  let mut vals := known
  for i in (varsL body).eraseDups do
    if !fv.contains i && (vals.lookup i).isNone then vals := vals ++ [(i, ← freshName)]
  let flags := ((callsL body).flatMap fun (p, args) => args.zipIdx.filterMap fun (t, i) =>
    match t with
    | .var f => if P.isFlag p i then some ((flagOwners P p args i).filterMap fun k => (vals.lookup k).map (f, ·)) else none
    | _ => none).flatten
  -- shared variables are listed in the order the group binds them; a union lists its own order
  let calls := callsL body
  let isUnion := fun (p : Id) => match P.def? p with | some d => d.length > 1 && (optLeft? d).isNone | none => false
  let vs := fun (c : Id × List QTerm) => (c.2.flatMap termVars).filterMap fun i => vals.lookup i
  return { vals, flags, order := (calls.filter (!isUnion ·.1)).map vs ++ order ++ (calls.filter (isUnion ·.1)).map vs }

/-- `known` and the names of the variables of `args`. -/
def Names.withArgs (ns : Names) (known : List (Nat × String)) (args : List QTerm) : List (Nat × String) :=
  known ++ ns.vals.filter fun p => args.contains (.var p.1) && (known.lookup p.1).isNone

def Names.node (ns : Names) : QTerm → Option Node
  | .var i => (ns.vals.lookup i).map (.var · default)
  | .const x => some (.iri (idIri x) default)
  | .val v => (liftValue v).map (.lit · default)
  | _ => none

def Names.slot (ns : Names) : Slot → Option Node
  | .var i => ns.node (.var i)
  | .const x => ns.node (.const x)
  | .val v => ns.node (.val v)

/-- The names a definition's head variables get from the arguments of a Call. -/
def bindHead (P : Prog) (p : Id) (ns : Names) (head args : List QTerm) : List (Nat × String) :=
  (head.zip args).zipIdx.filterMap fun ((h, a), i) => if P.isFlag p i then none else match h, a with
    | .var k, .var j => (ns.vals.lookup j).map (k, ·)
    | _, _ => none

/-! ## Paths -/

/-- A path between two terms. -/
structure Seg where
  /-- The place of the last definition the path made. -/
  idx : Nat
  path : Path
  a : QTerm
  b : QTerm

def slotTerm : Slot → QTerm
  | .var i => .var i
  | .const x => .const x
  | .val v => .val v

def flipPath : Path → Path
  | .inv p => p
  | p => .inv p

/-- Join two neighbours on a variable `z` that nothing else uses. -/
def joinSeg (hidden : Nat → Bool) (s t : Seg) : Option Seg :=
  let h := fun x => match x with | Metastrudel.Query.Term.var i => hidden i | _ => false
  if h s.b && s.b == t.a then some ⟨max s.idx t.idx, .seq s.path t.path, s.a, t.b⟩
  else if h s.b && s.b == t.b then some ⟨max s.idx t.idx, .seq s.path (.inv t.path), s.a, t.a⟩
  else if h s.a && s.a == t.a then some ⟨max s.idx t.idx, .seq (.inv s.path) t.path, s.b, t.b⟩
  else if h s.a && s.a == t.b then some ⟨max s.idx t.idx, .seq (.inv s.path) (.inv t.path), s.b, t.a⟩
  else none

/-- Join each segment with the last one, as long as they meet. -/
def pushSeg (hidden : Nat → Bool) : List Seg → Seg → List Seg
  | [], s => [s]
  | t :: ts, s => match joinSeg hidden t s with
    | some u => pushSeg hidden ts u
    | none => s :: t :: ts

mutual
/-- The path a definition of an alternative stands for. -/
def altPath (P : Prog) : Nat → Id → Option Path
  | 0, _ => none
  | n + 1, p => do
    let d ← P.def? p
    let side := fun (c : List QTerm × List Goal) => match c.1 with
      | [.var x, .var y] =>
        if x == y || P.isFlag p 0 || P.isFlag p 1 then none
        else match segs P n (fun i => i != x && i != y) c.2 with
          | some ([s], []) =>
            if s.a == Metastrudel.Query.Term.var x && s.b == Metastrudel.Query.Term.var y then some s.path
            else if s.a == Metastrudel.Query.Term.var y && s.b == Metastrudel.Query.Term.var x then some (Path.inv s.path)
            else none
          | _ => none
      | _ => none
    match d with
    | [c] => (side c).map fun p => .alt p p
    | [c, e] => (side c).bind fun p => (side e).map fun q => .alt p q
    | _ => none
/-- The path segments at the start of a list of goals, joined, and the goals after them. -/
def segs (P : Prog) : Nat → (Nat → Bool) → List Goal → Option (List Seg × List Goal)
  | 0, _, _ => none
  | n + 1, hidden, gs =>
    let rec go (acc : List Seg) : List Goal → Option (List Seg × List Goal)
      | .match_ ⟨none, none, some (.const p), some s, some o, true, none⟩ :: gs =>
        go (pushSeg hidden acc ⟨0, .iri (idIri p) default, slotTerm s, slotTerm o⟩) gs
      | .call f [] :: .match_ ⟨some (.var x), none, none, none, none, false, none⟩ :: gs =>
        if f == Eval.Builtin.fail then go (pushSeg hidden acc ⟨0, .iri (idIri 0) default, tt, .var x⟩) gs
        else some (acc.reverse, .call f [] :: .match_ ⟨some (.var x), none, none, none, none, false, none⟩ :: gs)
      | .call q [a, b] :: gs => match altPath P n q with
        | some p => go (pushSeg hidden acc ⟨P.idx q, p, a, b⟩) gs
        | none => some (acc.reverse, .call q [a, b] :: gs)
      | gs => some (acc.reverse, gs)
    go [] gs
end

/-- Is `b` bound before `a`, by the first list that has both? -/
def Names.flips (ns : Names) : QTerm → QTerm → Bool
  | .var i, .var j => match ns.vals.lookup i, ns.vals.lookup j with
    | some a, some b => a != b && ((ns.order.find? fun l => l.contains a && l.contains b).any fun l => l.idxOf b < l.idxOf a)
    | _, _ => false
  | _, _ => false

def segElt (ns : Names) (s : Seg) : Option Elt := do
  let a ← ns.node s.a
  let b ← ns.node s.b
  match a with
  | .lit _ _ => return .triple b (.path (flipPath s.path)) a
  | _ => return if ns.flips s.a s.b then .triple b (.path (flipPath s.path)) a else .triple a (.path s.path) b

/-! ## Groups -/

/-- The place of the last definition a body Calls. -/
def place (P : Prog) (body : List Goal) : Nat := ((callsL body).map fun c => P.idx c.1).foldl max 0

/-- One conjunct of a filter with the place of the first definition it made. -/
abbrev Item := Nat × Expr

def andAll : List Expr → Option Expr
  | [] => none
  | e :: es => some (es.foldl .and e)

/-- Insert by key, after equal ones. -/
def insertItem (x : Item) : List Item → List Item
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertItem x ys

def dropLeft (left : Option Id) (gs : List Goal) : List Goal :=
  match left, gs with
  | some l, .call p a :: gs => if p == l then gs else .call p a :: gs
  | _, gs => gs

def noFlagEq (ns : Names) : Goal → Bool
  | .call p [.var f, .val (.bool _)] => !(p == Eval.Builtin.eq && (ns.flags.lookup f).isSome)
  | _ => true

def isElt : Elt → Bool
  | .triple _ _ _ | .filter _ => true
  | _ => false

/-- The positive goals of a body without the names of their variables. -/
def bareOf (gs : List Goal) : List Goal := Metastrudel.Query.Goal.renameL (fun _ => 0) (gs.filter (goalRank · == 0))

/-- Drop the last `k` comparisons of a body. -/
def dropLast (k : Nat) (gs : List Goal) : List Goal :=
  let cs := gs.filter (goalRank · == 1)
  gs.filter (goalRank · == 0) ++ cs.take (cs.length - k) ++ gs.filter (goalRank · == 2)

/-- The definition of the rows an `EXISTS` group starts from, if it starts with one: its body has
the goals `base` of the patterns outside. -/
def startOf (P : Prog) (base : List Goal) (body : List Goal) : Option Id :=
  let bare := fun gs => Metastrudel.Query.Goal.renameL (fun _ => 0) (gs.filter (goalRank · == 0))
  match body with
  | .call l _ :: _ => match P.one? l with
    | some (_, b) => if bare b == bare base then some l else none
    | none => none
  | _ => none

/-- A `MINUS` that shares nothing: it does nothing but mention `v`, which makes `v` an argument of
the group's definitions. -/
def mention (v : String) : Elt := .minus [.filter (.bound v default)] default

/-- Mention the variables of `vs` the group does not. -/
def mentionAll (vs : List String) (es : List Elt) : List Elt :=
  (vs.filter fun v => !(groupVars es).contains v).map mention ++ es

/-- The tests of flags of `args` at the start of the comparisons of a body, with their values. -/
def leadTests (P : Prog) (p : Id) (args : List QTerm) (body : List Goal) : List (Nat × Bool) :=
  let fl := args.zipIdx.filterMap fun (t, i) => match t with
    | .var f => if P.isFlag p i then some f else none
    | _ => none
  ((body.filter (goalRank · == 1)).map fun g => match g with
    | .call q [.var f, .val (.bool b)] => if q == Eval.Builtin.eq && fl.contains f then some (f, b) else none
    | _ => none).takeWhile Option.isSome |>.filterMap id

/-- Drop the first `k` comparisons of a body. -/
def dropTests : Nat → List Goal → List Goal
  | _, [] => []
  | 0, gs => gs
  | k + 1, g :: gs => if goalRank g == 1 then dropTests k gs else g :: dropTests (k + 1) gs

/-- Clauses that treat each way the variables of one Call `p` can be bound: `p`, and how many
variables there are. The first clause has them all bound, the last none. -/
def splitOn? (P : Prog) (d : Def) : Option (Id × Nat) :=
  match d.head?, d.getLast? with
  | some (_, .call p a :: b), some (_, .call p' a' :: b') =>
    let k := ((leadTests P p' a' b').takeWhile fun t => !t.2).length
    let k' := ((leadTests P p a b).takeWhile fun t => t.2).length
    if p == p' && (P.one? p).isSome && k > 0 && k ≤ k' && d.all fun c => match c.2 with | .call q _ :: _ => q == p | _ => false
    then some (p, k) else none
  | _, _ => none

/-- The same when each clause is one Call of a union whose branches all start with that Call. -/
def splitTail (P : Prog) (d : Def) : Option (Id × Nat) :=
  let first := fun (c : List QTerm × List Goal) => match c.2 with
    | [.call q _] => (P.def? q).bind List.head?
    | _ => none
  match d.head?.bind first, d.getLast?.bind first with
  | some a, some b => splitOn? P [a, b]
  | _, _ => none

/-- A body with its variables replaced by the names a union's head gives them; the others by none. -/
def headKey (h : List QTerm) (g : Goal) : Goal :=
  Metastrudel.Query.Goal.rename (fun i => ((h.findIdx? (· == .var i)).map (· + 1)).getD 0) g

/-- How many goals every clause of a union starts with, when they bind only variables of the head. -/
def sharedGoals (d : Def) : Nat :=
  match d with
  | [] | [_] => 0
  | (h, b) :: ds =>
    let ok := fun (k : Nat) => match b[k]? with
      | some g => goalRank g == 0 && (varsG g).all (fun i => h.contains (.var i)) &&
          ds.all fun c => (c.2[k]?).any fun g' => headKey c.1 g' == headKey h g
      | none => false
    ((List.range b.length).takeWhile ok).length

/-- The clauses of a `GRAPH` whose group may leave shared variables unbound: the group's
definition, its first arguments, and how many variables there are. -/
def scopeSplit? (P : Prog) (d : Def) : Option (Id × List QTerm × Nat) :=
  let scope := fun (c : List QTerm × List Goal) => match (c.2.filter (goalRank · == 0)).getLast? with
    | some (.within _ [.call q a]) => some (q, a)
    | _ => none
  match d.head?, d.getLast?, d.head?.bind scope, d.getLast?.bind scope with
  | some c, some c', some (q, a), some (q', a') =>
    let k := ((leadTests P q a' c'.2).takeWhile fun t => !t.2).length
    let k' := ((leadTests P q a c.2).takeWhile fun t => t.2).length
    if q == q' && (P.one? q).isSome && k > 0 && k ≤ k' then some (q, a, k) else none
  | _, _, _, _ => none

/-- An `EXISTS` group that starts from the outside rows: it has an element that is neither a triple
nor a filter, and a filter that does nothing keeps an optional part no other one mentions. `maybe`
are the outside variables that may be unbound. -/
def keepParts (maybe : List String) (es : List Elt) : List Elt :=
  let es := if es.all isElt then mention "v" :: es else es
  let kept := dropOptionals es
  if kept.length == es.length then es else
  let sure := (patG (es.filter fun e => match e with | .optional _ _ => false | _ => true)).certain
  es ++ es.filterMap fun e => match e with
    | .optional g _ => ((groupVars g).find? fun v => sure.contains v && !maybe.contains v).map fun v => .filter (.bound v default)
    | _ => none

/-- The definition of a branch in a clause that is only its Call and tests of its flags. -/
def branchDef? (P : Prog) (c : List QTerm × List Goal) : Option (Id × List QTerm) :=
  match c.2 with
  | .call q a :: ts => if (P.one? q).isSome && !ts.isEmpty && (leadTests P q a c.2).length == ts.length then some (q, a) else none
  | _ => none

mutual
/-- A group: `left` is the definition of the rows it starts from, which the source does not write. -/
def readGroup (P : Prog) (r : Reading) (order : Option (List (List String))) : Nat → Option Id → List (Nat × String) → List Goal → RM (List Elt)
  | 0, _, _, _ => failure
  | n + 1, left, known, body => do
    let ns0 ← nameBody P known body
    let ns1 ← nameBody P known (dropLeft left body) (order.getD [known.map (·.2)])
    let ns := { ns0 with order := ns1.order }
    let body := dropLeft left body
    -- a filter with a disjunction: the patterns are a definition of their own
    match body with
    | .call b l :: rest =>
      let binds := rest.any fun g => match g with
        | .call j _ => (P.def? j).any fun d => d.all fun c => match c.2 with | .call b' _ :: _ => b' == b | _ => false
        | _ => false
      if binds then
        let some (h, base) := P.one? b | failure
        let es ← readGroup P r none n left (bindHead P b ns h l) base
        let fs ← readItems P r n ns (some b) base rest
        return es ++ fs.map (.filter ·.2)
      else readBody P r n ns left body known
    | _ => readBody P r n ns left body known

/-- The patterns, then the filters. -/
def readBody (P : Prog) (r : Reading) : Nat → Names → Option Id → List Goal → List (Nat × String) → RM (List Elt)
  | 0, _, _, _, _ => failure
  | n + 1, ns, left, body, known => do
    let pos := body.filter (goalRank · == 0)
    let neg := body.filter (goalRank · == 2)
    let used := varsL body
    let hidden := fun i => (known.lookup i).isNone && used.count i == 2
    let (pats, rest) ← readPats P r n ns left hidden pos
    -- a negation made before a later pattern is a `MINUS`
    let last := (pats.map (·.1)).foldl max 0
    let mut elts := pats
    let mut exs : List Goal := []
    let mut skip : List (Nat × List Goal) := []
    for g in neg do
      -- the other ways the variables of the last `MINUS` can be bound
      if let .not [.call j _] := g then
        if let some (_, b) := P.one? j then
          if let (m + 1, b0) :: _ := skip then
            if bareOf b == b0 then
              skip := [(m, b0)]
              continue
      skip := []
      match g with
      | .not [.call j a] =>
        let some (h, b) := P.one? j | failure
        let k := P.idx j
        let known' := bindHead P j ns h a
        let ex := (startOf P (pos.take (pos.length - rest.length)) b).isSome
        let start := startOf P (pos.take (pos.length - rest.length)) b
        -- a `MINUS` tests the flags of the shared variables that may be unbound, last
        let inn ← nameBody P known' b
        let k' := if start.isSome then 0 else (known'.filter fun p => inn.flags.any (·.2 == p.2)).length
        let b := if k' == 0 then b else dropLast k' b
        if k' > 0 then skip := [(2 ^ k' - 1, bareOf b)]
        let es ← readGroup P r none n start known' b
        if k < last || (r.minus && !ex) || k' > 0 || !(ex || es.all isElt) then
          let m : Nat × Elt := (k, .minus es default)
          let i := (elts.findIdx? fun e => e.1 > k).getD elts.length
          elts := elts.take i ++ [m] ++ elts.drop i
        else exs := exs ++ [g]
      | _ => failure
    let fs ← readItems P r n ns none (pos.take (pos.length - rest.length)) (rest ++ body.filter (goalRank · == 1) ++ exs)
    return elts.map (·.2) ++ fs.map (.filter ·.2)

/-- The patterns at the start of the positive goals, each with the place of the last definition it
made, and the goals of the filters. -/
def readPats (P : Prog) (r : Reading) : Nat → Names → Option Id → (Nat → Bool) → List Goal → RM (List (Nat × Elt) × List Goal)
  | 0, _, _, _, _ => failure
  | _ + 1, _, _, _, [] => return ([], [])
  | n + 1, ns, left, hidden, gs => do
    let (ss, rest) ← segs P (P.defs.length + 2) hidden gs
    if !ss.isEmpty then
      let es ← ss.mapM fun s => (segElt ns s).map (s.idx, ·)
      let (more, fs) ← readPats P r n ns left hidden rest
      return (es ++ more, fs)
    -- a variable only the scope uses keeps no name outside it
    -- a variable only the scope uses keeps no name outside it
    let namesIn := fun (b : List Goal) => ns.vals.filter fun p => !(hidden p.1 && (varsL b).count p.1 == 2)
    match gs with
    | .match_ ⟨some sx, none, none, none, none, false, none⟩ :: gs =>
      let x ← ns.slot sx
      match gs with
      | .within s b :: gs =>
        let outer := namesIn b
        if s == sx then
          let es ← readGroup P r (some ns.order) n none outer b
          let (more, fs) ← readPats P r n ns left hidden gs
          return ((place P b, .graph x es default) :: more, fs)
        else failure
      | .call o [.const hr, _, .const c] :: gs =>
        if !(o == Eval.Builtin.of && hr == Eval.Builtin.here) then failure else
        match gs with
        | .within s b :: gs' =>
          if s == sx && c == metaContext then
            let outer := namesIn b
            let es ← readGroup P r (some ns.order) n none outer b
            let (more, fs) ← readPats P r n ns left hidden gs'
            return ((place P b, .graph x es default) :: more, fs)
          else
            let (more, fs) ← readPats P r n ns left hidden gs
            return ((0, .triple x (.a default) (.iri (idIri c) default)) :: more, fs)
        | _ =>
          let (more, fs) ← readPats P r n ns left hidden gs
          return ((0, .triple x (.a default) (.iri (idIri c) default)) :: more, fs)
      | _ => failure
    | .match_ ⟨none, none, some (.var p), some s, some o, false, some .link⟩ :: gs =>
      let e := Elt.triple (← ns.slot s) (.var (← ns.vals.lookup p) default) (← ns.slot o)
      let (more, fs) ← readPats P r n ns left hidden gs
      return ((0, e) :: more, fs)
    | .call j a :: gs =>
      match P.def? j with
      | none => return ([], .call j a :: gs)
      | some d =>
        match optLeft? d with
        | some (l, h, b) =>
          let l' : List QTerm := match d with | [_, (_, .call _ a :: _)] => h.take a.length | _ => []
          let known := bindHead P j ns h a
          let es := mentionAll ((known.filter fun p => l'.contains (.var p.1)).map (·.2)) (← readGroup P r none n (some l) known b)
          let (more, fs) ← readPats P r n ns left hidden gs
          return ((P.idx j, .optional es default) :: more, fs)
        | none =>
          let one := d.length == 1
          let rest := gs.all fun g => match g with | .call q _ => (P.one? q).isSome || q == Eval.Builtin.fail | _ => false
          if one && rest && r.exists_ then return ([], .call j a :: gs)
          -- one clause per way some variables can be bound: the goals so far, then one element
          let inner := match d with
            | (h, [.call q a']) :: _ => if d.all (fun c => match c.2 with | [.call _ _] => true | _ => false) then
                (P.def? q).bind fun e => if e.length > 1 then (splitTail P d).map fun x => (h, q, a', e, x) else none
              else none
            | _ => none
          match splitOn? P d, inner with
          | some (q, k), _ =>
            let some (h, .call _ a' :: b) := d.head? | failure
            let some (hq, bq) := P.one? q | failure
            let known := bindHead P j ns h a
            let ns' ← nameBody P known (.call q a' :: b)
            let before ← readGroup P r none n left (bindHead P q ns' hq a') bq
            let e ← readGroup P r none n none (ns'.withArgs known a') (dropTests k b)
            let (more, fs) ← readPats P r n ns left hidden gs
            return (before.map (P.idx q, ·) ++ e.map (P.idx j, ·) ++ more, fs)
          | none, some (h, q, a', e, (l, k)) =>
            let known := bindHead P j ns h a
            let ns' ← nameBody P known [.call q a']
            let some (hl, bl) := P.one? l | failure
            let some (he, .call _ al :: _) := e.head? | failure
            let ns'' ← nameBody P (bindHead P q ns' he a') [.call l al]
            let before ← readGroup P r none n left (bindHead P l ns'' hl al) bl
            -- where all are unbound, the branches bind them anew: that clause has their order
            let hint := match d.getLast? with
              | some (hz, [.call _ az]) => let nz := bindHead P j ns hz a; [(az.flatMap termVars).filterMap fun i => nz.lookup i]
              | _ => []
            let brs ← e.mapM fun (h', b') => readGroup P r (some hint) n (some l) (bindHead P q ns' h' a') (dropTests k b')
            let (more, fs) ← readPats P r n ns left hidden gs
            return (before.map (P.idx l, ·) ++ [(P.idx j, .union brs)] ++ more, fs)
          | none, none =>
          match scopeSplit? P d with
          | some (q, a', k) =>
            let some (h, b) := d.head? | failure
            let some (hq, bq) := P.one? q | failure
            let known := bindHead P j ns h a
            let b := dropTests k b
            let ns' ← nameBody P known b
            let es ← readGroup P r none n left (ns'.withArgs known a') (b.map fun g => match g with | .within s _ => .within s [] | g => g)
            let inner ← readGroup P r none n none (bindHead P q ns' hq a') bq
            let (more, fs) ← readPats P r n ns left hidden gs
            return (es.map (fun e => match e with | .graph x [] sp => (P.idx j, .graph x inner sp) | e => (0, e)) ++ more, fs)
          | none =>
          let d := d.map fun c => (c.1, dropLeft left c.2)
          let k := if r.pull then sharedGoals d else 0
          if k > 0 then
            let some (h, b) := d.head? | failure
            let known := bindHead P j ns h a
            let before ← readGroup P r none n left known (b.take k)
            let brs ← readBranches P r n ns none j a (d.map fun c => (c.1, c.2.drop k))
            let (more, fs) ← readPats P r n ns left hidden gs
            return (before.map (0, ·) ++ [(P.idx j, .union brs)] ++ more, fs)
          let brs ← readBranches P r n ns left j a d
          -- an optional part joined with the rows on the left: one branch, which is the part itself
          if let ([es], some _) := (brs, left) then
            if (branchDef? P (d.head?.getD ([], []))).isSome then
              let (more, fs) ← readPats P r n ns left hidden gs
              return (es.map (P.idx j, ·) ++ more, fs)
          let (more, fs) ← readPats P r n ns left hidden gs
          return ((P.idx j, .union brs) :: more, fs)
    | _ => failure

/-- The branches of a union. A branch that may leave an outside variable unbound is a definition of
its own, with a clause for each way those variables can be bound. -/
def readBranches (P : Prog) (r : Reading) : Nat → Names → Option Id → Id → List QTerm → Def → RM (List (List Elt))
  | 0, _, _, _, _, _ => failure
  | _ + 1, _, _, _, _, [] => return []
  | n + 1, ns, left, j, a, (h, b) :: d => do
    match branchDef? P (h, b) with
    | some (q, a') =>
      let some (hq, bq) := P.one? q | failure
      let ns' ← nameBody P (bindHead P j ns h a) b
      let br ← readGroup P r none n none (bindHead P q ns' hq a') bq
      let more ← readBranches P r n ns left j a (d.dropWhile fun c => (branchDef? P c).any fun x => x.1 == q)
      return br :: more
    | none =>
      let br ← readGroup P r none n left (bindHead P j ns h a) b
      return br :: (← readBranches P r n ns left j a d)

/-- The conjuncts of a filter from its goals; `b` is the definition a disjunction starts from. -/
def readItems (P : Prog) (r : Reading) : Nat → Names → Option Id → List Goal → List Goal → RM (List Item)
  | 0, _, _, _, _ => failure
  | n + 1, ns, b, base, gs => do
    let mut out : List Item := []
    let mut pending : List Nat := []
    let big := P.defs.length
    for g in gs do
      let isF := fun (t : QTerm) => match t with | .var f => (ns.flags.lookup f).isSome | _ => false
      match g with
      | .call p [] =>
        if p == Eval.Builtin.fail then out := out ++ [(0, .bound (← freshName) default)]
        else out := insertItem (← readCall P r n ns b base false p []) out
      | .call p [x, y] =>
        match liftCmp p with
        | some op =>
          match x, y with
          | .var f, .val (.bool v) =>
            if p == Eval.Builtin.eq && isF x then
              if v then pending := pending ++ [f]
              else
                for f in pending do out := out ++ [(0, .bound (← ns.flags.lookup f) default)]
                pending := []
                out := out ++ [(0, .not (.bound (← ns.flags.lookup f) default))]
              continue
          | _, _ => pure ()
          -- the flags just read are the guards of this comparison
          let fl := fun (t : QTerm) => match t with
            | .var i => match ns.vals.lookup i with
              | some v => ((ns.flags.find? (·.2 == v)).map (·.1)).toList
              | none => []
            | _ => []
          let g1 := fl x ++ fl y
          let g2 := fl y ++ fl x
          let k := pending.length - g1.length
          let swap := pending.drop k != g1 && pending.drop k == g2
          for f in pending.take k do out := out ++ [(0, .bound (← ns.flags.lookup f) default)]
          pending := []
          let a ← ns.node x
          let c ← ns.node y
          let e := if swap then match op with
              | .lt => Expr.cmp .gt c a default
              | .le => .cmp .ge c a default
              | op => .cmp op c a default
            else .cmp op a c default
          out := out ++ [(0, e)]
        | none => out := insertItem (← readCall P r n ns b base false p [x, y]) out
      | .call p args =>
        out := insertItem (← readCall P r n ns b base false p args) out
      | .not [.call p args] => out := insertItem (← readCall P r n ns b base true p args) out
      | _ => failure
    for f in pending do out := out ++ [(0, .bound (← ns.flags.lookup f) default)]
    let _ := big
    return out

/-- A Call in a filter: a disjunction, or an existence test. -/
def readCall (P : Prog) (r : Reading) : Nat → Names → Option Id → List Goal → Bool → Id → List QTerm → RM Item
  | 0, _, _, _, _, _, _ => failure
  | n + 1, ns, b, base, neg, p, args => do
    let some d := P.def? p | failure
    let disj := match b with
      | some b => d.all fun c => match c.2 with | .call b' _ :: _ => b' == b | _ => false
      | none => false
    if disj && !neg then
      let sides ← d.mapM fun (h, body) => do
        let ns' ← nameBody P (bindHead P p ns h args) body
        let its ← readItems P r n ns' b base (body.drop 1)
        let e ← match andAll (its.map (·.2)) with
          | some e => pure e
          | none => return (P.idx p, Expr.not (.bound (← freshName) default))
        return (((its.map (·.1)).filter (· > 0)).foldl min (P.idx p), e)
      match sides with
      | [(i, x)] => return (i, .or x x)
      | [(i, x), (j, y)] => return (min i j, .or x y)
      | _ => failure
    else
      let [(h, body)] := d | failure
      let left := startOf P base body
      let known := bindHead P p ns h args
      let nsIn ← nameBody P known (body.take 1)
      let es ← readGroup P r none n left known body
      let es := if left.isSome then keepParts ((nsIn.flags.map (·.2))) (mentionAll (known.map (·.2)) es) else es
      return (P.idx p, .exists neg es default)
end

/-- A number no column is named with. -/
def firstFresh (cols : List Name) : Nat :=
  (cols.filterMap fun c => match c.toList with | 'v' :: ds => (String.ofList ds).toNat? | _ => none).foldl (fun a b => max a (b + 1)) 0

/-- The query a Compiled query reads as. -/
def readQuery (r : Reading) (c : Compiled) : Option Query := do
  let P := progOf c.program.clauses
  let (args, body) ← P.one? c.entry
  if args.length != 2 * c.shape.columns.length then none else
  let known := c.shape.columns.zipIdx.filterMap fun ((n, _), i) => match args[2 * i + 1]? with
    | some (.var k) => some (k, n)
    | _ => none
  let ord ← liftOrder c.shape.columns c.modifiers
  let (es, _) ← readGroup P r (some []) (8 * (c.program.clauses.length + 1) + 8 * body.length + 200) none known body (firstFresh (c.shape.columns.map (·.1)))
  let form := if c.shape.columns.isEmpty then Form.ask
    else Form.select false (some (c.shape.columns.map fun (n, _) => (n, default)))
  return { form, where_ := es, order := ord, limit := c.modifiers.limit,
           offset := if c.modifiers.offset == 0 then none else some c.modifiers.offset }

def readings : List Reading :=
  [true, false].flatMap fun p => [{ pull := p }, { exists_ := false, pull := p }, { minus := true, pull := p }, { exists_ := false, minus := true, pull := p }]

/-- The first reading that compiles to the query it was read from. -/
def liftFor (H : Bytes → Bytes) (h : Id) (env : Env) (c : Compiled) : Option Query :=
  readings.findSome? fun r => (readQuery r c).bind fun q => match translate H h env q with
    | .ok c' => if c' = c then some q else none
    | .error _ => none

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: proof}
/-- What `liftFor` returns compiles to the query it was given. -/
theorem liftFor_sound {H : Bytes → Bytes} {h : Id} {env : Env} {c : Compiled} {q : Query} (hl : liftFor H h env c = some q) :
    translate H h env q = .ok c := by
  obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨q', _, hq⟩ := Option.bind_eq_some_iff.mp hr
  split at hq
  · rename_i c' e; split at hq
    · rename_i hc; cases hq; rw [e, hc]
    · cases hq
  · cases hq

end Metastrudel.Frontend.Sparql.Decompile
