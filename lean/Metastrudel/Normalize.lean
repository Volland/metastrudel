import Metastrudel.Codec
import Elpi.Host.Ast

/-!
# Normalising the surface AST

Design D4–D7 of the query codec. `normalize H N h a` turns lean-elpi's public
clause AST (`Elpi.Host.Elpi.Host.Ast.Program`, the trust boundary) into the canonical
program of `Query.lean`, its locals and one variable-name hint per clause.

* Names resolve by the first rule that applies ([[openspec:query-codec#Name resolution]]):
  an enclosing binder; a shipped name (`meta.<snake_case>` for the prelude,
  `q.<Name>` for the `q:` vocabulary, the builtin spellings);
  `metastrudel.ref "<32 hex digits>"`; the name table `N`; in predicate
  position the library predicate of that name and arity (created on use); as
  the head of a compound term the library function symbol.
* The reserved goal forms `el`, `q.atom`, `q.match`, `q.call` and `M |- G` are
  recognised before name resolution; typing and link-type sugar applies in
  body positions only (design D5).
* Variables get a temporary id per name (per binder, per `_`) while the source
  is walked; each program clause is then renumbered by its canonical binding
  order (`sites`), so `Normal` holds whatever the order of the surface text.
* A final check (`finish`) returns the program only when it is `Normal`,
  `Encodable` and its locals `LocalsOk`, reporting the first failing
  `Encodable` condition otherwise; `normalize_good` follows from it.

Only `Elpi.Host.Ast` is imported from lean-elpi
([[openspec:query-codec#Parsing through Elpi.Host only]]).
-/
namespace Metastrudel.Query


/-! ## Shipped names -/

/-- `LinkType` → `link_type`. -/
def snakeCase (s : String) : String :=
  String.join <| (s.toList.zipIdx).map fun (c, i) =>
    if c.isUpper then (if i == 0 then "" else "_") ++ c.toLower.toString else c.toString

/-- The declared type of a shipped Element. -/
def shippedType (x : Id) : Id := ((base.find? (·.id == x)).map (·.type)).getD 0

/-- Every shipped spelling with its id: the prelude's named Elements as
`meta.<snake_case>`, the `q:` atom and link types as `q.<Name>`, and the
builtins by their Elpi spelling. -/
def shippedNames : List (String × Id) :=
  ((preludeNames.filter fun (_, n) => !n.contains ' ').map fun (x, n) => ("meta." ++ snakeCase n, x)) ++
  ((qVocabNames.filter fun (_, n) => !n.contains ' ' && n.startsWith "q:").map fun (x, n) =>
    ("q." ++ (n.drop 2).toString, x)) ++
  builtinSpellings.map fun (x, n) => (n, x)

/-- What a name stands for, by the declared type of its target (design D6). -/
inductive NameKind
  | atomType | linkType | builtin | other
  deriving DecidableEq, Repr

def NameKind.of (decl : Id) : NameKind :=
  if decl == P.Type_ then .atomType
  else if [P.LinkType, P.Role, P.Attribute, P.Parameter].contains decl then .linkType
  else if decl == Q.Builtin then .builtin
  else .other

/-! ## Value syntax ([[openspec:query-codec#Value syntax]]) -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitsNat (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- `0 | [1-9][0-9]*`. -/
def natDigitsOk (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isDigit && (cs == ['0'] || cs.head? != some '0')

/-- `-? (0 | [1-9][0-9]*)`, as an Int. -/
def parseIntText (s : String) : Option Int :=
  let (neg, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  if natDigitsOk cs then
    let n : Int := digitsNat cs
    some (if neg then -n else n)
  else none

/-- `-? (0 | [1-9][0-9]*) (. [0-9]+)?`, normalised (the kernel's `mkDec`). -/
def parseDecText (s : String) : Option Value :=
  let (neg, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  let ip := cs.takeWhile (· != '.')
  let rest := cs.drop ip.length
  let fp? : Option (List Char) := match rest with
    | [] => some []
    | '.' :: fs => if !fs.isEmpty && fs.all isDigit then some fs else none
    | _ => none
  match fp? with
  | none => none
  | some fp =>
    if natDigitsOk ip then
      let m : Int := digitsNat (ip ++ fp)
      some (Value.mkDec (if neg then -m else m) fp.length)
    else none

def hexVal (c : Char) : Option Nat :=
  if isDigit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Lowercase hex, two digits a byte. -/
def parseHexBytes : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexVal a
    let y ← hexVal b
    let r ← parseHexBytes rest
    pure ((16 * x + y).toUInt8 :: r)
  | [_] => none

/-- `metastrudel.ref "<32 lowercase hex digits>"`. -/
def parseRefText (s : String) : Option Id :=
  let cs := s.toList
  if cs.length == 32 then
    (cs.mapM hexVal).map fun ds => ⟨ds.foldl (fun n d => 16 * n + d) 0⟩
  else none

-- @tg: implements:: [[openspec:query-codec#Int and Bool payloads]]
-- @tg: implements:: [[openspec:query-codec#Dec payload]]
-- @tg: implements:: [[openspec:query-codec#Bytes and Iri payloads]]
-- @tg: implements:: [[openspec:query-codec#Time and Duration payloads]]
/-- The Value of `metastrudel.<tag> payload`, unchecked against the bounds. -/
def taggedValue : String → Elpi.Host.Ast.Term → Option Value
  | "int", .str s => (parseIntText s).map .int
  | "bool", .str "true" => some (.bool true)
  | "bool", .str "false" => some (.bool false)
  | "dec", .str s => parseDecText s
  | "str", .str s => some (strV s)
  | "bytes", .str s => (parseHexBytes s.toList).map .bytes
  | "iri", .str s => some (Value.iriOf s)
  | "time", .int n => if 0 ≤ n then some (.time n) else none
  | "time", .str s => (parseIntText s).map .time
  | "duration", .int n => if 0 ≤ n then some (.duration n) else none
  | "duration", .str s => (parseIntText s).map .duration
  | _, _ => none

/-! ## The normaliser state -/

/-- Per outermost clause: named variables and the display name of every
temporary variable id. Across clauses: the locals met so far. -/
structure NState where
  names : List (String × Nat) := []
  next : Nat := 0
  display : List (Nat × String) := []
  locals : List (Id × Local) := []

abbrev NM := StateT NState (Except CodecError)

-- @tg: implements:: [[openspec:query-codec#The scope constant q.here]]
/-- What the walk reads: hash, name table, home, the enclosing binders (name →
temporary id), the scope `S` of typing sugar, and the clause position. -/
structure NEnv where
  H : Bytes → Bytes
  N : NameTable
  h : Id
  binders : List (String × Nat) := []
  scope : Term := .const 32900
  pos : Elpi.Pos := {}

def NEnv.err {α} (env : NEnv) (c : CodecErrorCode) (d : String) : NM α :=
  throw ⟨c, .pos env.pos.line env.pos.col, d⟩

def NEnv.bind (env : NEnv) (x : String) (t : Nat) : NEnv := { env with binders := (x, t) :: env.binders }

/-- A fresh temporary variable with a display name. -/
def freshVar (name : String) : NM Nat := do
  let s ← get
  set { s with next := s.next + 1, display := (s.next, name) :: s.display }
  pure s.next

/-- The temporary id of a named variable of the clause. -/
def namedVar (name : String) : NM Nat := do
  match List.lookup name (← get).names with
  | some t => pure t
  | none =>
    let t ← freshVar name
    modify fun s => { s with names := (name, t) :: s.names }
    pure t

def addLocal (env : NEnv) (l : Local) : NM Id := do
  let x := localId env.H env.h l
  modify fun s => if s.locals.any (·.1 == x) then s else { s with locals := s.locals ++ [(x, l)] }
  pure x

/-- A shipped or tabled name: its target and the target's declared type. -/
def resolveName (env : NEnv) (n : String) : NM (Option (Id × Id)) := do
  match List.lookup n shippedNames with
  | some x => pure (some (x, shippedType x))
  | none =>
    match (env.N.filter (·.1 == n)).map (·.2) with
    | [] => pure none
    | (x, t) :: rest =>
      if rest.all (·.1 == x) then pure (some (x, t))
      else env.err .ambiguousName s!"{n} has more than one target"

def isTagged (n : String) : Bool := n.startsWith "metastrudel."

/-! ## Terms -/

mutual
/-- A term position. -/
def normTerm (env : NEnv) : Elpi.Host.Ast.Term → NM Term
  | .var "_" => do pure (.var (← freshVar "_"))
  | .var n => do
    match List.lookup n env.binders with
    | some t => pure (.var t)
    | none => pure (.var (← namedVar n))
  | .const n => do
    match List.lookup n env.binders with
    | some t => pure (.var t)
    | none =>
      if isTagged n then env.err .badValue s!"{n} needs one payload" else
      match ← resolveName env n with
      | some (x, _) => pure (.const x)
      | none => env.err .unknownName n
  | .int i =>
    if 0 ≤ i && Value.i64Ok i then pure (.val (.int i)) else env.err .badValue s!"Int {i} out of range"
  | .float _ => env.err .floatNumber "float literal"
  | .str s => let v := strV s; if v.inBounds then pure (.val v) else env.err .badValue "Str too long"
  | .app (.const f) args => do
    if (List.lookup f env.binders).isSome then env.err .unsupportedConstruct "a term headed by a bound variable" else
    if f == "metastrudel.ref" then
      match args with
      | [.str s] => match parseRefText s with
        | some x => pure (.const x)
        | none => env.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
      | _ => env.err .badValue "metastrudel.ref needs one Str"
    else if isTagged f then
      match args with
      | [p] => match taggedValue ((f.drop 12).toString) p with
        | some v => if v.inBounds then pure (.val v) else env.err .badValue s!"{f} payload out of bounds"
        | none => env.err .badValue s!"bad payload of {f}"
      | _ => env.err .badValue s!"{f} needs one payload"
    else
      let fx ← match ← resolveName env f with
        | some (x, _) => pure x
        | none => addLocal env (.sym f)
      pure (.app fx (← normTerms env args))
  | .app _ _ => env.err .unsupportedConstruct "term headed by a variable or compound"
  | .lam x b => do
    let t ← freshVar x
    pure (.lam t (← normTerm (env.bind x t) b))
def normTerms (env : NEnv) : List Elpi.Host.Ast.Term → NM (List Term)
  | [] => pure []
  | t :: ts => do
    let a ← normTerm env t
    pure (a :: (← normTerms env ts))
end

/-- A Match slot or `q:Within` scope: `_` omits a Match slot; a variable or
constant; a Value only in an object slot. -/
def normSlot (env : NEnv) (objectSlot : Bool) : Elpi.Host.Ast.Term → NM (Option Slot)
  | .var "_" => pure none
  | t => do
    match ← normTerm env t with
    | .var i => pure (some (.var i))
    | .const x => pure (some (.const x))
    | .val v => if objectSlot then pure (some (.val v)) else env.err .badSlot "a Value outside an object slot"
    | _ => env.err .badSlot "a compound term in a slot"

/-! ## Goals in term form

`M |- G` reaches the normaliser as a call whose second argument is a term, so
the term is classified as `Elpi.Host.Ast.goalOf` classifies parsed goals.
Builtins are not told apart here: an unshipped builtin under `|-` becomes a
library predicate. The walk takes fuel, the term's size. -/

mutual
def astTermSize : Elpi.Host.Ast.Term → Nat
  | .app f args => astTermSize f + astTermSizeL args + 1
  | .lam _ b => astTermSize b + 1
  | _ => 1
def astTermSizeL : List Elpi.Host.Ast.Term → Nat
  | [] => 0
  | t :: ts => astTermSize t + astTermSizeL ts + 1
end

mutual
def astGoalSize : Elpi.Host.Ast.Goal → Nat
  | .conj gs => astGoalSizeL gs + 1
  | .disj l r => astGoalSize l + astGoalSize r + 1
  | .not g | .pi _ g | .sigma _ g => astGoalSize g + 1
  | .impl hs b => astHypSizeL hs + astGoalSize b + 1
  | .call _ args | .builtin _ args => astTermSizeL args + 1
  | .other t => astTermSize t + 1
  | _ => 1
def astGoalSizeL : List Elpi.Host.Ast.Goal → Nat
  | [] => 1
  | g :: gs => astGoalSize g + astGoalSizeL gs + 1
def astHypSizeL : List Elpi.Host.Ast.Hyp → Nat
  | [] => 1
  | .mk h b :: hs => astTermSize h + astGoalSize b + astHypSizeL hs + 1
end

mutual
def goalOfTerm : Nat → Elpi.Host.Ast.Term → Elpi.Host.Ast.Goal
  | 0, t => .other t
  | _ + 1, .const "true" => .true
  | _ + 1, .const "fail" => .fail
  | _ + 1, .const "!" => .cut
  | _ + 1, .const n => .call n []
  | f + 1, .app (.const ",") gs => .conj (goalsOfTerms f gs)
  | f + 1, .app (.const ";") [a, b] => .disj (goalOfTerm f a) (goalOfTerm f b)
  | f + 1, .app (.const "not") [g] => .not (goalOfTerm f g)
  | f + 1, .app (.const "\\+") [g] => .not (goalOfTerm f g)
  | f + 1, .app (.const "pi") [.lam x b] => .pi x (goalOfTerm f b)
  | f + 1, .app (.const "sigma") [.lam x b] => .sigma x (goalOfTerm f b)
  | f + 1, .app (.const "=>") [hs, b] => .impl (hypsOfTerm f hs) (goalOfTerm f b)
  | f + 1, .app (.const "<=") [b, hs] => .impl (hypsOfTerm f hs) (goalOfTerm f b)
  | _ + 1, .app (.const n) args => .call n args
  | _ + 1, t => .other t
def goalsOfTerms : Nat → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Goal
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: ts => goalOfTerm f t :: goalsOfTerms f ts
def hypsOfTerm : Nat → Elpi.Host.Ast.Term → List Elpi.Host.Ast.Hyp
  | 0, h => [.mk h .true]
  | f + 1, .app (.const ",") hs => hypsOfTerms f hs
  | f + 1, .app (.const "::") [h, rest] => hypsOfTerm f h ++ hypsOfTerm f rest
  | _ + 1, .const "[]" => []
  | f + 1, .app (.const ":-") [h, b] => [.mk h (goalOfTerm f b)]
  | _ + 1, h => [.mk h .true]
def hypsOfTerms : Nat → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Hyp
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: ts => hypsOfTerm f t ++ hypsOfTerms f ts
end

/-! ## Goals and clauses -/

def builtinSpelled (n : String) : Bool := builtinSpellings.any (·.2 == n)

/-- `q.atom` / `q.link` in a shape slot. -/
def normShape (env : NEnv) : Elpi.Host.Ast.Term → NM (Option Shape)
  | .var "_" => pure none
  | t => do
    match ← normTerm env t with
    | .const x =>
      if x == Shape.atom.id then pure (some .atom)
      else if x == Shape.link.id then pure (some .link)
      else env.err .badSlot "a shape is q.atom or q.link"
    | _ => env.err .badSlot "a shape is q.atom or q.link"

/-- The head of a clause: its predicate name and arguments. -/
def headParts (env : NEnv) : Elpi.Host.Ast.Term → NM (String × List Elpi.Host.Ast.Term)
  | .const n => pure (n, [])
  | .app (.const n) args => pure (n, args)
  | _ => env.err .unsupportedConstruct "a clause head that is not a predicate"

/-- The predicate of `q.call P …`. -/
def callPred (env : NEnv) (n : Nat) : Elpi.Host.Ast.Term → NM Id
  | .app (.const "metastrudel.ref") [.str s] => match parseRefText s with
    | some x => pure x
    | none => env.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
  | .const p => do
    if (List.lookup p env.binders).isSome then env.err .unsupportedConstruct "q.call of a bound variable" else
    match ← resolveName env p with
    | some (x, _) => pure x
    | none => addLocal env (.pred p n)
  | _ => env.err .unsupportedConstruct "q.call of a variable or compound predicate"

/-- A Call of `p`, with the builtin's arity checked. -/
def mkCall (env : NEnv) (name : String) (p : Id) (args : List Term) : NM (List Goal) := do
  if p == answer then env.err .unsupportedConstruct "q.answer is only the head of an ad-hoc goal"
  else match builtinArity.find? (·.1 == p) with
  | some (_, k) => if k == args.length then pure [.call p args] else env.err .badArity name
  | none => pure [.call p args]

/-- The predicate of a clause head: a library predicate of the home, or the
`q.answer` head of an ad-hoc goal (`adHocOk`). -/
-- @tg: implements:: [[openspec:query-codec#Clause heads]]
def headPred (env : NEnv) (adHocOk : Bool) (n : String) (k : Nat) : NM Id := do
  if n == "q.answer" && adHocOk then pure answer else
  if isTagged n then env.err .headNotPredicate n else
  match ← resolveName env n with
  | some _ => env.err .headNotPredicate n
  | none => addLocal env (.pred n k)

mutual
/-- A body goal, as the conjuncts it flattens to. -/
def normGoal (env : NEnv) : Nat → Elpi.Host.Ast.Goal → NM (List Goal)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, .true => pure []
  | _ + 1, .fail => pure [.call 32896 []]
  | _ + 1, .cut => pure [.call 32897 []]
  | f + 1, .conj gs => normGoals env f gs
  | f + 1, .disj l r => do
    let l' ← normGoal env f l
    pure [.or l' (← normGoal env f r)]
  | f + 1, .not g => do pure [.not (← normGoal env f g)]
  | f + 1, .pi x b => do
    let t ← freshVar x
    pure [.pi t (← normGoal (env.bind x t) f b)]
  | f + 1, .sigma x b => do
    let t ← freshVar x
    pure [.sigma t (← normGoal (env.bind x t) f b)]
  | f + 1, .impl hs b => do
    let a ← normHyps env f hs
    pure [.hyp a (← normGoal env f b)]
  | f + 1, .call n args => normCall env f false n args
  | f + 1, .builtin n args => normCall env f true n args
  | _ + 1, .other _ => env.err .unsupportedConstruct "a variable goal or a goal headed by a compound"
def normGoals (env : NEnv) : Nat → List Elpi.Host.Ast.Goal → NM (List Goal)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, [] => pure []
  | f + 1, g :: gs => do
    let a ← normGoal env f g
    pure (a ++ (← normGoals env f gs))
def normHyps (env : NEnv) : Nat → List Elpi.Host.Ast.Hyp → NM (List Clause)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, [] => pure []
  | f + 1, .mk hd b :: hs => do
    let (n, args) ← headParts env hd
    let p ← headPred env false n args.length
    let args' ← normTerms env args
    let c := Clause.mk p args' (← normGoal env f b)
    pure (c :: (← normHyps env f hs))
/-- A Call goal named `n` (`builtin`: lean-elpi classified it as a builtin). -/
def normCall (env : NEnv) (fuel : Nat) (builtin : Bool) (n : String) (args : List Elpi.Host.Ast.Term) :
    NM (List Goal) := do
  let slot (o : Bool) := normSlot env o
  match n, args with
  | "el", [e, hm, t, s, o] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    let d ← slot false s
    let f ← slot true o
    pure [.match_ (MatchPat.mk a b c d f false (some .link))]
  | "el", [e, hm, t] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    pure [.match_ (MatchPat.mk a b c none none false (none))]
  | "el", _ => env.err .badArity "el"
  | "q.atom", [e, hm, t] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    pure [.match_ (MatchPat.mk a b c none none false (some .atom))]
  | "q.atom", _ => env.err .badArity "q.atom"
  | "q.match", [e, hm, t, i, s, o, k] => do
    let id ← slot false e
    let home ← slot false hm
    let ty ← slot false t
    let isa ← slot false i
    if ty.isSome && isa.isSome then env.err .badSlot "q.match with both T and I" else
    let subject ← slot false s
    let object ← slot true o
    let shape ← normShape env k
    pure [.match_ (MatchPat.mk id home (ty.or isa) subject object isa.isSome shape)]
  | "q.match", _ => env.err .badArity "q.match"
  | "q.call", p :: as => do
    let px ← callPred env as.length p
    mkCall env "q.call" px (← normTerms env as)
  | "q.call", [] => env.err .badArity "q.call"
  | "|-", [m, g] => do
    let some s ← normSlot env false m | env.err .badSlot "the scope of |- is a variable or constant"
    let sc : Term := match s with | .var i => .var i | .const x => .const x | .val v => .val v
    match fuel with
    | 0 => env.err .tooLarge "goal nesting"
    | f + 1 => pure [.within s (← normGoal { env with scope := sc } f (goalOfTerm (astTermSize g) g))]
  | "|-", _ => env.err .badArity "|-"
  | _, _ => do
    if (List.lookup n env.binders).isSome then env.err .unsupportedConstruct "a goal headed by a bound variable" else
    if builtin && !builtinSpelled n then env.err .unsupportedBuiltin n else
    if isTagged n then env.err .unsupportedConstruct s!"{n} in goal position" else
    match ← resolveName env n with
    | some (x, decl) =>
      match NameKind.of decl, args with
      | .atomType, [a] => do pure [.call 32898 [env.scope, ← normTerm env a, .const x]]
      | .atomType, _ => env.err .badArity n
      | .linkType, [s, o] => do
        let subject ← slot false s
        let object ← slot true o
        pure [.match_ (MatchPat.mk none none (some (.const x)) subject object true none)]
      | .linkType, _ => env.err .badArity n
      | _, _ => do mkCall env n x (← normTerms env args)
    | none => do
      let p ← addLocal env (.pred n args.length)
      pure [.call p (← normTerms env args)]
end

/-! ## Renumbering by binding order -/

def renum (perm : List Nat) (t : Nat) : Nat := perm.idxOf t

def Slot.rename (r : Nat → Nat) : Slot → Slot
  | .var i => .var (r i)
  | s => s

def MatchPat.rename (r : Nat → Nat) (m : MatchPat) : MatchPat :=
  { m with id := m.id.map (·.rename r), home := m.home.map (·.rename r), ty := m.ty.map (·.rename r),
           subject := m.subject.map (·.rename r), object := m.object.map (·.rename r) }

mutual
def Term.rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .app f args => .app f (Term.renameL r args)
  | .lam b t => .lam (r b) (Term.rename r t)
  | t => t
def Term.renameL (r : Nat → Nat) : List Term → List Term
  | [] => []
  | t :: ts => Term.rename r t :: Term.renameL r ts
end

mutual
def Goal.rename (r : Nat → Nat) : Goal → Goal
  | .match_ m => .match_ (m.rename r)
  | .call p args => .call p (Term.renameL r args)
  | .or l rr => .or (Goal.renameL r l) (Goal.renameL r rr)
  | .not b => .not (Goal.renameL r b)
  | .pi x b => .pi (r x) (Goal.renameL r b)
  | .sigma x b => .sigma (r x) (Goal.renameL r b)
  | .hyp a b => .hyp (Clause.renameL r a) (Goal.renameL r b)
  | .within s b => .within (s.rename r) (Goal.renameL r b)
def Goal.renameL (r : Nat → Nat) : List Goal → List Goal
  | [] => []
  | g :: gs => Goal.rename r g :: Goal.renameL r gs
def Clause.rename (r : Nat → Nat) : Clause → Clause
  | .mk p args body => .mk p (Term.renameL r args) (Goal.renameL r body)
def Clause.renameL (r : Nat → Nat) : List Clause → List Clause
  | [] => []
  | c :: cs => Clause.rename r c :: Clause.renameL r cs
end

/-- A clause renumbered by its binding order, and its hint: the display names
of its variables in index order. -/
def canonClause (display : List (Nat × String)) (c : Clause) : Clause × String :=
  let perm := sites c.evs
  (c.rename (renum perm), " ".intercalate (perm.map fun t => (List.lookup t display).getD "_"))

/-! ## Programs -/

/-- One program clause, with fresh per-clause variable state. -/
def normClause (H : Bytes → Bytes) (N : NameTable) (h : Id) (adHocOk : Bool) (c : Elpi.Host.Ast.Clause) :
    NM (Clause × String) := do
  let env : NEnv := { H, N, h, pos := c.pos }
  if c.name?.isSome then env.err .unsupportedConstruct "a clause name" else
  modify fun s => { s with names := [], next := 0, display := [] }
  let (n, args) ← headParts env c.head
  let p ← headPred env adHocOk n args.length
  let args' ← normTerms env args
  let body ← normGoal env (4 * astGoalSize c.body + 16) c.body
  pure (canonClause (← get).display (.mk p args' body))

/-- The program of the clauses with their hints, if it is `Normal`, `Encodable`
and `LocalsOk` with the locals met; else the first failing condition. -/
def finish (H : Bytes → Bytes) (h : Id) (locals : List (Id × Local)) (ps : List (Clause × String)) :
    Except CodecError (Program × List Local × Hints) :=
  let q : Program := ⟨ps.map (·.1)⟩
  let ls := q.refs.eraseDups.filterMap fun x => List.lookup x locals
  if q.isNormal = true ∧ isEncodable H h ls q = true ∧ isLocalsOk H h ls q = true then
    .ok (q, ls, ps.map (·.2))
  else match encodeError H h ls q with
    | some e => .error e
    | none => .error ⟨.nonCanonical, .none, "normalised program fails its own checks"⟩

-- @tg: implements:: [[openspec:query-codec#Name resolution]]
-- @tg: implements:: [[decisions#Name resolution and predicates on use]]
-- @tg: implements:: [[openspec:query-codec#Match and typing sugar]]
-- @tg: implements:: [[openspec:query-codec#Goal sugar]]
-- @tg: implements:: [[openspec:query-codec#Value syntax]]
-- @tg: implements:: [[openspec:query-codec#Alpha-normal form]]
-- @tg: implements:: [[openspec:query-codec#Predicates are created on use]]
-- @tg: implements:: [[openspec:query-codec#Variable name hints]]
-- @tg: implements:: [[openspec:query-codec#Unsupported constructs are rejected]] {confidence: partial}
/-- The canonical program of a parsed program in home `h` with name table `N`,
its locals and one hint per clause. Declarations are `unsupported-construct`
(the parse-only Host reports the rest, task 4.1). A `q.answer` head is
accepted only as the single clause of a program (an ad-hoc goal). -/
def normalize (H : Bytes → Bytes) (N : NameTable) (h : Id) (a : Elpi.Host.Ast.Program) :
    Except CodecError (Program × List Local × Hints) :=
  if !a.kinds.isEmpty || !a.types.isEmpty || !a.preds.isEmpty || !a.accumulates.isEmpty then
    .error ⟨.unsupportedConstruct, .none, "declarations"⟩
  else if a.clauses.isEmpty then
    .error ⟨.notAProgram, .none, "a program has at least one clause"⟩
  else
    let adHocOk := a.clauses.size == 1
    match (a.clauses.toList.mapM (normClause H N h adHocOk)).run {} with
    | .ok (ps, s) => finish H h s.locals ps
    | .error e => .error e

/-! ## Ad-hoc goals ([[openspec:query-codec#Ad-hoc goals]]) -/

mutual
/-- The named variables of a term, in order of first occurrence, outside the binders `bs`. -/
def astTermVars (bs : List String) : Elpi.Host.Ast.Term → List String
  | .var n => if n == "_" || bs.contains n then [] else [n]
  | .app f args => astTermVars bs f ++ astTermVarsL bs args
  | .lam x b => astTermVars (x :: bs) b
  | _ => []
def astTermVarsL (bs : List String) : List Elpi.Host.Ast.Term → List String
  | [] => []
  | t :: ts => astTermVars bs t ++ astTermVarsL bs ts
end

mutual
def astGoalVars (bs : List String) : Elpi.Host.Ast.Goal → List String
  | .conj gs => astGoalVarsL bs gs
  | .disj l r => astGoalVars bs l ++ astGoalVars bs r
  | .not g => astGoalVars bs g
  | .pi x b | .sigma x b => astGoalVars (x :: bs) b
  | .impl hs b => astHypVarsL bs hs ++ astGoalVars bs b
  | .call _ args | .builtin _ args => astTermVarsL bs args
  | .other t => astTermVars bs t
  | _ => []
def astGoalVarsL (bs : List String) : List Elpi.Host.Ast.Goal → List String
  | [] => []
  | g :: gs => astGoalVars bs g ++ astGoalVarsL bs gs
def astHypVarsL (bs : List String) : List Elpi.Host.Ast.Hyp → List String
  | [] => []
  | .mk hd b :: hs => astTermVars bs hd ++ astGoalVars bs b ++ astHypVarsL bs hs
end

/-- The one-clause program of an ad-hoc goal: head `q.answer V1 … Vn`, the
named variables of the goal in order of first occurrence. -/
def adHocProgram (g : Elpi.Host.Ast.Goal) (pos : Elpi.Pos := {}) : Elpi.Host.Ast.Program :=
  let vs := (astGoalVars [] g).eraseDups
  let head : Elpi.Host.Ast.Term := if vs.isEmpty then .const "q.answer" else .app (.const "q.answer") (vs.map .var)
  { clauses := #[{ pred := "q.answer", head, body := g, pos }] }

/-! ## Laws -/

theorem finish_good {H : Bytes → Bytes} {h : Id} {locals : List (Id × Local)}
    {ps : List (Clause × String)} {q : Program} {ls : List Local} {hs : Hints} :
    finish H h locals ps = .ok (q, ls, hs) → Good H h ls q ∧ hs.length = q.clauses.length := by
  unfold finish
  intro hf
  dsimp only at hf
  split at hf
  · rename_i hg
    cases hf
    exact ⟨⟨(isNormal_iff _).1 hg.1, hg.2.1, hg.2.2⟩, by simp⟩
  · split at hf <;> cases hf

theorem normalize_finish {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {r : Program × List Local × Hints} :
    normalize H N h a = .ok r → ∃ locals ps, finish H h locals ps = .ok r := by
  unfold normalize
  intro hn
  dsimp only at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · split at hn
      · exact ⟨_, _, hn⟩
      · cases hn

-- @tg: verifies:: [[openspec:query-codec#Program locals]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Encodable programs#Normalised programs are encodable]] {level: proof}
theorem normalize_good {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → Good H h ls q := fun hn =>
  let ⟨_, _, hf⟩ := normalize_finish hn
  (finish_good hf).1

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}
theorem normalize_normal {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → q.Normal := fun hn => (normalize_good hn).1

-- @tg: verifies:: [[openspec:query-codec#Variable name hints]] {level: proof}
theorem hints_length {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → hs.length = q.clauses.length := fun hn =>
  let ⟨_, _, hf⟩ := normalize_finish hn
  (finish_good hf).2

/-! ## Alpha-equivalence of surface programs

`AlphaEq` is defined on the surface AST, without reference to `normalize`, so
`encode_alpha` is not circular. Within a clause, bound names correspond through
the binder stack `σ` (innermost first) and named variables through a
bijection `ρ` shared by the whole clause (hypothetical clauses use their outer
clause's variables). Constants that no binder captures, predicate names,
literals and positions are equal on both sides. -/

/-- `a` and `b` correspond in the binder stack: the innermost binding of `a` on
the left is at the same depth as the innermost binding of `b` on the right. -/
def boundAs : List (String × String) → String → String → Bool
  | [], _, _ => false
  | (x, y) :: σ, a, b => if x == a || y == b then x == a && y == b else boundAs σ a b

def freeIn (σ : List (String × String)) (a b : String) : Bool :=
  !(σ.any (·.1 == a)) && !(σ.any (·.2 == b))

/-- The same name on both sides, captured by corresponding binders or by none. -/
def sameName (σ : List (String × String)) (a b : String) : Prop :=
  boundAs σ a b = true ∨ (a = b ∧ freeIn σ a b = true)

mutual
inductive AlphaTerm (ρ : List (String × String)) :
    List (String × String) → Elpi.Host.Ast.Term → Elpi.Host.Ast.Term → Prop
  | anon {σ} : AlphaTerm ρ σ (.var "_") (.var "_")
  | var {σ a b} : a ≠ "_" → b ≠ "_" →
      (boundAs σ a b = true ∨ (freeIn σ a b = true ∧ (a, b) ∈ ρ)) → AlphaTerm ρ σ (.var a) (.var b)
  | const {σ a b} : sameName σ a b → AlphaTerm ρ σ (.const a) (.const b)
  | int {σ i} : AlphaTerm ρ σ (.int i) (.int i)
  | str {σ s} : AlphaTerm ρ σ (.str s) (.str s)
  | float {σ x y} : x.toBits = y.toBits → AlphaTerm ρ σ (.float x) (.float y)
  | app {σ f g as bs} : AlphaTerm ρ σ f g → AlphaTerms ρ σ as bs → AlphaTerm ρ σ (.app f as) (.app g bs)
  | lam {σ x y b c} : AlphaTerm ρ ((x, y) :: σ) b c → AlphaTerm ρ σ (.lam x b) (.lam y c)
inductive AlphaTerms (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Term → Prop
  | nil {σ} : AlphaTerms ρ σ [] []
  | cons {σ a b as bs} : AlphaTerm ρ σ a b → AlphaTerms ρ σ as bs → AlphaTerms ρ σ (a :: as) (b :: bs)
end

mutual
inductive AlphaGoal (ρ : List (String × String)) :
    List (String × String) → Elpi.Host.Ast.Goal → Elpi.Host.Ast.Goal → Prop
  | true {σ} : AlphaGoal ρ σ .true .true
  | fail {σ} : AlphaGoal ρ σ .fail .fail
  | cut {σ} : AlphaGoal ρ σ .cut .cut
  | conj {σ gs hs} : AlphaGoals ρ σ gs hs → AlphaGoal ρ σ (.conj gs) (.conj hs)
  | disj {σ a b c d} : AlphaGoal ρ σ a c → AlphaGoal ρ σ b d → AlphaGoal ρ σ (.disj a b) (.disj c d)
  | not {σ a b} : AlphaGoal ρ σ a b → AlphaGoal ρ σ (.not a) (.not b)
  | pi {σ x y a b} : AlphaGoal ρ ((x, y) :: σ) a b → AlphaGoal ρ σ (.pi x a) (.pi y b)
  | sigma {σ x y a b} : AlphaGoal ρ ((x, y) :: σ) a b → AlphaGoal ρ σ (.sigma x a) (.sigma y b)
  | impl {σ hs ks a b} : AlphaHyps ρ σ hs ks → AlphaGoal ρ σ a b → AlphaGoal ρ σ (.impl hs a) (.impl ks b)
  | call {σ p q as bs} : sameName σ p q → AlphaTerms ρ σ as bs → AlphaGoal ρ σ (.call p as) (.call q bs)
  | builtin {σ p q as bs} : sameName σ p q → AlphaTerms ρ σ as bs →
      AlphaGoal ρ σ (.builtin p as) (.builtin q bs)
  | other {σ s t} : AlphaTerm ρ σ s t → AlphaGoal ρ σ (.other s) (.other t)
inductive AlphaGoals (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Goal → List Elpi.Host.Ast.Goal → Prop
  | nil {σ} : AlphaGoals ρ σ [] []
  | cons {σ a b as bs} : AlphaGoal ρ σ a b → AlphaGoals ρ σ as bs → AlphaGoals ρ σ (a :: as) (b :: bs)
inductive AlphaHyps (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Hyp → List Elpi.Host.Ast.Hyp → Prop
  | nil {σ} : AlphaHyps ρ σ [] []
  | cons {σ h k a b hs ks} : AlphaTerm ρ σ h k → AlphaGoal ρ σ a b → AlphaHyps ρ σ hs ks →
      AlphaHyps ρ σ (.mk h a :: hs) (.mk k b :: ks)
end

/-- Two clauses that differ only in the names of their variables and binders;
`ρ` is a bijection between the clauses' named variables. -/
def AlphaClause (c d : Elpi.Host.Ast.Clause) : Prop :=
  c.pred = d.pred ∧ c.name? = d.name? ∧ c.pos = d.pos ∧
  ∃ ρ : List (String × String), (ρ.map (·.1)).Nodup ∧ (ρ.map (·.2)).Nodup ∧
    AlphaTerm ρ [] c.head d.head ∧ AlphaGoal ρ [] c.body d.body

/-- Two programs with the same declarations (as far as `normalize` reads them)
whose clauses are pairwise alpha-equivalent. -/
def AlphaEq (a b : Elpi.Host.Ast.Program) : Prop :=
  a.kinds.isEmpty = b.kinds.isEmpty ∧ a.types.isEmpty = b.types.isEmpty ∧
  a.preds.isEmpty = b.preds.isEmpty ∧ a.accumulates.isEmpty = b.accumulates.isEmpty ∧
  a.clauses.size = b.clauses.size ∧ ∀ p ∈ a.clauses.toList.zip b.clauses.toList, AlphaClause p.1 p.2

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}
/-- Alpha-equivalent programs normalise to the same encoding, or fail alike.
Left open and counted in the Lean baseline (task 3.4): the proof is a simulation of the two walks, with
the states related by `ρ` (named variables), equal counters and equal locals. -/
theorem encode_alpha {H : Bytes → Bytes} {N : NameTable} {h : Id} {a₁ a₂ : Elpi.Host.Ast.Program} :
    AlphaEq a₁ a₂ →
    (normalize H N h a₁).map (fun (q, ls, _) => encode H h q ls) =
      (normalize H N h a₂).map (fun (q, ls, _) => encode H h q ls) := sorry

end Metastrudel.Query
