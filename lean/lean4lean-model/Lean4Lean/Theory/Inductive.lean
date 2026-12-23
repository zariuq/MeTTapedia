module

public import Lean4Lean.Theory.Telescope
public import Lean4Lean.Theory.VDecl
public import Lean4Lean.Theory.LevelDecide
public import Lean4Lean.Theory.Typing.Basic
import all Init.Prelude

@[expose] public section

/-!
# Inductive declarations

A block of mutual inductive types shares a parameter telescope. Each type former has an index
telescope and lives in one sort; each constructor takes the parameters and its fields and
returns its type former at the parameters and some indices. A field is either *recursive*,
when its domain is definitionally `∀ xs, I params is` for a type former `I` of the block with
no type former of the block occurring in `xs` or `is`, or *non-recursive*, when its domain is
definitionally a type in which no type former of the block occurs: this is strict positivity.

The recursor of each type former takes the parameters, one motive per type former, one minor
premise per constructor, the indices and the major premise. Each constructor contributes a
computation rule: the recursor applied to the constructor is the minor premise applied to the
fields and to the recursive calls on the recursive fields. A rule with variables is stated, as
for the quotient, as an equation between closed abstractions over the variables, which the
`extra` rule of the typing judgment, applications and β instantiate.

The constants are those the kernel declares, built in the same order: the declared types of
the type formers, the constructor types, and the recursor types, whose binders are the
parameter and index telescopes of the type formers and the declared field domains, with the
inductive hypotheses read off the recursive fields.

The recursors eliminate into every universe when the block cannot be a proposition, or when it
is a single type former with no constructor, or with one constructor each of whose fields is a
proof or occurs among the indices of its result. Their first universe parameter is then the
motive's; otherwise motives land in `Prop`.
-/

namespace Lean4Lean
open VExpr

/-- A telescope is well formed in a context when each of its types is a type in the context
extended by the binders before it. -/
def VEnv.TelWF (env : VEnv) (U : Nat) : List VExpr → List VExpr → Prop
  | _, [] => True
  | Γ, A :: Δ => env.IsType U Γ A ∧ env.TelWF U (A :: Γ) Δ

/-- Two telescopes are definitionally equal binder by binder, each pair in the context extended
by the binders of the second telescope before it. -/
def VEnv.TelDefEq (env : VEnv) (U : Nat) : List VExpr → List VExpr → List VExpr → Prop
  | _, [], [] => True
  | Γ, A :: Δ, A' :: Δ' => (∃ u, env.IsDefEq U Γ A A' (.sort u)) ∧ env.TelDefEq U (A' :: Γ) Δ Δ'
  | _, _, _ => False

/-- Arguments typed against a telescope: each argument has its binder's type with the earlier
arguments substituted. -/
def VEnv.ArgsWF (env : VEnv) (U : Nat) (Γ : List VExpr) : List VExpr → List VExpr → Prop
  | [], [] => True
  | a :: as, A :: Δ => env.HasType U Γ a A ∧ env.ArgsWF U Γ as (instTel a 0 Δ)
  | _, _ => False

/-- Add constants in order; `none` if a name is already taken. -/
def VEnv.addConstList (env : VEnv) (cs : List (Name × VConstant)) : Option VEnv :=
  cs.foldlM (fun env c => env.addConst c.1 c.2) env

/-- The name of a type former's recursor. -/
def recName (n : Name) : Name := .str n "rec"

namespace VInductDecl
variable (decl : VInductDecl)

def nparams : Nat := decl.params.length
def ntypes : Nat := decl.types.length

/-- The number of declared type formers; the auxiliary ones of a nested block follow them. -/
def norig : Nat := (decl.types.takeWhile (·.container.isNone)).length

/-- The names of the declared type formers. -/
def typeNames : List Name := (decl.types.take decl.norig).map (·.name)

/-- The constructors in order, each with the position of its type former. -/
def ctors : List (Nat × VConstructor) :=
  decl.types.zipIdx.flatMap fun (t, d) => t.ctors.map (d, ·)

def nminors : Nat := decl.ctors.length

/-- The level of the sort the block lives in. -/
def resultLevel : VLevel :=
  match decl.types with
  | t :: _ => t.level
  | [] => .zero

def typeName (j : Nat) : Name := ((decl.types[j]?).map (·.name)).getD .anonymous

def containerOf (j : Nat) : Option VContainer := (decl.types[j]?).bind (·.container)

/-- The `j`-th type former applied to the parameters, bound `k` binders up, and to indices `is`;
an auxiliary type former is its container. -/
def typeApp (j k : Nat) (is : List VExpr) : VExpr :=
  match decl.containerOf j with
  | some C => appN (.const C.name C.levels) (C.args.map (·.liftN k) ++ is)
  | none => appN (.const (decl.typeName j) (VLevel.params decl.uvars)) (bvarsFrom k decl.nparams ++ is)

/-- A constructor of the `d`-th type former applied to the parameters, bound `k` binders up,
and to fields `fs`. -/
def ctorApp (d : Nat) (c : VConstructor) (k : Nat) (fs : List VExpr) : VExpr :=
  match decl.containerOf d with
  | some C => appN (.const c.name C.levels) (C.args.map (·.liftN k) ++ fs)
  | none => appN (.const c.name (VLevel.params decl.uvars)) (bvarsFrom k decl.nparams ++ fs)

/-- The name of the recursor of the `j`-th type former: `I.rec` for a declared type former `I`,
and `I.rec_n` for the `n`-th auxiliary one, where `I` is the first declared type former. -/
def recNameOf (j : Nat) : Name :=
  if j < decl.norig then recName (decl.typeName j)
  else .str (decl.typeName 0) s!"rec_{j - decl.norig + 1}"

def indicesOf (j : Nat) : List VExpr :=
  match decl.types[j]? with
  | some t => t.indices
  | none => []

/-- The type of a constructor of the `d`-th type former. -/
def ctorType (d : Nat) (c : VConstructor) : VExpr :=
  forallTel (c.params ++ c.fields.map (·.dom))
    (appN (.const (decl.typeName d) (VLevel.params decl.uvars))
      (bvarsFrom c.fields.length decl.nparams ++ c.ret))

/-- The recursive fields of a constructor: position, binders, type former and indices. -/
def recFields (fs : List VField) : List (Nat × List VExpr × Nat × List VExpr) :=
  fs.zipIdx.filterMap fun (f, p) =>
    match f.kind with
    | .nonrecursive => none
    | .recursive xs j is => some (p, xs, j, is)

/-- Whether every field of a constructor is a proof or occurs among the indices of its result. -/
def fieldsInRet (c : VConstructor) : Bool :=
  c.fields.zipIdx.all fun (f, i) =>
    decide (f.level ≈ .zero) || c.ret.contains (.bvar (c.fields.length - 1 - i))

/-- Whether the recursors eliminate into every universe. -/
def largeElim : Bool :=
  decide (VLevel.succ .zero ≤ decl.resultLevel) ||
  match decl.types with
  | [t] =>
    match t.ctors with
    | [] => true
    | [c] => fieldsInRet c
    | _ => false
  | _ => false

/-- The number of universe parameters of the recursors. -/
def recUvars : Nat := if decl.largeElim then decl.uvars + 1 else decl.uvars

/-- The universe arguments of the block's constants inside a recursor. -/
def blockLevels : List VLevel :=
  if decl.largeElim then (List.range decl.uvars).map fun i => .param (i + 1)
  else VLevel.params decl.uvars

/-- A term of the block, read in the universe context of the recursors. -/
def toRec (e : VExpr) : VExpr := e.instL decl.blockLevels

/-- The sort the motives land in. -/
def elimSort : VExpr := if decl.largeElim then .sort (.param 0) else .sort .zero

def recConst (j : Nat) : VExpr := .const (decl.recNameOf j) (VLevel.params decl.recUvars)

/-- The type of the motive of the `j`-th type former, in the context of the parameters. -/
def motiveType (j : Nat) : VExpr :=
  let is := (decl.indicesOf j).map decl.toRec
  let ni := is.length
  forallTel is
    (.forallE (decl.toRec (decl.typeApp j ni (bvarsFrom 0 ni))) decl.elimSort)

/-- The motive binders, after the parameters. -/
def motives : List VExpr := indepTel 0 ((List.range decl.ntypes).map decl.motiveType)

/-- The type of the inductive hypothesis of the recursive field at position `p`, binding `xs`,
for type former `j` at indices `is`; in the context of the `nf` fields, the motives and the
parameters. -/
def ihType (nf : Nat) : Nat × List VExpr × Nat × List VExpr → VExpr
  | (p, xs, j, is) =>
    let nt := decl.ntypes
    let xs := xs.map decl.toRec
    let is := is.map decl.toRec
    let nx := xs.length
    forallTel (liftTel (nf - p) 0 (liftTel nt p xs))
      (.app
        (appN (.bvar (nx + nf + (nt - 1 - j)))
          (is.map fun e => (e.liftN nt (nx + p)).liftN (nf - p) nx))
        (appN (.bvar (nx + (nf - 1 - p))) (bvarsFrom 0 nx)))

/-- The type of the minor premise of a constructor of the `d`-th type former, in the context of
the motives and the parameters. -/
def minorType (d : Nat) (c : VConstructor) : VExpr :=
  let nt := decl.ntypes
  let nf := c.fields.length
  let rs := recFields c.fields
  let r := rs.length
  let ds := c.fields.map fun f => decl.toRec f.type
  let ret := c.ret.map decl.toRec
  forallTel (liftTel nt 0 ds)
    (forallTel (indepTel 0 (rs.map (decl.ihType nf)))
      (.app (appN (.bvar (r + nf + (nt - 1 - d))) (ret.map fun e => (e.liftN nt nf).liftN r))
        (decl.toRec (decl.ctorApp d c (r + nf + nt) (bvarsFrom r nf)))))

/-- The minor premise binders, after the motives. -/
def minors : List VExpr := indepTel 0 (decl.ctors.map fun (d, c) => decl.minorType d c)

/-- The type of the recursor of the `d`-th type former. -/
def recType (d : Nat) : VExpr :=
  let nt := decl.ntypes
  let nm := decl.nminors
  let is := (decl.indicesOf d).map decl.toRec
  let ni := is.length
  forallTel (decl.params.map decl.toRec)
    (forallTel decl.motives
      (forallTel decl.minors
        (forallTel (liftTel (nt + nm) 0 is)
          (.forallE (decl.toRec (decl.typeApp d (ni + nm + nt) (bvarsFrom 0 ni)))
            (.app (appN (.bvar (1 + ni + nm + (nt - 1 - d))) (bvarsFrom 1 ni)) (.bvar 0))))))

/-- The binders of the computation rule of a constructor: parameters, motives, minor premises
and fields. -/
def ruleBinders (c : VConstructor) : List VExpr :=
  decl.params.map decl.toRec ++ decl.motives ++ decl.minors ++
    liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map fun f => decl.toRec f.type)

/-- The recursor of the `j`-th type former applied to the parameters, motives and minor
premises, under `n` binders above the `nf` fields of a computation rule. -/
def recHead (nf n j : Nat) : VExpr :=
  let nt := decl.ntypes
  let nm := decl.nminors
  appN (decl.recConst j)
    (bvarsFrom (n + nf + nm + nt) decl.nparams ++ bvarsFrom (n + nf + nm) nt ++ bvarsFrom (n + nf) nm)

/-- The recursive call on a recursive field, in the context of a computation rule. -/
def ihValue (nf : Nat) : Nat × List VExpr × Nat × List VExpr → VExpr
  | (p, xs, j, is) =>
    let nt := decl.ntypes
    let nm := decl.nminors
    let xs := xs.map decl.toRec
    let is := is.map decl.toRec
    let nx := xs.length
    lamTel (liftTel (nf - p) 0 (liftTel (nt + nm) p xs))
      (.app
        (appN (decl.recHead nf nx j) (is.map fun e => (e.liftN (nt + nm) (nx + p)).liftN (nf - p) nx))
        (appN (.bvar (nx + (nf - 1 - p))) (bvarsFrom 0 nx)))

/-- The constructor applied to the parameters and fields, in the context of a computation rule. -/
def ruleCtorApp (d : Nat) (c : VConstructor) : VExpr :=
  let nf := c.fields.length
  decl.toRec (decl.ctorApp d c (nf + decl.nminors + decl.ntypes) (bvarsFrom 0 nf))

/-- The indices of a constructor's result, in the context of a computation rule. -/
def ruleRet (c : VConstructor) : List VExpr :=
  c.ret.map fun e => (decl.toRec e).liftN (decl.ntypes + decl.nminors) c.fields.length

/-- The computation rule of the `m`-th constructor, of the `d`-th type former. -/
def iotaRule (m d : Nat) (c : VConstructor) : VDefEq :=
  let nt := decl.ntypes
  let nm := decl.nminors
  let nf := c.fields.length
  let bs := decl.ruleBinders c
  { uvars := decl.recUvars
    lhs := lamTel bs (.app (appN (decl.recHead nf 0 d) (decl.ruleRet c)) (decl.ruleCtorApp d c))
    rhs := lamTel bs (appN (.bvar (nf + (nm - 1 - m)))
      (bvarsFrom 0 nf ++ (recFields c.fields).map (decl.ihValue nf)))
    type := forallTel bs
      (.app (appN (.bvar (nf + nm + (nt - 1 - d))) (decl.ruleRet c)) (decl.ruleCtorApp d c)) }

def iotaRules : List VDefEq := decl.ctors.mapIdx fun m (d, c) => decl.iotaRule m d c

/-- Whether a declared domain of a constructor mentions a declared type former. -/
def isRec : Bool :=
  decl.ctors.any fun (_, c) =>
    c.params.any (·.mentions decl.typeNames) || c.fields.any (·.dom.mentions decl.typeNames)

/-- A type former with one constructor and no indices: the type of a projection. -/
def structLike (d : Nat) : Option VConstructor :=
  if d < decl.norig then
    match decl.types[d]? with
    | some t => if t.indices.isEmpty then match t.ctors with | [c] => some c | _ => none else none
    | none => none
  else none

/-- The constructor of a structure-like type former of a block in which no constructor mentions
a type former of the block and none has a recursive field: the type formers with an η rule. -/
def structCtor (d : Nat) : Option VConstructor :=
  if decl.isRec = false ∧ decl.ctors.all (fun p => (recFields p.2.fields).isEmpty) then decl.structLike d
  else none

/-- The binders of the minor premise of a constructor: its fields, then the inductive
hypotheses of its recursive fields; in the context of the motives and the parameters. -/
def minorBinders (c : VConstructor) : List VExpr :=
  liftTel decl.ntypes 0 (c.fields.map fun f => decl.toRec f.type) ++
    indepTel 0 ((recFields c.fields).map (decl.ihType c.fields.length))

/-- The universe arguments of the recursor in a projection onto a field of level `l`. -/
def projLevels (l : VLevel) : List VLevel :=
  if decl.largeElim then l :: VLevel.params decl.uvars else VLevel.params decl.uvars

/-- A motive of a projection onto a field of type `T`, in the context of the parameters and the
value: the projected type former's goes to `T` at its argument, every other's to `T → T`. -/
def projMotive (d : Nat) (T : VExpr) (j : Nat) : VExpr :=
  if j = d then .lam (decl.typeApp d 1 []) (T.liftN 1 1)
  else
    let ni := (decl.indicesOf j).length
    lamTel (liftTel 1 0 (decl.indicesOf j)) (.lam (decl.typeApp j (ni + 1) (bvarsFrom 0 ni))
      (.forallE (T.liftN (ni + 1)) (T.liftN (ni + 2))))

/-- The `i`-th projection of a value of the structure-like `d`-th type former, given the earlier
ones, in the context of the parameters and the value (`bvar 0`): the recursor at the motives
above; the minor premise of the constructor selects the `i`-th field, every other is the
identity on `T`. -/
def projection (d : Nat) (c : VConstructor) (prev : List VExpr) (i : Nat) : VExpr :=
  let f := c.fields.getD i default
  let ls := decl.projLevels f.level
  let T := substArgs (f.type.liftN 1 i) prev
  let ms := (List.range decl.ntypes).map (decl.projMotive d T)
  let ns := decl.ctors.map fun (j, c') =>
    let bs := substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map (·.instL ls))) ms
    lamTel bs (if j = d then .bvar (bs.length - 1 - i) else .lam (T.liftN bs.length) (.bvar 0))
  appN (.const (recName (decl.typeName d)) ls) (bvarsFrom 1 decl.nparams ++ ms ++ ns ++ [.bvar 0])

/-- The first `n` projections. -/
def projectionsUpTo (d : Nat) (c : VConstructor) : Nat → List VExpr
  | 0 => []
  | n+1 => let prev := projectionsUpTo d c n; prev ++ [decl.projection d c prev n]

/-- The projections of a value of a structure-like type former, in the context of the
parameters and the value (`bvar 0`). -/
def projections (d : Nat) (c : VConstructor) : List VExpr :=
  decl.projectionsUpTo d c c.fields.length

/-- The η rule of a structure-like type former whose recursor eliminates into every universe:
a value is its constructor applied to the parameters and its projections. -/
def etaRule (d : Nat) (c : VConstructor) : VDefEq where
  uvars := decl.uvars
  lhs := lamTel decl.params (.lam (decl.typeApp d 0 []) (.bvar 0))
  rhs := lamTel decl.params (.lam (decl.typeApp d 0 []) (decl.ctorApp d c 1 (decl.projections d c)))
  type := forallTel decl.params (.forallE (decl.typeApp d 0 []) (decl.typeApp d 1 []))

def etaRules : List VDefEq :=
  if decl.largeElim then
    (List.range decl.norig).filterMap fun d => (decl.structCtor d).map (decl.etaRule d)
  else []

/-- The declared type formers. -/
def typeConstants : List (Name × VConstant) :=
  (decl.types.take decl.norig).map fun t => (t.name, ⟨decl.uvars, t.type⟩)

/-- The constructors of the declared type formers. -/
def ctorConstants : List (Name × VConstant) :=
  (decl.ctors.filter (·.1 < decl.norig)).map fun (d, c) => (c.name, ⟨decl.uvars, decl.ctorType d c⟩)

/-- The recursors of all type formers, auxiliary ones included. -/
def recConstants : List (Name × VConstant) :=
  (List.range decl.ntypes).map fun d => (decl.recNameOf d, ⟨decl.recUvars, decl.recType d⟩)

/-- A block is present in an environment: its type formers, constructors and recursors are
constants there, with their generated types, and its computation rules are among the
environment's rules. -/
def InEnv (env : VEnv) : Prop :=
  (∀ c ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants,
    env.constants c.1 = some c.2) ∧
  ∀ df ∈ decl.iotaRules, env.defeqs df

end VInductDecl

/-- A field's type is its declared domain up to definitional equality, lies in a sort no larger
than the block's (unless the block is a proposition), and is read correctly, in the context `Γ`
of the parameters and the earlier fields. -/
def VField.WF (env : VEnv) (decl : VInductDecl) (Γ : List VExpr) (f : VField) : Prop :=
  let U := decl.uvars
  f.level.WF U ∧
  env.IsDefEq U Γ f.type f.dom (.sort f.level) ∧
  (decl.resultLevel ≈ .zero ∨ f.level ≤ decl.resultLevel) ∧
  match f.kind with
  | .nonrecursive =>
    ∃ A, env.IsDefEq U Γ f.type A (.sort f.level) ∧ A.mentions decl.typeNames = false
  | .recursive xs j is =>
    j < decl.ntypes ∧
    env.TelWF U Γ xs ∧
    env.ArgsWF U (xs.reverse ++ Γ) is
      (liftTel (Γ.length - decl.nparams + xs.length) 0 (decl.indicesOf j)) ∧
    (∀ x ∈ xs, x.mentions decl.typeNames = false) ∧
    (∀ e ∈ is, e.mentions decl.typeNames = false) ∧
    env.IsDefEq U Γ f.type
      (forallTel xs (decl.typeApp j (Γ.length - decl.nparams + xs.length) is)) (.sort f.level)

/-- The fields of a constructor, each in the context of the parameters and the fields before it. -/
def VEnv.FieldsWF (env : VEnv) (decl : VInductDecl) : List VExpr → List VField → Prop
  | _, [] => True
  | Γ, f :: fs => f.WF env decl Γ ∧ env.FieldsWF decl (f.type :: Γ) fs

/-- A type former's type is definitionally `∀ params indices, Sort level`, at the block's level.
An auxiliary type former's container has the type `∀ indices, Sort level` at the parameters, and
is a declared type former of a block present in the environment, at that block's numbers of
universe parameters and parameters; the auxiliary type former's constructors are exactly the
container's, in order. -/
def VInductiveType.WF (env : VEnv) (decl : VInductDecl) (t : VInductiveType) : Prop :=
  t.level.WF decl.uvars ∧ t.level ≈ decl.resultLevel ∧
  env.TelWF decl.uvars decl.params.reverse t.indices ∧
  match t.container with
  | none =>
    ∃ v, env.IsDefEq decl.uvars [] t.type (forallTel (decl.params ++ t.indices) (.sort t.level)) (.sort v)
  | some C =>
    (∀ l ∈ C.levels, l.WF decl.uvars) ∧
    env.HasType decl.uvars decl.params.reverse (appN (.const C.name C.levels) C.args)
      (forallTel t.indices (.sort t.level)) ∧
    ∃ (cdecl : VInductDecl) (k : Nat) (tk : VInductiveType),
      cdecl.InEnv env ∧ k < cdecl.norig ∧ cdecl.types[k]? = some tk ∧ tk.name = C.name ∧
      C.levels.length = cdecl.uvars ∧ C.args.length = cdecl.nparams ∧
      t.ctors.map (·.name) = tk.ctors.map (·.name)

/-- A constructor of the `d`-th type former, in an environment holding the declared type
formers: its fields are well formed, its result indices are typed against the type former's
indices and do not mention the block, and either
its parameter binders agree with the block's and its type is a type, or, for an auxiliary type
former, its container's constructor at the parameters takes these fields to this result. -/
def VConstructor.WF (env : VEnv) (decl : VInductDecl) (d : Nat) (c : VConstructor) : Prop :=
  env.FieldsWF decl decl.params.reverse c.fields ∧
  env.ArgsWF decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse) c.ret
    (liftTel c.fields.length 0 (decl.indicesOf d)) ∧
  (∀ e ∈ c.ret, e.mentions decl.typeNames = false) ∧
  match decl.containerOf d with
  | none => env.TelDefEq decl.uvars [] c.params decl.params ∧ env.IsType decl.uvars [] (decl.ctorType d c)
  | some _ =>
    env.HasType decl.uvars decl.params.reverse (decl.ctorApp d c 0 [])
      (forallTel (c.fields.map (·.type)) (decl.typeApp d c.fields.length c.ret))

/-- A well-formed inductive block: a parameter telescope, well-formed type formers, and, once
the type formers are declared, well-formed constructors. -/
def VInductDecl.WF (env : VEnv) (decl : VInductDecl) : Prop :=
  0 < decl.norig ∧ (∀ t ∈ decl.types.drop decl.norig, t.container.isSome) ∧
  env.TelWF decl.uvars [] decl.params ∧
  (∀ t ∈ decl.types, t.WF env decl) ∧
  ∀ envT, env.addConstList decl.typeConstants = some envT →
    ∀ dc ∈ decl.ctors, dc.2.WF envT decl dc.1

/-- Declare the type formers, then the constructors, then the recursors, then the computation
rules and the η rules of structure-like type formers. -/
def VEnv.addInduct (env : VEnv) (decl : VInductDecl) : Option VEnv := do
  let env ← env.addConstList decl.typeConstants
  let env ← env.addConstList decl.ctorConstants
  let env ← env.addConstList decl.recConstants
  return (decl.iotaRules ++ decl.etaRules).foldl VEnv.addDefEq env

end Lean4Lean
