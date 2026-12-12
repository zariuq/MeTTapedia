module

public import Mettapedia.Languages.Lean.Spec.Telescope
public import Mettapedia.Languages.Lean.Spec.Env
public import Lean4Lean.Theory.Typing.InductiveLemmas

/-!
# Inductive blocks over the kernel's expressions

A block of mutual inductive types (`InductDecl`) as lean4lean declares it (`VInductDecl`), over
`Spec.Expr`: a parameter telescope and type formers, each with an index telescope, a level and
constructors, each constructor with its parameter binders, its fields and the indices of its
result; an auxiliary type former of a nested block stands for its container, a declared type
former of an earlier block. Field domains, field types, indices and declared types are terms of
`Expr`, so they may contain `let`, literals and projections, as the kernel's constructor types may.

* **What a block generates**: lean4lean's constructions, over `Expr`: the constants of the
  declared type formers, of their constructors and of the recursors (`typeConstants`,
  `ctorConstants`, `recConstants`), the computation rules (`iotaRules`) and the η rules of the
  structure-like type formers (`etaRules`), with everything they are built from (motives, minor
  premises, inductive hypotheses, projections). Names are compared by `nameEqB`, so the
  constructions compute in the kernel.
* **lean4lean's blocks inside**: `InductDecl.ofV` embeds `VInductDecl`, `InductDecl.toV` erases a
  block back exactly on the image (`InductDecl.toV_eq_some`), and every construction commutes
  with the embedding (`InductDecl.typeConstants_ofV`, …, `InductDecl.etaRules_ofV`).
* **What a block generates is closed** (`InductDecl.Scoped`): a block whose telescopes, fields and
  indices are closed in their contexts generates closed constants and equations.
* **The parts no construction reads** (`InductDecl.strip`): the declared type of an auxiliary type
  former and the parameter binders of its constructors are read by no construction except
  through the occurrence of the block's names; `strip` erases them to lean4lean's terms, keeping
  every name, and leaves every construction unchanged.
* **lean4lean's block standing for a block** (`InductDecl.eraseV`): every term erased to
  lean4lean's (`Expr.eraseV`), which is the identity on lean4lean's blocks; the constants and
  the computation rules commute with it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## 1. Blocks -/

/-- How a constructor field's domain is read: `recursive xs j is` when the domain is
definitionally `∀ xs, I params is` for the `j`-th type former `I` of the block, `nonrecursive`
when it is definitionally a type in which no type former of the block occurs. -/
inductive FieldKind where
  | nonrecursive
  | recursive (xs : List Expr) (j : Nat) (is : List Expr)

/-- A constructor field: its domain as the constructor's type declares it, its type (what the
recursor binds), the level of the sort its type lies in, and how it is read. -/
structure Field where
  dom : Expr
  type : Expr
  level : VLevel
  kind : FieldKind

/-- lean4lean's default field. -/
instance : Inhabited Field := ⟨⟨.sort .zero, .sort .zero, .zero, .nonrecursive⟩⟩

/-- A constructor, whose type is `∀ params fields, I params ret` (`InductDecl.ctorType`). -/
structure Constructor where
  name : Name
  /-- its parameter binders, definitionally equal to the block's -/
  params : List Expr
  fields : List Field
  /-- the indices of its result type -/
  ret : List Expr

/-- An inductive type former of an earlier block at universe arguments and parameters, which an
auxiliary type former of a nested block stands for. -/
structure Container where
  name : Name
  levels : List VLevel
  args : List Expr

/-- A type former: its declared type, which is definitionally `∀ params indices, Sort level`, its
constructors, and, for an auxiliary type former of a nested block, its container. -/
structure InductiveType where
  name : Name
  type : Expr
  indices : List Expr
  level : VLevel
  ctors : List Constructor
  container : Option Container := none

/-- A block of mutual inductive types: its number of universe parameters, its parameter
telescope, and its type formers, the declared ones first. -/
structure InductDecl where
  uvars : Nat
  params : List Expr
  types : List InductiveType

/-! ## 2. What a block generates -/

namespace InductDecl

open Expr

variable (decl : InductDecl)

def nparams : Nat := decl.params.length
def ntypes : Nat := decl.types.length

/-- The number of declared type formers; the auxiliary ones of a nested block follow them. -/
def norig : Nat := (decl.types.takeWhile (·.container.isNone)).length

/-- The names of the declared type formers. -/
def typeNames : List Name := (decl.types.take decl.norig).map (·.name)

/-- The constructors in order, each with the position of its type former. -/
def ctors : List (Nat × Constructor) :=
  decl.types.zipIdx.flatMap fun (t, d) => t.ctors.map (d, ·)

def nminors : Nat := decl.ctors.length

/-- The level of the sort the block lives in. -/
def resultLevel : VLevel :=
  match decl.types with
  | t :: _ => t.level
  | [] => .zero

def typeName (j : Nat) : Name := ((decl.types[j]?).map (·.name)).getD .anonymous

def containerOf (j : Nat) : Option Container := (decl.types[j]?).bind (·.container)

/-- The `j`-th type former applied to the parameters, bound `k` binders up, and to indices `is`;
an auxiliary type former is its container. -/
def typeApp (j k : Nat) (is : List Expr) : Expr :=
  match decl.containerOf j with
  | some C => appN (.const C.name C.levels) (C.args.map (·.liftN k) ++ is)
  | none => appN (.const (decl.typeName j) (VLevel.params decl.uvars))
      (bvarsFrom k decl.nparams ++ is)

/-- A constructor of the `d`-th type former applied to the parameters, bound `k` binders up, and
to fields `fs`. -/
def ctorApp (d : Nat) (c : Constructor) (k : Nat) (fs : List Expr) : Expr :=
  match decl.containerOf d with
  | some C => appN (.const c.name C.levels) (C.args.map (·.liftN k) ++ fs)
  | none => appN (.const c.name (VLevel.params decl.uvars)) (bvarsFrom k decl.nparams ++ fs)

/-- The name of the recursor of the `j`-th type former: `I.rec` for a declared type former `I`,
and `I.rec_n` for the `n`-th auxiliary one, where `I` is the first declared type former. -/
def recNameOf (j : Nat) : Name :=
  if j < decl.norig then recName (decl.typeName j)
  else .str (decl.typeName 0) s!"rec_{j - decl.norig + 1}"

def indicesOf (j : Nat) : List Expr :=
  match decl.types[j]? with
  | some t => t.indices
  | none => []

/-- The type of a constructor of the `d`-th type former. -/
def ctorType (d : Nat) (c : Constructor) : Expr :=
  forallTel (c.params ++ c.fields.map (·.dom))
    (appN (.const (decl.typeName d) (VLevel.params decl.uvars))
      (bvarsFrom c.fields.length decl.nparams ++ c.ret))

/-- The recursive fields of a constructor: position, binders, type former and indices. -/
def recFields (fs : List Field) : List (Nat × List Expr × Nat × List Expr) :=
  fs.zipIdx.filterMap fun (f, p) =>
    match f.kind with
    | .nonrecursive => none
    | .recursive xs j is => some (p, xs, j, is)

/-- Whether every field of a constructor is a proof or occurs among the indices of its result. -/
def fieldsInRet (c : Constructor) : Bool :=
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
def toRec (e : Expr) : Expr := e.instL decl.blockLevels

/-- The sort the motives land in. -/
def elimSort : Expr := if decl.largeElim then .sort (.param 0) else .sort .zero

def recConst (j : Nat) : Expr := .const (decl.recNameOf j) (VLevel.params decl.recUvars)

/-- The type of the motive of the `j`-th type former, in the context of the parameters. -/
def motiveType (j : Nat) : Expr :=
  let is := (decl.indicesOf j).map decl.toRec
  let ni := is.length
  forallTel is
    (.forallE (decl.toRec (decl.typeApp j ni (bvarsFrom 0 ni))) decl.elimSort)

/-- The motive binders, after the parameters. -/
def motives : List Expr := indepTel 0 ((List.range decl.ntypes).map decl.motiveType)

/-- The type of the inductive hypothesis of the recursive field at position `p`, binding `xs`,
for type former `j` at indices `is`; in the context of the `nf` fields, the motives and the
parameters. -/
def ihType (nf : Nat) : Nat × List Expr × Nat × List Expr → Expr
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
def minorType (d : Nat) (c : Constructor) : Expr :=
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
def minors : List Expr := indepTel 0 (decl.ctors.map fun (d, c) => decl.minorType d c)

/-- The type of the recursor of the `d`-th type former. -/
def recType (d : Nat) : Expr :=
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

/-- The binders of the computation rule of a constructor: parameters, motives, minor premises and
fields. -/
def ruleBinders (c : Constructor) : List Expr :=
  decl.params.map decl.toRec ++ decl.motives ++ decl.minors ++
    liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map fun f => decl.toRec f.type)

/-- The recursor of the `j`-th type former applied to the parameters, motives and minor premises,
under `n` binders above the `nf` fields of a computation rule. -/
def recHead (nf n j : Nat) : Expr :=
  let nt := decl.ntypes
  let nm := decl.nminors
  appN (decl.recConst j)
    (bvarsFrom (n + nf + nm + nt) decl.nparams ++ bvarsFrom (n + nf + nm) nt ++
      bvarsFrom (n + nf) nm)

/-- The recursive call on a recursive field, in the context of a computation rule. -/
def ihValue (nf : Nat) : Nat × List Expr × Nat × List Expr → Expr
  | (p, xs, j, is) =>
    let nt := decl.ntypes
    let nm := decl.nminors
    let xs := xs.map decl.toRec
    let is := is.map decl.toRec
    let nx := xs.length
    lamTel (liftTel (nf - p) 0 (liftTel (nt + nm) p xs))
      (.app
        (appN (decl.recHead nf nx j)
          (is.map fun e => (e.liftN (nt + nm) (nx + p)).liftN (nf - p) nx))
        (appN (.bvar (nx + (nf - 1 - p))) (bvarsFrom 0 nx)))

/-- The constructor applied to the parameters and fields, in the context of a computation rule. -/
def ruleCtorApp (d : Nat) (c : Constructor) : Expr :=
  let nf := c.fields.length
  decl.toRec (decl.ctorApp d c (nf + decl.nminors + decl.ntypes) (bvarsFrom 0 nf))

/-- The indices of a constructor's result, in the context of a computation rule. -/
def ruleRet (c : Constructor) : List Expr :=
  c.ret.map fun e => (decl.toRec e).liftN (decl.ntypes + decl.nminors) c.fields.length

/-- The computation rule of the `m`-th constructor, of the `d`-th type former. -/
def iotaRule (m d : Nat) (c : Constructor) : Equation :=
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

def iotaRules : List Equation := decl.ctors.mapIdx fun m (d, c) => decl.iotaRule m d c

/-- Whether a declared domain of a constructor mentions a declared type former. -/
def isRec : Bool :=
  decl.ctors.any fun (_, c) =>
    c.params.any (·.mentions decl.typeNames) || c.fields.any (·.dom.mentions decl.typeNames)

/-- A type former with one constructor and no indices: the type of a projection. -/
def structLike (d : Nat) : Option Constructor :=
  if d < decl.norig then
    match decl.types[d]? with
    | some t => if t.indices.isEmpty then match t.ctors with | [c] => some c | _ => none else none
    | none => none
  else none

/-- The constructor of a structure-like type former of a block in which no constructor mentions a
type former of the block and none has a recursive field: the type formers with an η rule. -/
def structCtor (d : Nat) : Option Constructor :=
  if decl.isRec = false ∧ decl.ctors.all (fun p => (recFields p.2.fields).isEmpty) then
    decl.structLike d
  else none

/-- The binders of the minor premise of a constructor: its fields, then the inductive hypotheses
of its recursive fields; in the context of the motives and the parameters. -/
def minorBinders (c : Constructor) : List Expr :=
  liftTel decl.ntypes 0 (c.fields.map fun f => decl.toRec f.type) ++
    indepTel 0 ((recFields c.fields).map (decl.ihType c.fields.length))

/-- The universe arguments of the recursor in a projection onto a field of level `l`. -/
def projLevels (l : VLevel) : List VLevel :=
  if decl.largeElim then l :: VLevel.params decl.uvars else VLevel.params decl.uvars

/-- A motive of a projection onto a field of type `T`, in the context of the parameters and the
value: the projected type former's goes to `T` at its argument, every other's to `T → T`. -/
def projMotive (d : Nat) (T : Expr) (j : Nat) : Expr :=
  if j = d then .lam (decl.typeApp d 1 []) (T.liftN 1 1)
  else
    let ni := (decl.indicesOf j).length
    lamTel (liftTel 1 0 (decl.indicesOf j)) (.lam (decl.typeApp j (ni + 1) (bvarsFrom 0 ni))
      (.forallE (T.liftN (ni + 1)) (T.liftN (ni + 2))))

/-- The `i`-th projection of a value of the structure-like `d`-th type former, given the earlier
ones, in the context of the parameters and the value (`bvar 0`): the recursor at the motives
above; the minor premise of the constructor selects the `i`-th field, every other is the identity
on `T`. -/
def projection (d : Nat) (c : Constructor) (prev : List Expr) (i : Nat) : Expr :=
  let f := c.fields.getD i default
  let ls := decl.projLevels f.level
  let T := substArgs (f.type.liftN 1 i) prev
  let ms := (List.range decl.ntypes).map (decl.projMotive d T)
  let ns := decl.ctors.map fun (j, c') =>
    let bs := substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map (·.instL ls))) ms
    lamTel bs (if j = d then .bvar (bs.length - 1 - i) else .lam (T.liftN bs.length) (.bvar 0))
  appN (.const (recName (decl.typeName d)) ls) (bvarsFrom 1 decl.nparams ++ ms ++ ns ++ [.bvar 0])

/-- The first `n` projections. -/
def projectionsUpTo (d : Nat) (c : Constructor) : Nat → List Expr
  | 0 => []
  | n + 1 => let prev := projectionsUpTo d c n; prev ++ [decl.projection d c prev n]

/-- The projections of a value of a structure-like type former, in the context of the parameters
and the value (`bvar 0`). -/
def projections (d : Nat) (c : Constructor) : List Expr :=
  decl.projectionsUpTo d c c.fields.length

/-- The η rule of a structure-like type former whose recursor eliminates into every universe: a
value is its constructor applied to the parameters and its projections. -/
def etaRule (d : Nat) (c : Constructor) : Equation where
  uvars := decl.uvars
  lhs := lamTel decl.params (.lam (decl.typeApp d 0 []) (.bvar 0))
  rhs := lamTel decl.params
    (.lam (decl.typeApp d 0 []) (decl.ctorApp d c 1 (decl.projections d c)))
  type := forallTel decl.params (.forallE (decl.typeApp d 0 []) (decl.typeApp d 1 []))

def etaRules : List Equation :=
  if decl.largeElim then
    (List.range decl.norig).filterMap fun d => (decl.structCtor d).map (decl.etaRule d)
  else []

/-- The computation and η rules are unmarked; a block marks them as its own
(`Block.blockEqns`). -/
theorem rules_isUnsafe : ∀ df ∈ decl.iotaRules ++ decl.etaRules, df.isUnsafe = false := by
  intro df hdf
  rcases List.mem_append.mp hdf with h | h
  · obtain ⟨m, -, rfl⟩ := List.mem_mapIdx.mp h
    rfl
  · unfold etaRules at h
    split at h
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp h
      obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hd
      rfl
    · cases h

/-- The declared type formers: name, number of universe parameters, type. -/
def typeConstants : List (Name × Nat × Expr) :=
  (decl.types.take decl.norig).map fun t => (t.name, decl.uvars, t.type)

/-- The constructors of the declared type formers. -/
def ctorConstants : List (Name × Nat × Expr) :=
  (decl.ctors.filter (·.1 < decl.norig)).map fun (d, c) => (c.name, decl.uvars, decl.ctorType d c)

/-- The recursors of all type formers, auxiliary ones included. -/
def recConstants : List (Name × Nat × Expr) :=
  (List.range decl.ntypes).map fun d => (decl.recNameOf d, decl.recUvars, decl.recType d)

end InductDecl

/-! ## 3. lean4lean's blocks inside -/

def FieldKind.ofV : VFieldKind → FieldKind
  | .nonrecursive => .nonrecursive
  | .recursive xs j is => .recursive (xs.map Spec.ofV) j (is.map Spec.ofV)

def Field.ofV (f : VField) : Field := ⟨Spec.ofV f.dom, Spec.ofV f.type, f.level, .ofV f.kind⟩

def Constructor.ofV (c : VConstructor) : Constructor :=
  ⟨c.name, c.params.map Spec.ofV, c.fields.map Field.ofV, c.ret.map Spec.ofV⟩

def Container.ofV (C : VContainer) : Container := ⟨C.name, C.levels, C.args.map Spec.ofV⟩

def InductiveType.ofV (t : VInductiveType) : InductiveType :=
  ⟨t.name, Spec.ofV t.type, t.indices.map Spec.ofV, t.level, t.ctors.map Constructor.ofV,
    t.container.map Container.ofV⟩

/-- lean4lean's blocks are the blocks all of whose terms are lean4lean's. -/
def InductDecl.ofV (d : VInductDecl) : InductDecl :=
  ⟨d.uvars, d.params.map Spec.ofV, d.types.map InductiveType.ofV⟩

/-- lean4lean's equations as equations of the specification. -/
def Equation.ofV (df : VDefEq) : Equation :=
  ⟨df.uvars, Spec.ofV df.lhs, Spec.ofV df.rhs, Spec.ofV df.type, false⟩

def FieldKind.toV : FieldKind → Option VFieldKind
  | .nonrecursive => some .nonrecursive
  | .recursive xs j is => do pure (.recursive (← xs.mapM Spec.toV) j (← is.mapM Spec.toV))

def Field.toV (f : Field) : Option VField := do
  pure ⟨← Spec.toV f.dom, ← Spec.toV f.type, f.level, ← f.kind.toV⟩

def Constructor.toV (c : Constructor) : Option VConstructor := do
  pure ⟨c.name, ← c.params.mapM Spec.toV, ← c.fields.mapM Field.toV, ← c.ret.mapM Spec.toV⟩

def Container.toV (C : Container) : Option VContainer := do
  pure ⟨C.name, C.levels, ← C.args.mapM Spec.toV⟩

def InductiveType.toV (t : InductiveType) : Option VInductiveType := do
  pure ⟨t.name, ← Spec.toV t.type, ← t.indices.mapM Spec.toV, t.level,
    ← t.ctors.mapM Constructor.toV, ← t.container.mapM Container.toV⟩

/-- The erasure of a block to lean4lean, defined exactly on lean4lean's blocks. -/
def InductDecl.toV (d : InductDecl) : Option VInductDecl := do
  pure ⟨d.uvars, ← d.params.mapM Spec.toV, ← d.types.mapM InductiveType.toV⟩

section Image

/-- A map erasing exactly on the image of `f` erases a list exactly on the lists of images. -/
theorem mapM_eq_some_iff {α β : Type} {g : α → Option β} {f : β → α}
    (hg : ∀ {a b}, g a = some b ↔ a = f b) :
    ∀ {l : List α} {vl : List β}, l.mapM g = some vl ↔ l = vl.map f
  | [], vl => by cases vl <;> simp
  | a :: l, vl => by
    cases vl with
    | nil => simp [List.mapM_cons]
    | cons b vl =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨b', hb', vl', hl', rfl, rfl⟩
        exact ⟨hg.mp hb', (mapM_eq_some_iff hg).mp hl'⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨b, hg.mpr rfl, vl, (mapM_eq_some_iff hg).mpr rfl, rfl, rfl⟩

theorem mapM_toV_eq_some {l : List Expr} {vl : List VExpr} :
    l.mapM Spec.toV = some vl ↔ l = vl.map Spec.ofV :=
  mapM_eq_some_iff toV_eq_some

theorem FieldKind.toV_eq_some {k : FieldKind} {v : VFieldKind} : k.toV = some v ↔ k = .ofV v := by
  cases k <;> cases v <;>
    simp [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, mapM_toV_eq_some]
  constructor
  · rintro ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩

theorem Field.toV_eq_some {f : Field} {v : VField} : f.toV = some v ↔ f = .ofV v := by
  obtain ⟨dom, type, level, kind⟩ := f
  obtain ⟨vdom, vtype, vlevel, vkind⟩ := v
  simp only [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Field.mk.injEq, VField.mk.injEq, Spec.toV_eq_some, FieldKind.toV_eq_some]
  constructor
  · rintro ⟨_, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨_, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem Constructor.toV_eq_some {c : Constructor} {v : VConstructor} :
    c.toV = some v ↔ c = .ofV v := by
  obtain ⟨name, params, fields, ret⟩ := c
  obtain ⟨vname, vparams, vfields, vret⟩ := v
  simp only [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Constructor.mk.injEq, VConstructor.mk.injEq, mapM_toV_eq_some,
    mapM_eq_some_iff Field.toV_eq_some]
  constructor
  · rintro ⟨_, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨_, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem Container.toV_eq_some {C : Container} {v : VContainer} : C.toV = some v ↔ C = .ofV v := by
  obtain ⟨name, levels, args⟩ := C
  obtain ⟨vname, vlevels, vargs⟩ := v
  simp only [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Container.mk.injEq, VContainer.mk.injEq, mapM_toV_eq_some]
  constructor
  · rintro ⟨_, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem optionContainer_toV_eq_some {o : Option Container} {v : Option VContainer} :
    o.mapM Container.toV = some v ↔ o = v.map Container.ofV := by
  cases o <;> cases v <;> simp [Option.mapM, Container.toV_eq_some]

theorem InductiveType.toV_eq_some {t : InductiveType} {v : VInductiveType} :
    t.toV = some v ↔ t = .ofV v := by
  obtain ⟨name, type, indices, level, ctors, container⟩ := t
  obtain ⟨vname, vtype, vindices, vlevel, vctors, vcontainer⟩ := v
  simp only [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, InductiveType.mk.injEq, VInductiveType.mk.injEq, Spec.toV_eq_some,
    mapM_toV_eq_some, mapM_eq_some_iff Constructor.toV_eq_some, optionContainer_toV_eq_some]
  constructor
  · rintro ⟨_, rfl, _, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A block erases exactly when it is lean4lean's block. -/
theorem InductDecl.toV_eq_some {d : InductDecl} {v : VInductDecl} :
    d.toV = some v ↔ d = .ofV v := by
  obtain ⟨uvars, params, types⟩ := d
  obtain ⟨vuvars, vparams, vtypes⟩ := v
  simp only [toV, ofV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, InductDecl.mk.injEq, VInductDecl.mk.injEq, mapM_toV_eq_some,
    mapM_eq_some_iff InductiveType.toV_eq_some]
  constructor
  · rintro ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl, rfl⟩

theorem InductDecl.toV_ofV (v : VInductDecl) : (InductDecl.ofV v).toV = some v :=
  InductDecl.toV_eq_some.mpr rfl

theorem InductDecl.ofV_injective {v v' : VInductDecl} (h : InductDecl.ofV v = InductDecl.ofV v') :
    v = v' := by
  have := InductDecl.toV_ofV v
  rw [h, InductDecl.toV_ofV] at this
  exact (Option.some.inj this).symm

theorem Constructor.ofV_injective {v v' : VConstructor} (h : Constructor.ofV v = Constructor.ofV v') :
    v = v' := by
  have h1 := Constructor.toV_eq_some.mpr (rfl : Constructor.ofV v = Constructor.ofV v)
  rw [h, Constructor.toV_eq_some.mpr rfl] at h1
  exact (Option.some.inj h1).symm

end Image

/-! ### Every construction commutes with the embedding -/

/-- A recursive field of lean4lean's as one of the specification's. -/
def recFieldOfV : Nat × List VExpr × Nat × List VExpr → Nat × List Expr × Nat × List Expr
  | (p, xs, j, is) => (p, xs.map Spec.ofV, j, is.map Spec.ofV)

theorem contains_bvar_map_ofV (l : List VExpr) (i : Nat) :
    (l.map Spec.ofV).contains (.bvar i) = l.contains (.bvar i) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩
    rwa [show v = .bvar i from ofV_injective (v' := .bvar i) he] at hv
  · intro h; exact ⟨_, h, rfl⟩

theorem default_field_ofV : (default : Field) = Field.ofV default := rfl

@[simp] theorem Field.dom_ofV (f : VField) : (Field.ofV f).dom = Spec.ofV f.dom := rfl
@[simp] theorem Field.type_ofV (f : VField) : (Field.ofV f).type = Spec.ofV f.type := rfl
@[simp] theorem Field.level_ofV (f : VField) : (Field.ofV f).level = f.level := rfl
@[simp] theorem Field.kind_ofV (f : VField) : (Field.ofV f).kind = .ofV f.kind := rfl
@[simp] theorem Constructor.name_ofV (c : VConstructor) : (Constructor.ofV c).name = c.name := rfl
@[simp] theorem Constructor.params_ofV (c : VConstructor) :
    (Constructor.ofV c).params = c.params.map Spec.ofV := rfl
@[simp] theorem Constructor.fields_ofV (c : VConstructor) :
    (Constructor.ofV c).fields = c.fields.map Field.ofV := rfl
@[simp] theorem Constructor.ret_ofV (c : VConstructor) :
    (Constructor.ofV c).ret = c.ret.map Spec.ofV := rfl
@[simp] theorem Equation.ofV_mk (u : Nat) (l r t : VExpr) :
    Equation.ofV ⟨u, l, r, t⟩ = ⟨u, Spec.ofV l, Spec.ofV r, Spec.ofV t, false⟩ := rfl

namespace InductDecl

variable (v : VInductDecl)

@[simp] theorem uvars_ofV : (ofV v).uvars = v.uvars := rfl
@[simp] theorem params_ofV : (ofV v).params = v.params.map Spec.ofV := rfl
@[simp] theorem types_ofV : (ofV v).types = v.types.map InductiveType.ofV := rfl

theorem nparams_ofV : (ofV v).nparams = v.nparams := by
  simp [nparams, VInductDecl.nparams]

theorem ntypes_ofV : (ofV v).ntypes = v.ntypes := by
  simp [ntypes, VInductDecl.ntypes]

theorem norig_ofV : (ofV v).norig = v.norig := by
  simp only [norig, VInductDecl.norig, types_ofV, List.takeWhile_map, List.length_map]
  congr 2
  funext t
  simp [InductiveType.ofV]

theorem typeNames_ofV : (ofV v).typeNames = v.typeNames := by
  simp only [typeNames, VInductDecl.typeNames, norig_ofV, types_ofV, ← List.map_take,
    List.map_map]
  rfl

theorem ctors_ofV : (ofV v).ctors = v.ctors.map fun p => (p.1, Constructor.ofV p.2) := by
  simp only [ctors, VInductDecl.ctors, types_ofV, List.zipIdx_map, List.flatMap_map,
    List.map_flatMap, List.map_map]
  congr 1
  funext ⟨t, d⟩
  simp [InductiveType.ofV, Function.comp_def]

theorem nminors_ofV : (ofV v).nminors = v.nminors := by
  simp [nminors, VInductDecl.nminors, ctors_ofV]

theorem resultLevel_ofV : (ofV v).resultLevel = v.resultLevel := by
  obtain ⟨_, _, _ | ⟨_, _⟩⟩ := v <;> rfl

theorem typeName_ofV (j : Nat) : (ofV v).typeName j = v.typeName j := by
  simp only [typeName, VInductDecl.typeName, types_ofV, List.getElem?_map, Option.map_map]
  rfl

theorem containerOf_ofV (j : Nat) :
    (ofV v).containerOf j = (v.containerOf j).map Container.ofV := by
  simp only [containerOf, VInductDecl.containerOf, types_ofV, List.getElem?_map]
  cases v.types[j]? <;> simp [InductiveType.ofV]

theorem typeApp_ofV (j k : Nat) (is : List VExpr) :
    (ofV v).typeApp j k (is.map Spec.ofV) = Spec.ofV (v.typeApp j k is) := by
  unfold typeApp VInductDecl.typeApp
  rw [containerOf_ofV]
  cases v.containerOf j <;>
    simp [Container.ofV, ofV_appN, Spec.ofV, map_ofV_bvarsFrom, ofV_liftN, typeName_ofV,
      nparams_ofV, Function.comp_def]

theorem ctorApp_ofV (d : Nat) (c : VConstructor) (k : Nat) (fs : List VExpr) :
    (ofV v).ctorApp d (.ofV c) k (fs.map Spec.ofV) = Spec.ofV (v.ctorApp d c k fs) := by
  unfold ctorApp VInductDecl.ctorApp
  rw [containerOf_ofV]
  cases v.containerOf d <;>
    simp [Container.ofV, Constructor.ofV, ofV_appN, Spec.ofV, map_ofV_bvarsFrom, ofV_liftN,
      nparams_ofV, Function.comp_def]

theorem recNameOf_ofV (j : Nat) : (ofV v).recNameOf j = v.recNameOf j := by
  simp [recNameOf, VInductDecl.recNameOf, norig_ofV, typeName_ofV]

theorem indicesOf_ofV (j : Nat) : (ofV v).indicesOf j = (v.indicesOf j).map Spec.ofV := by
  simp only [indicesOf, VInductDecl.indicesOf, types_ofV, List.getElem?_map]
  cases v.types[j]? <;> rfl

theorem ctorType_ofV (d : Nat) (c : VConstructor) :
    (ofV v).ctorType d (.ofV c) = Spec.ofV (v.ctorType d c) := by
  simp [ctorType, VInductDecl.ctorType, ofV_forallTel, ofV_appN, Constructor.ofV, Field.ofV,
    Spec.ofV, map_ofV_bvarsFrom, typeName_ofV, nparams_ofV, Function.comp_def]

theorem recFields_ofV (fs : List VField) :
    recFields (fs.map Field.ofV) = (VInductDecl.recFields fs).map recFieldOfV := by
  simp only [recFields, VInductDecl.recFields, List.zipIdx_map, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext ⟨⟨_, _, _, k⟩, _⟩
  cases k <;> rfl

theorem fieldsInRet_ofV (c : VConstructor) : fieldsInRet (.ofV c) = VInductDecl.fieldsInRet c := by
  simp only [fieldsInRet, VInductDecl.fieldsInRet, Constructor.ofV, List.zipIdx_map, List.all_map,
    List.length_map, contains_bvar_map_ofV]
  rfl

theorem largeElim_ofV : (ofV v).largeElim = v.largeElim := by
  unfold largeElim VInductDecl.largeElim
  rw [resultLevel_ofV]
  obtain ⟨_, _, _ | ⟨⟨_, _, _, _, _ | ⟨c, _ | ⟨_, _⟩⟩, _⟩, _ | ⟨_, _⟩⟩⟩ := v <;>
    simp [InductiveType.ofV, fieldsInRet_ofV]

theorem recUvars_ofV : (ofV v).recUvars = v.recUvars := by
  simp [recUvars, VInductDecl.recUvars, largeElim_ofV]

theorem blockLevels_ofV : (ofV v).blockLevels = v.blockLevels := by
  simp [blockLevels, VInductDecl.blockLevels, largeElim_ofV]

theorem toRec_ofV (e : VExpr) : (ofV v).toRec (Spec.ofV e) = Spec.ofV (v.toRec e) := by
  simp [toRec, VInductDecl.toRec, blockLevels_ofV, ofV_instL]

theorem elimSort_ofV : (ofV v).elimSort = Spec.ofV v.elimSort := by
  unfold elimSort VInductDecl.elimSort
  rw [largeElim_ofV]
  split <;> rfl

theorem recConst_ofV (j : Nat) : (ofV v).recConst j = Spec.ofV (v.recConst j) := by
  simp [recConst, VInductDecl.recConst, recNameOf_ofV, recUvars_ofV, Spec.ofV]

section Constructions

/-- Push the embedding through lean4lean's constructions. -/
local macro "push_ofV" : tactic => `(tactic| simp only [ofV_forallTel, ofV_lamTel, ofV_appN,
  ofV_liftN, ofV_instL, ofV_substArgs, map_ofV_bvarsFrom, map_ofV_liftTel, map_ofV_indepTel,
  map_ofV_substTel, List.map_map, List.map_append, List.map_cons, List.map_nil, List.length_map,
  List.length_append, Function.comp_def, Spec.ofV, ← typeApp_ofV, ← ctorApp_ofV, ← toRec_ofV,
  ntypes_ofV, nminors_ofV, nparams_ofV, params_ofV, elimSort_ofV, recConst_ofV, typeName_ofV,
  indicesOf_ofV, recFields_ofV, uvars_ofV, recUvars_ofV, Field.type_ofV, Field.dom_ofV,
  Field.level_ofV, Constructor.fields_ofV, Constructor.ret_ofV, Constructor.params_ofV,
  Constructor.name_ofV])

theorem motiveType_ofV (j : Nat) : (ofV v).motiveType j = Spec.ofV (v.motiveType j) := by
  simp only [motiveType, VInductDecl.motiveType]
  push_ofV

theorem motives_ofV : (ofV v).motives = v.motives.map Spec.ofV := by
  have h : (ofV v).motiveType = fun j => Spec.ofV (v.motiveType j) := funext (motiveType_ofV v)
  simp only [motives, VInductDecl.motives, h]
  push_ofV

theorem ihType_ofV (nf : Nat) (r : Nat × List VExpr × Nat × List VExpr) :
    (ofV v).ihType nf (recFieldOfV r) = Spec.ofV (v.ihType nf r) := by
  obtain ⟨p, xs, j, is⟩ := r
  simp only [recFieldOfV, ihType, VInductDecl.ihType]
  push_ofV

theorem minorType_ofV (d : Nat) (c : VConstructor) :
    (ofV v).minorType d (.ofV c) = Spec.ofV (v.minorType d c) := by
  simp only [minorType, VInductDecl.minorType]
  push_ofV
  simp only [ihType_ofV]

theorem minors_ofV : (ofV v).minors = v.minors.map Spec.ofV := by
  simp only [minors, VInductDecl.minors, ctors_ofV, List.map_map, Function.comp_def,
    minorType_ofV]
  push_ofV

theorem recType_ofV (d : Nat) : (ofV v).recType d = Spec.ofV (v.recType d) := by
  simp only [recType, VInductDecl.recType, motives_ofV, minors_ofV]
  push_ofV

theorem ruleBinders_ofV (c : VConstructor) :
    (ofV v).ruleBinders (.ofV c) = (v.ruleBinders c).map Spec.ofV := by
  simp only [ruleBinders, VInductDecl.ruleBinders, motives_ofV, minors_ofV]
  push_ofV

theorem recHead_ofV (nf n j : Nat) : (ofV v).recHead nf n j = Spec.ofV (v.recHead nf n j) := by
  simp only [recHead, VInductDecl.recHead]
  push_ofV

theorem ihValue_ofV (nf : Nat) (r : Nat × List VExpr × Nat × List VExpr) :
    (ofV v).ihValue nf (recFieldOfV r) = Spec.ofV (v.ihValue nf r) := by
  obtain ⟨p, xs, j, is⟩ := r
  simp only [recFieldOfV, ihValue, VInductDecl.ihValue, recHead_ofV]
  push_ofV

theorem ruleCtorApp_ofV (d : Nat) (c : VConstructor) :
    (ofV v).ruleCtorApp d (.ofV c) = Spec.ofV (v.ruleCtorApp d c) := by
  simp only [ruleCtorApp, VInductDecl.ruleCtorApp]
  push_ofV

theorem ruleRet_ofV (c : VConstructor) :
    (ofV v).ruleRet (.ofV c) = (v.ruleRet c).map Spec.ofV := by
  simp only [ruleRet, VInductDecl.ruleRet]
  push_ofV

theorem iotaRule_ofV (m d : Nat) (c : VConstructor) :
    (ofV v).iotaRule m d (.ofV c) = Equation.ofV (v.iotaRule m d c) := by
  simp only [iotaRule, VInductDecl.iotaRule, Equation.ofV_mk, ruleBinders_ofV, recHead_ofV,
    ruleRet_ofV, ruleCtorApp_ofV]
  push_ofV
  simp only [ihValue_ofV]

theorem iotaRules_ofV : (ofV v).iotaRules = v.iotaRules.map Equation.ofV := by
  simp only [iotaRules, VInductDecl.iotaRules, ctors_ofV, List.mapIdx_eq_zipIdx_map,
    List.zipIdx_map, List.map_map]
  congr 1
  funext ⟨⟨d, c⟩, m⟩
  exact iotaRule_ofV v m d c

theorem isRec_ofV : (ofV v).isRec = v.isRec := by
  simp only [isRec, VInductDecl.isRec, ctors_ofV, List.any_map, Function.comp_def,
    Constructor.params_ofV, Constructor.fields_ofV, Field.dom_ofV, mentions_ofV, typeNames_ofV]

theorem structLike_ofV (d : Nat) :
    (ofV v).structLike d = (v.structLike d).map Constructor.ofV := by
  unfold structLike VInductDecl.structLike
  rw [norig_ofV, types_ofV, List.getElem?_map]
  split
  · cases v.types[d]? with
    | none => rfl
    | some t =>
      obtain ⟨_, _, is, _, cs, _⟩ := t
      cases is <;> rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> rfl
  · rfl

theorem structCtor_ofV (d : Nat) :
    (ofV v).structCtor d = (v.structCtor d).map Constructor.ofV := by
  simp only [structCtor, VInductDecl.structCtor, isRec_ofV, ctors_ofV, List.all_map,
    Function.comp_def, Constructor.fields_ofV, recFields_ofV, List.isEmpty_map, structLike_ofV]
  split <;> rfl

theorem minorBinders_ofV (c : VConstructor) :
    (ofV v).minorBinders (.ofV c) = (v.minorBinders c).map Spec.ofV := by
  simp only [minorBinders, VInductDecl.minorBinders]
  push_ofV
  simp only [ihType_ofV]

theorem projLevels_ofV (l : VLevel) : (ofV v).projLevels l = v.projLevels l := by
  simp [projLevels, VInductDecl.projLevels, largeElim_ofV]

theorem projMotive_ofV (d : Nat) (T : VExpr) (j : Nat) :
    (ofV v).projMotive d (Spec.ofV T) j = Spec.ofV (v.projMotive d T j) := by
  unfold projMotive VInductDecl.projMotive
  split
  · push_ofV
  · push_ofV

theorem projection_ofV (d : Nat) (c : VConstructor) (prev : List VExpr) (i : Nat) :
    (ofV v).projection d (.ofV c) (prev.map Spec.ofV) i = Spec.ofV (v.projection d c prev i) := by
  have hm : ∀ T, (ofV v).projMotive d (Spec.ofV T) = fun j => Spec.ofV (v.projMotive d T j) :=
    fun T => funext (projMotive_ofV v d T)
  simp only [projection, VInductDecl.projection, Constructor.fields_ofV, default_field_ofV,
    List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map, projLevels_ofV,
    Field.level_ofV, Field.type_ofV, ← ofV_liftN, ← ofV_substArgs, hm, ctors_ofV, List.map_map,
    Function.comp_def, minorBinders_ofV]
  push_ofV
  simp only [Expr.length_substTel, Expr.length_liftTel, VExpr.length_substTel,
    VExpr.length_liftTel, List.length_map, apply_ite Spec.ofV, Spec.ofV, ofV_liftN, ofV_substArgs]

theorem projectionsUpTo_ofV (d : Nat) (c : VConstructor) :
    ∀ n, (ofV v).projectionsUpTo d (.ofV c) n = (v.projectionsUpTo d c n).map Spec.ofV
  | 0 => rfl
  | n + 1 => by
    simp only [projectionsUpTo, VInductDecl.projectionsUpTo, projectionsUpTo_ofV d c n,
      projection_ofV, List.map_append, List.map_cons, List.map_nil]

theorem projections_ofV (d : Nat) (c : VConstructor) :
    (ofV v).projections d (.ofV c) = (v.projections d c).map Spec.ofV := by
  simp only [projections, VInductDecl.projections, Constructor.fields_ofV, List.length_map,
    projectionsUpTo_ofV]

theorem etaRule_ofV (d : Nat) (c : VConstructor) :
    (ofV v).etaRule d (.ofV c) = Equation.ofV (v.etaRule d c) := by
  simp only [etaRule, VInductDecl.etaRule, Equation.ofV_mk, projections_ofV]
  push_ofV

theorem etaRules_ofV : (ofV v).etaRules = v.etaRules.map Equation.ofV := by
  simp only [etaRules, VInductDecl.etaRules, largeElim_ofV, norig_ofV]
  split
  · simp only [List.map_filterMap, structCtor_ofV, Option.map_map]
    congr 1
    funext d
    cases v.structCtor d <;> simp [etaRule_ofV]
  · rfl

theorem typeConstants_ofV :
    (ofV v).typeConstants = v.typeConstants.map fun c => (c.1, c.2.uvars, Spec.ofV c.2.type) := by
  simp only [typeConstants, VInductDecl.typeConstants, norig_ofV, types_ofV, ← List.map_take,
    List.map_map]
  rfl

theorem ctorConstants_ofV :
    (ofV v).ctorConstants = v.ctorConstants.map fun c => (c.1, c.2.uvars, Spec.ofV c.2.type) := by
  simp only [ctorConstants, VInductDecl.ctorConstants, norig_ofV, ctors_ofV, List.filter_map,
    List.map_map]
  congr 1
  · funext ⟨d, c⟩
    simp [ctorType_ofV]

theorem recConstants_ofV :
    (ofV v).recConstants = v.recConstants.map fun c => (c.1, c.2.uvars, Spec.ofV c.2.type) := by
  simp only [recConstants, VInductDecl.recConstants, ntypes_ofV, List.map_map]
  congr 1
  funext d
  simp [recNameOf_ofV, recUvars_ofV, recType_ofV]

end Constructions

end InductDecl

/-! ## 4. What a block generates is closed -/

namespace InductDecl

section Structure

variable {decl : InductDecl}

theorem norig_le_ntypes : decl.norig ≤ decl.ntypes := (List.takeWhile_sublist _).length_le

/-- A declared type former has no container. -/
theorem container_of_take {t : InductiveType} (ht : t ∈ decl.types.take decl.norig) :
    t.container = none := by
  unfold norig at ht
  rw [VInductDecl.take_length_takeWhile] at ht
  have := List.all_eq_true.1 (List.all_takeWhile (l := decl.types)
    (p := fun t => t.container.isNone)) t ht
  simpa using this

theorem mem_ctors {d : Nat} {c : Constructor} :
    (d, c) ∈ decl.ctors ↔ ∃ t, decl.types[d]? = some t ∧ c ∈ t.ctors := by
  simp only [ctors, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨t, d'⟩, hm, c', hc', he⟩
    cases he
    exact ⟨t, List.mk_mem_zipIdx_iff_getElem?.1 hm, hc'⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨⟨t, d⟩, List.mk_mem_zipIdx_iff_getElem?.2 ht, c, hc, rfl⟩

theorem lt_ntypes_of_mem_ctors {d : Nat} {c : Constructor} (h : (d, c) ∈ decl.ctors) :
    d < decl.ntypes := by
  obtain ⟨t, ht, -⟩ := mem_ctors.mp h
  exact (List.getElem?_eq_some_iff.1 ht).1

theorem containerOf_of_lt_norig {d : Nat} (hd : d < decl.norig) : decl.containerOf d = none := by
  have hlt : d < decl.types.length := Nat.lt_of_lt_of_le hd norig_le_ntypes
  have hmem : decl.types[d] ∈ decl.types.take decl.norig := by
    have h2 : d < (decl.types.take decl.norig).length := by simp [List.length_take]; omega
    have := List.getElem_mem h2
    rwa [List.getElem_take] at this
  unfold containerOf
  rw [List.getElem?_eq_getElem hlt]
  exact container_of_take hmem

theorem mem_recFields {fs : List Field} {rf : Nat × List Expr × Nat × List Expr}
    (h : rf ∈ recFields fs) :
    ∃ (hp : rf.1 < fs.length), (fs[rf.1]).kind = .recursive rf.2.1 rf.2.2.1 rf.2.2.2 := by
  obtain ⟨p, xs, j, is⟩ := rf
  simp only [recFields, List.mem_filterMap] at h
  obtain ⟨⟨f, q⟩, hm, he⟩ := h
  have hq := List.mk_mem_zipIdx_iff_getElem?.1 hm
  revert he
  cases hk : f.kind with
  | nonrecursive => simp
  | recursive xs' j' is' =>
    intro he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hq
    exact ⟨hlt, by simp [heq, hk]⟩

theorem structLike_spec {d : Nat} {c : Constructor} (h : decl.structLike d = some c) :
    d < decl.norig ∧ ∃ t, decl.types[d]? = some t ∧ t.indices = [] ∧ t.ctors = [c] := by
  unfold structLike at h
  split at h
  · rename_i hd
    split at h
    · rename_i t ht
      split at h
      · rename_i hi
        split at h
        · rename_i c' hcs
          cases h; exact ⟨hd, t, ht, by simpa using hi, hcs⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem structCtor_spec {d : Nat} {c : Constructor} (h : decl.structCtor d = some c) :
    decl.structLike d = some c ∧ ∀ p ∈ decl.ctors, recFields p.2.fields = [] := by
  unfold structCtor at h
  split at h
  · rename_i hc
    refine ⟨h, fun p hp => ?_⟩
    simpa using List.all_eq_true.1 hc.2 p hp
  · cases h

end Structure

theorem motives_length (decl : InductDecl) : decl.motives.length = decl.ntypes := by
  simp [motives]

theorem minors_length (decl : InductDecl) : decl.minors.length = decl.nminors := by
  simp [minors, nminors]

theorem ruleBinders_length (decl : InductDecl) (c : Constructor) :
    (decl.ruleBinders c).length = decl.nparams + decl.ntypes + decl.nminors + c.fields.length := by
  simp [ruleBinders, motives, minors, nparams, nminors, ntypes]
  omega

theorem length_projectionsUpTo (decl : InductDecl) (d : Nat) (c : Constructor) :
    ∀ n, (decl.projectionsUpTo d c n).length = n
  | 0 => rfl
  | n + 1 => by simp [projectionsUpTo, length_projectionsUpTo decl d c n]

/-- A field is scoped over `k` binders: its type is closed over them, and a recursive field reads
a type former of the block through a telescope and indices closed there. -/
def FieldScoped (decl : InductDecl) (k : Nat) (f : Field) : Prop :=
  f.type.ClosedN k ∧ ∀ xs j is, f.kind = .recursive xs j is →
    j < decl.ntypes ∧ TelClosed k xs ∧ ∀ e ∈ is, e.ClosedN (k + xs.length)

/-- The fields of a constructor, scoped over `k` binders and the fields before each. -/
def FieldsScoped (decl : InductDecl) : Nat → List Field → Prop
  | _, [] => True
  | k, f :: fs => FieldScoped decl k f ∧ FieldsScoped decl (k + 1) fs

theorem FieldsScoped.get {decl : InductDecl} : ∀ {k : Nat} {fs : List Field},
    FieldsScoped decl k fs → ∀ (p : Nat) (hp : p < fs.length), FieldScoped decl (k + p) fs[p]
  | _, [], _, _, hp => absurd hp (Nat.not_lt_zero _)
  | _, _ :: _, ⟨h, _⟩, 0, _ => h
  | k, _ :: _, ⟨_, h⟩, p + 1, hp => by
    have := FieldsScoped.get h p (by simpa using hp)
    rwa [show k + 1 + p = k + (p + 1) by omega] at this

theorem FieldsScoped.types {decl : InductDecl} {g : Expr → Expr}
    (hg : ∀ {e : Expr} {k : Nat}, e.ClosedN k → (g e).ClosedN k) : ∀ {k : Nat} {fs : List Field},
    FieldsScoped decl k fs → TelClosed k (fs.map fun f => g f.type)
  | _, [], _ => trivial
  | _, _ :: _, ⟨h, hs⟩ => And.intro (hg h.1) (FieldsScoped.types hg hs)

/-- **The data of a block is scoped**: each of its terms is closed over the binders it lies
under. -/
structure Scoped (decl : InductDecl) : Prop where
  params : TelClosed 0 decl.params
  indices : ∀ t ∈ decl.types, TelClosed decl.nparams t.indices
  type : ∀ t ∈ decl.types.take decl.norig, t.type.ClosedN 0
  container : ∀ t ∈ decl.types, ∀ C, t.container = some C → ∀ a ∈ C.args, a.ClosedN decl.nparams
  ctorType : ∀ dc ∈ decl.ctors, decl.containerOf dc.1 = none → (decl.ctorType dc.1 dc.2).ClosedN 0
  fields : ∀ dc ∈ decl.ctors, FieldsScoped decl decl.nparams dc.2.fields
  ret : ∀ dc ∈ decl.ctors, ∀ e ∈ dc.2.ret, e.ClosedN (decl.nparams + dc.2.fields.length)

section Scope

open Expr

variable {decl : InductDecl}

theorem closedN_toRec {e : Expr} {k : Nat} (h : e.ClosedN k) : (decl.toRec e).ClosedN k :=
  h.instL _

theorem Scoped.indicesOf (h : Scoped decl) (j : Nat) : TelClosed decl.nparams (decl.indicesOf j) := by
  unfold InductDecl.indicesOf
  split
  · next t ht => exact h.indices t (List.mem_of_getElem? ht)
  · trivial

theorem Scoped.containerArgs (h : Scoped decl) {j : Nat} {C : Container}
    (hC : decl.containerOf j = some C) : ∀ a ∈ C.args, a.ClosedN decl.nparams := by
  unfold InductDecl.containerOf at hC
  cases ht : decl.types[j]? with
  | none => simp [ht] at hC
  | some t =>
    simp only [ht, Option.bind_some] at hC
    exact h.container t (List.mem_of_getElem? ht) C hC

theorem Scoped.typeApp (h : Scoped decl) (j : Nat) {k : Nat} {is : List Expr}
    (his : ∀ e ∈ is, e.ClosedN (decl.nparams + k)) :
    (decl.typeApp j k is).ClosedN (decl.nparams + k) := by
  unfold InductDecl.typeApp
  split
  · next C hC =>
    refine closedN_appN closedN_const fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact (h.containerArgs hC a' ha').liftN _ _
    · exact his a ha
  · refine closedN_appN closedN_const fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact closedN_bvarsFrom (by omega) a ha
    · exact his a ha

theorem Scoped.ctorApp (h : Scoped decl) (d : Nat) (c : Constructor) {k : Nat} {fs : List Expr}
    (hfs : ∀ e ∈ fs, e.ClosedN (decl.nparams + k)) :
    (decl.ctorApp d c k fs).ClosedN (decl.nparams + k) := by
  unfold InductDecl.ctorApp
  split
  · next C hC =>
    refine closedN_appN closedN_const fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact (h.containerArgs hC a' ha').liftN _ _
    · exact hfs a ha
  · refine closedN_appN closedN_const fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact closedN_bvarsFrom (by omega) a ha
    · exact hfs a ha

theorem Scoped.motiveType (h : Scoped decl) (j : Nat) :
    (decl.motiveType j).ClosedN decl.nparams := by
  unfold InductDecl.motiveType
  dsimp only
  refine ((h.indicesOf j).map closedN_toRec).forallTel (And.intro ?_ ?_)
  · exact closedN_toRec (h.typeApp j fun e he => closedN_bvarsFrom (by simp) e he)
  · unfold InductDecl.elimSort; split <;> exact closedN_sort

theorem Scoped.motives (h : Scoped decl) : TelClosed decl.nparams decl.motives := by
  unfold InductDecl.motives
  simpa using TelClosed.indepTel (j := 0) (k := decl.nparams) (Ms := (List.range decl.ntypes).map
    decl.motiveType) (fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hM; exact h.motiveType j)

theorem Scoped.recField {fs : List Field} (hfs : FieldsScoped decl decl.nparams fs)
    {rf : Nat × List Expr × Nat × List Expr} (hrf : rf ∈ recFields fs) :
    rf.1 < fs.length ∧ rf.2.2.1 < decl.ntypes ∧ TelClosed (decl.nparams + rf.1) rf.2.1 ∧
      ∀ e ∈ rf.2.2.2, e.ClosedN (decl.nparams + rf.1 + rf.2.1.length) := by
  obtain ⟨hp, hk⟩ := mem_recFields hrf
  obtain ⟨hj, hxs, his⟩ := (hfs.get rf.1 hp).2 _ _ _ hk
  exact ⟨hp, hj, hxs, his⟩

theorem Scoped.ihType {fs : List Field} (hfs : FieldsScoped decl decl.nparams fs)
    {rf : Nat × List Expr × Nat × List Expr} (hrf : rf ∈ recFields fs) :
    (decl.ihType fs.length rf).ClosedN (decl.nparams + decl.ntypes + fs.length) := by
  obtain ⟨hp, hj, hxs, his⟩ := Scoped.recField hfs hrf
  obtain ⟨p, xs, j, is⟩ := rf
  dsimp only at hp hj hxs his
  unfold InductDecl.ihType
  dsimp only
  have hx : TelClosed (decl.nparams + decl.ntypes + fs.length)
      (liftTel (fs.length - p) 0 (liftTel decl.ntypes p (xs.map decl.toRec))) :=
    ((hxs.map closedN_toRec).liftTel.liftTel).mono (by omega)
  refine hx.forallTel (And.intro (closedN_appN (closedN_bvar (by simp; omega)) ?_)
    (closedN_appN (closedN_bvar (by simp; omega)) (closedN_bvarsFrom (by simp))))
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha'
  exact (((closedN_toRec (his e he)).liftN _ _).liftN _ _).mono (by simp; omega)

theorem Scoped.minorType (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) : (decl.minorType d c).ClosedN (decl.nparams + decl.ntypes) := by
  have hfs := h.fields _ hdc
  unfold InductDecl.minorType
  dsimp only
  have hds : TelClosed (decl.nparams + decl.ntypes)
      (liftTel decl.ntypes 0 (c.fields.map fun f => decl.toRec f.type)) :=
    (FieldsScoped.types closedN_toRec hfs).liftTel
  refine hds.forallTel ?_
  have hih : TelClosed (decl.nparams + decl.ntypes + c.fields.length + 0)
      (indepTel 0 ((recFields c.fields).map (decl.ihType c.fields.length))) :=
    TelClosed.indepTel fun M hM => by
      obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hM
      exact Scoped.ihType hfs hrf
  simp only [length_liftTel, List.length_map, Nat.add_zero] at hih ⊢
  refine hih.forallTel (And.intro (closedN_appN (closedN_bvar (by
    have := lt_ntypes_of_mem_ctors hdc; simp; omega)) ?_) ?_)
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha'
    exact (((closedN_toRec (h.ret _ hdc e he)).liftN _ _).liftN _ _).mono (by simp; omega)
  · refine closedN_toRec ((h.ctorApp d c fun e he => closedN_bvarsFrom (by omega) e he).mono ?_)
    simp; omega

theorem Scoped.minors (h : Scoped decl) : TelClosed (decl.nparams + decl.ntypes) decl.minors := by
  unfold InductDecl.minors
  simpa using TelClosed.indepTel (j := 0) (k := decl.nparams + decl.ntypes) (fun M hM => by
    obtain ⟨⟨d, c⟩, hdc, rfl⟩ := List.mem_map.mp hM; exact h.minorType hdc)

theorem Scoped.recType (h : Scoped decl) {d : Nat} (hd : d < decl.ntypes) :
    (decl.recType d).ClosedN 0 := by
  unfold InductDecl.recType
  dsimp only
  have hp : TelClosed 0 (decl.params.map decl.toRec) := h.params.map closedN_toRec
  refine hp.forallTel ?_
  simp only [List.length_map, Nat.zero_add]
  refine h.motives.forallTel ?_
  rw [motives_length]
  refine h.minors.forallTel ?_
  rw [minors_length]
  have hi : TelClosed (decl.nparams + decl.ntypes + decl.nminors)
      (liftTel (decl.ntypes + decl.nminors) 0 ((decl.indicesOf d).map decl.toRec)) :=
    (((h.indicesOf d).map closedN_toRec).liftTel).mono (by omega)
  refine hi.forallTel (And.intro ?_ (And.intro (closedN_appN (closedN_bvar (by simp; omega))
    (closedN_bvarsFrom (by simp; omega))) (closedN_bvar (by omega))))
  refine closedN_toRec ((h.typeApp d fun e he => closedN_bvarsFrom (by omega) e he).mono ?_)
  simp; omega

theorem Scoped.ruleBinders (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) : TelClosed 0 (decl.ruleBinders c) := by
  unfold InductDecl.ruleBinders
  refine TelClosed.append (TelClosed.append (TelClosed.append (h.params.map closedN_toRec) ?_) ?_) ?_
  · simpa [InductDecl.nparams] using h.motives
  · simpa [motives_length, InductDecl.nparams] using h.minors
  · simp only [List.length_append, List.length_map, motives_length, minors_length, Nat.zero_add]
    exact ((FieldsScoped.types closedN_toRec (h.fields _ hdc)).liftTel).mono (by
      simp [InductDecl.nparams]; omega)

theorem closedN_recHead {nf n j k : Nat}
    (hk : n + nf + decl.nminors + decl.ntypes + decl.nparams ≤ k) :
    (decl.recHead nf n j).ClosedN k := by
  unfold InductDecl.recHead
  dsimp only
  refine closedN_appN closedN_const fun a ha => ?_
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha <;> exact closedN_bvarsFrom (by omega) a ha

theorem Scoped.ihValue {fs : List Field} (hfs : FieldsScoped decl decl.nparams fs)
    {rf : Nat × List Expr × Nat × List Expr} (hrf : rf ∈ recFields fs) :
    (decl.ihValue fs.length rf).ClosedN
      (decl.nparams + decl.ntypes + decl.nminors + fs.length) := by
  obtain ⟨hp, hj, hxs, his⟩ := Scoped.recField hfs hrf
  obtain ⟨p, xs, j, is⟩ := rf
  dsimp only at hp hj hxs his
  unfold InductDecl.ihValue
  dsimp only
  have hx : TelClosed (decl.nparams + decl.ntypes + decl.nminors + fs.length)
      (liftTel (fs.length - p) 0 (liftTel (decl.ntypes + decl.nminors) p (xs.map decl.toRec))) :=
    ((hxs.map closedN_toRec).liftTel.liftTel).mono (by omega)
  refine hx.lamTel (And.intro (closedN_appN (closedN_recHead (by simp; omega)) ?_)
    (closedN_appN (closedN_bvar (by simp; omega)) (closedN_bvarsFrom (by simp))))
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha'
  exact (((closedN_toRec (his e he)).liftN _ _).liftN _ _).mono (by simp; omega)

theorem Scoped.ruleRet (h : Scoped decl) {d : Nat} {c : Constructor} (hdc : (d, c) ∈ decl.ctors) :
    ∀ e ∈ decl.ruleRet c,
      e.ClosedN (decl.nparams + decl.ntypes + decl.nminors + c.fields.length) := by
  intro a ha
  unfold InductDecl.ruleRet at ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have hr : e.ClosedN (decl.nparams + c.fields.length) := h.ret _ hdc e he
  exact ((closedN_toRec hr).liftN _ _).mono (by omega)

theorem Scoped.ruleCtorApp (h : Scoped decl) (d : Nat) (c : Constructor) :
    (decl.ruleCtorApp d c).ClosedN
      (decl.nparams + decl.ntypes + decl.nminors + c.fields.length) := by
  unfold InductDecl.ruleCtorApp
  dsimp only
  refine closedN_toRec ((h.ctorApp d c fun e he => closedN_bvarsFrom (by omega) e he).mono ?_)
  omega

/-- A computation rule of a scoped block is closed. -/
theorem Scoped.iotaRule (h : Scoped decl) {m d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) (hm : m < decl.nminors) :
    (decl.iotaRule m d c).lhs.ClosedN 0 ∧ (decl.iotaRule m d c).rhs.ClosedN 0 ∧
      (decl.iotaRule m d c).type.ClosedN 0 := by
  have hb := h.ruleBinders hdc
  have hd := lt_ntypes_of_mem_ctors hdc
  have hl := ruleBinders_length decl c
  unfold InductDecl.iotaRule
  dsimp only
  refine ⟨hb.lamTel ?_, hb.lamTel ?_, hb.forallTel ?_⟩ <;> rw [Nat.zero_add, hl]
  · exact And.intro (closedN_appN (closedN_recHead (by omega)) (h.ruleRet hdc))
      (h.ruleCtorApp d c)
  · refine closedN_appN (closedN_bvar (by omega)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact closedN_bvarsFrom (by omega) a ha
    · obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp ha
      exact Scoped.ihValue (h.fields _ hdc) hrf
  · exact And.intro (closedN_appN (closedN_bvar (by omega)) (h.ruleRet hdc)) (h.ruleCtorApp d c)

theorem Scoped.minorBinders (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) :
    TelClosed (decl.nparams + decl.ntypes) (decl.minorBinders c) := by
  have hfs := h.fields _ hdc
  unfold InductDecl.minorBinders
  refine TelClosed.append (FieldsScoped.types closedN_toRec hfs).liftTel ?_
  simpa using TelClosed.indepTel (j := 0) (k := decl.nparams + decl.ntypes + c.fields.length)
    (Ms := (recFields c.fields).map (decl.ihType c.fields.length)) (fun M hM => by
      obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hM; exact Scoped.ihType hfs hrf)

theorem Scoped.projMotive (h : Scoped decl) (d : Nat) {T : Expr}
    (hT : T.ClosedN (decl.nparams + 1)) (j : Nat) :
    (decl.projMotive d T j).ClosedN (decl.nparams + 1) := by
  unfold InductDecl.projMotive
  split
  · exact And.intro (h.typeApp d (fun _ h => nomatch h)) ((hT.liftN _ _).mono (by omega))
  · dsimp only
    have hi : TelClosed (decl.nparams + 1) (liftTel 1 0 (decl.indicesOf j)) :=
      (h.indicesOf j).liftTel
    refine hi.lamTel (And.intro ?_ (And.intro ?_ ?_))
    · rw [length_liftTel]
      exact (h.typeApp j fun e he => closedN_bvarsFrom (by omega) e he).mono (by omega)
    · exact (hT.liftN _ _).mono (by simp; omega)
    · exact (hT.liftN _ _).mono (by simp; omega)

theorem Scoped.projection (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) {prev : List Expr} {i : Nat} (hlen : prev.length = i)
    (hprev : ∀ e ∈ prev, e.ClosedN (decl.nparams + 1)) :
    (decl.projection d c prev i).ClosedN (decl.nparams + 1) := by
  have hf : (c.fields.getD i default).type.ClosedN (decl.nparams + i) := by
    rw [List.getD_eq_getElem?_getD]
    cases hi : c.fields[i]? with
    | none => exact closedN_sort
    | some f =>
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact ((h.fields _ hdc).get i hlt).1
  have hT : (substArgs (((c.fields.getD i default).type).liftN 1 i) prev).ClosedN
      (decl.nparams + 1) :=
    closedN_substArgs (by rw [hlen]; exact (hf.liftN _ _).mono (by omega)) hprev
  unfold InductDecl.projection
  dsimp only
  refine closedN_appN closedN_const fun a ha => ?_
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha | ha) | ha) | rfl
  · exact closedN_bvarsFrom (by omega) a ha
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact h.projMotive d hT j
  · obtain ⟨⟨j, c'⟩, hjc, rfl⟩ := List.mem_map.mp ha
    dsimp only
    have hmb : TelClosed (decl.nparams + 1 + decl.ntypes)
        (liftTel 1 decl.ntypes ((decl.minorBinders c').map
          (·.instL (decl.projLevels (c.fields.getD i default).level)))) :=
      (((h.minorBinders hjc).map fun hc => hc.instL _).liftTel).mono (by omega)
    have hbs := TelClosed.substTel (k := decl.nparams + 1)
      (as := (List.range decl.ntypes).map (decl.projMotive d
        (substArgs (((c.fields.getD i default).type).liftN 1 i) prev)))
      (by simpa using hmb) (fun a ha => by
        obtain ⟨j', -, rfl⟩ := List.mem_map.mp ha; exact h.projMotive d hT j')
    refine hbs.lamTel ?_
    simp only [length_substTel, length_liftTel, List.length_map]
    split
    · exact closedN_bvar (by omega)
    · exact And.intro ((hT.liftN _ _).mono (by omega)) (closedN_bvar (by omega))
  · exact closedN_bvar (by omega)

theorem Scoped.projectionsUpTo (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) :
    ∀ n, ∀ e ∈ decl.projectionsUpTo d c n, e.ClosedN (decl.nparams + 1)
  | 0 => fun _ h => nomatch h
  | n + 1 => by
    intro e he
    simp only [InductDecl.projectionsUpTo, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h.projectionsUpTo hdc n e he
    · exact h.projection hdc (length_projectionsUpTo decl d c n) (h.projectionsUpTo hdc n)

/-- An η rule of a scoped block is closed. -/
theorem Scoped.etaRule (h : Scoped decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) :
    (decl.etaRule d c).lhs.ClosedN 0 ∧ (decl.etaRule d c).rhs.ClosedN 0 ∧
      (decl.etaRule d c).type.ClosedN 0 := by
  have hp := h.params
  have hT0 : (decl.typeApp d 0 []).ClosedN (0 + decl.params.length) :=
    (h.typeApp d (k := 0) (is := []) fun _ h => nomatch h).mono (by simp [InductDecl.nparams])
  refine ⟨hp.lamTel (And.intro hT0 (closedN_bvar (by omega))),
    hp.lamTel (And.intro hT0 ?_), hp.forallTel (And.intro hT0 ?_)⟩
  · refine (h.ctorApp d c (k := 1) fun e he => ?_).mono (by simp [InductDecl.nparams])
    exact h.projectionsUpTo hdc _ e he
  · exact (h.typeApp d (k := 1) (is := []) fun _ h => nomatch h).mono
      (by simp [InductDecl.nparams])

/-- **The constants a scoped block generates have closed types.** -/
theorem Scoped.constants_closed (h : Scoped decl) :
    ∀ c ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants, c.2.2.ClosedN 0 := by
  intro c hc
  simp only [typeConstants, ctorConstants, recConstants, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨t, ht, rfl⟩ | ⟨⟨d, c⟩, hdc, rfl⟩) | ⟨d, hd, rfl⟩
  · exact h.type t ht
  · obtain ⟨hdc, hlt⟩ := List.mem_filter.mp hdc
    exact h.ctorType _ hdc (containerOf_of_lt_norig (by simpa using hlt))
  · exact h.recType (List.mem_range.mp hd)

/-- **The equations a scoped block generates are closed.** -/
theorem Scoped.equations_closed (h : Scoped decl) :
    ∀ df ∈ decl.iotaRules ++ decl.etaRules,
      df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 := by
  intro df hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.mp hv
    exact h.iotaRule (List.getElem_mem hm) hm
  · unfold InductDecl.etaRules at hv
    split at hv
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hv
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨hs, -⟩ := structCtor_spec hc
      obtain ⟨-, t, ht, -, htc⟩ := structLike_spec hs
      exact h.etaRule (mem_ctors.mpr ⟨t, ht, by rw [htc]; exact List.mem_singleton_self _⟩)
    · cases hv

end Scope

end InductDecl

/-! ## 5. The parts no construction reads

No construction reads the declared type of an auxiliary type former, and the parameter binders of
an auxiliary type former's constructors are read only by `isRec`, through the names occurring in
them. `strip` erases these parts to lean4lean's terms, keeping the names occurring; every
construction is unchanged (`InductDecl.typeConstants_strip`, …, `InductDecl.etaRules_strip`), and
lean4lean's blocks are fixed (`InductDecl.strip_ofV`). -/

namespace Expr

/-- lean4lean's term standing for a term: the term itself on lean4lean's terms, `let` as a
β-redex, a literal as `Sort 0`, a projection as `Sort 0` applied to its structure. The constants
occurring are kept. -/
def eraseV : Expr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app f.eraseV a.eraseV
  | .lam A b => .lam A.eraseV b.eraseV
  | .forallE A b => .forallE A.eraseV b.eraseV
  | .letE A v b => .app (.lam A.eraseV b.eraseV) v.eraseV
  | .lit _ => .sort .zero
  | .proj _ _ s => .app (.sort .zero) s.eraseV

theorem eraseV_ofV : ∀ v : VExpr, (Spec.ofV v).eraseV = v
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by simp [Spec.ofV, eraseV, eraseV_ofV f, eraseV_ofV a]
  | .lam A b => by simp [Spec.ofV, eraseV, eraseV_ofV A, eraseV_ofV b]
  | .forallE A b => by simp [Spec.ofV, eraseV, eraseV_ofV A, eraseV_ofV b]

theorem mentions_eraseV (ns : List Name) : ∀ e : Expr, e.eraseV.mentions ns = e.mentions ns
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const c _ => (any_nameEqB ns c).symm
  | .app f a => by
    simp only [eraseV, VExpr.mentions, mentions, mentions_eraseV ns f, mentions_eraseV ns a]
  | .lam A b => by
    simp only [eraseV, VExpr.mentions, mentions, mentions_eraseV ns A, mentions_eraseV ns b]
  | .forallE A b => by
    simp only [eraseV, VExpr.mentions, mentions, mentions_eraseV ns A, mentions_eraseV ns b]
  | .letE A v b => by
    simp only [eraseV, VExpr.mentions, mentions, mentions_eraseV ns A, mentions_eraseV ns v,
      mentions_eraseV ns b, Bool.or_assoc, Bool.or_comm (b.mentions ns)]
  | .proj _ _ s => by
    simp only [eraseV, VExpr.mentions, mentions, mentions_eraseV ns s, Bool.false_or]

end Expr

/-- A constructor with its parameter binders erased to lean4lean's terms. -/
def Constructor.erase (c : Constructor) : Constructor :=
  { c with params := c.params.map fun e => Spec.ofV e.eraseV }

theorem Constructor.erase_erase (c : Constructor) : c.erase.erase = c.erase := by
  simp [erase, Expr.eraseV_ofV]

theorem Constructor.erase_ofV (c : VConstructor) : (Constructor.ofV c).erase = .ofV c := by
  simp [erase, Constructor.ofV, Expr.eraseV_ofV]

/-- An auxiliary type former with its declared type and its constructors' parameter binders erased
to lean4lean's terms; a declared type former is unchanged. -/
def InductiveType.strip (t : InductiveType) : InductiveType :=
  match t.container with
  | none => t
  | some _ => { t with type := Spec.ofV t.type.eraseV, ctors := t.ctors.map Constructor.erase }

/-- **A block with the parts no construction reads erased**: the declared types of its auxiliary
type formers and the parameter binders of their constructors. -/
def InductDecl.strip (d : InductDecl) : InductDecl := { d with types := d.types.map InductiveType.strip }

namespace InductiveType

variable (t : InductiveType)

@[simp] theorem name_strip : t.strip.name = t.name := by unfold strip; split <;> rfl
@[simp] theorem indices_strip : t.strip.indices = t.indices := by unfold strip; split <;> rfl
@[simp] theorem level_strip : t.strip.level = t.level := by unfold strip; split <;> rfl
@[simp] theorem container_strip : t.strip.container = t.container := by unfold strip; split <;> rfl

theorem strip_of_container {t : InductiveType} (h : t.container = none) : t.strip = t := by
  unfold strip; rw [h]

theorem map_ctors_strip {β : Type} (F : Constructor → β) (hF : ∀ c, F c.erase = F c) :
    t.strip.ctors.map F = t.ctors.map F := by
  unfold strip
  split
  · rfl
  · simp only [List.map_map, Function.comp_def, hF]

theorem strip_strip : t.strip.strip = t.strip := by
  obtain ⟨n, ty, is, l, cs, _ | C⟩ := t
  · rfl
  · simp [strip, Expr.eraseV_ofV, List.map_map, Function.comp_def, Constructor.erase_erase]

theorem strip_ofV (v : VInductiveType) : (InductiveType.ofV v).strip = .ofV v := by
  unfold strip
  split
  · rfl
  · simp only [InductiveType.ofV, Expr.eraseV_ofV, List.map_map, Function.comp_def,
      Constructor.erase_ofV]

end InductiveType

namespace InductDecl

variable (d : InductDecl)

@[simp] theorem uvars_strip : d.strip.uvars = d.uvars := rfl
@[simp] theorem params_strip : d.strip.params = d.params := rfl
theorem types_strip : d.strip.types = d.types.map InductiveType.strip := rfl

theorem strip_ofV (v : VInductDecl) : (InductDecl.ofV v).strip = .ofV v := by
  simp only [strip, InductDecl.ofV, List.map_map, Function.comp_def, InductiveType.strip_ofV]

theorem nparams_strip : d.strip.nparams = d.nparams := rfl

theorem ntypes_strip : d.strip.ntypes = d.ntypes := by simp [ntypes, types_strip]

theorem norig_strip : d.strip.norig = d.norig := by
  simp only [norig, types_strip, List.takeWhile_map, List.length_map]
  congr 2
  funext t
  simp

theorem typeNames_strip : d.strip.typeNames = d.typeNames := by
  simp only [typeNames, norig_strip, types_strip, ← List.map_take, List.map_map]
  congr 1
  funext t
  simp

theorem typeName_strip : d.strip.typeName = d.typeName := by
  funext j
  simp only [typeName, types_strip, List.getElem?_map, Option.map_map]
  cases d.types[j]? <;> simp

theorem containerOf_strip : d.strip.containerOf = d.containerOf := by
  funext j
  simp only [containerOf, types_strip, List.getElem?_map]
  cases d.types[j]? <;> simp

theorem indicesOf_strip : d.strip.indicesOf = d.indicesOf := by
  funext j
  simp only [indicesOf, types_strip, List.getElem?_map]
  cases d.types[j]? <;> simp

theorem resultLevel_strip : d.strip.resultLevel = d.resultLevel := by
  obtain ⟨_, _, _ | ⟨_, _⟩⟩ := d <;> simp [resultLevel, strip]

theorem typeApp_strip : d.strip.typeApp = d.typeApp := by
  funext j k is
  simp only [typeApp, containerOf_strip, typeName_strip, nparams_strip, uvars_strip]

theorem ctorApp_strip : d.strip.ctorApp = d.ctorApp := by
  funext j c k fs
  simp only [ctorApp, containerOf_strip, nparams_strip, uvars_strip]

theorem recNameOf_strip : d.strip.recNameOf = d.recNameOf := by
  funext j
  simp only [recNameOf, norig_strip, typeName_strip]

/-- A map of the constructors that does not read parameter binders is unchanged by `strip`. -/
theorem map_ctors_strip {β : Type} (F : Nat × Constructor → β)
    (hF : ∀ j c, F (j, c.erase) = F (j, c)) : d.strip.ctors.map F = d.ctors.map F := by
  simp only [ctors, types_strip, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1
  funext ⟨t, j⟩
  simpa [Function.comp_def] using t.map_ctors_strip (fun c => F (j, c)) (fun c => hF j c)

theorem ctors_strip_erase :
    d.strip.ctors.map (fun p => (p.1, p.2.erase)) = d.ctors.map (fun p => (p.1, p.2.erase)) :=
  d.map_ctors_strip _ fun _ c => by simp [Constructor.erase_erase]

theorem nminors_strip : d.strip.nminors = d.nminors := by
  have := congrArg List.length d.ctors_strip_erase
  simpa [nminors] using this

theorem mapIdx_ctors_strip {β : Type} (F : Nat → Nat × Constructor → β)
    (hF : ∀ m j c, F m (j, c.erase) = F m (j, c)) :
    d.strip.ctors.mapIdx F = d.ctors.mapIdx F := by
  have h : ∀ l : List (Nat × Constructor),
      l.mapIdx F = (l.map fun p => (p.1, p.2.erase)).mapIdx F := fun l => by
    simp only [List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
    congr 1
    funext ⟨⟨j, c⟩, m⟩
    exact (hF m j c).symm
  rw [h, ctors_strip_erase, ← h]

theorem any_ctors_strip (P : Nat × Constructor → Bool) (hP : ∀ j c, P (j, c.erase) = P (j, c)) :
    d.strip.ctors.any P = d.ctors.any P := by
  have := congrArg (fun l => l.any id) (d.map_ctors_strip P hP)
  simpa [List.any_map] using this

theorem all_ctors_strip (P : Nat × Constructor → Bool) (hP : ∀ j c, P (j, c.erase) = P (j, c)) :
    d.strip.ctors.all P = d.ctors.all P := by
  have := congrArg (fun l => l.all id) (d.map_ctors_strip P hP)
  simpa [List.all_map] using this

theorem largeElim_strip : d.strip.largeElim = d.largeElim := by
  obtain ⟨u, ps, ts⟩ := d
  rcases ts with _ | ⟨⟨n, ty, is, l, cs, _ | C⟩, _ | ⟨t', ts⟩⟩ <;> try rfl
  all_goals rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl

theorem recUvars_strip : d.strip.recUvars = d.recUvars := by
  simp only [recUvars, largeElim_strip, uvars_strip]

theorem blockLevels_strip : d.strip.blockLevels = d.blockLevels := by
  simp only [blockLevels, largeElim_strip, uvars_strip]

theorem toRec_strip : d.strip.toRec = d.toRec := by
  funext e
  simp only [toRec, blockLevels_strip]

theorem elimSort_strip : d.strip.elimSort = d.elimSort := by
  simp only [elimSort, largeElim_strip]

theorem recConst_strip : d.strip.recConst = d.recConst := by
  funext j
  simp only [recConst, recNameOf_strip, recUvars_strip]

theorem motiveType_strip : d.strip.motiveType = d.motiveType := by
  funext j
  simp only [motiveType, indicesOf_strip, toRec_strip, typeApp_strip, elimSort_strip]

theorem motives_strip : d.strip.motives = d.motives := by
  simp only [motives, ntypes_strip, motiveType_strip]

theorem ihType_strip : d.strip.ihType = d.ihType := by
  funext nf r
  obtain ⟨p, xs, j, is⟩ := r
  simp only [ihType, ntypes_strip, toRec_strip]

theorem minorType_strip : d.strip.minorType = d.minorType := by
  funext j c
  simp only [minorType, ntypes_strip, toRec_strip, ihType_strip, ctorApp_strip]

theorem minors_strip : d.strip.minors = d.minors := by
  simp only [minors, minorType_strip]
  rw [d.map_ctors_strip _ fun _ _ => rfl]

theorem recType_strip : d.strip.recType = d.recType := by
  funext j
  simp only [recType, ntypes_strip, nminors_strip, indicesOf_strip, toRec_strip, params_strip,
    motives_strip, minors_strip, typeApp_strip]

theorem ruleBinders_strip : d.strip.ruleBinders = d.ruleBinders := by
  funext c
  simp only [ruleBinders, params_strip, toRec_strip, motives_strip, minors_strip, ntypes_strip,
    nminors_strip]

theorem recHead_strip : d.strip.recHead = d.recHead := by
  funext nf n j
  simp only [recHead, ntypes_strip, nminors_strip, recConst_strip, nparams_strip]

theorem ihValue_strip : d.strip.ihValue = d.ihValue := by
  funext nf r
  obtain ⟨p, xs, j, is⟩ := r
  simp only [ihValue, ntypes_strip, nminors_strip, toRec_strip, recHead_strip]

theorem ruleCtorApp_strip : d.strip.ruleCtorApp = d.ruleCtorApp := by
  funext j c
  simp only [ruleCtorApp, toRec_strip, ctorApp_strip, nminors_strip, ntypes_strip]

theorem ruleRet_strip : d.strip.ruleRet = d.ruleRet := by
  funext c
  simp only [ruleRet, toRec_strip, ntypes_strip, nminors_strip]

theorem iotaRule_strip : d.strip.iotaRule = d.iotaRule := by
  funext m j c
  simp only [iotaRule, ntypes_strip, nminors_strip, ruleBinders_strip, recUvars_strip,
    recHead_strip, ruleRet_strip, ruleCtorApp_strip, ihValue_strip]

/-- The computation rules depend only on the stripped block. -/
theorem iotaRules_strip : d.strip.iotaRules = d.iotaRules := by
  simp only [iotaRules, iotaRule_strip]
  exact d.mapIdx_ctors_strip _ fun _ _ _ => rfl

/-- Whether the block is recursive depends only on the stripped block. -/
theorem isRec_strip : d.strip.isRec = d.isRec := by
  simp only [isRec, typeNames_strip]
  refine d.any_ctors_strip _ fun j c => ?_
  simp only [Constructor.erase, List.any_map, Function.comp_def, mentions_ofV,
    Expr.mentions_eraseV]

theorem structLike_strip : d.strip.structLike = d.structLike := by
  funext j
  unfold structLike
  rw [norig_strip]
  split
  · next hj =>
    rw [types_strip, List.getElem?_map]
    cases ht : d.types[j]? with
    | none => rfl
    | some t =>
      have hc : t.container = none := by
        have := containerOf_of_lt_norig (decl := d) hj
        simpa [containerOf, ht] using this
      simp [InductiveType.strip_of_container hc]
  · rfl

theorem structCtor_strip : d.strip.structCtor = d.structCtor := by
  funext j
  simp only [structCtor, isRec_strip, structLike_strip]
  rw [d.all_ctors_strip _ fun _ _ => rfl]

theorem minorBinders_strip : d.strip.minorBinders = d.minorBinders := by
  funext c
  simp only [minorBinders, ntypes_strip, toRec_strip, ihType_strip]

theorem projLevels_strip : d.strip.projLevels = d.projLevels := by
  funext l
  simp only [projLevels, largeElim_strip, uvars_strip]

theorem projMotive_strip : d.strip.projMotive = d.projMotive := by
  funext j T i
  simp only [projMotive, typeApp_strip, indicesOf_strip]

theorem projection_strip : d.strip.projection = d.projection := by
  funext j c prev i
  simp only [projection, projLevels_strip, ntypes_strip, projMotive_strip, minorBinders_strip,
    typeName_strip, nparams_strip]
  rw [d.map_ctors_strip _ fun _ _ => rfl]

theorem projectionsUpTo_strip : d.strip.projectionsUpTo = d.projectionsUpTo := by
  funext j c n
  induction n with
  | zero => rfl
  | succ n ih => simp only [projectionsUpTo, ih, projection_strip]

theorem projections_strip : d.strip.projections = d.projections := by
  funext j c
  simp only [projections, projectionsUpTo_strip]

theorem etaRule_strip : d.strip.etaRule = d.etaRule := by
  funext j c
  simp only [etaRule, uvars_strip, params_strip, typeApp_strip, ctorApp_strip, projections_strip]

/-- The η rules depend only on the stripped block. -/
theorem etaRules_strip : d.strip.etaRules = d.etaRules := by
  simp only [etaRules, largeElim_strip, norig_strip, structCtor_strip, etaRule_strip]

/-- The declared type formers are unchanged by `strip`. -/
theorem take_norig_strip : d.strip.types.take d.strip.norig = d.types.take d.norig := by
  rw [norig_strip, types_strip, ← List.map_take]
  refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
  exact InductiveType.strip_of_container (container_of_take ht)

/-- The constants of the declared type formers are unchanged by `strip`. -/
theorem typeConstants_strip : d.strip.typeConstants = d.typeConstants := by
  simp only [typeConstants, take_norig_strip, uvars_strip]

/-- The constructors of the declared type formers are unchanged by `strip`. -/
theorem filter_ctors_strip :
    d.strip.ctors.filter (·.1 < d.norig) = d.ctors.filter (·.1 < d.norig) := by
  simp only [ctors, types_strip, List.zipIdx_map, List.flatMap_map, List.filter_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun ⟨t, j⟩ hm => ?_
  by_cases hj : j < d.norig
  · have ht := List.mk_mem_zipIdx_iff_getElem?.1 hm
    have hc : t.container = none := by
      have := containerOf_of_lt_norig (decl := d) hj
      simpa [containerOf, ht] using this
    simp [InductiveType.strip_of_container hc]
  · have h0 : ∀ l : List Constructor, l.filter (fun _ => false) = [] := fun l => by
      induction l <;> simp_all [List.filter]
    simp [List.filter_map, Function.comp_def, hj, h0]

theorem ctorType_strip : d.strip.ctorType = d.ctorType := by
  funext j c
  simp only [ctorType, typeName_strip, nparams_strip, uvars_strip]

theorem mem_ctors_strip {j : Nat} {c : Constructor} :
    (j, c) ∈ d.strip.ctors ↔ ∃ t, d.types[j]? = some t ∧ c ∈ t.strip.ctors := by
  rw [mem_ctors, types_strip]
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hc⟩
    exact ⟨t, ht, hc⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨_, ⟨t, ht, rfl⟩, hc⟩

/-- A property of the constructors that does not read the parameter binders of an auxiliary type
former's constructors holds of the stripped block's constructors exactly when it holds of the
block's. -/
theorem forall_ctors_strip (P : Nat × Constructor → Prop)
    (hP : ∀ j c, (d.containerOf j).isSome → (P (j, c.erase) ↔ P (j, c))) :
    (∀ dc ∈ d.strip.ctors, P dc) ↔ ∀ dc ∈ d.ctors, P dc := by
  have hco : ∀ {j : Nat} {t : InductiveType}, d.types[j]? = some t →
      d.containerOf j = t.container := fun ht => by simp [containerOf, ht]
  constructor
  · rintro h ⟨j, c⟩ hc
    obtain ⟨t, ht, hct⟩ := mem_ctors.mp hc
    cases hC : t.container with
    | none =>
      exact h _ (d.mem_ctors_strip.mpr ⟨t, ht, by rwa [InductiveType.strip_of_container hC]⟩)
    | some C =>
      refine (hP j c (by rw [hco ht, hC]; rfl)).mp (h _ (d.mem_ctors_strip.mpr ⟨t, ht, ?_⟩))
      simp only [InductiveType.strip, hC]
      exact List.mem_map_of_mem hct
  · rintro h ⟨j, c'⟩ hc
    obtain ⟨t, ht, hct⟩ := d.mem_ctors_strip.mp hc
    cases hC : t.container with
    | none =>
      rw [InductiveType.strip_of_container hC] at hct
      exact h _ (mem_ctors.mpr ⟨t, ht, hct⟩)
    | some C =>
      simp only [InductiveType.strip, hC] at hct
      obtain ⟨c, hc₀, rfl⟩ := List.mem_map.mp hct
      exact (hP j c (by rw [hco ht, hC]; rfl)).mpr (h _ (mem_ctors.mpr ⟨t, ht, hc₀⟩))

/-- The constants of the declared constructors are unchanged by `strip`. -/
theorem ctorConstants_strip : d.strip.ctorConstants = d.ctorConstants := by
  simp only [ctorConstants, norig_strip, filter_ctors_strip, uvars_strip, ctorType_strip]

/-- The constants of the recursors are unchanged by `strip`. -/
theorem recConstants_strip : d.strip.recConstants = d.recConstants := by
  simp only [recConstants, ntypes_strip, recNameOf_strip, recUvars_strip, recType_strip]

theorem strip_strip : d.strip.strip = d.strip := by
  simp [strip, List.map_map, Function.comp_def, InductiveType.strip_strip]

end InductDecl

/-! ## 6. lean4lean's block standing for a block -/

namespace Expr

theorem eraseV_of_toV {e : Expr} {v : VExpr} (h : toV e = some v) : e.eraseV = v := by
  rw [toV_eq_some.mp h, eraseV_ofV]

theorem eraseV_liftN (n : Nat) : ∀ (e : Expr) (k : Nat), (e.liftN n k).eraseV = e.eraseV.liftN n k
  | .bvar i, k => by
    rw [liftN_bvar]
    show _ = VExpr.bvar (liftVar n i k)
    unfold liftVar
    split <;> simp [eraseV, Nat.add_comm]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp only [liftN, eraseV, VExpr.liftN, eraseV_liftN n f, eraseV_liftN n a]
  | .lam A b, k => by simp only [liftN, eraseV, VExpr.liftN, eraseV_liftN n A, eraseV_liftN n b]
  | .forallE A b, k => by
    simp only [liftN, eraseV, VExpr.liftN, eraseV_liftN n A, eraseV_liftN n b]
  | .letE A v b, k => by
    simp only [liftN, eraseV, VExpr.liftN, eraseV_liftN n A, eraseV_liftN n v, eraseV_liftN n b]
  | .proj _ _ s, k => by simp only [liftN, eraseV, VExpr.liftN, eraseV_liftN n s]

theorem eraseV_instL (ls : List VLevel) : ∀ e : Expr, (e.instL ls).eraseV = e.eraseV.instL ls
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp only [instL, eraseV, VExpr.instL, eraseV_instL ls f, eraseV_instL ls a]
  | .lam A b => by simp only [instL, eraseV, VExpr.instL, eraseV_instL ls A, eraseV_instL ls b]
  | .forallE A b => by
    simp only [instL, eraseV, VExpr.instL, eraseV_instL ls A, eraseV_instL ls b]
  | .letE A v b => by
    simp only [instL, eraseV, VExpr.instL, eraseV_instL ls A, eraseV_instL ls v,
      eraseV_instL ls b]
  | .proj _ _ s => by simp only [instL, eraseV, VExpr.instL, eraseV_instL ls s, VLevel.inst]

theorem eraseV_appN : ∀ (h : Expr) (args : List Expr),
    (h.appN args).eraseV = h.eraseV.appN (args.map eraseV)
  | _, [] => rfl
  | h, a :: as => eraseV_appN (.app h a) as

theorem eraseV_forallTel : ∀ (Δ : List Expr) (B : Expr),
    (forallTel Δ B).eraseV = VExpr.forallTel (Δ.map eraseV) B.eraseV
  | [], _ => rfl
  | A :: Δ, B => by simp [forallTel, eraseV, eraseV_forallTel Δ B]

theorem eraseV_lamTel : ∀ (Δ : List Expr) (b : Expr),
    (lamTel Δ b).eraseV = VExpr.lamTel (Δ.map eraseV) b.eraseV
  | [], _ => rfl
  | A :: Δ, b => by simp [lamTel, eraseV, eraseV_lamTel Δ b]

theorem map_eraseV_bvarsFrom (k : Nat) : ∀ n, (bvarsFrom k n).map eraseV = VExpr.bvarsFrom k n
  | 0 => rfl
  | n + 1 => by simp [bvarsFrom, VExpr.bvarsFrom, eraseV, map_eraseV_bvarsFrom k n]

theorem map_eraseV_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List Expr),
    (liftTel n k Δ).map eraseV = VExpr.liftTel n k (Δ.map eraseV)
  | _, [] => rfl
  | k, A :: Δ => by simp [eraseV_liftN, map_eraseV_liftTel n (k + 1) Δ]

theorem map_eraseV_indepTel : ∀ (k : Nat) (Ms : List Expr),
    (indepTel k Ms).map eraseV = VExpr.indepTel k (Ms.map eraseV)
  | _, [] => rfl
  | k, M :: Ms => by simp [eraseV_liftN, map_eraseV_indepTel (k + 1) Ms]

theorem eraseV_eq_bvar {e : Expr} {i : Nat} : e.eraseV = .bvar i ↔ e = .bvar i := by
  cases e <;> simp [eraseV]

theorem contains_bvar_map_eraseV (l : List Expr) (i : Nat) :
    (l.map eraseV).contains (.bvar i) = l.contains (.bvar i) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩; rwa [eraseV_eq_bvar.mp h] at he
  · intro h; exact ⟨_, h, rfl⟩

end Expr

def FieldKind.eraseV : FieldKind → VFieldKind
  | .nonrecursive => .nonrecursive
  | .recursive xs j is => .recursive (xs.map Expr.eraseV) j (is.map Expr.eraseV)

def Field.eraseV (f : Field) : VField := ⟨f.dom.eraseV, f.type.eraseV, f.level, f.kind.eraseV⟩

def Constructor.eraseV (c : Constructor) : VConstructor :=
  ⟨c.name, c.params.map Expr.eraseV, c.fields.map Field.eraseV, c.ret.map Expr.eraseV⟩

def Container.eraseV (C : Container) : VContainer := ⟨C.name, C.levels, C.args.map Expr.eraseV⟩

def InductiveType.eraseV (t : InductiveType) : VInductiveType :=
  ⟨t.name, t.type.eraseV, t.indices.map Expr.eraseV, t.level, t.ctors.map Constructor.eraseV,
    t.container.map Container.eraseV⟩

/-- **lean4lean's block standing for a block**: every term erased to lean4lean's. -/
def InductDecl.eraseV (d : InductDecl) : VInductDecl :=
  ⟨d.uvars, d.params.map Expr.eraseV, d.types.map InductiveType.eraseV⟩

def Equation.eraseV (df : Equation) : VDefEq :=
  ⟨df.uvars, df.lhs.eraseV, df.rhs.eraseV, df.type.eraseV⟩

/-- A recursive field of the specification's as lean4lean's. -/
def recFieldEraseV : Nat × List Expr × Nat × List Expr → Nat × List VExpr × Nat × List VExpr
  | (p, xs, j, is) => (p, xs.map Expr.eraseV, j, is.map Expr.eraseV)

theorem default_field_eraseV : (default : VField) = Field.eraseV default := rfl

@[simp] theorem Field.dom_eraseV (f : Field) : f.eraseV.dom = f.dom.eraseV := rfl
@[simp] theorem Field.type_eraseV (f : Field) : f.eraseV.type = f.type.eraseV := rfl
@[simp] theorem Field.level_eraseV (f : Field) : f.eraseV.level = f.level := rfl
@[simp] theorem Constructor.name_eraseV (c : Constructor) : c.eraseV.name = c.name := rfl
@[simp] theorem Constructor.params_eraseV (c : Constructor) :
    c.eraseV.params = c.params.map Expr.eraseV := rfl
@[simp] theorem Constructor.fields_eraseV (c : Constructor) :
    c.eraseV.fields = c.fields.map Field.eraseV := rfl
@[simp] theorem Constructor.ret_eraseV (c : Constructor) :
    c.eraseV.ret = c.ret.map Expr.eraseV := rfl
@[simp] theorem InductiveType.name_eraseV (t : InductiveType) : t.eraseV.name = t.name := rfl
@[simp] theorem InductiveType.ctors_eraseV (t : InductiveType) :
    t.eraseV.ctors = t.ctors.map Constructor.eraseV := rfl
@[simp] theorem InductiveType.container_eraseV (t : InductiveType) :
    t.eraseV.container = t.container.map Container.eraseV := rfl

theorem InductDecl.eraseV_ofV (v : VInductDecl) : (InductDecl.ofV v).eraseV = v := by
  have hk : ∀ k : VFieldKind, (FieldKind.ofV k).eraseV = k := by
    intro k; cases k <;> simp [FieldKind.ofV, FieldKind.eraseV, Function.comp_def, Expr.eraseV_ofV]
  have hf : ∀ f : VField, (Field.ofV f).eraseV = f := by
    intro f; simp [Field.ofV, Field.eraseV, Expr.eraseV_ofV, hk]
  have hc : ∀ c : VConstructor, (Constructor.ofV c).eraseV = c := by
    intro c; simp [Constructor.ofV, Constructor.eraseV, Function.comp_def, Expr.eraseV_ofV, hf]
  have hC : ∀ C : VContainer, (Container.ofV C).eraseV = C := by
    intro C; simp [Container.ofV, Container.eraseV, Function.comp_def, Expr.eraseV_ofV]
  have ht : ∀ t : VInductiveType, (InductiveType.ofV t).eraseV = t := by
    intro t
    simp [InductiveType.ofV, InductiveType.eraseV, Function.comp_def, Expr.eraseV_ofV, hc, hC,
      Option.map_map]
  simp [InductDecl.ofV, InductDecl.eraseV, Function.comp_def, Expr.eraseV_ofV, ht]

/-! ### A block whose terms are lean4lean's is lean4lean's block -/

theorem Expr.ofV_eraseV {e : Expr} (h : ∃ v, e = Spec.ofV v) : Spec.ofV e.eraseV = e := by
  obtain ⟨v, rfl⟩ := h
  rw [eraseV_ofV]

theorem map_map_eq_self {α β : Type} {f : α → β} {g : β → α} :
    ∀ {l : List α}, (∀ a ∈ l, g (f a) = a) → (l.map f).map g = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, h a List.mem_cons_self,
      map_map_eq_self fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem Field.ofV_eraseV {f : Field} (hd : ∃ v, f.dom = Spec.ofV v)
    (ht : ∃ v, f.type = Spec.ofV v)
    (hk : ∀ xs j is, f.kind = .recursive xs j is →
      (∀ x ∈ xs, ∃ v, x = Spec.ofV v) ∧ ∀ e ∈ is, ∃ v, e = Spec.ofV v) :
    Field.ofV f.eraseV = f := by
  obtain ⟨dom, type, level, kind⟩ := f
  have h1 := Expr.ofV_eraseV hd
  have h2 := Expr.ofV_eraseV ht
  cases kind with
  | nonrecursive =>
    simp only [Field.ofV, Field.eraseV, FieldKind.eraseV, FieldKind.ofV] at h1 h2 ⊢
    rw [h1, h2]
  | recursive xs j is =>
    obtain ⟨hxs, his⟩ := hk xs j is rfl
    simp only [Field.ofV, Field.eraseV, FieldKind.eraseV, FieldKind.ofV] at h1 h2 ⊢
    rw [h1, h2, map_map_eq_self fun x hx => Expr.ofV_eraseV (hxs x hx),
      map_map_eq_self fun e he => Expr.ofV_eraseV (his e he)]

theorem Constructor.ofV_eraseV {c : Constructor} (hp : ∀ e ∈ c.params, ∃ v, e = Spec.ofV v)
    (hf : ∀ f ∈ c.fields, Field.ofV f.eraseV = f) (hr : ∀ e ∈ c.ret, ∃ v, e = Spec.ofV v) :
    Constructor.ofV c.eraseV = c := by
  obtain ⟨n, ps, fs, rs⟩ := c
  simp only [Constructor.ofV, Constructor.eraseV] at hp hf hr ⊢
  rw [map_map_eq_self fun e he => Expr.ofV_eraseV (hp e he), map_map_eq_self hf,
    map_map_eq_self fun e he => Expr.ofV_eraseV (hr e he)]

theorem InductiveType.ofV_eraseV {t : InductiveType} (hty : ∃ v, t.type = Spec.ofV v)
    (hi : ∀ e ∈ t.indices, ∃ v, e = Spec.ofV v) (hc : ∀ c ∈ t.ctors, Constructor.ofV c.eraseV = c)
    (hC : ∀ C, t.container = some C → ∀ a ∈ C.args, ∃ v, a = Spec.ofV v) :
    InductiveType.ofV t.eraseV = t := by
  obtain ⟨n, ty, is, l, cs, _ | ⟨cn, cl, ca⟩⟩ := t
  · simp only [InductiveType.ofV, InductiveType.eraseV, Option.map_none] at hty hi hc ⊢
    rw [Expr.ofV_eraseV hty, map_map_eq_self fun e he => Expr.ofV_eraseV (hi e he),
      map_map_eq_self hc]
  · have ha := hC _ rfl
    simp only [InductiveType.ofV, InductiveType.eraseV, Option.map_some, Container.eraseV,
      Container.ofV] at hty hi hc ha ⊢
    rw [Expr.ofV_eraseV hty, map_map_eq_self fun e he => Expr.ofV_eraseV (hi e he),
      map_map_eq_self hc, map_map_eq_self fun e he => Expr.ofV_eraseV (ha e he)]

theorem InductDecl.ofV_eraseV {d : InductDecl} (hp : ∀ e ∈ d.params, ∃ v, e = Spec.ofV v)
    (ht : ∀ t ∈ d.types, InductiveType.ofV t.eraseV = t) : InductDecl.ofV d.eraseV = d := by
  obtain ⟨u, ps, ts⟩ := d
  simp only [InductDecl.ofV, InductDecl.eraseV] at hp ht ⊢
  rw [map_map_eq_self fun e he => Expr.ofV_eraseV (hp e he), map_map_eq_self ht]

/-- **A block's stripped form is lean4lean's block** when every term `strip` keeps is
lean4lean's. -/
theorem InductDecl.ofV_eraseV_strip {d : InductDecl} (hp : ∀ e ∈ d.params, ∃ v, e = Spec.ofV v)
    (hty : ∀ t ∈ d.types, t.container = none → ∃ v, t.type = Spec.ofV v)
    (hi : ∀ t ∈ d.types, ∀ e ∈ t.indices, ∃ v, e = Spec.ofV v)
    (hC : ∀ t ∈ d.types, ∀ C, t.container = some C → ∀ a ∈ C.args, ∃ v, a = Spec.ofV v)
    (hcp : ∀ dc ∈ d.ctors, d.containerOf dc.1 = none → ∀ e ∈ dc.2.params, ∃ v, e = Spec.ofV v)
    (hcf : ∀ dc ∈ d.ctors, ∀ f ∈ dc.2.fields, Field.ofV f.eraseV = f)
    (hcr : ∀ dc ∈ d.ctors, ∀ e ∈ dc.2.ret, ∃ v, e = Spec.ofV v) :
    InductDecl.ofV d.strip.eraseV = d.strip := by
  refine InductDecl.ofV_eraseV hp fun t ht => ?_
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht₀
  have hco : d.containerOf j = t₀.container := by simp [InductDecl.containerOf, hj]
  have hmem : ∀ c₀ ∈ t₀.ctors, (j, c₀) ∈ d.ctors := fun c₀ h =>
    InductDecl.mem_ctors.mpr ⟨t₀, hj, h⟩
  refine InductiveType.ofV_eraseV ?_ ?_ ?_ ?_
  · cases hc : t₀.container with
    | none => rw [InductiveType.strip_of_container hc]; exact hty t₀ ht₀ hc
    | some C => simp only [InductiveType.strip, hc]; exact ⟨_, rfl⟩
  · rw [InductiveType.indices_strip]; exact hi t₀ ht₀
  · intro c hc
    cases hcn : t₀.container with
    | none =>
      rw [InductiveType.strip_of_container hcn] at hc
      exact Constructor.ofV_eraseV (hcp _ (hmem c hc) (hco.trans hcn)) (hcf _ (hmem c hc))
        (hcr _ (hmem c hc))
    | some C =>
      simp only [InductiveType.strip, hcn] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      refine Constructor.ofV_eraseV (fun e he => ?_) (hcf _ (hmem c₀ hc₀)) (hcr _ (hmem c₀ hc₀))
      obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
      exact ⟨_, rfl⟩
  · rw [InductiveType.container_strip]; exact hC t₀ ht₀

namespace InductDecl

variable (d : InductDecl)

@[simp] theorem uvars_eraseV : d.eraseV.uvars = d.uvars := rfl
@[simp] theorem params_eraseV : d.eraseV.params = d.params.map Expr.eraseV := rfl
@[simp] theorem types_eraseV : d.eraseV.types = d.types.map InductiveType.eraseV := rfl

theorem nparams_eraseV : d.eraseV.nparams = d.nparams := by
  simp [nparams, VInductDecl.nparams]

theorem ntypes_eraseV : d.eraseV.ntypes = d.ntypes := by simp [ntypes, VInductDecl.ntypes]

theorem norig_eraseV : d.eraseV.norig = d.norig := by
  simp only [norig, VInductDecl.norig, types_eraseV, List.takeWhile_map, List.length_map]
  congr 2
  funext t
  simp [InductiveType.eraseV]

theorem typeNames_eraseV : d.eraseV.typeNames = d.typeNames := by
  simp only [typeNames, VInductDecl.typeNames, norig_eraseV, types_eraseV, ← List.map_take,
    List.map_map]
  rfl

theorem ctors_eraseV : d.eraseV.ctors = d.ctors.map fun p => (p.1, p.2.eraseV) := by
  simp only [ctors, VInductDecl.ctors, types_eraseV, List.zipIdx_map, List.flatMap_map,
    List.map_flatMap, List.map_map]
  congr 1
  funext ⟨t, d⟩
  simp [InductiveType.eraseV, Function.comp_def]

theorem nminors_eraseV : d.eraseV.nminors = d.nminors := by
  simp [nminors, VInductDecl.nminors, ctors_eraseV]

theorem resultLevel_eraseV : d.eraseV.resultLevel = d.resultLevel := by
  obtain ⟨_, _, _ | ⟨_, _⟩⟩ := d <;> rfl

theorem typeName_eraseV (j : Nat) : d.eraseV.typeName j = d.typeName j := by
  simp only [typeName, VInductDecl.typeName, types_eraseV, List.getElem?_map, Option.map_map]
  rfl

theorem containerOf_eraseV (j : Nat) :
    d.eraseV.containerOf j = (d.containerOf j).map Container.eraseV := by
  simp only [containerOf, VInductDecl.containerOf, types_eraseV, List.getElem?_map]
  cases d.types[j]? <;> simp [InductiveType.eraseV]

theorem typeApp_eraseV (j k : Nat) (is : List Expr) :
    d.eraseV.typeApp j k (is.map Expr.eraseV) = (d.typeApp j k is).eraseV := by
  unfold typeApp VInductDecl.typeApp
  rw [containerOf_eraseV]
  cases d.containerOf j <;>
    simp [Container.eraseV, Expr.eraseV_appN, Expr.eraseV, Expr.map_eraseV_bvarsFrom,
      Expr.eraseV_liftN, typeName_eraseV, nparams_eraseV, Function.comp_def]

theorem ctorApp_eraseV (j : Nat) (c : Constructor) (k : Nat) (fs : List Expr) :
    d.eraseV.ctorApp j c.eraseV k (fs.map Expr.eraseV) = (d.ctorApp j c k fs).eraseV := by
  unfold ctorApp VInductDecl.ctorApp
  rw [containerOf_eraseV]
  cases d.containerOf j <;>
    simp [Container.eraseV, Constructor.eraseV, Expr.eraseV_appN, Expr.eraseV,
      Expr.map_eraseV_bvarsFrom, Expr.eraseV_liftN, nparams_eraseV, Function.comp_def]

theorem recNameOf_eraseV (j : Nat) : d.eraseV.recNameOf j = d.recNameOf j := by
  simp [recNameOf, VInductDecl.recNameOf, norig_eraseV, typeName_eraseV]

theorem indicesOf_eraseV (j : Nat) :
    d.eraseV.indicesOf j = (d.indicesOf j).map Expr.eraseV := by
  simp only [indicesOf, VInductDecl.indicesOf, types_eraseV, List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem ctorType_eraseV (j : Nat) (c : Constructor) :
    d.eraseV.ctorType j c.eraseV = (d.ctorType j c).eraseV := by
  simp [ctorType, VInductDecl.ctorType, Expr.eraseV_forallTel, Expr.eraseV_appN,
    Constructor.eraseV, Field.eraseV, Expr.eraseV, Expr.map_eraseV_bvarsFrom, typeName_eraseV,
    nparams_eraseV, Function.comp_def]

theorem recFields_eraseV (fs : List Field) :
    VInductDecl.recFields (fs.map Field.eraseV) = (recFields fs).map recFieldEraseV := by
  simp only [recFields, VInductDecl.recFields, List.zipIdx_map, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext ⟨⟨_, _, _, k⟩, _⟩
  cases k <;> rfl

theorem fieldsInRet_eraseV (c : Constructor) :
    VInductDecl.fieldsInRet c.eraseV = fieldsInRet c := by
  simp only [fieldsInRet, VInductDecl.fieldsInRet, Constructor.eraseV, List.zipIdx_map,
    List.all_map, List.length_map, Expr.contains_bvar_map_eraseV]
  rfl

theorem largeElim_eraseV : d.eraseV.largeElim = d.largeElim := by
  unfold largeElim VInductDecl.largeElim
  rw [resultLevel_eraseV]
  obtain ⟨_, _, _ | ⟨⟨_, _, _, _, _ | ⟨c, _ | ⟨_, _⟩⟩, _⟩, _ | ⟨_, _⟩⟩⟩ := d <;>
    simp [InductiveType.eraseV, fieldsInRet_eraseV]

theorem recUvars_eraseV : d.eraseV.recUvars = d.recUvars := by
  simp [recUvars, VInductDecl.recUvars, largeElim_eraseV]

theorem blockLevels_eraseV : d.eraseV.blockLevels = d.blockLevels := by
  simp [blockLevels, VInductDecl.blockLevels, largeElim_eraseV]

theorem toRec_eraseV (e : Expr) : d.eraseV.toRec e.eraseV = (d.toRec e).eraseV := by
  simp [toRec, VInductDecl.toRec, blockLevels_eraseV, Expr.eraseV_instL]

theorem elimSort_eraseV : d.eraseV.elimSort = d.elimSort.eraseV := by
  unfold elimSort VInductDecl.elimSort
  rw [largeElim_eraseV]
  split <;> rfl

theorem recConst_eraseV (j : Nat) : d.eraseV.recConst j = (d.recConst j).eraseV := by
  simp [recConst, VInductDecl.recConst, recNameOf_eraseV, recUvars_eraseV, Expr.eraseV]

section Constructions

/-- Push the erasure through the constructions. -/
local macro "push_eraseV" : tactic => `(tactic| simp only [Expr.eraseV_forallTel,
  Expr.eraseV_lamTel, Expr.eraseV_appN, Expr.eraseV_liftN, Expr.eraseV_instL,
  Expr.map_eraseV_bvarsFrom, Expr.map_eraseV_liftTel, Expr.map_eraseV_indepTel, List.map_map,
  List.map_append, List.map_cons, List.map_nil, List.length_map, List.length_append,
  Function.comp_def, Expr.eraseV, ← typeApp_eraseV, ← ctorApp_eraseV, ← toRec_eraseV,
  ntypes_eraseV, nminors_eraseV, nparams_eraseV, params_eraseV, elimSort_eraseV,
  recConst_eraseV, typeName_eraseV, indicesOf_eraseV, recFields_eraseV, uvars_eraseV,
  recUvars_eraseV, Field.type_eraseV, Field.dom_eraseV, Field.level_eraseV,
  Constructor.fields_eraseV, Constructor.ret_eraseV, Constructor.params_eraseV,
  Constructor.name_eraseV])

theorem motiveType_eraseV (j : Nat) : d.eraseV.motiveType j = (d.motiveType j).eraseV := by
  simp only [motiveType, VInductDecl.motiveType]
  push_eraseV

theorem motives_eraseV : d.eraseV.motives = d.motives.map Expr.eraseV := by
  have h : d.eraseV.motiveType = fun j => (d.motiveType j).eraseV := funext (motiveType_eraseV d)
  simp only [motives, VInductDecl.motives, h]
  push_eraseV

theorem ihType_eraseV (nf : Nat) (r : Nat × List Expr × Nat × List Expr) :
    d.eraseV.ihType nf (recFieldEraseV r) = (d.ihType nf r).eraseV := by
  obtain ⟨p, xs, j, is⟩ := r
  simp only [recFieldEraseV, ihType, VInductDecl.ihType]
  push_eraseV

theorem minorType_eraseV (j : Nat) (c : Constructor) :
    d.eraseV.minorType j c.eraseV = (d.minorType j c).eraseV := by
  simp only [minorType, VInductDecl.minorType]
  push_eraseV
  simp only [ihType_eraseV]

theorem minors_eraseV : d.eraseV.minors = d.minors.map Expr.eraseV := by
  simp only [minors, VInductDecl.minors, ctors_eraseV, List.map_map, Function.comp_def,
    minorType_eraseV]
  push_eraseV

theorem recType_eraseV (j : Nat) : d.eraseV.recType j = (d.recType j).eraseV := by
  simp only [recType, VInductDecl.recType, motives_eraseV, minors_eraseV]
  push_eraseV

theorem ruleBinders_eraseV (c : Constructor) :
    d.eraseV.ruleBinders c.eraseV = (d.ruleBinders c).map Expr.eraseV := by
  simp only [ruleBinders, VInductDecl.ruleBinders, motives_eraseV, minors_eraseV]
  push_eraseV

theorem recHead_eraseV (nf n j : Nat) : d.eraseV.recHead nf n j = (d.recHead nf n j).eraseV := by
  simp only [recHead, VInductDecl.recHead]
  push_eraseV

theorem ihValue_eraseV (nf : Nat) (r : Nat × List Expr × Nat × List Expr) :
    d.eraseV.ihValue nf (recFieldEraseV r) = (d.ihValue nf r).eraseV := by
  obtain ⟨p, xs, j, is⟩ := r
  simp only [recFieldEraseV, ihValue, VInductDecl.ihValue, recHead_eraseV]
  push_eraseV

theorem ruleCtorApp_eraseV (j : Nat) (c : Constructor) :
    d.eraseV.ruleCtorApp j c.eraseV = (d.ruleCtorApp j c).eraseV := by
  simp only [ruleCtorApp, VInductDecl.ruleCtorApp]
  push_eraseV

theorem ruleRet_eraseV (c : Constructor) :
    d.eraseV.ruleRet c.eraseV = (d.ruleRet c).map Expr.eraseV := by
  simp only [ruleRet, VInductDecl.ruleRet]
  push_eraseV

theorem iotaRule_eraseV (m j : Nat) (c : Constructor) :
    d.eraseV.iotaRule m j c.eraseV = (d.iotaRule m j c).eraseV := by
  simp only [iotaRule, VInductDecl.iotaRule, Equation.eraseV, ruleBinders_eraseV, recHead_eraseV,
    ruleRet_eraseV, ruleCtorApp_eraseV]
  push_eraseV
  simp only [ihValue_eraseV]

theorem iotaRules_eraseV : d.eraseV.iotaRules = d.iotaRules.map Equation.eraseV := by
  simp only [iotaRules, VInductDecl.iotaRules, ctors_eraseV, List.mapIdx_eq_zipIdx_map,
    List.zipIdx_map, List.map_map]
  congr 1
  funext ⟨⟨j, c⟩, m⟩
  exact iotaRule_eraseV d m j c

theorem typeConstants_eraseV :
    d.eraseV.typeConstants = d.typeConstants.map fun c => (c.1, ⟨c.2.1, c.2.2.eraseV⟩) := by
  simp only [typeConstants, VInductDecl.typeConstants, norig_eraseV, types_eraseV,
    ← List.map_take, List.map_map]
  rfl

theorem ctorConstants_eraseV :
    d.eraseV.ctorConstants = d.ctorConstants.map fun c => (c.1, ⟨c.2.1, c.2.2.eraseV⟩) := by
  simp only [ctorConstants, VInductDecl.ctorConstants, norig_eraseV, ctors_eraseV,
    List.filter_map, List.map_map]
  congr 1
  · funext ⟨j, c⟩
    simp [ctorType_eraseV]

theorem recConstants_eraseV :
    d.eraseV.recConstants = d.recConstants.map fun c => (c.1, ⟨c.2.1, c.2.2.eraseV⟩) := by
  simp only [recConstants, VInductDecl.recConstants, ntypes_eraseV, List.map_map]
  congr 1
  funext j
  simp [recNameOf_eraseV, recUvars_eraseV, recType_eraseV]

end Constructions

end InductDecl

end Mettapedia.Languages.Lean.Spec
