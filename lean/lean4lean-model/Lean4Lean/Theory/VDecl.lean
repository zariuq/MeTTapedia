module

public import Lean4Lean.Theory.VEnv

@[expose] public section

namespace Lean4Lean

structure VConstVal extends VConstant where
  name : Name

structure VDefVal extends VConstVal where
  value : VExpr

def VDefVal.toDefEq (v : VDefVal) : VDefEq :=
  ⟨v.uvars, .const v.name (VLevel.params v.uvars), v.value, v.type⟩

/-- How a constructor field's domain is read: `recursive xs j is` when the domain is definitionally
`∀ xs, I params is` for the `j`-th type former `I` of the block, `nonrecursive` when it is
definitionally a type in which no type former of the block occurs. -/
inductive VFieldKind where
  | nonrecursive
  | recursive (xs : List VExpr) (j : Nat) (is : List VExpr)
  deriving Inhabited

/-- A constructor field: its domain as the constructor's type declares it, its type (the domain
with its annotations such as default values removed, which is what the recursor binds), the
level of the sort its type lies in, and how it is read. -/
structure VField where
  dom : VExpr
  type : VExpr
  level : VLevel
  kind : VFieldKind
  deriving Inhabited

/-- A constructor, whose type is `∀ params fields, I params ret` (`VInductDecl.ctorType`). -/
structure VConstructor where
  name : Name
  /-- its parameter binders, definitionally equal to the block's -/
  params : List VExpr
  fields : List VField
  /-- the indices of its result type -/
  ret : List VExpr

/-- An inductive type former of an earlier block at universe arguments and parameters, which
an auxiliary type former of a nested block stands for. The parameters lie in the context of the
block's parameters. -/
structure VContainer where
  name : Name
  levels : List VLevel
  args : List VExpr

/-- A type former: its declared type, which is definitionally `∀ params indices, Sort level`,
and its constructors. An auxiliary type former of a nested block has a container, and its
constructors are the container's. -/
structure VInductiveType where
  name : Name
  type : VExpr
  indices : List VExpr
  level : VLevel
  ctors : List VConstructor
  container : Option VContainer := none

/-- A block of mutual inductive types sharing a parameter telescope: the declared type formers,
then the auxiliary type formers of its nested occurrences. -/
structure VInductDecl where
  uvars : Nat
  params : List VExpr
  types : List VInductiveType

inductive VDecl where
  | axiom (_ : VConstVal)
  | def (_ : VDefVal)
  | opaque (_ : VDefVal)
  | example (_ : VDefVal)
  | quot
  | induct (_ : VInductDecl)
  | mutualDef (_ : List VDefVal)
