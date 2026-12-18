module

public import Mettapedia.Languages.Lean.Spec.NestedExpansion
public import Mettapedia.Languages.Lean.Spec.Inductive

/-!
# Restoring the meanings of nested families

The expansion records one specialization for each copied family.
Its temporary type and constructors take the parameters of the
surrounding block. Their public meanings take the saved arguments
of the container instead. Indices and fields follow that prefix.

Depth counts the local binders above the block parameters. A saved
argument is lifted by that depth and receives the levels of the
current occurrence, including the shift below a recursor universe.
A short spine keeps its unresolved head. It cannot masquerade as
the completed specialization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr

namespace Expansion

variable (p : Expansion)

def originals : Nat := p.auxiliary.ntypes - p.copies.length

def copyAt (j : Nat) : Option Copy :=
  if j < p.originals then none else p.copies[j - p.originals]?

def containerAt (j : Nat) : Option Container := (p.copyAt j).map Copy.container

def constructorName (j : Nat) (c : Constructor) : Name :=
  match p.copyAt j with
  | none => c.name
  | some info => info.ctors[Block.ctorIdx p.auxiliary j c]?.getD c.name

def recursorName (j : Nat) : Name :=
  if j < p.originals then recName (p.auxiliary.typeName j)
  else .str (p.auxiliary.typeName 0) s!"rec_{j - p.originals + 1}"

structure Image where
  name : Name
  container : Option Container

def typeImage (j : Nat) (n : Name) : Image :=
  match p.containerAt j with
  | none => ⟨n,none⟩
  | some C => ⟨C.name,some C⟩

def constructorImage (j : Nat) (c : Constructor) : Image :=
  ⟨p.constructorName j c,p.containerAt j⟩

def images : List (Name × Image) :=
  let d := p.auxiliary
  d.types.zipIdx.map (fun (t,j) => (t.name,p.typeImage j t.name)) ++
    d.ctors.map (fun (j,c) => (c.name,p.constructorImage j c)) ++
    (List.range d.ntypes).map (fun j => (d.recNameOf j,⟨p.recursorName j,none⟩))

def image (n : Name) : Option Image :=
  (p.images.find? fun pair => nameEqB pair.1 n).map Prod.snd

/-- An occurrence is restored at its actual universe arguments. -/
def replace (k : Nat) (n : Name) (us : List VLevel) (xs : List Expr) : Expr :=
  match p.image n with
  | none => appN (.const n us) xs
  | some ⟨target,none⟩ => appN (.const target us) xs
  | some ⟨target,some C⟩ =>
    if xs.length < p.auxiliary.nparams then appN (.const n us) xs
    else appN (.const target (C.levels.map (VLevel.inst us)))
      ((C.args.map fun a => (a.instL us).liftN k) ++ xs.drop p.auxiliary.nparams)

/-- The accumulator contains the already restored operands, in order.
Only the head of the completed spine can change the parameter prefix. -/
def spine : Nat → Expr → List Expr → Expr
  | k,.app f a,xs => spine k f (spine k a [] :: xs)
  | k,.const n us,xs => p.replace k n us xs
  | k,.lam A body,xs => appN (.lam (spine k A []) (spine (k+1) body [])) xs
  | k,.forallE A body,xs => appN (.forallE (spine k A []) (spine (k+1) body [])) xs
  | k,.letE A v body,xs =>
    appN (.letE (spine k A []) (spine k v []) (spine (k+1) body [])) xs
  | k,.proj n i t,xs => appN (.proj n i (spine k t [])) xs
  | _,t,xs => appN t xs
termination_by structural _ t _ => t

end Expansion

variable (p : Expansion)

def restoreExpr (k : Nat) (t : Expr) : Expr := p.spine k t []

def restoreTel : Nat → List Expr → List Expr
  | _,[] => []
  | k,t :: ts => restoreExpr p k t :: restoreTel (k+1) ts

/-- The parameter binders of a constructor or recursor precede the
local telescope and keep their original domains. -/
def restoreForall (t : Expr) : Expr :=
  match peelForall p.auxiliary.nparams t with
  | none => t
  | some (params,body) => forallTel params (restoreExpr p 0 body)

def restoreLambda (t : Expr) : Expr :=
  match peelLam p.auxiliary.nparams t with
  | none => t
  | some (params,body) => lamTel params (restoreExpr p 0 body)

def restoreField (k : Nat) (f : Field) : Field :=
  { f with
    dom := restoreExpr p k f.dom
    type := restoreExpr p k f.type
    kind := match f.kind with
      | .nonrecursive => .nonrecursive
      | .recursive xs j indices =>
        .recursive (restoreTel p k xs) j (indices.map (restoreExpr p (k + xs.length))) }

def restoreCtor (j : Nat) (c : Constructor) : Constructor :=
  { c with
    name := p.constructorName j c
    fields := c.fields.mapIdx (restoreField p)
    ret := c.ret.map (restoreExpr p c.fields.length) }

def restoreType (j : Nat) (t : InductiveType) : InductiveType :=
  { t with
    indices := restoreTel p 0 t.indices
    ctors := t.ctors.map (restoreCtor p j)
    container := p.containerAt j }

/-- The specialized copy remains a motive of the block. The ordinary
record generator exports only its recursor. -/
def restore : InductDecl :=
  { p.auxiliary with types := p.auxiliary.types.mapIdx (restoreType p) }

end Mettapedia.Languages.Lean.Spec.Nested
