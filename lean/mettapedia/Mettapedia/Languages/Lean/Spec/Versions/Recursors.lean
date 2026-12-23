module

public import Mettapedia.Languages.Lean.Spec.Versions.Features

/-!
# Recursors from a choice of elimination

The shared part of a recursor's type and computation is a telescope
of parameters, motives and minors. A recursive field gives both an
induction hypothesis in a minor and a recursive call on its right
side. The binder walk is the same in these two cases, with additional
minor binders in scope only at the call.

An inferred choice recovers the earlier recursor records. In a
declaration with explicit permissions, the same construction takes
the requested target sort and omits the rules for small elimination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

namespace Recursors

variable (d : InductDecl)

structure Policy where
  large : Bool
  k : Bool
  computes : Bool

def inferred : Policy := ⟨d.largeElim,Block.kTarget d,true⟩
def declared (a : Features) : Policy := ⟨a.large,a.k,a.large⟩

namespace Policy

variable (q : Policy)

def arity : Nat := if q.large then d.uvars + 1 else d.uvars

def levels : List VLevel :=
  if q.large then (List.range d.uvars).map fun i => .param (i + 1)
  else VLevel.params d.uvars

def liftLevels (e : Expr) := e.instL (q.levels d)

def target : Expr := if q.large then .sort (.param 0) else .sort .zero

def motive (j : Nat) : Expr :=
  let is := (d.indicesOf j).map (q.liftLevels d)
  let subject := d.typeApp j is.length (bvarsFrom 0 is.length)
  forallTel is (.forallE (q.liftLevels d subject) q.target)

def motives : List Expr := indepTel 0 ((List.range d.ntypes).map (q.motive d))

def head (j shift : Nat) : Expr :=
  let recursor := Expr.const (d.recNameOf j) (VLevel.params (q.arity d))
  recursor.appN (bvarsFrom (shift + d.nminors + d.ntypes) d.nparams ++
    bvarsFrom (shift + d.nminors) d.ntypes ++ bvarsFrom shift d.nminors)

/-- The binders and indices of a recursive field serve twice. -/
def recursiveField (call : Bool) (nf : Nat) : Nat × List Expr × Nat × List Expr → Expr
  | (p,xs,j,is) =>
    let width := if call then d.ntypes + d.nminors else d.ntypes
    let tel := xs.map (q.liftLevels d)
    let nx := tel.length
    let binders := liftTel (nf - p) 0 (liftTel width p tel)
    let indices := (is.map (q.liftLevels d)).map fun e =>
      (e.liftN width (nx + p)).liftN (nf - p) nx
    let lhs := if call then q.head d j (nx + nf) else .bvar (nx + nf + (d.ntypes - 1 - j))
    let obj := appN (.bvar (nx + (nf - 1 - p))) (bvarsFrom 0 nx)
    let body := Expr.app (lhs.appN indices) obj
    if call then lamTel binders body else forallTel binders body

def minor (j : Nat) (c : Constructor) : Expr :=
  let nf := c.fields.length
  let fields := liftTel d.ntypes 0 (c.fields.map fun f => q.liftLevels d f.type)
  let positions := InductDecl.recFields c.fields
  let r := positions.length
  let ihs := indepTel 0 (positions.map (q.recursiveField d false nf))
  let indices := (c.ret.map (q.liftLevels d)).map fun e => (e.liftN d.ntypes nf).liftN r
  let obj := d.ctorApp j c (r + nf + d.ntypes) (bvarsFrom r nf)
  let atResult := appN (.bvar (r + nf + (d.ntypes - 1 - j))) indices
  forallTel (fields ++ ihs) (.app atResult (q.liftLevels d obj))

def prefixTel : List Expr :=
  d.params.map (q.liftLevels d) ++ q.motives d ++
    indepTel 0 (d.ctors.map fun (j,c) => q.minor d j c)

def signature (j : Nat) : Expr :=
  let is := (d.indicesOf j).map (q.liftLevels d)
  let ni := is.length
  let obj := d.typeApp j (ni + d.nminors + d.ntypes) (bvarsFrom 0 ni)
  let family := Expr.bvar (1 + ni + d.nminors + (d.ntypes - 1 - j))
  forallTel (q.prefixTel d ++ liftTel (d.ntypes + d.nminors) 0 is)
    (.forallE (q.liftLevels d obj) (.app (family.appN (bvarsFrom 1 ni)) (.bvar 0)))

def rhs (m : Nat) (c : Constructor) : Expr :=
  let nf := c.fields.length
  let fs := liftTel (d.ntypes + d.nminors) 0 (c.fields.map fun f => q.liftLevels d f.type)
  let ihs := (InductDecl.recFields c.fields).map (q.recursiveField d true nf)
  lamTel (q.prefixTel d ++ fs)
    (appN (.bvar (nf + (d.nminors - 1 - m))) (bvarsFrom 0 nf ++ ihs))

def rules (j : Nat) : List RecRule :=
  if q.computes then
    (d.ctors.zipIdx.filter fun p => decide (p.1.1 = j)).map fun p =>
      ⟨p.1.2.name,p.1.2.fields.length,q.rhs d p.2 p.1.2⟩
  else []

def record (unsafeFlag : Bool) (j : Nat) : ConstInfo :=
  .recInfo (d.recNameOf j) (q.arity d) (q.signature d j) d.typeNames d.nparams
    (d.indicesOf j).length d.ntypes d.nminors (q.rules d j) q.k unsafeFlag

end Policy

theorem recursiveField_ih (nf : Nat) :
    (inferred d).recursiveField d false nf = d.ihType nf := by
  funext pos
  rcases pos with ⟨p,xs,j,is⟩
  rfl

theorem recursiveField_call (nf : Nat) :
    (inferred d).recursiveField d true nf = d.ihValue nf := by
  funext pos
  rcases pos with ⟨p,xs,j,is⟩
  rfl

theorem minor_eq (j : Nat) (c : Constructor) :
    (inferred d).minor d j c = d.minorType j c := by
  unfold Policy.minor
  rw [forallTel_append,recursiveField_ih]
  rfl

theorem prefix_eq :
    (inferred d).prefixTel d = d.params.map d.toRec ++ d.motives ++ d.minors := by
  unfold Policy.prefixTel
  simp only [minor_eq]
  rfl

theorem signature_eq (j : Nat) :
    (inferred d).signature d j = d.recType j := by
  simp only [Policy.signature,prefix_eq,forallTel_append]
  rfl

theorem rhs_eq (m j : Nat) (c : Constructor) :
    (inferred d).rhs d m c = (d.iotaRule m j c).rhs := by
  simp only [Policy.rhs,prefix_eq,recursiveField_call]
  rfl

theorem rules_eq (j : Nat) : (inferred d).rules d j = Block.recRules d j := by
  have compute : (inferred d).computes = true := rfl
  simp only [Policy.rules, compute, ite_true, Block.recRules,rhs_eq d _ j]

theorem record_eq (unsafeFlag : Bool) (j : Nat) :
    (inferred d).record d unsafeFlag j = Block.recInfo d unsafeFlag j := by
  rw [Policy.record,signature_eq,rules_eq]
  rfl

theorem small_has_no_rules {a : Features} (small : a.large = false) (j : Nat) :
    (declared a).rules d j = [] := by simp [Policy.rules,declared,small]

theorem same_arity_iff (a : Features) :
    (declared a).arity d = d.recUvars ↔ a.large = d.largeElim := by
  unfold Policy.arity declared InductDecl.recUvars
  cases a.large <;> cases d.largeElim <;> simp

theorem large_transport {a : Features} (large : d.largeElim = true) (target : a.large = true)
    (k : a.k = Block.kTarget d) (unsafeFlag : Bool) (j : Nat) :
    (declared a).record d unsafeFlag j = Block.recInfo d unsafeFlag j := by
  have same : declared a = inferred d := by simp [declared,inferred,target,large,k]
  rw [same,record_eq]

def generate (d : InductDecl) (v : Revision) (input : Option (List Features))
    (unsafeFlag : Bool) : Option (List ConstInfo) := do
  let flags ← Features.select v d input
  let first :: _ := flags | none
  let q := match v with
    | .v436 => inferred d
    | .v438 => declared first
  return (List.range d.ntypes).map (q.record d unsafeFlag)

theorem generate_legacy (existsType : d.types ≠ []) (unsafeFlag : Bool) :
    generate d .v436 none unsafeFlag =
      some ((List.range d.ntypes).map (Block.recInfo d unsafeFlag)) := by
  have eq := funext (record_eq d unsafeFlag)
  unfold generate
  simp only [Features.select,Option.bind_eq_bind,Option.bind_some,eq]
  generalize d.types = types at existsType ⊢
  cases types with
  | nil => contradiction
  | cons => rfl

theorem generate_declared (a : Features) (more : List Features) (unsafeFlag : Bool)
    (valid : Features.Declared d (a :: more)) :
    generate d .v438 (some (a :: more)) unsafeFlag =
      some ((List.range d.ntypes).map ((declared a).record d unsafeFlag)) := by
  have declaredRun : Features.select .v438 d (some (a::more)) = some (a::more) :=
    Features.select_iff.mpr (Or.inr ⟨rfl,rfl,valid⟩)
  rw [generate,declaredRun]
  rfl

end Recursors

end Mettapedia.Languages.Lean.Spec
