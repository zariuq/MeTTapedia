module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyIndexValues
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMaterial

/-!
# Deriving indexed material polynomials from constructor syntax

Interpret the ordinary domains, retain the bound data
and evaluate every child and result index in its own scope. The
inputs are the parameter and type-code interpretations. The children
and their positions are determined by the declared fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths
open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u v

variable {p n : ℕ} {axes : List (Axis p)} {Γ : Context p n}

/-- The nonrecursive payload, what it presents, and the part read
by later fields or by the result index. -/
structure Piece (I : Type u) (q : Shape) (R : Type v) where
  data : Type u
  description : Field.Description I q data
  atoms : Field.Atoms description
  project : data → R

namespace Piece

variable {I : Type u} {R : Type v} {S : Type u} {q r : Shape}

noncomputable def plain {b : Base.{u} p} (e : Values b Γ) (a : Domain Γ) :
    Piece I .data (a.slot.Value b) :=
  ⟨(a.atEnv e).carrier, .data _, (a.atEnv e).material, a.expose e⟩

def child (i : I) : Piece I .child PUnit.{u+1} :=
  ⟨PUnit, .child i, PUnit.unit, fun _ => PUnit.unit⟩

def finalIndex (i : I) : Piece I .data I :=
  ⟨PUnit, .data _, PresentedType.onePosition, fun _ => i⟩

variable {A : Type u} {D : A → Type u}

def productDescription (f : ∀ a, Field.Description I q (D a)) :
    Field.Description I q.pointwise ((a : A) → D a) := by
  cases q with
  | data => exact .data _
  | _ => exact .each f

def productAtoms (domain : PresentedType A) (f : ∀ a, Field.Description I q (D a))
    (d : ∀ a, Field.Atoms (f a)) : Field.Atoms (productDescription f) := by
  cases q with
  | data => exact domain.product fun a => Field.payload (f a) (d a)
  | _ => exact ⟨domain,d⟩

def sumDescription (a : Field.Description I q A)
    (b : ∀ i, Field.Description I r (D i)) :
    Field.Description I (q.join r) (Sigma D) := by
  cases q <;> cases r <;> first | exact .split a b | exact .data _

def sumAtoms (a : Field.Description I q A) (b : ∀ i, Field.Description I r (D i))
    (l : Field.Atoms a) (u : ∀ i, Field.Atoms (b i)) :
    Field.Atoms (sumDescription a b) := by
  cases q <;> cases r <;>
    first | exact ⟨l,u⟩ | exact (Field.payload a l).sum fun i => Field.payload (b i) (u i)

def function (domain : PresentedType A) (f : A → Piece I q S) :
    Piece I q.pointwise PUnit.{u+1} :=
  ⟨(a : A) → (f a).data,productDescription (fun a => (f a).description),
    productAtoms domain _ (fun a => (f a).atoms), fun _ => PUnit.unit⟩

def sequence (l : Piece I q S) (f : l.data → Piece I r R) :
    Piece I (q.join r) R :=
  ⟨Σ a, (f a).data, sumDescription l.description (fun a => (f a).description),
    sumAtoms _ _ l.atoms (fun a => (f a).atoms), fun ⟨a,b⟩ => (f a).project b⟩

def paired {S T : Type u} (l : Piece I q S) (f : l.data → Piece I r T) :
    Piece I (q.join r) (S × T) :=
  ⟨Σ x, (f x).data, sumDescription l.description (fun x => (f x).description),
    sumAtoms _ _ l.atoms (fun x => (f x).atoms),
    fun ⟨x,y⟩ => (l.project x,(f x).project y)⟩

end Piece

noncomputable def Argument.describe (b : Base.{u} p) :
    {n : ℕ} → {Γ : Context p n} → {j : Slot p} → Values b Γ → (a : Argument axes Γ j) →
      Piece (Indices b axes) a.shape (j.Value b)
  | _,_,_,e,.plain a => .plain e a
  | _,_,_,e,.recursive t => .child (t.run e)
  | _,_,_,e,.each a f => .function ((a.atEnv e).material) fun x =>
      f.describe b (extendValues e (a.expose e x))
  | _,_,_,e,.pair a f =>
    let l := a.describe b e
    .paired l fun x => f.describe b (extendValues e (l.project x))

noncomputable def Row.describe (b : Base.{u} p) :
    {n : ℕ} → {Γ : Context p n} → Values b Γ → (t : Row axes Γ) →
      Piece (Indices b axes) (Shape.group t.shapes) (Indices b axes)
  | _,_,e,.endAt t => .finalIndex (t.run e)
  | _,_,e,.bind a f =>
    let l := a.describe b e
    .sequence l fun x => f.describe b (extendValues e (l.project x))

/-- The selected constructor number and its original scoped row. -/
abbrev Rows {p : ℕ} (roles : Roles p) (axes : List (Axis p)) (count : ℕ) := Fin count → Row axes roles.context

namespace Rows

variable {roles : Roles p} {count : ℕ} (d : Rows roles axes count)

def plan (tag : Fin count) := Shape.group (d tag).shapes

noncomputable def piece (b : Base.{u} p) (tag : Fin count) :=
  (d tag).describe b (available roles b)

noncomputable def family :
    Field.Family (fun b : Base.{u} p => Indices b axes) (Fin count) (plan d) where
  Data b tag := (piece d b tag).data
  fields b tag := (piece d b tag).description
  result b tag := (piece d b tag).project

noncomputable def material : (family.{u} d).Material id where
  indices b := indices b axes
  tags := PresentedType.tags count
  atoms b tag := (piece d b tag).atoms

noncomputable def carrier (b : Base.{u} p) (i : Indices b axes) :=
  (material d).fixed b i

theorem index_iff {b : Base.{u} p} {i : Indices b axes}
    (x : (family d).polynomial.Fix b i) (j : Indices b axes) :
    (carrier d b i).value x ∈ (carrier d b j).carrier ↔ i = j :=
  (material d).index_iff (b := b) x j

theorem node_iff (b : Base.{u} p) (i : Indices b axes) (t : Fin count)
    (a : (piece d b t).data) :
    ((material d).offers b).value ⟨⟨t⟩,a⟩ ∈ ((material d).nodes b i).carrier ↔
      (piece d b t).project a = i :=
  (material d).node_mem_iff b i _

end Rows

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
