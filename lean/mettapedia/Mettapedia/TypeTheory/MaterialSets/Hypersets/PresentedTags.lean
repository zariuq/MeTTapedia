module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.NaturalAlgebraRepresentation
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedSubtypes
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.LabelledDependentProducts

/-!
# Material constructor tags and disjoint alternatives

Constructor numbers use finite ordinal graphs. Binary alternatives use a
dependent sum over the two distinct ordinals, so coincident left and right
payloads do not collapse the branch. All operations stay at the original
graph bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType

open NaturalOrdinalModel NaturalAlgebraRepresentation

universe u

noncomputable def ordinals : PresentedType (ULift.{u} Nat) where
  graph := AccessiblePointedGraph.sup fun n : ULift.{u} Nat => NaturalOrdinalModel.graph n.down
  decode := naturalEquivalence.symm.trans Equiv.ulift.symm

theorem ordinals_value (n : Nat) : ordinals.{u}.value ⟨n⟩ = ordinal n :=
  naturalEquivalence_ordinal n

noncomputable def tags (n : Nat) : PresentedType (ULift.{u} (Fin n)) :=
  (ordinals.restrict fun i => i.down < n).relabel {
    toFun i := ⟨⟨i.val.down, i.property⟩⟩
    invFun i := ⟨⟨i.down.val⟩, i.down.isLt⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem tags_value (n : Nat) (i : Fin n) : (tags.{u} n).value ⟨i⟩ = ordinal i.val :=
  ordinals_value i.val

noncomputable def bits : PresentedType (ULift.{u} Bool) :=
  (tags 2).relabel (Equiv.ulift.trans (finTwoEquiv.trans Equiv.ulift.symm))

def noPosition : PresentedType PEmpty.{u+1} :=
  empty.relabel {
    toFun x := x.down.elim
    invFun x := x.elim
    left_inv x := x.down.elim
    right_inv x := x.elim }

def onePosition : PresentedType PUnit.{u+1} :=
  unit.relabel {
    toFun _ := .unit
    invFun _ := ⟨.unit⟩
    left_inv _ := rfl
    right_inv _ := rfl }

variable {A B : Type u}

def side (A B : Type u) : ULift.{u} Bool → Type u
  | ⟨false⟩ => A
  | ⟨true⟩ => B

def alternatives : (Σ i, side A B i) ≃ A ⊕ B where
  toFun
    | ⟨⟨false⟩, a⟩ => .inl a
    | ⟨⟨true⟩, b⟩ => .inr b
  invFun
    | .inl a => ⟨⟨false⟩, a⟩
    | .inr b => ⟨⟨true⟩, b⟩
  left_inv x := by rcases x with ⟨⟨_ | _⟩, x⟩ <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable def coproduct (L : PresentedType A) (R : PresentedType B) :
    PresentedType (A ⊕ B) :=
  (sum (B := side A B) bits (fun i => by rcases i with ⟨_ | _⟩; exact L; exact R)).relabel
    alternatives

theorem opposite_sides_distinct (L : PresentedType A) (R : PresentedType B) (a : A) (b : B) :
    (coproduct L R).value (.inl a) ≠ (coproduct L R).value (.inr b) :=
  fun h => by cases (coproduct L R).value_injective h

end Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType
