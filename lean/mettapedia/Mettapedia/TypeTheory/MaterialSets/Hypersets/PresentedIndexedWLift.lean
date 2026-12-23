module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedW
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTypeCumulativity

/-!
# Lifting the inputs of indexed W formation

Raise the graph bound on all indices, shapes and addresses, then form the
indexed family again. Its members and carrier are exactly the lifts of the
originals. The argument uses the ordinary W comparison on the total space
and checks that recursive index constraints are preserved and reflected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW

open Mettapedia.TypeTheory.IndexedPolynomial
open Mettapedia.TypeTheory.FamilyEnclosingUniverse
open PresentedTypeCumulativity

universe u v

variable {Base : Type v} {I : Base → Type u}
variable (P : IndexedPolynomial.{v,u,u,u} Base I)

def raise : IndexedPolynomial.{v,u+1,u+1,u+1} Base (fun b => ULift.{u+1} (I b)) where
  Shape b i := ULift.{u+1} (P.Shape b i.down)
  Position s := ULift.{u+1} (P.Position s.down)
  next s p := ⟨P.next s.down p.down⟩

def tagEquiv (b : Base) : Tag (raise P) b ≃ Tag P b :=
  sigmaEquiv Equiv.ulift (fun _ => Equiv.ulift)

def slotEquiv (b : Base) (a : Tag (raise P) b) :
    Slots (raise P) a ≃ Slots P (tagEquiv P b a) := Equiv.ulift

def treeEquiv (b : Base) : Tree (raise P) b ≃ Tree P b :=
  Trees.equiv (tagEquiv P b) (slotEquiv P b)

variable {b : Base} {j : ULift.{u+1} (I b)}

theorem sorted_raise (t : Tree (raise P) b) (j : ULift.{u+1} (I b)) :
    Sorted (raise P) t j ↔ Sorted P (treeEquiv P b t) j.down := by
  induction t generalizing j with
  | sup a c ih =>
    change Sorted (raise P) _ _ ↔
      Sorted P (Trees.lower (tagEquiv P b) (slotEquiv P b) (.sup a c)) _
    rw [Trees.lower, Sorted, Sorted]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun p => (ih ⟨p⟩ _).mp (h ⟨p⟩)⟩
    · rintro ⟨e, h⟩
      exact ⟨ULift.ext e, fun p => (ih p _).mpr (h p.down)⟩

noncomputable def lower (b : Base) (j : ULift.{u+1} (I b)) :
    (raise P).Fix b j ≃ P.Fix b j.down :=
  (trees (raise P) b j).trans
    (((treeEquiv P b).subtypeEquiv (fun t => sorted_raise P t j)).trans
      (trees P b j.down).symm)

theorem tag_lower (t : (raise P).Fix b j) :
    tag P (lower P b j t) = treeEquiv P b (tag (raise P) t) :=
  tag_recover P _ ((sorted_raise P _ j).mp (tag_sorted (raise P) t))

theorem lower_roll (s : (raise P).Shape b j) (c : ∀ p, (raise P).Fix b ((raise P).next s p)) :
    lower P b j (.roll s c) = .roll s.down (fun p => lower P b _ (c ⟨p⟩)) := by
  apply tag_injective P
  rw [tag_lower]
  change Trees.lower (tagEquiv P b) (slotEquiv P b)
      (.sup ⟨j,s⟩ (fun p => tag (raise P) (c p))) =
    WTree.sup ⟨j.down,s.down⟩ (fun p => tag P (lower P b _ (c ⟨p⟩)))
  rw [Trees.lower]
  exact congrArg (WTree.sup (Position := Slots P) ⟨j.down,s.down⟩)
    (funext fun p => (tag_lower P (c ⟨p⟩)).symm)

variable {P} (D : Inputs P)

def Inputs.up : Inputs (raise P) where
  indices b := liftModel (D.indices b)
  shapes b i := liftModel (D.shapes b i.down)
  positions b i s := liftModel (D.positions b i.down s.down)

theorem tags_up (b : Base) (a : Tag (raise P) b) :
    (tags D.up b).value a = HSet.lift ((tags D b).value (tagEquiv P b a)) :=
  PresentedTypeCumulativity.sum_value (D.indices b) (D.shapes b)
    (D.up.indices b) (D.up.shapes b) Equiv.ulift (fun _ => Equiv.ulift)
    (fun _ => rfl) (fun _ _ => rfl) a

theorem value_up (x : (raise P).Fix b j) :
    (model D.up b j).value x = HSet.lift ((model D b j.down).value (lower P b j x)) := by
  rw [model_value, model_value, tag_lower]
  exact w_value (tags D b) (slots D b) (tags D.up b) (slots D.up b)
    (tagEquiv P b) (slotEquiv P b) (tags_up D b) (fun _ _ => rfl) _

theorem carrier_up (b : Base) (j : ULift.{u+1} (I b)) :
    (model D.up b j).carrier = HSet.lift (model D b j.down).carrier :=
  carrier_eq_lift_of_values _ _ (lower P b j) (value_up D)

end Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW
