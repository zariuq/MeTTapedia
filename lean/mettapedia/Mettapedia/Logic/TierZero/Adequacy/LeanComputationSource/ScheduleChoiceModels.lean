module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SchedulePartition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadReductionModel

/-!
# Type inversion in the presence of the choice axiom

The existence and choice declarations supply types and no
equations. Adding them to a natural signature leaves its
computations unchanged. If equivalence is present, the retraction
removes just its recursor equation before using the model.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InertShapeInversion (PropStructTheory)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open IndependentSignatures (Join keeping)
open NatIffInversion (LargeNatPropStructTheory)
open TypeGeneration (ShapeLaws SortsApart)
open HeadAction (RankedImage)
open EliminationInversion (smallNat_inert empty_inert)

variable {a t : Theory} {large : Bool} {xs left base right : List Command}

private theorem last_model (last : right = [] ∨ right = natural)
    (parts : Join a (finalTheory large right) t) (first : PropStructTheory a) :
    PropStructTheory t ∨ LargeNatPropStructTheory t := by
  rcases last with rfl | rfl
  · exact .inl (parts.ranked first empty_inert.toPropStruct)
  rw [natural_theory] at parts
  cases large with
  | false => exact .inl (parts.ranked first smallNat_inert.toPropStruct)
  | true => exact .inr (parts.arithmetic first)

theorem retained_valid (more : Revision.Grows a t) (old : a.Valid) (valid : t.Valid) :
    (keeping a t).Valid where
  revision := valid.revision
  index := valid.index
  closed := ⟨valid.closed.type_closed,valid.closed.value_closed,fun law =>
    valid.closed.eqn_closed ((IndependentSignatures.included more).laws law)⟩
  bodies := valid.bodies
  laws _ law := valid.laws ((IndependentSignatures.included more).laws law)
  active _ _ hit := (IndependentSignatures.includes more).enabled (old.active hit)

theorem registrations (left : ordered [] base = true) (next : ordered [] right = true)
    (order : ordered [] (base ++ right) = true)
    (quiet : ∀ df, ¬ (finalTheory large base).equations df) :
    (finalTheory large (base ++ right)).registered = (finalTheory large right).registered := by
  funext o df
  have split := union_facts left next order (List.Perm.of_eq (published_append base right))
    large (.equation o df)
  exact propext (split.trans (or_iff_right (fun here =>
    quiet df ⟨o,here,(library large left).2.1.valid.active here⟩)))

theorem Partition.model (parts : Partition xs equivalence base right)
    (good : ordered [] xs = true) (large : Bool) :
    let target := keeping (finalTheory large (base ++ right)) (finalTheory large xs)
    PropStructTheory target ∨ LargeNatPropStructTheory target := by
  obtain ⟨head,middle,last,first,second⟩ := parts.orders
  have ranked := parts.middle.ranked large
  have joined := signature_join head middle first (List.Perm.of_eq (published_append equivalence base)) large
  have old := joined.headers.ranked (equivalence_headers large)
    (by rwa [IndependentSignatures.fixed (library large middle).2.1.valid ranked.no_equations])
  have order := parts.order
  rw [← published_append] at order
  have rest := signature_join first last good order large
  have reduced := rest.keeping_right (library large last).2.1.valid
  dsimp only [keeping]
  rw [registrations middle last second ranked.no_equations]
  exact last_model parts.numbers reduced old

theorem Partition.reduction_preserving (parts : Partition xs left base right)
    (good : ordered [] xs = true) (large : Bool) :
    ∃ (u : Theory) (φ : Expr → Expr), HeadAction.Reduction (finalTheory large xs) u φ ∧ u.Valid ∧
      Revision.Grows (finalTheory large right) u ∧
      (PropStructTheory u ∨ LargeNatPropStructTheory u) := by
  obtain ⟨_,middle,last,_,second⟩ := parts.orders
  have valid := (library large good).2.1.valid
  have order := parts.order
  rcases parts.proof with rfl | rfl
  · have all := signature_join middle last good order large
    exact ⟨_,_,.identity valid,valid,all.right,last_model parts.numbers all (parts.middle.ranked large)⟩
  · rw [List.append_assoc,← published_append] at order
    have reduce := eliminate_iff second good order large
    have prior := (signature_join (xs := equivalence) rfl second good order large).right
    have later := (signature_join middle last second (List.Perm.of_eq (published_append base right)) large).right
    exact ⟨_,_,.equivalence reduce,retained_valid prior (library large second).2.1.valid valid,
      later.trans (IndependentSignatures.includes prior),parts.model good large⟩

theorem Partition.reduction (parts : Partition xs left base right) (good : ordered [] xs = true)
    (large : Bool) : RankedImage (finalTheory large xs) := by
  obtain ⟨u,φ,h,valid,_,model⟩ := parts.reduction_preserving good large
  exact ⟨u,φ,h,valid,model⟩

theorem Partition.inversion (parts : Partition xs left base right) (good : ordered [] xs = true)
    (large : Bool) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory large xs) U .safe P ∧ SortsApart (finalTheory large xs) U :=
  (parts.reduction good large).inversion (generation large good)
    (equivalence_only large good).proof_records U P

theorem four_inversion (support : published xs ⊆ fourTopics) (good : ordered [] xs = true)
    (large : Bool) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory large xs) U .safe P ∧ SortsApart (finalTheory large xs) U := by
  obtain ⟨_,_,_,parts⟩ := partition good support
  exact parts.inversion good large U P

theorem four_conditions (support : published xs ⊆ fourTopics) (good : ordered [] xs = true)
    (large : Bool) (U : Nat) : SpineConditions large xs U :=
  .of_shape_laws good (four_inversion support good large U (exportedNames xs)).1

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
