module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadReduction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalObservations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSaturation

/-!
# Type inversion through a reduced signature

The target signature may keep the full equations of the natural
recursor. Its other visible entries have no bodies, and its
projections select proofs. The retraction carries its type
inversion results back to terms in the original theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace HeadAction

open NatIffInversion (LargeNatPropStructTheory)
open InertShapeInversion (PropStructTheory)
open TypeGeneration (Generation ProofRecords ShapeLaws SortsApart)
open NatWeakHead (natTheory natTheory_equations_iff)

def RankedImage (t : Theory) :=
  ∃ (u : Theory) (φ : Expr → Expr), Reduction t u φ ∧ u.Valid ∧
    (PropStructTheory u ∨ LargeNatPropStructTheory u)

variable {t : Theory}

theorem arithmetic_generation (ht : LargeNatPropStructTheory t) : Generation t .safe := by
  have previous : Generation natTheory .safe :=
    (EliminationInversion.naturalElimination_regular true).generation
  have earlier {df : Equation} (active : t.equations df) : natTheory.equations df :=
    natTheory_equations_iff.mpr ((ht.equations_iff _).mp active)
  refine ⟨ht.closed,⟨ht.products,?_,?_⟩,⟨?_,?_⟩⟩
  · intro _ _ hit safe _ _ wf size
    exact ht.constant_formed hit safe wf size
  · intro _ law safe _ _ wf size
    exact TypeFormation.grow (previous.types.rule (earlier law) safe wf size) ht.grows_nat
  · intro _ _ _ hit _ found
    rw [ht.no_delta hit] at found
    cases found
  · intro _ law safe _ _ wf size
    obtain ⟨x,y⟩ := previous.exposed.rule (earlier law) safe wf size
    exact ⟨x.grow ht.grows_nat,y.grow ht.grows_nat⟩

theorem model_laws (model : PropStructTheory t ∨ LargeNatPropStructTheory t)
    (proofs : ProofRecords t) (U : Nat) (P : Name → Prop) :
    ShapeLaws t U .safe P ∧ SortsApart t U := by
  rcases model with quiet | active
  · exact ⟨.records quiet proofs U P,fun {_ _ _ _} => InertShapeInversion.propStruct_sort_forallE_false quiet⟩
  · exact ⟨UniverseObservation.arithmetic_laws active (arithmetic_generation active) proofs U P,
      fun {_ _ _ _} => NatIffInversion.largeNatPropStruct_sort_forallE_false active⟩

theorem RankedImage.inversion (model : RankedImage t) (ok : Generation t .safe)
    (proofs : ProofRecords t) (U : Nat) (P : Name → Prop) :
    ShapeLaws t U .safe P ∧ SortsApart t U := by
  obtain ⟨_,_,h,_,target⟩ := model
  have ret := h.retraction ok U
  obtain ⟨laws,apart⟩ := model_laws target (h.proofs proofs) U P
  exact ⟨.pullback ret ok laws,fun {_ _ _ _} => ret.transfer_sort_forallE_false apart⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
