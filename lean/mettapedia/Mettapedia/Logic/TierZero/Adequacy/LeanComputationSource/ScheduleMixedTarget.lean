module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleIffAgreement

/-!
# The target of equivalence elimination beside natural numbers

The target has the natural theory with its original computation
policy and the equivalence signature with both projections. It
does not depend on the order of the two publications. Structural
typing remains available before proving inversion in that target.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open IndependentSignatures (keeping)
open PropStructInversion (iffRequest elimIffRec)
open EliminationInversion (naturalElimTheory)
open InversionTransfer (ConservativeRetraction)
open TypeGeneration (ShapeLaws Generation ProofRecords)

variable {xs : List Command} {large : Bool} {U : Nat} {P : Name → Prop}

theorem mixed_target (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) :
    keeping (finalTheory large natural) (finalTheory large xs) =
      Revision.signature (naturalElimTheory large) iffRequest := by
  have perm := pair.trans paired_permutation.symm
  rw [(same_outcome large good paired_order.2.1 perm).1,natural_theory]
  change keeping (naturalElimTheory large) (Revision.Core.result .empty
    [.family (CanonicalSchedule.numbers large).request,.family CanonicalFamilies.Group.iff.request]) = _
  rw [Revision.Core.result,List.foldl_cons,Revision.Core.Event.next_eq,List.foldl_cons,Revision.Core.Event.next_eq]
  cases large <;> rfl

theorem mixed_retraction (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (U : Nat) :
    ConservativeRetraction (finalTheory large xs) (Revision.signature (naturalElimTheory large) iffRequest)
      U elimIffRec := by
  rw [← mixed_target large good pair]
  exact iff_retraction (ys := natural) rfl good pair large U

theorem mixed_generation (large : Bool) :
    Generation (Revision.signature (naturalElimTheory large) iffRequest) .safe := by
  rw [← mixed_target large paired_order.1 (.refl _)]
  exact retained_generation (ys := natural) rfl paired_order.1 (.refl _) large

theorem mixed_proof_records (large : Bool) :
    ProofRecords (Revision.signature (naturalElimTheory large) iffRequest) := by
  rw [← mixed_target large paired_order.1 (.refl _)]
  exact (equivalence_only large paired_order.1).proof_records

theorem mixed_laws (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat))
    (target : ShapeLaws (Revision.signature (naturalElimTheory large) iffRequest) U .safe P) :
    ShapeLaws (finalTheory large xs) U .safe P :=
  .pullback (mixed_retraction large good pair U) (generation large good) target

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
