module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNatIff
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentEquivalence

/-!
# Removing the equivalence recursor from an interleaved schedule

The remaining scheduled article keeps all its registrations. Its
declaration types and computation equations cannot mention the
recursor supplied by the other component. The combined type and
field signatures remain available after the translation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open InertShapeInversion (PropStructTheory)
open IndependentSignatures (Join headers)

namespace BranchSchedule

noncomputable section

open PropStructInversion (iffTheory iffSignature_propStruct iffTheory_hasIffRecElim
  HasIffRecElim elimIffRec)
open IndependentSignatures (keeping)
open InversionTransfer (ConservativeRetraction)
open Lean4Lean (recName)

variable {ys zs : List Command}

theorem equivalence_theory (large : Bool) : finalTheory large equivalence = iffTheory := by
  change Revision.Core.result .empty [.family CanonicalFamilies.Group.iff.request] = _
  rw [Revision.Core.result,List.foldl_cons,Revision.Core.Event.next_eq]
  rfl

theorem equivalence_headers (large : Bool) :
    PropStructTheory (headers (finalTheory large equivalence)) := by
  rw [equivalence_theory]
  exact iffSignature_propStruct

theorem equivalence_reduction (large : Bool) :
    HasIffRecElim (finalTheory large equivalence) (headers (finalTheory large equivalence)) := by
  rw [equivalence_theory]
  exact iffTheory_hasIffRecElim

variable (other : ordered [] ys = true) (whole : ordered [] zs = true)
    (order : (published zs).Perm (published equivalence ++ published ys))

include whole order in
theorem without_iff_rec : List.Disjoint [recName iffName] ((published ys).flatMap exports) := by
  intro n member used
  obtain rfl := List.mem_singleton.mp member
  exact separate_parts whole order (by exact .tail _ (.tail _ List.mem_cons_self)) used

include other whole order

theorem retaining (large : Bool) :
    Join (headers (finalTheory large equivalence)) (finalTheory large ys)
      (keeping (finalTheory large ys) (finalTheory large zs)) :=
  (signature_join (xs := equivalence) rfl other whole order large).keeping_right (library large other).2.1.valid

theorem retained_generation (large : Bool) :
    TypeGeneration.Generation (keeping (finalTheory large ys) (finalTheory large zs)) .safe :=
  (retaining other whole order large).generation (UniverseObservation.generation (equivalence_headers large))
    (generation large other)

theorem eliminate_iff (large : Bool) :
    HasIffRecElim (finalTheory large zs) (keeping (finalTheory large ys) (finalTheory large zs)) := by
  have pair := signature_join (xs := equivalence) rfl other whole order large
  rw [equivalence_theory] at pair
  exact pair.eliminates_iff (library large other).2.1 (library large whole).2.1.valid
    (generation large whole).types (fun ⦃_ _⦄ hit => no_value large other hit)

theorem iff_retraction (large : Bool) (U : Nat) :
    ConservativeRetraction (finalTheory large zs)
      (keeping (finalTheory large ys) (finalTheory large zs)) U elimIffRec :=
  (eliminate_iff other whole order large).retraction U

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
