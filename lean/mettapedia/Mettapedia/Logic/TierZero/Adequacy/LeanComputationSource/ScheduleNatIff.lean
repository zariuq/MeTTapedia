module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleRetraction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleInversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFieldChecks

/-!
# The independent natural and equivalence publications

The combined library is an actual join in either order. The small
natural policy contributes no equations, so the active equations
of the union are exactly those of the equivalence library. The
large policy still retains its natural computation rules.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open InertShapeInversion (PropStructTheory)
open IndependentSignatures (Join headers)
open EliminationInversion (smallNat_inert)
open SelectedSpine (Host)
open Execution (Checks)

namespace BranchSchedule

noncomputable section

abbrev equivalence : List Command := [.publish (.standard .equivalence)]
abbrev iffThenNat : List Command := equivalence ++ natural
abbrev natThenIff : List Command := natural ++ equivalence

variable {xs : List Command}

theorem paired_order : ordered [] iffThenNat = true ∧ ordered [] natThenIff = true ∧
    ordered [] (iffThenNat ++ equivalence) = false ∧ ordered [] (natThenIff ++ natural) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem paired_permutation : (published natThenIff).Perm (published iffThenNat) :=
  List.Perm.swap _ _ []

theorem paired_join (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) :
    Join (finalTheory large equivalence) (finalTheory large natural) (finalTheory large xs) :=
  signature_join (xs := equivalence) (ys := natural) rfl rfl good pair large

theorem natural_headers : PropStructTheory (headers (finalTheory false natural)) := by
  have valid := (library false (xs := natural) rfl).2.1.valid
  rw [natural_theory] at valid ⊢
  rw [IndependentSignatures.fixed valid smallNat_inert.no_equations]
  exact smallNat_inert.toPropStruct

theorem paired_headers (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat))
    (first : PropStructTheory (headers (finalTheory false equivalence))) :
    PropStructTheory (headers (finalTheory false xs)) :=
  (paired_join false good pair).headers.ranked first natural_headers

theorem paired_equations (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (df : Equation) :
    (finalTheory false xs).equations df ↔ (finalTheory false equivalence).equations df := by
  have parts := paired_join false good pair
  have quiet : ¬ (finalTheory false natural).equations df := by
    rw [natural_theory]
    exact smallNat_inert.no_equations df
  exact ⟨fun law => (parts.equations law).resolve_right quiet,parts.left.laws⟩

theorem paired_agreement (large : Bool) :
    finalTheory large iffThenNat = finalTheory large natThenIff :=
  (same_outcome large paired_order.1 paired_order.2.1 paired_permutation.symm).1

theorem repeated_entry (large : Bool) (F : Host (Alphabet (iffThenNat ++ equivalence))) :
    ¬ Checks F .open [] (article (addressesOf (iffThenNat ++ equivalence)) large (iffThenNat ++ equivalence)) := by
  let xs := iffThenNat ++ equivalence
  let M := Places.fin ((vocabulary xs).length + 1)
  intro accepted
  exact Bool.false_ne_true (paired_order.2.2.1.symm.trans ((criterion M (labels xs).distinct large F).mp accepted))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
