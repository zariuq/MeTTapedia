module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedSubmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInversionModel

/-!
# Closing interleaved comparison obligations by a model family

It suffices to classify the scheduled signatures that actually
install a natural, quotient or projecting family. The type-only
extension theorem takes care of every subsequent ordinary
declaration. No closure under arbitrary definitions needs to be
proved again for each model.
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
open Revision (Theory)
open _root_.Lean (Name)
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory}

open HeadAction (SourceHistory ReducesTo InversionModel)
open TypeGeneration (ShapeLaws SortsApart)

def ActiveEntries (xs : List Command) :=
  Entry.standard .natural ∈ published xs ∨ Entry.standard .quotient ∈ published xs ∨
    Entry.standard .equivalence ∈ published xs

theorem scheduled_history (large : Bool) (good : ordered [] xs = true) :
    SourceHistory .standard (finalTheory large xs) :=
  ⟨(library large good).2.1,rfl,(equivalence_only large good).proof_records,
    fun hit => installed large good (natural_entry large good hit)⟩

variable {P : Theory → Prop} (model : InversionModel P)
include model

theorem Coverage.models
    (available : ∀ xs, List.IsPrefix xs all → ordered [] xs = true → ActiveEntries xs →
      ReducesTo P (finalTheory large xs)) : Coverage large all := by
  intro xs cut order es direct run U
  by_cases active : ActiveEntries xs
  · have prior := scheduled_history large order
    have later := prior.sequence run direct
    have image := (available xs cut order active).sequence model prior run direct
    exact .after_shape_laws order (run.grows prior.history.valid).1 later.generation later.proofs
      (image.inversion model later U (exportedNames xs)).1
  exact ⟨fun h => (active (.inl h)).elim,fun h => (active (.inr (.inl h))).elim,
    fun h => (active (.inr (.inr h))).elim⟩

theorem Coverage.direct
    (available : ∀ xs, List.IsPrefix xs all → ordered [] xs = true → ActiveEntries xs →
      P (finalTheory large xs)) : Coverage large all :=
  .models model fun xs cut good active =>
    .current (scheduled_history large good) (available xs cut good active)

theorem State.inversion (site : State M D f large all xs old t)
    (reduced : ReducesTo P (finalTheory large xs)) (U : Nat) (Q : Name → Prop) :
    ShapeLaws t U .safe Q ∧ SortsApart t U := by
  have prior := scheduled_history large site.good
  obtain ⟨_,_,stored⟩ := site.sorted
  obtain ⟨_,direct,run,rfl⟩ := suffix stored
  exact (reduced.sequence model prior run direct).inversion model (prior.sequence run direct) U Q

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
