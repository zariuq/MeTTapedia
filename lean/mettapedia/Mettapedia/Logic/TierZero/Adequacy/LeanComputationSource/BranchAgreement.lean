module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchChecks

/-!
# Exact agreement for interleaved branching groups

The reference criterion contains a genuine declaration sequence and
all unpublished questions in their own theories. Both the reference
and source criteria are equivalent to an order test. The theorem
constructs a finite address assignment for every input, regardless
of the sizes of its keys, and checks neither input's success as a
hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Core (result)
open MixedArticleAgreement (publications)
open LeanDeclarations.Revised (Builds collect)
open Execution (Checks)
open SelectedSpine (Host)
open Files (Names)

namespace BranchSchedule

noncomputable section

def finalTheory (large : Bool) (xs : List Command) := result .empty (publications (actions large xs))

variable {xs ys : List Command}

theorem reference (large : Bool) : Accepted .empty large xs ↔ ordered [] xs = true := by
  refine ⟨necessary empty,?_⟩
  intro good
  let M := Places.fin ((keys xs).length + 1)
  obtain ⟨C⟩ := exists_interpretation (Names (Fin ((keys xs).length+1)))
  exact (run M C (numbered xs) (StandardDirectory.initial _) rfl Theory.init .nil
    (space large good) ((scope_iff (numbered xs) large).mpr good)).2

theorem library (large : Bool) (good : ordered [] xs = true) :
    Builds .standard (finalTheory large xs) (collect .empty .empty (publications (actions large xs))) ∧
    History .standard (finalTheory large xs) ∧
    (collect .empty .empty (publications (actions large xs))).Exact (finalTheory large xs) := by
  have built := ((reference large).mpr good).1.builds .empty
  exact ⟨built,built.exact_library⟩

theorem stable (large : Bool) (good : ordered [] xs = true) :
    ProjectionUniverses.Stable (finalTheory large xs) :=
  ProjectionUniverses.stable_sequence ((reference large).mpr good).1 (projection_tests large xs)

theorem prior (large : Bool) (good : ordered [] xs = true) : FamilyReading.Prefix (finalTheory large xs) :=
  .of_history (library large good).2.1 rfl (stable large good)

theorem same_outcome (large : Bool) (left : ordered [] xs = true) (right : ordered [] ys = true)
    (perm : (published xs).Perm (published ys)) :
    finalTheory large xs = finalTheory large ys ∧
    ∀ lib, PublicationPermutation.Same (collect .empty lib (publications (actions large xs)))
      (collect .empty lib (publications (actions large ys))) := by
  refine PublicationPermutation.reorder Theory.init ((reference large).mpr left).1
    ((reference large).mpr right).1 ?_
  rw [issued,issued]
  exact perm.map _

variable {N : Type} [DecidableEq N] {f : Key → N}
    (M : Places N) (one : Distinct f xs)
include M one

theorem criterion (large : Bool) (F : Host N) :
    Checks F .open [] (article f large xs) ↔ ordered [] xs = true := by
  refine ⟨fun answer => (scope_iff one large).mp (DeclarationOrder.scoped_steps answer),?_⟩
  intro good
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have scope := (scope_iff one large).mpr good
  exact ProgramSelection.assemble M C F scope
    (run M C one (StandardDirectory.initial _) rfl Theory.init .nil (space large good) scope).1

theorem agreement (large : Bool) (F : Host N) :
    Checks F .open [] (article f large xs) ↔ Accepted .empty large xs :=
  (criterion M one large F).trans (reference large).symm

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
