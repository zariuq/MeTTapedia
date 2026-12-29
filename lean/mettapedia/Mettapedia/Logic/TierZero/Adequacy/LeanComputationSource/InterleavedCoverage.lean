module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedStep
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleRanked

/-!
# Where inversion is needed between scheduled entries

The condition speaks about independent reference continuations.
No source acceptance or selected result is supplied. For the
four topics with a ranked model, and separately for schedules
with no arithmetic, quotient or projection entries, it follows
from the declared vocabulary.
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
open DeclarationOrder (Library after)

namespace BranchSchedule

noncomputable section

open IndependentFamilies (Sequence)
open Revision.Core (Event result)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory} {ci : ConstInfo}
    {e : Entry}

open HeadAction (RankedHistory)

def Coverage (large : Bool) (all : List Command) :=
  ∀ xs, List.IsPrefix xs all → ordered [] xs = true →
    ∀ es : List Event, (∀ e ∈ es, ∃ ci, e = .constant ci) →
      Sequence .standard (finalTheory large xs) es →
        ∀ U, SpineConditions large xs U (result (finalTheory large xs) es)

theorem Coverage.ranked
    (model : ∀ xs, List.IsPrefix xs all → ordered [] xs = true →
      RankedHistory .standard (finalTheory large xs)) : Coverage large all := by
  intro xs cut order es direct run U
  have before := model xs cut order
  have after := before.sequence run direct
  exact .after_shape_laws order (run.grows before.history.valid).1 after.generation
    after.proofs (after.inversion U (exportedNames xs)).1

theorem Coverage.four (large : Bool) (support : published all ⊆ fourTopics) : Coverage large all :=
  .ranked fun _ cut good => four_ranked (fun _ m => support (included cut m)) good large

theorem Coverage.inactive (large : Bool) (numbers : Entry.standard .natural ∉ published all)
    (quotient : Entry.standard .quotient ∉ published all)
    (records : Entry.standard .equivalence ∉ published all) : Coverage large all := by
  intro _ cut _ _ _ _ _
  exact ⟨fun h => (numbers (included cut h)).elim,fun h => (quotient (included cut h)).elim,
    fun h => (records (included cut h)).elim⟩

theorem one (t : Theory) (d : Event) : result t [d] = d.commit t := by
  rw [result,List.foldl_cons,Event.next_eq,List.foldl_nil]

theorem suffix (run : Published M D f large xs old t) :
    ∃ es : List Event, (∀ e ∈ es, ∃ ci, e = .constant ci) ∧
      Sequence .standard (finalTheory large xs) es ∧ t = result (finalTheory large xs) es := by
  induction run with
  | start => exact ⟨[],by nofun,.empty,rfl⟩
  | @add _ _ _ _ ci _ _ step ih =>
    obtain ⟨es,direct,earlier,rfl⟩ := ih
    refine ⟨es ++ [.constant ci],?_,Sequence.split.mpr ⟨earlier,.next step .empty⟩,?_⟩
    · intro e h
      rcases List.mem_append.mp h with old | next
      · exact direct e old
      exact ⟨_,List.mem_singleton.mp next⟩
    rw [IndependentArticles.concat,one]
    rfl

theorem State.ready (site : State M D f large all xs old t) (allCuts : Coverage large all)
    (U : Nat) : SpineConditions large xs U t := by
  obtain ⟨_,_,stored⟩ := site.sorted
  obtain ⟨_,direct,run,equal⟩ := suffix stored
  exact equal.symm ▸ allCuts xs site.cut site.good _ direct run U

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
