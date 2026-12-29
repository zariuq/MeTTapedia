module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedModels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadNumericModel
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleExpansionQuestions

/-!
# Arithmetic models at arbitrary cuts of mixed articles

For small elimination the change of recursor reserves every
fresh symbol. For large elimination the reduction keeps the
natural signature and both computation equations. Either model
therefore distinguishes literals through any ordinary continuation.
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

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {old : Library N} {t u : Theory} {n : Name}

open HeadAction (NumericTarget Reserves)
open InversionTransfer (natSmallTranslate)
open InertShapeInversion (PropStructTheory)
open NatIffInversion (LargeNatPropStructTheory)

variable {left base right : List Command}

theorem natural_part (parts : Partition xs left base right)
    (used : Entry.standard .natural ∈ published xs) : right = natural := by
  have required := parts.order.mem_iff.mp used
  rw [List.mem_append,List.mem_append] at required
  rcases required with (first | next) | last
  · rcases parts.proof with rfl | rfl
    · cases first
    cases List.mem_singleton.mp first
  · rcases parts.middle with rfl | rfl | rfl
    · cases next
    · cases List.mem_singleton.mp next
    · rcases List.mem_cons.mp next with bad | bad
      · cases bad
      cases List.mem_singleton.mp bad
  · rcases parts.numbers with rfl | yes
    · cases last
    exact yes

variable (good : ordered [] xs = true) (used : Entry.standard .natural ∈ published xs)
include good used

theorem reserved_recipient :
    Reserves (finalTheory false xs) (finalTheory true xs) natSmallTranslate := by
  intro n free
  have clear := (unused_name false good).mpr free
  refine ⟨(unused_name true good).mp clear,NaturalExtension.name ?_⟩
  intro eq
  subst n
  exact clear (List.mem_flatMap.mpr ⟨.standard .natural,used,.tail _ (.tail _ (.tail _ List.mem_cons_self))⟩)

theorem natural_target (support : published xs ⊆ fourTopics) (large : Bool) :
    NumericTarget (fun u => PropStructTheory u ∨ LargeNatPropStructTheory u) (finalTheory large xs) := by
  obtain ⟨left,base,right,parts⟩ := partition good support
  obtain rfl := natural_part parts used
  obtain ⟨u,φ,h,valid,growth,shape⟩ := parts.reduction_preserving good true
  rw [natural_theory] at growth
  have real : NumericTarget (fun u => PropStructTheory u ∨ LargeNatPropStructTheory u) (finalTheory true xs) :=
    ⟨u,φ,h.forward,h.fresh,valid,growth,shape.elim UniverseObservation.generation HeadAction.arithmetic_generation,
      h.proofs (equivalence_only true good).proof_records,shape⟩
  cases large with
  | true => exact real
  | false => exact real.pullback (expansion good used).interprets (reserved_recipient good used)

omit good in
theorem State.natural (site : State M D f large all xs old t)
    (support : published xs ⊆ fourTopics) :
    NumericTarget (fun u => PropStructTheory u ∨ LargeNatPropStructTheory u) t := by
  obtain ⟨_,_,stored⟩ := site.sorted
  obtain ⟨_,direct,run,rfl⟩ := suffix stored
  exact (natural_target site.good used support large).sequence .ranked
    (scheduled_history large site.good) run direct

omit good in
theorem State.installed (site : State M D f large all xs old t) : NumericImport.Installed t := by
  obtain ⟨_,_,stored⟩ := site.sorted
  have original := BranchSchedule.installed large site.good used
  have grow := stored.state.grows.visible
  exact ⟨stored.state.history.valid.hidden,grow.lookup original.family,grow.lookup original.zero,
    grow.lookup original.successor⟩

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
