module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleAddresses

/-!
# Recursor answers after an arbitrary mixed schedule

A later publication can depend on an earlier one. Independent
admission of a family in the empty theory nevertheless gives a
growth map from its single-block result into the final theory. The
corresponding source line is present in the final library by its
position in the schedule.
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
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open DeclarationOrder (after)
open IndependentFamilies (Sequence)
open MixedArticleAgreement (publications)

variable {e : Entry} {g : Subject} {large : Bool} {xs : List Command}
    {ys : List Event} {r : Request}

theorem growth {p : AxiomPolicy} {t : Theory} {entry : Event}
    (valid : t.Valid) (alone : Admits p t entry) (sequence : Sequence p t ys) (used : entry ∈ ys) :
    Grows (entry.commit t) (result t ys) := by
  obtain ⟨before,rest,rfl⟩ := List.append_of_mem used
  obtain ⟨prior,later⟩ := Sequence.split.mp sequence
  obtain ⟨more,next⟩ := prior.grows valid
  cases later with
  | next step tail =>
    rw [IndependentArticles.concat,result,List.foldl_cons,Event.next_eq]
    exact (PublicationOrder.commit more alone).trans (tail.grows (step.step.preserves next).2).1

variable {N : Type} [DecidableEq N] {f : Key → N} {old : Library N}
    (M : Places N) (D : Index N) (one : Distinct f xs) (ready : ordered [] xs = true)
include one ready

theorem with_prefix (large : Bool)
    (unique : ((after old (article f large xs)).map Prod.fst).Nodup)
    (run : Sequence .standard .empty (ys ++ publications (actions large xs)))
    (used : Event.family r ∈ publications (actions large xs)) :
    Receives M (directory f large xs D).book (after old (article f large xs))
      (result .empty (ys ++ publications (actions large xs))) r := by
  have posted := used
  rw [issued] at posted
  obtain ⟨item,member,eq⟩ := List.mem_map.mp posted
  obtain ⟨g,family,rfl⟩ := family_iff.mp eq
  have listed := present_line old f large member
  rw [(described family f).2] at listed
  exact g.caller M (alphabet f) (registered large D one ready member family) listed
    unique (growth Theory.init g.issued run (List.mem_append_right _ used)) (run.grows Theory.init).2

theorem receives (large : Bool) (used : Event.family r ∈ publications (actions large xs)) :
    Receives M (directory f large xs D).book (after [] (article f large xs)) (finalTheory large xs) r :=
  with_prefix M D one ready large (ys := []) (ordered_lines large one ready)
    ((reference large).mpr ready).1 used

end
end BranchSchedule

namespace BranchPrefix

noncomputable section

open BranchSchedule
open DeclarationOrder (after)
open OrdinaryArticleAgreement (Action Encoding)
open OriginalArticle (Steps)
open OrdinaryPrefix (active)
open MixedArticleAgreement (publications)

variable {N : Type} [DecidableEq N] {M : Places N} {d : FamilyControls.Directory N} {refer : N → Name}
    {f : Key → N} {xs : List Command} {ys : List Action} {ss : Steps N .open} {r : Request}

theorem receives (input : Encoding M d refer .standard .open ss ys)
    (labels : OrdinaryAgreement.Distinct d (active d refer)) (free : Reserved ys)
    (one : Distinct f xs) (names : ∀ k ∈ keys xs, refer (f k) = owner k)
    (large : Bool) (valid : Verifies ys large xs)
    (used : Event.family r ∈ publications (actions large xs)) :
    Receives M (BranchSchedule.directory f large xs (initial d refer)).book
      (after (after [] ss) (article f large xs)) (result .empty (publications (together ys large xs))) r := by
  have good := necessary (known free) ((split ys large xs).mp valid).2
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Files.Names N))
  have accepted := (agreement input labels free one names large F).mpr valid
  obtain ⟨head,tail⟩ := RelativeSelection.split M (old := []) List.nodup_nil accepted
  have ordered := RelativeSelection.ordered_after (RelativeSelection.ordered_after (old := []) List.nodup_nil head) tail
  have sequence := valid.1
  rw [together,MixedArticleAgreement.publications_append] at sequence ⊢
  exact with_prefix M _ one good large ordered sequence used

end
end BranchPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
