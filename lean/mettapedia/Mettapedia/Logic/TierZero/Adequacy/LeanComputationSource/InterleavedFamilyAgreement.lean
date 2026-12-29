module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedFamily

/-!
# Publishing a final group after the mixed article

Every successful assignment of field levels gives a declaration
with the supplied public records and laws. Published libraries
therefore agree even when the source operation reconstructed a
different assignment. Admission of the raw request follows when
the supplied assignment itself passed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {t : Theory} {i : N} {S : Files.Says N} {ss : Steps N .open}
    {acts : List Action} {F : Host N}

open Revision.Layout (Request)
open PublicationOrder (Vacant)
open FamilyReading (Assigned Format LocalSeeds)
open FamilyRecords (annotateRequest)
open FieldUniverses (Assignment)
open TypeGeneration (ShapeLaws SortsApart)
open ConstructorFormation (Unindexed)

variable {r : Request} {a : Features} {flags : List Features} {pick : Assignment} {j : N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
    (planned : Prepared D f large all) (cut : List.IsPrefix xs all)
include input planned cut

variable (written : FamilyReading.Printed r (snapshot M D [] (current acts) r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant (current acts) (.family r)) (name : D.refer j = r.d.typeName 0)
include written fmt free name

theorem final_group (coverage : Coverage large all) (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ [.publish j S]) ↔
      Satisfies acts tests ∧ ∃ pick, Assigned (current acts) r.d a pick := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  rw [presented_iff M _ _ _ F,split_checks M,input.agreement planned cut coverage]
  refine and_congr_right fun accepted => ?_
  have site := input.state planned cut accepted.1
  exact site.family (site.ready coverage _) (printed_family written) fmt free (some j)
    (by rintro _ eq; cases eq; exact name) F

theorem complete_group (accepted : Satisfies acts tests)
    (held : ∃ pick, Assigned (current acts) r.d a pick)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ [.publish j S]) := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have before := input.forward planned cut accepted F
  have site := input.state planned cut accepted.1
  exact (presented_iff M C _ _ F).mpr ((split_checks M _ _).mpr
    ⟨before,site.public_line (printed_family written) fmt free name held F⟩)

theorem assignment (accepted : Satisfies acts tests)
    (indices : Unindexed r.d ∨ LocalSeeds r.d.uvars r.d.params.reverse r.d.types ∧
      ShapeLaws (current acts) r.d.uvars .safe (Active (current acts)) ∧ SortsApart (current acts) r.d.uvars)
    (held : Assigned (current acts) r.d a pick) :
    let t := current acts
    let lib := LeanDeclarations.Revised.collect .empty .empty (publications acts)
    PublishedGroup M D (after [] ss) t j S (annotateRequest pick r) a ∧
      LeanDeclarations.Revised.Builds .standard (Revision.addFamily t r) (lib.publish t (.family r)) := by
  have site := input.state planned cut accepted.1
  have issued := site.public_group (printed_family written) fmt free name indices held
  have previous := accepted.1.1.builds .empty
  exact ⟨issued,FamilyAdmission.extend previous
    ((FamilyAdmission.admissible site.continued.history.valid).mp issued.admitted)⟩

theorem unindexed (plain : Unindexed r.d)
    (accepted : Satisfies acts tests) (held : Assigned (current acts) r.d a pick)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ [.publish j S]) ∧
      PublishedGroup M D (after [] ss) (current acts) j S (annotateRequest pick r) a :=
  ⟨input.complete_group planned cut written fmt free name accepted ⟨pick,held⟩ C,
    (input.assignment planned cut written fmt free name accepted (.inl plain) held).1⟩

theorem four_assignments (support : published all ⊆ fourTopics)
    (seeds : LocalSeeds r.d.uvars r.d.params.reverse r.d.types)
    (C : GuardedPremises.Interpretation (Names N))
    (checked : Presented C .open (ss ++ [.publish j S])) :
    let t := current acts
    let lib := LeanDeclarations.Revised.collect .empty .empty (publications acts)
    (∃ pick, Assigned t r.d a pick) ∧
      (∀ pick, Assigned t r.d a pick → PublishedGroup M D (after [] ss) t j S (annotateRequest pick r) a) ∧
      LeanDeclarations.Revised.Builds .standard (Revision.addFamily t r) (lib.publish t (.family r)) ∧
      (Assigned t r.d a FamilyReading.supplied → Admits .standard t (.family r)) := by
  obtain ⟨prior,existsPick⟩ :=
    (input.final_group planned cut written fmt free name (.four large support) C).mp checked
  have site := input.state planned cut prior.1
  obtain ⟨_,_,stored⟩ := site.sorted
  have history := stored.four_ranked_history (fun _ m => support (included cut m))
  have bound := history.inversion r.d.uvars (Active (current acts))
  have atPick {pick} := input.assignment (pick := pick) planned cut written fmt free name prior
    (.inr ⟨seeds,bound⟩)
  obtain ⟨i,fits⟩ := existsPick
  refine ⟨⟨i,fits⟩,fun _ h => (atPick h).1,(atPick fits).2,?_⟩
  intro supplied
  have admitted := (atPick supplied).1.admitted
  rwa [FamilyReading.unchanged] at admitted

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
