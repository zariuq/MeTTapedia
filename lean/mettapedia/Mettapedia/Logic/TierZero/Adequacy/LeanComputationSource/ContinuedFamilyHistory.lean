module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedFamily

/-!
# Public records and equations of a final mutual declaration

Every field-level assignment passing the reference tests yields a
checked declaration with these records and active laws. The same
library therefore results even if the submitted annotation differs.
The uncorrected annotation is separately admissible when its own
assignment passes the constructor tests.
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
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {xs : List Command} {t : Theory} {S : Files.Says N}

open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)

variable {ss tail : Steps N .open} {ys : List Action} {F : Host N} {attempts : List Trial}

variable (first : Trials M D f large xs ss attempts)
    (last : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) tail ys)
    (labels : Labels D f xs)
    (support : published xs ⊆ fourTopics)
include first last labels support
open Revision.Layout (Request)
open PublicationOrder (Vacant)
open FamilyReading (Format Assigned Seed)
open FamilyRecords (annotateRequest)
open PublicPage (Page)

variable {r : Request} {a : Features} {flags : List Features} {j : N}
open LeanDeclarations.Revised (Builds collect)

variable (written : FamilyReading.Printed r (endpoint M D f large xs ss tail ys r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant (endTheory large xs ys) (.family r))
    (name : (directory f large xs D).refer j = r.d.typeName 0)
    (seed : 1 < r.d.norig → Seed r.d.uvars r.d.params.reverse r.d.resultLevel)
    (C : GuardedPremises.Interpretation (Names N))
    (checked : Presented C .open ((ss ++ tail) ++ [.publish j S]))
include written fmt free name seed checked

theorem Trials.final_assignments :
    let t := endTheory large xs ys
    (∃ pick, Assigned t r.d a pick) ∧
    ∀ pick, Assigned t r.d a pick →
      Admits .standard t (.family (annotateRequest pick r)) ∧
      (∀ df ∈ (annotateRequest pick r).computations,
        Theory.RuleTyped (Revision.signature t (annotateRequest pick r)) df) ∧
      ∃ page : Page M (FamilyReading.stage t (annotateRequest pick r)) .v438 (annotateRequest pick r),
        page.src = (directory f large xs D).book.scope M r.d.uvars ∧ page.line = S ∧ page.flags = a ∧
          PublicExtension.Consequences page j (after [] (ss ++ tail)) := by
  obtain ⟨accepted,_,held⟩ :=
    (first.final_family last labels support written fmt free (some j)
      (by rintro _ eq; cases eq; exact name) C).mp checked
  have run := first.accepted_output last labels accepted
  have past := run.four_ranked_history support
  have prior := FamilyReading.Prefix.of_history past.history rfl past.stable
  have book := run.correspondence (run.four_conditions support r.d.uvars) 0
  obtain ⟨laws,apart⟩ := past.inversion r.d.uvars (Active (endTheory large xs ys))
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have finalStep := ((split_checks M _ _).mp ((presented_iff M C _ _ F).mp checked)).2
  cases finalStep with
  | publish clear _ used _ _ =>
    exact ⟨held,assignment_consequences fmt written book rfl prior free seed
      past.generation laws apart held clear used⟩

theorem Trials.final_history :
    let t := endTheory large xs ys
    let lib := collect .empty .empty (publications (actions large xs ++ ys))
    Builds .standard (Revision.addFamily t r) (lib.publish t (.family r)) := by
  obtain ⟨⟨pick,fits⟩,all⟩ := first.final_assignments last labels support written fmt free name seed C checked
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have earlier := ((split_checks M _ _).mp ((presented_iff M C _ _ F).mp checked)).1
  have built := first.four_library last labels support C ((presented_iff M C _ _ F).mpr earlier)
  exact FamilyAdmission.extend built.1 ((FamilyAdmission.admissible built.2.1.valid).mp (all pick fits).1)

theorem Trials.final_supplied (fits : Assigned (endTheory large xs ys) r.d a FamilyReading.supplied) :
    Admits .standard (endTheory large xs ys) (.family r) := by
  have evidence := first.final_assignments last labels support written fmt free name seed C checked
  have step := (evidence.2 _ fits).1
  rwa [FamilyReading.unchanged] at step

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
