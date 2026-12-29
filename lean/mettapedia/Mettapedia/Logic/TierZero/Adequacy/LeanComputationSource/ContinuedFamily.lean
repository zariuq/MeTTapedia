module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedChoice

/-!
# A mutual declaration after a mixed history

The declaration can be a question or a publication. Its only
name condition beyond its printed input is freshness in the
deterministically computed signature. Scope and source-name
freshness follow from the preceding article.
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
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}

open Revision.Layout (Request)
open PublicationOrder (Vacant)
open FamilyReading (Format Assigned)
open Execution (Checks)

variable {r : Request} {a : Features} {flags : List Features} {j : N}

theorem Published.family (run : Published M D f large xs old t)
    (ready : SpineConditions large xs r.d.uvars t)
    (written : FamilyReading.Printed r (snapshot M (directory f large xs D) old t r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant t (.family r)) (label : Option N)
    (name : ∀ j, label = some j → (directory f large xs D).refer j = r.d.typeName 0)
    (F : Host N) :
    Checks F .open old (FinalGroup.last .open label S) ↔ ∃ pick, Assigned t r.d a pick := by
  let R := snapshot M (directory f large xs D) old t r.d.uvars
  have prior := run.state
  have valid := prior.history.valid
  obtain ⟨_,_,_,display,rfl⟩ := written
  have clear (k : N) (atLabel : label = some k) (used : k ∈ old.map Prod.fst) : False := by
    obtain ⟨_,seen,_⟩ := prior.active used
    have vacant := FinalGroup.first_free fmt display.plain free
    rw [name k atLabel,Theory.visible,valid.revision] at seen
    change (t.env.lookup _).map ConstInfo.hideProof = some _ at seen
    rw [vacant] at seen
    cases seen
  have last := FinalGroup.last_iff (p := .open) (i := label) display
    (run.correspondence ready 0) rfl valid (NameCoverage.safe prior.history rfl) fmt free
    (.generated (prior.supported r.d.uvars) prior.generation (P := Active t) .initial) F
  exact last.trans ((and_iff_right clear).trans
    ((PublicArticle.at_family (R := R) (r := r) rfl a).trans (FamilyReading.assigned_iff rfl fmt)))

open MixedArticleAgreement (Action)
open OriginalArticle (Steps)
open Execution (Checks)

variable {ss tail : Steps N .open} {ys : List Action} {F : Host N} {attempts : List Trial}

variable (first : Trials M D f large xs ss attempts)
    (last : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) tail ys)
    (labels : Labels D f xs)
    (support : published xs ⊆ fourTopics)
include first last labels support
abbrev endpoint (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (xs : List Command)
    (ss tail : Steps N .open) (ys : List Action) (U : Nat) :=
  snapshot M (directory f large xs D) (after [] (ss ++ tail)) (endTheory large xs ys) U

variable (written : FamilyReading.Printed r (endpoint M D f large xs ss tail ys r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant (endTheory large xs ys) (.family r))
include written fmt free

theorem Trials.final_family (label : Option N)
    (name : ∀ j, label = some j → (directory f large xs D).refer j = r.d.typeName 0)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open ((ss ++ tail) ++ FinalGroup.last .open label S) ↔
      Verified .empty (actions large xs ++ ys) ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        ∃ pick, Assigned (endTheory large xs ys) r.d a pick := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  rw [presented_iff M _ _ _ F,split_checks M,← presented_iff M C,first.four_continued last labels support,
    and_assoc]
  refine and_congr_right fun accepted => and_congr_right fun _ => ?_
  have run := first.accepted_output last labels accepted
  exact run.family (run.four_conditions support _) written fmt free label name F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
