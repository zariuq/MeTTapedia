module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicInterpretation

/-!
# A typing criterion for mixed libraries with mutual groups

The same ordered list of reference comparisons decides the source
article and the selection problem. The latter also tests the names
of all earlier dependencies. The resulting library uses the proposed
public records and laws. Restoring field levels affects neither.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open FamilyFormation
open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Core (result)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications questions)
open RawPublications (Fits)
open CollectedFamilies (Justified)
open LeanDeclarations.Revised (Builds collect)
open UnseenValues (AlikeLists)
open SelectedSpine (Host)
open Execution (Checks)
open Files (Names)

namespace PublicArticle

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old short : Library N} {t : Theory} {p : Policy} {ss : Steps N p} {xs : List Action} {qs : Tests}

variable (pinned : α.allowUnsafe = false)
include pinned

theorem File.relative (file : File M f refer α p old t ss xs qs) (F : Host N)
    (prior : Base f α old t) (same : AlikeLists old short) (free : Fits t xs)
    (projections : ProjectionUniverses.checked t (publications xs) = true) :
    Checks F p short ss ↔ (publishing N p).Scoped (old.map Prod.fst) ss ∧ Satisfied qs := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (RelativeSelection.selections M C F prior.ordered same).trans
    (and_congr_right fun scope => (file.read C pinned prior free projections scope).1)

variable (file : File M f refer α p [] .empty ss xs qs) (free : Fits .empty xs)
    (projections : ProjectionUniverses.checked .empty (publications xs) = true)
include file free projections

theorem File.source (C : GuardedPremises.Interpretation (Names N))
    (scope : (publishing N p).Scoped [] ss) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ ↔ Satisfied qs :=
  (DeclarationOrder.checked_iff C scope).trans
    (file.read C pinned (start f α) free projections scope).1

theorem File.selected (F : Host N) :
    Checks F p [] ss ↔ (publishing N p).Scoped [] ss ∧ Satisfied qs :=
  file.relative pinned F (start f α) .nil free projections

theorem File.both (scope : (publishing N p).Scoped [] ss) (tests : Satisfied qs) :
    (∀ F : Host N, Checks F p [] ss) ∧ Outcome α .empty xs := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ⟨fun F => (file.selected pinned free projections F).mpr ⟨scope,tests⟩,
    (file.read C pinned (start f α) free projections scope).2 tests⟩

theorem File.history (F : Host N) (used : Checks F p [] ss) :
    Builds α (result .empty (publications xs)) (collect .empty .empty (publications xs)) ∧
    History α (result .empty (publications xs)) ∧
    (collect .empty .empty (publications xs)).Exact (result .empty (publications xs)) ∧
    ∀ q ∈ questions .empty xs, Answer α q.1 q.2 := by
  obtain ⟨scope,tests⟩ := (file.selected pinned free projections F).mp used
  obtain ⟨issued,asked⟩ := (file.both pinned free projections scope tests).2
  have built := issued.builds .empty
  exact ⟨built,built.exact_library.1,built.exact_library.2,asked⟩

theorem File.failed {base : Theory} {q : Test} (member : (base,q) ∈ qs)
    (missing : ¬ q.holds base) (F : Host N) : ¬ Checks F p [] ss :=
  fun used => missing (((file.selected pinned free projections F).mp used).2 _ member)

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
