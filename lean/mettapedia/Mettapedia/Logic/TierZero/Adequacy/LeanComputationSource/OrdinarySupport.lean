module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceDeclarations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleJoining

/-!
# Ordinary declarations recover their own source scope

After a publication the same address supports every visible use of
the new record. The reference condition on an unpublished question
supplies only its term comparisons. Thus the source scope test can
be derived at every prefix, including after opaque declarations.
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
open Revision (Theory Single)
open Revision.Core (Event)
open OrdinaryHistory (Sequence)
open FamilyControls (Directory)
open OrdinaryPrefix (active Prefix)
open OrdinaryAgreement (Distinct)
open Articles (Policy publishing)
open DeclarationOrder (Library after)
open OriginalArticle (Steps)
open OrdinaryArticleAgreement (Action Encoding publications questions)
open ArticleJoining (lift)
open Execution (Checks)
open SelectedSpine (Host)
open _root_.Lean (Name)

namespace PrintedNames

noncomputable section

variable {α : AxiomPolicy} {t : Theory} {cs : List ConstInfo}

theorem constants :
    IndependentFamilies.Sequence α t (cs.map Event.constant) ↔ Sequence α t cs := by
  induction cs generalizing t with
  | nil => exact iff_of_true .empty .empty
  | cons c cs ih =>
    rw [List.map_cons]
    constructor
    · intro published
      cases published with
      | next head tail =>
        obtain ⟨unused,legal,step⟩ := LeanDeclarations.Revised.constant_iff.mp head
        exact .next unused legal step (ih.mp tail)
    · intro published
      cases published with
      | next unused legal step tail =>
        exact .next (LeanDeclarations.Revised.constant_iff.mpr ⟨unused,legal,step⟩) (ih.mpr tail)

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N} {refer : N → Name}
    {old : Library N} {p : Policy} {ss : Steps N p} {xs : List Action}

variable (input : Encoding M d refer α p ss xs)
include input

theorem ordered (before : Prefix M d refer old t) (valid : t.Valid)
    (sig : Signature d (old.map Prod.fst) t .safe)
    (issued : Sequence α t (publications xs)) (asked : ∀ q ∈ questions t xs, Single α q.1 q.2) :
    (publishing N p).Scoped (old.map Prod.fst) ss ∧
    Signature d ((after old ss).map Prod.fst) (t.append (publications xs)) .safe := by
  induction input generalizing old t with
  | empty => exact ⟨trivial,sig⟩
  | @ask S ci ss xs read _ _ ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp asked
    obtain ⟨rest,final⟩ := ih before valid sig issued more
    exact ⟨⟨sig.scopedAt read head p,rest⟩,final⟩
  | @publish a S ci ss xs line _ _ ih =>
    cases issued with
    | next vacant allowed step more =>
      have free := (before.fresh line).mpr vacant
      have advance := sig.advance valid line.emitted step
      rw [line.label] at advance
      have next := (Revision.Step.preserves valid (.single vacant allowed step)).2
      obtain ⟨rest,final⟩ := ih (before.publish line free) next advance more asked
      exact ⟨⟨⟨free,sig.scopedAt line.emitted step p⟩,rest⟩,final⟩

theorem scope (issued : Sequence α .empty (publications xs))
    (asked : ∀ q ∈ questions .empty xs, Single α q.1 q.2) :
    (publishing N p).Scoped [] ss :=
  (ordered input OrdinaryPrefix.initial Theory.init (.initial _) issued asked).1

theorem from_mixed (issued : IndependentFamilies.Sequence α .empty
      (MixedArticleAgreement.publications (xs.map lift)))
    (asked : ∀ q ∈ MixedArticleAgreement.questions .empty (xs.map lift),
      MixedArticleAgreement.Question α q.1 q.2) :
    (publishing N p).Scoped [] ss := by
  rw [ArticleJoining.issued,constants] at issued
  rw [ArticleJoining.requested,List.forall_mem_map] at asked
  exact scope input issued (fun q m => (asked q m).2)

theorem agreement (labels : Distinct d (active d refer)) (F : Host N) :
    Checks F p [] ss ↔ Sequence α .empty (publications xs) ∧
      ∀ q ∈ questions .empty xs, Single α q.1 q.2 :=
  (input.selected labels F).trans ⟨And.right,fun h => ⟨scope input h.1 h.2,h⟩⟩

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
