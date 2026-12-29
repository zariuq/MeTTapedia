module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedArticleAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryArticleAgreement
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Joining a printed article to independent mixed contributions

An ordinary prefix establishes the exact vocabulary used at each
of its publication positions. A subsequent mixed plan is attached
to that prefix, including its unpublished questions. The result
can be checked against the original statements even when the
receiving interpreter has shortened the proofs of previous theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying assumed AlikeLists)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open SelectedSpine (Host)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open IndependentFamilies (Sequence)
open OriginalArticle (Steps)
open Execution (Checks)

open MixedHistory (Decision Plan)
open MixedFormation (Printed PolicyFor)
open MixedReadback (Correspondence)
open FieldIndices (Scope)
open DeclarationOrder (Ready tasks after)
open PublicationOrder (Vacant)

open MixedArticleAgreement (Action Encoding Material Question publications questions)
open OrdinaryPrefix (active Prefix)
open OrdinaryAgreement (Distinct)
open FamilyControls (Directory environment)

namespace ArticleJoining

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {refer : N → Name} {old short : Library N}
    {t : Theory} {α : AxiomPolicy} {p : Policy} {ci : ConstInfo} {S : Files.Says N}
    {xs : List Action} {ss tail : Steps N p} {es : List Event} {d : Directory N}
    {ordinary : List OrdinaryArticleAgreement.Action}

theorem relative (F : Host N) (input : Encoding M refer α p old t ss xs) (valid : t.Valid)
    (ordered : (old.map Prod.fst).Nodup) (same : AlikeLists old short) :
    Checks F p short ss ↔ (publishing N p).Scoped (old.map Prod.fst) ss ∧
      Sequence α t (publications xs) ∧ ∀ q ∈ questions t xs, Question α q.1 q.2 := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (RelativeSelection.selections M C F ordered same).trans
    (and_congr_right fun names => input.ready C valid ordered names)

def lift : OrdinaryArticleAgreement.Action → Action
  | .publish ci => .publish (.constant ci)
  | .ask ci => .ask (.constant ci)

theorem issued (xs : List OrdinaryArticleAgreement.Action) :
    publications (xs.map lift) = (OrdinaryArticleAgreement.publications xs).map Event.constant := by
  induction xs with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | ask => exact ih
    | publish ci => exact congrArg (List.cons (.constant ci)) ih

theorem outcome (t : Theory) (xs : List OrdinaryArticleAgreement.Action) :
    result t (publications (xs.map lift)) = t.append (OrdinaryArticleAgreement.publications xs) := by
  rw [issued,result]
  generalize OrdinaryArticleAgreement.publications xs = cs
  induction cs generalizing t with
  | nil => rfl
  | cons ci cs ih =>
    rw [List.map_cons,List.foldl_cons,Event.next_eq]
    exact ih _

theorem requested (t : Theory) (xs : List OrdinaryArticleAgreement.Action) :
    questions t (xs.map lift) = (OrdinaryArticleAgreement.questions t xs).map fun q => (q.1,.constant q.2) := by
  induction xs generalizing t with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | ask ci => exact congrArg (List.cons (t,.constant ci)) (ih t)
    | publish ci => exact ih (t.append [ci])

theorem first (labels : Distinct d (active d refer))
    (earlier : OrdinaryArticleAgreement.Encoding M d refer α p ss ordinary)
    (bound : Prefix M d refer old t) (scope : (publishing N p).Scoped (old.map Prod.fst) ss) :
    Encoding M refer α p old t ss (ordinary.map lift) := by
  induction earlier generalizing old t with
  | empty => exact .empty
  | @ask S ci ss xs printed auth _ ih =>
    refine .ask (name := ci.name) ?_ (ih bound scope.2)
    exact .printed (P := active d refer) (root := environment M d ci.uvars) (rule := .scoped)
      (.ordinary (bound.exactBook labels _)) (OrdinaryAcceptance.proposal printed) auth
  | @publish a S ci ss xs line auth _ ih =>
    refine .publish ?_ ?_ (ih (bound.publish line scope.1.1) scope.2)
    · rw [line.name]
      exact .printed (P := active d refer) (root := environment M d ci.uvars) (rule := .scoped)
        (.ordinary (bound.exactBook labels _)) (OrdinaryAcceptance.proposal line.emitted) auth
    · intro _
      exact ⟨fun _ h => by
        obtain rfl := List.mem_singleton.mp h
        exact (bound.fresh line).mp scope.1.1,by nofun⟩

theorem combine (labels : Distinct d (active d refer))
    (earlier : OrdinaryArticleAgreement.Encoding M d refer α p ss ordinary)
    (bound : Prefix M d refer old t) (scope : (publishing N p).Scoped (old.map Prod.fst) ss)
    (later : Plan M refer α p (after old ss) (t.append (OrdinaryArticleAgreement.publications ordinary))
      tail es) :
    ∃ ys, publications ys = es ∧ Encoding M refer α p old t (ss ++ tail) (ordinary.map lift ++ ys) := by
  obtain ⟨ys,active,rest⟩ := MixedArticleAgreement.of_plan later
  rw [← outcome] at rest
  exact ⟨ys,active,(first labels earlier bound scope).append rest⟩

/-- A later contribution cannot conceal an invalid earlier check.
Conversely no assumption about acceptance of the prefix is needed
to state the equivalence. -/
theorem joined (labels : Distinct d (active d refer))
    (earlier : OrdinaryArticleAgreement.Encoding M d refer α p ss ordinary)
    (later : Plan M refer α p (after [] ss)
      (Theory.empty.append (OrdinaryArticleAgreement.publications ordinary)) tail es)
    (F : Host N) :
    Checks F p [] (ss ++ tail) ↔ (publishing N p).Scoped [] (ss ++ tail) ∧
      Spec.OrdinaryHistory.Sequence α .empty (OrdinaryArticleAgreement.publications ordinary) ∧
      ∀ q ∈ OrdinaryArticleAgreement.questions .empty ordinary, Revision.Single α q.1 q.2 := by
  constructor
  · intro run
    have front := (RelativeSelection.split M (old := []) List.nodup_nil run).1
    exact ⟨DeclarationOrder.scoped_steps run,((earlier.selected labels F).mp front).2⟩
  · rintro ⟨scope,steps,asked⟩
    obtain ⟨front,back⟩ := RelativeSelection.scope_append (old := []) |>.mp scope
    have start := (earlier.selected labels F).mpr ⟨front,steps,asked⟩
    have valid := (Spec.OrdinaryHistory.revised .empty steps).valid
    exact RelativeSelection.splice M (old := []) List.nodup_nil start (((later.steps valid).2 F).mp back)

end
end ArticleJoining
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
