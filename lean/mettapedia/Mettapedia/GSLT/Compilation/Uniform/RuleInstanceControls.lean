module

import Mettapedia.GSLT.Compilation.Uniform.RuleInstances
import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages.FullLambda
import Mettapedia.OSLF.MeTTaIL.GeneralPremiseControls
import Mettapedia.OSLF.MeTTaIL.GeneralTypedSitesGenerator
import Mettapedia.OSLF.MeTTaIL.StructuralDescentScheduledExecution

/-! # Rule instances through arguments and binder ports -/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.RuleInstanceControls

open Mettapedia.GSLT.Corpus (fullLambda)
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames openNames_named)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.OSLF.MeTTaIL.Syntax

private def redex : Pattern := .apply "App" [lamRedex, err]
private def reduct : Pattern := .apply "App" [lamId, err]
private def body : Pattern := .apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0]
private def portSite : SiteData :=
  ((SiteData.here [term.2] term.2 body).wrapLambda none term.2).wrapApplication 0 "Lam" [.lambda none body] 0

private theorem beta_at_port (base : BasePremiseEvaluator) :
    SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term lamRedex [.port 0]
      portSite.typingFrames lamId := by
  have generated : portSite ∈ generate fullLambda term.1 .all [] term.2 lamRedex := by decide +kernel
  have licensed := generate_sound fullLambda term.1 .all [] term.2 lamRedex portSite generated
  apply (RuleInstances.sortedFramedAt_port_iff_of_licensed
    (domain := term.2) (codomain := term.2) (b := .lambda none body) (arity := 1) (body := body)
    licensed lamRedex_formed rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl).mpr
  refine ⟨.bvar 0, [], rfl, ?_⟩
  intro names length _ _
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
  refine .root (RuleInstances.root_iff_sortedStep.mpr ?_)
  have opened : openNames 0 [x] (.bvar 0) = .fvar x := openNames_named 0 [x] ⟨0, by simp⟩
  rw [show openNames 0 [x] body = _ from openNames_redexBody x, opened]
  exact fullLambda_beta_open base (extend_named x)

/-- The `Beta` instance uses the name introduced by `Lam`. The enclosing
`App` keeps both the port address and its declaration witness. -/
theorem fullLambda_beta_at_argument_port (base : BasePremiseEvaluator) :
    let site := portSite.wrapApplication 1 "App" [lamRedex, err] 0
    site ∈ generate fullLambda term.1 .all [] term.2 redex ∧
      SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term redex [.argument 0, .port 0]
        site.typingFrames reduct ∧
      (∀ target, SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term redex
          [.argument 0, .port 0] site.typingFrames target →
        ∃ innerTarget, target = .apply "App" [innerTarget, err] ∧
          SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term lamRedex [.port 0]
            portSite.typingFrames innerTarget) ∧
      (∃ (free : FreeTypeContext) (before after : Pattern) (fuel : Nat),
        Nonempty (RuleInstances.CheckedInstance base fullLambda free fuel [] site.focusType before after)) := by
  intro site
  let outerSite := (SiteData.here [] term.2 lamRedex).wrapApplication 1 "App" [lamRedex, err] 0
  have generated : site ∈ generate fullLambda term.1 .all [] term.2 redex := by decide +kernel
  have outerGenerated : outerSite ∈ generate fullLambda term.1 .all [] term.2 redex := by decide +kernel
  have outerLicensed := generate_sound fullLambda term.1 .all [] term.2 redex outerSite outerGenerated
  have framed : SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term redex
      [.argument 0, .port 0] site.typingFrames reduct :=
    RuleInstances.sortedFramedAt_append_of_licensed (address := [.argument 0])
      outerLicensed
      (app_formed lamRedex_formed) rfl (by decide +kernel) (by intro i; simp) (beta_at_port base)
  refine ⟨generated, framed, ?_, RuleInstances.checkedInstance_of_framedAt
    (generate_sound fullLambda term.1 .all [] term.2 redex site generated) rfl
    (RuleInstances.framedAt_iff.mp framed)⟩
  intro target step
  obtain ⟨innerTarget, filled, below⟩ := RuleInstances.sortedFramedAt_suffix_of_licensed
    (address := [.argument 0]) (suffix := [.port 0]) (suffixFrames := portSite.typingFrames)
    outerLicensed rfl (by intro i; simp) step
  exact ⟨innerTarget, filled.symm, below⟩

/-- The same address refuses a witness that changes the sort of the binder. -/
theorem fullLambda_wrong_port_sort_refused (base : BasePremiseEvaluator) (target : Pattern) :
    ¬ SortedFramedAt fullLambda (RuleInstances.Root base fullLambda) term redex [.argument 0, .port 0]
      [.application 1 0, .application 0 0, .lambda (.base "Name")] target := by
  intro step
  obtain ⟨_, _, _, _, read⟩ := typeAtVia_of_sortedFramedAt step
  have refused : typeAtVia fullLambda term.2 redex [.argument 0, .port 0]
      [.application 1 0, .application 0 0, .lambda (.base "Name")] = none := by decide +kernel
  rw [refused] at read
  cases read

#print axioms fullLambda_beta_at_argument_port
#print axioms fullLambda_wrong_port_sort_refused

namespace Premised

open Mettapedia.OSLF.MeTTaIL.GeneralPremise
open Mettapedia.OSLF.MeTTaIL.StructuralDescent.Scheduled (Goal Result run start)

private def acceptCongruence : RewriteRule where
  name := "accept-argument"
  typeContext := [("before", Controls.term), ("after", Controls.term)]
  left := .apply "Accept" [.fvar "before"]
  right := .apply "Accept" [.fvar "after"]
  premises := [.congruence (.fvar "before") (.fvar "after")]

private def environment : Environment :=
  { Controls.environment with
      language := { Controls.language with rewrites := Controls.language.rewrites ++ [acceptCongruence] }
      specifications := Controls.environment.specifications ++
        [(2, Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference.inferredSpec acceptCongruence)] }

private def source : Pattern := Controls.source [Controls.zero, Controls.zero]
private def target : Pattern := .apply "Accept" [Controls.zero]
private def goal : Goal := .root 2 [] Controls.term source 1

private def observation (answer : Result environment goal) : Pattern × List (Nat × List TypeExpr × Pattern × Pattern) :=
  match answer with
  | .root _ _ _ history result _ => (result, history.flatMap Controls.scopedChildReadout)

/-- A scheduled root with a scoped premise can fire at the generated site
inside a declared argument. Its history records the child's name telescope. -/
theorem scheduled_scoped_root_at_argument :
    let enclosing := Pattern.apply "Accept" [source]
    let site := (SiteData.here [] Controls.term source).wrapApplication 3 "Accept" [source] 0
    SortedFramedAt environment.language (RuleInstances.InterpretedRoot environment (fun _ => ordinaryInterpretation))
      (environment.free, Controls.term) enclosing [.argument 0] site.typingFrames (.apply "Accept" [target]) ∧
    Formed environment.language (environment.free, Controls.term) (.apply "Accept" [target]) ∧
    ∃ trace captured completed history,
      RootFiring environment [] Controls.term source 1 trace captured completed history target ∧
      history.flatMap Controls.scopedChildReadout =
        [(0, [Controls.name], .apply "Successor" [Controls.zero], Controls.zero)] := by
  intro enclosing site
  let state := run environment goal 512 (start environment goal)
  have observed : state.answers.map observation =
      [(target, [(0, [Controls.name], .apply "Successor" [Controls.zero], Controls.zero)])] := by
    decide +kernel
  obtain ⟨answer, _, result⟩ := List.mem_map.mp (show
      (target, [(0, [Controls.name], .apply "Successor" [Controls.zero], Controls.zero)]) ∈
        state.answers.map observation by rw [observed]; exact List.mem_singleton_self _)
  cases answer with
  | root trace captured completed history actual valid =>
      dsimp only [observation] at result
      obtain ⟨rfl, child⟩ := Prod.mk.inj result
      have generated : site ∈ generate environment.language environment.free .all [] Controls.term enclosing := by
        decide +kernel
      have licensed := generate_sound environment.language environment.free .all [] Controls.term enclosing site generated
      have framed : SortedFramedAt environment.language
          (RuleInstances.InterpretedRoot environment (fun _ => ordinaryInterpretation))
          (environment.free, Controls.term) enclosing [.argument 0] site.typingFrames (.apply "Accept" [target]) :=
        RuleInstances.sortedFramedAt_of_licensed licensed
          (checkOpenPatternWellSorted_sound (by decide +kernel)) rfl (by decide +kernel) (by intro i; simp)
          ⟨1, trace, captured, completed, history, valid⟩
      exact ⟨framed, (RuleInstances.InterpretedRoot.framedAt_formed framed).2,
        trace, captured, completed, history, valid, child⟩

/-- Removing the required provider row exhausts the root search. -/
theorem missing_provider_row_drains :
    let missing := { environment with provider := { environment.provider with rows := [] } }
    let state := run missing goal 512 (start missing goal)
    state.answers.isEmpty = true ∧ Scheduler.complete state = true := by
  decide +kernel

/-- The source name has to be declared in the context of the selected hole. -/
theorem missing_free_name_refuses_root :
    ¬ RuleInstances.InterpretedRoot environment (fun _ => ordinaryInterpretation)
      (FreeTypeContext.empty, Controls.term) source target := by
  rintro ⟨index, trace, captured, completed, history, firing⟩
  cases firing with
  | fire _ _ _ typed _ _ _ _ _ =>
      have checked : checkOpenPatternWellSorted environment.language FreeTypeContext.empty [] Controls.term source = true :=
        checkOpenPatternWellSorted_complete typed
      have refused : checkOpenPatternWellSorted environment.language FreeTypeContext.empty [] Controls.term source = false := by
        decide +kernel
      rw [refused] at checked
      cases checked

#print axioms scheduled_scoped_root_at_argument
#print axioms missing_provider_row_drains
#print axioms missing_free_name_refuses_root

end Premised

end Mettapedia.GSLT.Compilation.Uniform.RuleInstanceControls
