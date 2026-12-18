module

public import Mettapedia.GSLT.Compilation.DispatchPublicStages
public import Mettapedia.GSLT.Compilation.EvaluationRealizationMust

/-! # Universal publication through the actual compiled evaluator

Every maximal visible commitment history satisfies a publication predicate
exactly when the original dispatch judgment requires it. This conclusion
uses the fixed program and a valid initial store. No finite exploration
region or repeated-configuration cutoff enters the theorem.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPublicStages.Prepared
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open LanguageDef.ModuleSource (ApplicationPolicy Module)
open LanguageDef.WellSorted (checkOpenPatternWellSorted_sound)
open DispatchSourceResolution (Result MustResolve)
open DispatchRunRefinement (guest)
open DispatchStageMachine (wire published)
open EvaluationMachineLowering (value)
open EvaluationMachineLowering.StrictExecution (initial)
open InevitableObservation (Inevitable)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation (current)
open Uniform.EquationRules (placeRow moves)
variable {lib : ModuleProgram.Library} {src : Module} {text : String} {supply : List String}
    {f : AuthoredDispatchMachine.Interface} {policy : ApplicationPolicy} (b : Prepared lib src text supply f policy)

def observes (accept : Result → Prop) (t : Pattern) := ∃ r, t = b.goal r ∧ accept r

theorem must_reference (w : Pattern) (accept : Result → Prop) (well : b.acceptsStore w = true) :
    Inevitable (Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata) (b.observes accept) (b.start w) ↔
      MustResolve (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w accept := by
  obtain ⟨⟨object,typed⟩,_⟩ := (by simpa only [acceptsStore,Bool.and_eq_true] using well : _ ∧ _)
  let run := EvaluationMachineLowering.SortedExecution.realization b.read b.aligned b.signatures b.frames
    RelationEnv.empty RelationEnv.empty b.empty_rows
  let input := wire b.dispatch.stem (.scan 0 w)
  let pred := published b.dispatch.stem accept
  have live : run.Invariant (initial b.stage input) := ⟨trivial,checkOpenPatternWellSorted_sound typed⟩
  have law := run.must_value pred input live
  have valPred : (fun v => b.stage.spec.declaration.isValue v = true ∧ pred v) = pred := by
    funext v
    apply propext
    exact ⟨And.right,fun h => ⟨by obtain ⟨r,rfl,_⟩ := h; exact DispatchStageMachine.done_value b.qualifies r,h⟩⟩
  have readout : (fun t => ∃ v, t = value b.out.code.layout b.dispatch.sort v ∧ pred v) = b.observes accept := by
    funext t
    apply propext
    constructor
    · rintro ⟨v,rfl,r,rfl,h⟩
      exact ⟨r,rfl,h⟩
    · rintro ⟨r,rfl,h⟩
      exact ⟨_,rfl,r,rfl,h⟩
  rw [valPred,readout] at law
  exact law.symm.trans (DispatchStageMachine.source_must b.qualifies w object accept)

theorem schematic_must (w : Pattern) (accept : Result → Prop) (well : b.acceptsStore w = true)
    (reading : enabled b.out.entry.language.eraseBinderMetadata) :
    Inevitable (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata)
      (b.observes accept) (b.start w) ↔
      MustResolve (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w accept := by
  rw [← steps_eq RelationEnv.empty reading]
  exact b.must_reference w accept well

variable {O : Type} [DecidableEq O] [Infinite O]

theorem must_commits (w : Pattern) (accept : Result → Prop) (well : b.acceptsStore w = true) (seed : SState O)
    (reads : ReadsBag seed {current (placeRow [] (.base b.out.code.sort) (b.start w))}) :
    (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations RelationEnv.empty b.out.entry.language.eraseBinderMetadata)
      b.out.target.clauses moves seed (placeRow [] (.base b.out.code.sort) (b.start w)) word →
      EvaluationCommitMust.Hits (fun row => ∃ t, row = placeRow [] (.base b.out.code.sort) t ∧ b.observes accept t) word)
      ↔ MustResolve (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w accept := by
  have typed := checkOpenPatternWellSorted_sound (Bool.and_eq_true_iff.mp well).2
  exact (EvaluationCommitMust.equationFree b.out RelationEnv.empty b.empty_provider b.eqFree []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) (b.observes accept) (b.start w)
      typed seed reads).trans (b.must_reference w accept well)
end Mettapedia.GSLT.Compilation.DispatchPublicStages.Prepared
