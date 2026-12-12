module

public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicRuns

/-! # Universal value observations on actual directional Transform commits

Visible executions carry their own clause firings, including administrative
work between commits. A finite maximal execution ending away from the
requested value and an infinite productive execution avoiding it both refute
the corresponding guarantee.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine SourceStep)
open BindingExecution (Object)
open StrictExecution (initial)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.EquationRules (placeRow moves)
open Uniform.DemandTransformation (current)
open InevitableObservation (Inevitable)

/-- The only physical initial condition is that the caller has loaded the
specified current row. In particular there is no target-side test for
value rules, contractions, or terminality. -/
theorem TermOutput.source_must_commits {m : Machine} {supply : List String} {out : DerivedEvaluator.Output}
    (result : TermOutput m supply out) (checks : mixedRunCheck m.language m.spec = true)
    {root : String} (decl : root ∈ m.language.typeNames) (src dst : Engine.RelationEnv)
    {s : Pattern} (well : Object m.language root s) (P : Pattern → Prop)
    {O : Type} [DecidableEq O] [Infinite O] (seed : SState O)
    (reads : ReadsBag seed {current (placeRow [] (.base out.code.sort) (out.load (termInput result.term root s)))}) :
    (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations dst out.entry.language.eraseBinderMetadata)
          out.target.clauses moves seed (placeRow [] (.base out.code.sort) (out.load (termInput result.term root s))) word →
      EvaluationCommitMust.Hits (fun row => ∃ v, row = placeRow [] (.base out.code.sort) (value out.code.layout root v) ∧ P v) word) ↔
      Inevitable (SourceStep src m.language m.spec) (fun v => m.spec.declaration.isValue v = true ∧ P v) s := by
  rw [load_termInput] at reads ⊢
  have source := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
  have layout := (Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok out.code from result.emitted)).1
  obtain ⟨sys,live⟩ : ∃ sys : StrictExecution.Realization m out.code.layout out.entry.language.eraseBinderMetadata root src dst
      (SortedExecution.rendering m out.code.layout root), sys.Invariant (initial m s) := by
    rw [layout]
    exact ⟨mixed_realization checks result.emitted out.read decl src dst, trivial,well⟩
  have input := (result.value_query ((mixedSourceCheck_iff ..).mp source) dst decl well well).1
  rw [load_termInput] at input
  have provider : out.Provider dst := fun h => by rw [result.forward] at h; contradiction
  exact sys.must_committed out P s live provider (mixed_static_gates source result.emitted out.read).2.1 []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) input seed reads

#print axioms TermOutput.source_must_commits
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
