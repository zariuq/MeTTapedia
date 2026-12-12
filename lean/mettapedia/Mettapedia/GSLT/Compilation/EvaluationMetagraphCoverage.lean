module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphPublic
public import Mettapedia.GSLT.Compilation.EvaluationPublicCoverage
public import Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping

/-! # Source admission for the two evaluator representations

The ordinary source conditions give an actual result of the public
preparer before any query, target layout, heap or set of occurrences is
supplied. A value query on source-typed terms can then be run against any occurrence
of the source value in a finite shared heap. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (World)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Control.AuthoredEvaluation (Machine deriveModule)
open PositionedEvaluation (PublicValue)

theorem metagraph_prepares {lib : ModuleProgram.Library} {src : Module} {text sort : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib src text policy = .ok m) (read : ModuleProgram.read lib src policy = .ok guest)
    (admission : SortedExecution.guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : sort ∈ m.language.typeNames) :
    ∃ p, SortedExecution.prepare? lib src text sort supply policy = some p ∧ p.machine = m ∧
      ∀ (O : Type) [DecidableEq O] (w : World O) (o : O) (s v : Pattern),
        w.sees o = some (EvaluationMetagraphValues.tree s) →
        OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) s →
        OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) v →
        PublicValue m p.out sort w o s v := by
  obtain ⟨p⟩ := always_prepares supply derived read admission ordinary fo decl
  have same := Except.ok.inj (p.derived.symm.trans derived)
  refine ⟨p,p.prepare?_self,same,?_⟩
  intro O inst w o s v view first last
  subst m
  exact p.metagraph_value w o s v view (accepts_of_source_objects p ordinary decl first last)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
