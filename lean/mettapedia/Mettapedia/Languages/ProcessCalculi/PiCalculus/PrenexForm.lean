module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Mettapedia.OSLF.MeTTaIL.Syntax
import all MeTTailCore.MeTTaIL.Syntax
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredSemantics
import all Mettapedia.OSLF.MeTTaIL.Syntax.Surface
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationCompleteness
import all Mettapedia.Tools.ConstructorMatcher
import all Mettapedia.Tools.ExposedRepr
import all Mettapedia.Util.LinearHash
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredCommunication
import all Mettapedia.Data.List.EraseDups
import all Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationLawShapes
import all Mettapedia.GSLT.LanguageDef.WellSortedClosing
import all Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.BindingAgreement
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.Interaction
import all Mettapedia.OSLF.MeTTaIL.MatchSpec
import all Mettapedia.OSLF.MeTTaIL.Substitution
import all Mettapedia.GSLT.LanguageDef.BagNormalForm
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationKeeps
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution
import all Mettapedia.GSLT.LanguageDef.WellSorted
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
import all Mettapedia.OSLF.MeTTaIL.EquationalAdmission
import all Mettapedia.OSLF.MeTTaIL.FlowAdmission
import all Mettapedia.OSLF.MeTTaIL.GeneratedRuleValidation
import all Mettapedia.OSLF.MeTTaIL.Match
import all Mettapedia.OSLF.MeTTaIL.NameSubstitutionLaws
import all Mettapedia.OSLF.MeTTaIL.PatternCode
import all Mettapedia.OSLF.MeTTaIL.ScopedPattern
import all Mettapedia.OSLF.Framework.ConstructorCategory
import all Mettapedia.GSLT.LanguageDef.ClosedTermChecker
import all Mettapedia.GSLT.LanguageDef.EquationInvariant
import all Mettapedia.GSLT.LanguageDef.Interaction.IntroducedOperands
import all Mettapedia.GSLT.LanguageDef.Interaction.Migration
import all Mettapedia.GSLT.LanguageDef.Interaction.Presentability
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Generators
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationLawsCanon
import all Mettapedia.GSLT.LanguageDef.SchemaTyping
import all Mettapedia.GSLT.LanguageDef.StructuralCategory
import all Mettapedia.Languages.ProcessCalculi.PiCalculus.Syntax
import all Mettapedia.OSLF.MeTTaIL.BindingAgreement
import all Mettapedia.OSLF.MeTTaIL.ContextualStep
import all Mettapedia.OSLF.MeTTaIL.DerivedContexts
import all Mettapedia.OSLF.MeTTaIL.Engine
import all Mettapedia.OSLF.MeTTaIL.UnaryNumerals
import all Mettapedia.OSLF.Formula
import all Mettapedia.OSLF.Framework.DerivedTyping
import all Mettapedia.OSLF.Framework.TypeSynthesis
import all Mettapedia.GSLT.LanguageDef.ContinuationRetyping
import all Mettapedia.GSLT.LanguageDef.EquationSemantics
import all Mettapedia.GSLT.LanguageDef.InteractionCut
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationTails
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Typed
import all Mettapedia.GSLT.LanguageDef.SemanticCategory
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Engine
import all Mettapedia.OSLF.MeTTaIL.LogicSemantics
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
import all Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
import all Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
import all Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution
import all Mettapedia.OSLF.Framework.CategoryBridge
import all Mettapedia.OSLF.Framework.DerivedModalities
import all Mettapedia.OSLF.Framework.GSLTTypeSynthesis
import all Mettapedia.OSLF.Framework.GeneratedTyping
import all Mettapedia.OSLF.Framework.ModalEquivalence
import all Mettapedia.OSLF.Framework.RewriteSystem
import all Mettapedia.OSLF.Framework.ToposReduction
import all Mettapedia.Data.FreshString
import all Mettapedia.GSLT.Core.GSLT
import all Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationValidation
import all Mettapedia.GSLT.LanguageDef.InteractiveCategory
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Coherence
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationRawLaws
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.SemanticSubstitution
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.StructuralCongruence
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Types
import all Mettapedia.OSLF.MeTTaIL.ReferenceStep
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
import all Mettapedia.OSLF.MeTTaIL.ReflectionProfile
import all Mettapedia.OSLF.MeTTaIL.ScopedRuleExecution
import all Mettapedia.OSLF.Syntax.ObservationClosure
import all Mettapedia.OSLF.Framework.ConstructorFibration
import all Mettapedia.CategoryTheory.DeFinettiCategoricalInterface
import all Mettapedia.CategoryTheory.DeFinettiExports
import all Mettapedia.CategoryTheory.DeFinettiHausdorffBridge
import all Mettapedia.CategoryTheory.DeFinettiKernelInterface
import all Mettapedia.CategoryTheory.DeFinettiPermutationCone
import all Mettapedia.CategoryTheory.DeFinettiSequenceKernelCone
import all Mettapedia.CategoryTheory.FuzzyFrame
import all Mettapedia.CategoryTheory.Hypercube
import all Mettapedia.CategoryTheory.LambdaTheory
import all Mettapedia.GSLT.Core.LambdaTheoryCategory
import all Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecoration
import all Mettapedia.GSLT.LanguageDef.LogicExtension
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Completeness
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationContext
import all Mettapedia.GSLT.Topos.PredicateFibration
import all Mettapedia.Logic.LP.Core
/-!
# Prenex forms of π processes

π's canonical form is the restriction-block theory's at π's blocks (`Blocks.piBlock`): modulo π's static theory a
process is a block of restrictions over a bag of components, each an input, an output or a replicated input, with
canonical parts inside. The theory makes it sound and complete at every sort; the controls below read it on named
processes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm

open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (canon)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piBlock)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern)

/-! ### Controls -/

/-- `(νa) 0` is `0`. -/
example : canon piBlock (piToPattern (.nu "a" .nil)) = canon piBlock (piToPattern .nil) := by decide +kernel

/-- Extrusion: `(νx)(x⟨w⟩ | a⟨b⟩)` and `(νx) x⟨w⟩ | a⟨b⟩`. -/
example :
    canon piBlock (piToPattern (.nu "x" (.par (.output "x" "w") (.output "a" "b")))) =
      canon piBlock (piToPattern (.par (.nu "x" (.output "x" "w")) (.output "a" "b"))) := by
  decide +kernel

/-- Exchange: `(νx)(νy) x⟨y⟩` and `(νy)(νx) x⟨y⟩`. -/
example :
    canon piBlock (piToPattern (.nu "x" (.nu "y" (.output "x" "y")))) =
      canon piBlock (piToPattern (.nu "y" (.nu "x" (.output "x" "y")))) := by
  decide +kernel

/-- Inside a guard: `a(z).(νx)0` and `a(z).0`. -/
example :
    canon piBlock (piToPattern (.input "a" "z" (.nu "x" .nil))) = canon piBlock (piToPattern (.input "a" "z" .nil)) := by
  decide +kernel

/-- **Negative**: a restriction does not leave a guard: `(νx) a(z).x⟨z⟩` and `a(z).(νx) x⟨z⟩` differ. -/
example :
    canon piBlock (piToPattern (.nu "x" (.input "a" "z" (.output "x" "z")))) ≠
      canon piBlock (piToPattern (.input "a" "z" (.nu "x" (.output "x" "z")))) := by
  decide +kernel

/-- **Negative**: two outputs on one private channel are not two outputs on two private channels. -/
example :
    canon piBlock (piToPattern (.nu "v" (.par (.output "c" "v") (.output "c" "v")))) ≠
      canon piBlock (piToPattern (.nu "v" (.nu "u" (.par (.output "c" "v") (.output "c" "u"))))) := by
  decide +kernel

end Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm
