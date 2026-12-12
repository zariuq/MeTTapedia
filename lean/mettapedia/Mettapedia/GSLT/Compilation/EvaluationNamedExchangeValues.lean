module

public import Mettapedia.GSLT.Compilation.EvaluationNamedExchangeExecution
public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicRuns
public import Mettapedia.GSLT.Compilation.EvaluationMixedRunControls

/-! # Source values at the original named exchange entry

The query accepts a closed well-sorted input of the authored language.
Its meaning is evaluation according to the authored occurrence declaration
on the canonical term representation. Every candidate payload is covered.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine SourceStep deriveModule)
open BindingExecution (Object)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (core surface names_derived core_derived)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (text)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (source_gate)

/-- All closed well-sorted inputs at every declared sort of the *unmodified
authored module* have the stated public query law. A finite completed no
excludes every source evaluation reaching the requested value. -/
theorem named_source_values (supply : List String) (interface : AuthoredDispatchMachine.Interface) :
    let module_ := DeclaredRewriteRuleControls.PermutingRule.module
    ∃ (m : Machine) (out : DerivedEvaluator.Output) (term : out.boundary = .term),
      deriveModule [] module_ text = .ok m ∧ DerivedEvaluator.compile [] module_ text supply interface = .ok out ∧
      out.installed.backend = .forwardDeclarations ∧
      ∀ (root : String), root ∈ m.language.typeNames → ∀ (src dst : Engine.RelationEnv)
        (s : Pattern), Object m.language root s → ∀ v : Pattern,
          let a := out.load (termInput term root s)
          let b := value out.code.layout root v
          let meaning := Relation.ReflTransGen (SourceStep src m.language.eraseBinderMetadata m.spec) s v ∧
            m.spec.declaration.isValue v = true
          (((∃ depth fuel, out.target.reach dst [] a b fuel depth = .yes) ↔ meaning) ∧
            ∀ fuel depth, out.target.reach dst [] a b fuel depth = .no → ¬meaning) := by
  obtain ⟨a,b,namedCompile,coreCompile,agree⟩ := named_public_outputs supply interface
  obtain ⟨b',compiled,certificate⟩ := authored_forward_output core_derived source_gate supply interface
  obtain rfl := Except.ok.inj (compiled.symm.trans coreCompile)
  refine ⟨surface,a,agree.namedTerm,names_derived,namedCompile,agree.namedForward,?_⟩
  intro root inSource src dst s well v
  have included : surface.language.terms ⊆ core.language.terms := fun _ mem => mem
  have coreWell : Object core.language root s := ⟨well.1.of_terms_subset included,well.2⟩
  have law := certificate.source_values RunControls.exchange_gates.1 inSource src dst coreWell v
  dsimp only at law ⊢
  simp_rw [agree.verdict dst [] root s v]
  exact law

/-- The raw guest's reduct still carries its displayed binder names. The
canonical observation discards those labels while retaining the swapped
indices. This distinguishes literal printed endpoints from source values. -/
theorem named_reduct_display :
    let start := DeclaredRewriteRuleControls.start
    let swapped := DeclaredRewriteRuleControls.swapped
    let written := (ReferenceStep.stepsAt Engine.RelationEnv.empty surface.language 1 start).map Prod.snd
    let normal := (ReferenceStep.stepsAt Engine.RelationEnv.empty core.language 1 start).map Prod.snd
    written ≠ [swapped] ∧ written.map Pattern.eraseBinderMetadata = [swapped] ∧ normal = [swapped] := by
  decide_cbv

#print axioms named_source_values
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
