module

public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardBackend
public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingStatic

/-! # Exact public reachability for the source-checked directional evaluator

`mixedForwardCheck` certifies the directional `DeclaredRewriteRules` table on
`ReferenceStep.Fixed.Step` without checking `linearInstructions`; when
`mixedRunCheck` also holds, `deployed_steps` equates `Fixed.Step` with
schematic `ReferenceStep.Step` (see `mixed_forward_reach_schematic` in
`EvaluationMixedPublicRuns`). -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open ReferenceStep.Fixed (Step)
open Control.AuthoredEvaluation (Machine)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Uniform.DeclaredRewriteRules (compileAt? reach_exact)

/-- On every well-sorted input the selected output's reach observer finds
all finite reference paths. A completed no rules out every such path. -/
theorem mixed_forward_reach {m : Machine} (check : mixedForwardCheck m.language m.spec = true) (supply : List String) :
    let ty := TypeExpr.base (layout m.language).state
    ∃ c e installed, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧
      DerivedEvaluator.install e ty supply = .ok installed ∧ installed.backend = .forwardDeclarations ∧
      compileAt? e ty = some installed.target ∧
      ∀ (env : Engine.RelationEnv) (Γ : List TypeExpr) (free : FreeTypeContext) (s t : Pattern),
        OpenPatternWellSorted e.language.eraseBinderMetadata free Γ ty s →
        (((∃ depth fuel, installed.target.reach env Γ s t fuel depth = .yes) ↔
            Relation.ReflTransGen (Step env e.language.eraseBinderMetadata) s t) ∧
          ∀ fuel depth, installed.target.reach env Γ s t fuel depth = .no →
            ¬Relation.ReflTransGen (Step env e.language.eraseBinderMetadata) s t) := by
  obtain ⟨⟨class_,directions⟩,genuine⟩ := Bool.and_eq_true_iff.mp check |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨c,e,em,read⟩ := always_reads_checked class_
  have src := (mixedSourceCheck_iff ..).mp class_
  obtain ⟨valid,free,present⟩ := mixed_static_gates class_ em read
  have sort : (layout m.language).state ∈ e.language.eraseBinderMetadata.typeNames :=
    (Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok c from em)).2.1 ▸ present
  obtain ⟨each,yes⟩ := mixed_forward_table src (fun r mem => (directionalRowCheck_iff r).mp (List.all_eq_true.mp directions r mem))
    (by simpa only [List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] using genuine) em read
  obtain ⟨installed,selected,back,forward⟩ := selects_directional e _ supply valid free sort each yes
  exact ⟨c,e,installed,em,read,selected,back,forward,fun env Γ _ _ _ typed => reach_exact forward env Γ typed⟩

#print axioms mixed_forward_reach
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
