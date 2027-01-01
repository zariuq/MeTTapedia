module

public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence
public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.GSLT.LanguageDef.SortedStepModuleControls

/-!
# Controls: the compiled step on object terms

Each control compiles a typed presentation and reads the compiled relation of steps from an object term through
`TypedCorrespondence.derives_step_iff_typed`: no splice or open-row argument is supplied, only the presentation's
typing, its alignment and the empty relation environment.

* `Grow` binds a bag as a whole argument and splices it. In the closed context its compiled step from `k({b})` is
  the reference step to `k({a, b})` (`grow_compiled`). Over a free atom `s` of the bag type the context is not
  collection-free: `k(s)` is an object term whose reference step keeps the tail open, its splice does not close, and
  the compiled program derives nothing from it (`atom_not_compiled`).
* The authored presentations that splice a variable bound as a whole value: the ground CHR kernel's `RestoreCons`
  with `RestoreNil` (`chr_compiled`), Python's `StepEvalVar` (`evalVar_compiled`), and Soufflé's `ApplyInstance`
  with `Membership` (`apply_compiled`). Each compiles, and its compiled step from the control's source is exactly
  the reference step, to an object term of the source's sort.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step StepValid)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (base base_sorted growLanguage growLanguage_valid
  growLanguage_choice growLanguage_typesRedexes grownSource grownTarget atomSource atomTarget bagAtomContext
  elementSort growRule)
open Mettapedia.GSLT.LanguageDef.SortedRewritingModuleControls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Clause Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open TypedCorrespondence (derives_step_iff_typed splicesClose_of_object)

/-- The empty environment offers no rows of its own. -/
theorem empty_rows (language : LanguageDef.Source) (free : FreeTypeContext) :
    ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? [] relation asked.length = some argTypes →
      row ∈ RelationEnv.empty.tuples relation asked → RowSorted language free argTypes row :=
  fun _ member => absurd member List.not_mem_nil

/-- With no relation declared, the built-in rows answer no declared relation. -/
theorem empty_builtinRows (language : LanguageDef.Source) (free : FreeTypeContext) :
    ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? [] relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row :=
  builtinRows_sorted_of_eq_undeclared rfl

/-! ## A bag bound as a whole argument -/

theorem growLanguage_aligned : ReferenceProfile growLanguage := by
  unfold ReferenceProfile
  decide +kernel

/-- **Positive.** In the closed context the compiled step from `k({b})` is the reference step to `k({a, b})`. -/
theorem grow_compiled : ∃ program, clausesOf growLanguage [] = .ok program ∧
    (∀ w : Expr, Derives (premiseRelations RelationEnv.empty growLanguage) program stepRelation
        (encode grownSource) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty growLanguage grownSource t ∧
        OpenPatternWellSorted growLanguage FreeTypeContext.empty [] elementSort t) ∧
    Derives (premiseRelations RelationEnv.empty growLanguage) program stepRelation (encode grownSource)
      (encode grownTarget) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf growLanguage [] = .ok program := ⟨_, rfl⟩
  have correspondence := fun w : Expr => derives_step_iff_typed (signatures := []) growLanguage_valid
    growLanguage_choice growLanguage_aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) (TypesRedexes.typesRedexesAt (growLanguage_typesRedexes _) _)
    (clausesOf_spec computed).1
    (type := elementSort) (s := grownSource) nil_mem_collectionFreeContexts_empty
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (w := w)
  refine ⟨program, computed, correspondence, (correspondence _).mpr ⟨_, rfl, ?_, ?_⟩⟩
  · exact (contextualStep_iff_step RelationEnv.empty growLanguage growLanguage_aligned).mp
      (step_of_sortedStep Mettapedia.GSLT.LanguageDef.SortedRewritingControls.grow_raw_step_sorted)
  · exact sortedStep_preserves Mettapedia.GSLT.LanguageDef.SortedRewritingControls.grow_raw_step_sorted

/-- **Negative: the context condition is needed.** Over a free atom `s` of the bag type, `k(s)` is an object term
with a reference step to `k({a | r})`, whose splice stays open; the splices do not close there, and the compiled
program derives nothing from `k(s)`. -/
theorem atom_not_compiled : ∃ program, clausesOf growLanguage [] = .ok program ∧
    OpenPatternWellSorted growLanguage bagAtomContext [] elementSort atomSource ∧
    Step RelationEnv.empty growLanguage atomSource atomTarget ∧
    ¬ StepPremises.SplicesClose RelationEnv.empty growLanguage atomSource ∧
    ∀ w : Expr, ¬ Derives (premiseRelations RelationEnv.empty growLanguage) program stepRelation
      (encode atomSource) w := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf growLanguage [] = .ok program := ⟨_, rfl⟩
  have valid : StepValid RelationEnv.empty growLanguage atomSource (.rule 0 [("r", .fvar "s")] []) atomTarget :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ growLanguage _).mp (by decide +kernel)
  refine ⟨program, computed, checkOpenPatternWellSorted_sound (by decide +kernel), ⟨_, valid⟩,
    fun closing => absurd (closing _ _ valid) (by decide +kernel), ?_⟩
  rintro w ⟨depth, derived⟩
  obtain ⟨t, -, rule, member, initial, final, witnesses, matched, passed, -, closesHere⟩ :=
    DemandRules.closedInstance_of_derivesAt (clausesOf_spec computed).1 depth derived
  simp only [growLanguage, List.mem_singleton] at member
  subst member
  have found : initial ∈ matchPattern growRule.left atomSource := by
    rw [← Mettapedia.GSLT.Compilation.Uniform.StepPremises.captureCompatible_match (rule := growRule)
      (by decide +kernel)]
    exact matched
  have one : matchPattern growRule.left atomSource = [[("r", .fvar "s")]] := by decide +kernel
  rw [one, List.mem_singleton] at found
  subst found
  cases passed
  exact absurd closesHere (by decide +kernel)

/-! ## CHR: the restored store, bound by a step premise -/

theorem chrRestoreLanguage_aligned : ReferenceProfile chrRestoreLanguage := by
  unfold ReferenceProfile
  decide +kernel

/-- **Positive, CHR.** The compiled program derives exactly the reference steps from `restore [o1] {o2}`, among them
the step to `restored {o1, o2}`, which splices the store a step premise binds whole. -/
theorem chr_compiled : ∃ program, clausesOf chrRestoreLanguage [] = .ok program ∧
    (∀ w : Expr, Derives (premiseRelations RelationEnv.empty chrRestoreLanguage) program stepRelation
        (encode chrSource) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty chrRestoreLanguage chrSource t ∧
        OpenPatternWellSorted chrRestoreLanguage occurrenceAtoms [] restoreDataSort t) ∧
    Derives (premiseRelations RelationEnv.empty chrRestoreLanguage) program stepRelation (encode chrSource)
      (encode chrTarget) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf chrRestoreLanguage [] = .ok program := ⟨_, rfl⟩
  have correspondence := fun w : Expr => derives_step_iff_typed (signatures := []) chrRestoreLanguage_valid
    chrRestoreLanguage_choice chrRestoreLanguage_aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) (TypesRedexes.typesRedexesAt chrRestoreLanguage_typesRedexes _)
    (clausesOf_spec computed).1
    (type := restoreDataSort) (s := chrSource) (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (w := w)
  refine ⟨program, computed, correspondence,
    (correspondence _).mpr ⟨_, rfl, ?_, sortedStep_preserves chr_raw_step_sorted⟩⟩
  exact (contextualStep_iff_step RelationEnv.empty chrRestoreLanguage chrRestoreLanguage_aligned).mp chr_raw_step

/-! ## Python: the read footprint, bound as a whole argument -/

theorem evalVarLanguage_aligned : ReferenceProfile evalVarLanguage := by
  unfold ReferenceProfile
  decide +kernel

/-- **Positive, Python.** The compiled program derives exactly the reference steps from evaluating the variable `x`,
among them the step that pushes `None` and adds `x` to the read footprint, a set bound whole by the left side. -/
theorem evalVar_compiled : ∃ program, clausesOf evalVarLanguage [] = .ok program ∧
    (∀ w : Expr, Derives (premiseRelations RelationEnv.empty evalVarLanguage) program stepRelation
        (encode evalVarSource) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty evalVarLanguage evalVarSource t ∧
        OpenPatternWellSorted evalVarLanguage localAtoms [] stateSort t) ∧
    Derives (premiseRelations RelationEnv.empty evalVarLanguage) program stepRelation (encode evalVarSource)
      (encode evalVarTarget) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf evalVarLanguage [] = .ok program := ⟨_, rfl⟩
  have correspondence := fun w : Expr => derives_step_iff_typed (signatures := []) evalVarLanguage_valid
    evalVarLanguage_choice evalVarLanguage_aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) (TypesRedexes.typesRedexesAt evalVarLanguage_typesRedexes _)
    (clausesOf_spec computed).1
    (type := stateSort) (s := evalVarSource) (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (w := w)
  refine ⟨program, computed, correspondence,
    (correspondence _).mpr ⟨_, rfl, ?_, sortedStep_preserves evalVar_raw_step_sorted⟩⟩
  exact (contextualStep_iff_step RelationEnv.empty evalVarLanguage evalVarLanguage_aligned).mp evalVar_raw_step

/-! ## Soufflé: the known facts, bound as a whole argument and read by a quantified premise -/

/-- **Positive, Soufflé.** The compiled program derives exactly the reference steps from applying the instance with
the known premise fact `f`, among them the step that adds the conclusion `c` to the known facts, a set bound whole by
the left side; the universal premise's body steps by `Membership`. -/
theorem apply_compiled : ∃ program, clausesOf applyLanguage [] = .ok program ∧
    (∀ w : Expr, Derives (premiseRelations RelationEnv.empty applyLanguage) program stepRelation
        (encode applySource) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty applyLanguage applySource t ∧
        OpenPatternWellSorted applyLanguage groundAtoms [] inferenceSort t) ∧
    Derives (premiseRelations RelationEnv.empty applyLanguage) program stepRelation (encode applySource)
      (encode applyTarget) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf applyLanguage [] = .ok program := ⟨_, rfl⟩
  have correspondence := fun w : Expr => derives_step_iff_typed (signatures := []) applyLanguage_valid
    applyLanguage_choice applyLanguage_aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) (TypesRedexes.typesRedexesAt applyLanguage_typesRedexes _)
    (clausesOf_spec computed).1
    (type := inferenceSort) (s := applySource) (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (w := w)
  refine ⟨program, computed, correspondence,
    (correspondence _).mpr ⟨_, rfl, ?_, sortedStep_preserves apply_raw_step_sorted⟩⟩
  exact (contextualStep_iff_step RelationEnv.empty applyLanguage applyLanguage_aligned).mp apply_raw_step

/-- **Negative, Soufflé.** An instance with a premise fact that is not known derives nothing: the compiled
relation of steps is the reference one there too, and the reference takes no step. -/
theorem unknown_premise_not_compiled : ∃ program, clausesOf applyLanguage [] = .ok program ∧
    ∀ w : Expr, ¬ Derives (premiseRelations RelationEnv.empty applyLanguage) program stepRelation
      (encode unknownSource) w := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf applyLanguage [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, fun w derived => ?_⟩
  obtain ⟨t, -, stepped, -⟩ := (derives_step_iff_typed (signatures := []) applyLanguage_valid
    applyLanguage_choice applyLanguage_aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) (TypesRedexes.typesRedexesAt applyLanguage_typesRedexes _)
    (clausesOf_spec computed).1
    (type := inferenceSort) (s := unknownSource) (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp derived
  exact unknown_premise_no_step t
    ((contextualStep_iff_step RelationEnv.empty applyLanguage applyLanguage_aligned).mpr stepped)

/-- **The splices of the authored steps close, by typing alone.** -/
theorem authored_splicesClose :
    StepPremises.SplicesClose RelationEnv.empty chrRestoreLanguage chrSource ∧
      StepPremises.SplicesClose RelationEnv.empty evalVarLanguage evalVarSource ∧
      StepPremises.SplicesClose RelationEnv.empty applyLanguage applySource :=
  ⟨splicesClose_of_object chrRestoreLanguage_valid chrRestoreLanguage_choice chrRestoreLanguage_aligned
      (base_sorted _ _) (TypesRedexes.typesRedexesAt chrRestoreLanguage_typesRedexes _) (type := restoreDataSort)
      (collectionFree_ofList (by decide +kernel)) (checkOpenPatternWellSorted_sound (by decide +kernel)),
    splicesClose_of_object evalVarLanguage_valid evalVarLanguage_choice evalVarLanguage_aligned
      (base_sorted _ _) (TypesRedexes.typesRedexesAt evalVarLanguage_typesRedexes _) (type := stateSort)
      (collectionFree_ofList (by decide +kernel)) (checkOpenPatternWellSorted_sound (by decide +kernel)),
    splicesClose_of_object applyLanguage_valid applyLanguage_choice applyLanguage_aligned
      (base_sorted _ _) (TypesRedexes.typesRedexesAt applyLanguage_typesRedexes _) (type := inferenceSort)
      (collectionFree_ofList (by decide +kernel)) (checkOpenPatternWellSorted_sound (by decide +kernel))⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.grow_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.atom_not_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.chr_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.evalVar_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.apply_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.unknown_premise_not_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls.authored_splicesClose
