module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteReachability
public import Mettapedia.GSLT.LanguageDef.CaptureScope

/-! # Subject reduction for forward declared rewriting

The check inspects the possible left-hand sorts and types both sides of each
applicable source rule. Declared uses are typed at their own binder paths.
The resulting invariant applies to open objects and to finite paths taken by
the ordinary reference step or found by the public directional backend.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSemantics (BinderScope)
open LanguageDef.DeclaredSchemaTyping (DeclaredTyping)
open LanguageDef.DeclaredSchemaTypingCheck (checkDeclaredTyping declaredTyping_of_check)
open Uniform.TypesRedexesCheck (matchesAt matchesAt_of_match)
open Uniform.WellFormedCheck (ruleScope)
open Uniform.DeclaredRewriteRules (compileAt? reach_exact)

/-- A possible redex must be typed at the queried sort. Every splice
on its right is already matched as a splice on its left. -/
def rulePreservesAt (l : LanguageDef.Source) (ty : TypeExpr) (r : RewriteRule) : Bool :=
  r.premises.isEmpty && Uniform.DirectLeftMatching.admits r &&
    (!matchesAt l r.left ty ||
      (decide ((instanceContext r).map Prod.fst).Nodup &&
        (restNames r.right).all (fun x => (restNames r.left).contains x) &&
        match r.bindings with
        | some d => checkDeclaredTyping l r d (ruleScope l r ty) ty
        | none =>
          (instanceContext r).all (fun x => r.left.freeFvarNames.contains x.1) &&
          checkRuleTyping l r (ruleScope l r ty) ty))

/-- The gate depends only on the source language and selected sort. -/
def subjectReductionCheck (l : LanguageDef.Source) (ty : TypeExpr) : Bool :=
  l.validate.isEmpty && collectionChoiceCheck l.terms && l.rewrites.all (rulePreservesAt l ty) && staticUses l

private theorem splices {r : RewriteRule} {l : LanguageDef.Source} {free : FreeTypeContext} {Γ : List TypeExpr}
    {scope : BinderScope} {bs : Match.Bindings}
    (state : PremiseState l free Γ scope (instanceContext r) r.left.freeFvarNames (restNames r.left) bs)
    (bound : ∀ x ∈ restNames r.right, x ∈ restNames r.left) : RestsSpliced r.right bs := by
  intro x used
  obtain ⟨kind,elems,found⟩ := state.spliced x (bound x used)
  exact ⟨kind,elems,by simp [Match.applyBindings,found]⟩

/-- All successors retain their original sort, free-variable context, binder
context, object form and canonical metadata. Premise-free source steps can
be run against any relation provider. -/
theorem fixed_reference_preserves {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s) (step : ReferenceStep.Fixed.Step env l s t) :
    OpenPatternWellSorted l free Γ ty t := by
  obtain ⟨⟨valid,choice⟩,rows⟩ := (by simpa only [subjectReductionCheck,Bool.and_eq_true,List.isEmpty_iff,
    List.all_eq_true] using (Bool.and_eq_true_iff.mp checked).1 : (l.validate = [] ∧ _) ∧ ∀ r ∈ l.rewrites, rulePreservesAt l ty r = true)
  have deterministic : CollectionChoiceDeterministic l := collectionChoiceDeterministic_of_check choice
  obtain ⟨_,applied⟩ := step
  cases applied with
  | rule found matched premises reduced =>
    rename_i i r initial final ws
    have row := rows r (List.mem_iff_getElem?.mpr ⟨i,found⟩)
    simp only [rulePreservesAt,Bool.and_eq_true,List.isEmpty_iff] at row
    obtain ⟨⟨quiet,direct⟩,shapes⟩ := row
    rw [ReferenceStep.Inputs.left_literal,Uniform.DirectLeftMatching.matchRule_eq_matchPattern direct,MatchSpec.matchPattern_iff_matchRel] at matched
    rw [quiet] at premises
    cases premises
    have yes := matchesAt_of_match r.left matched start.1
    simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at shapes
    obtain ⟨⟨distinct,splice⟩,typed⟩ := shapes
    cases declared : r.bindings with
    | some d =>
      rw [declared] at typed
      have typing := declaredTyping_of_check typed
      have state := PremiseState.of_match valid deterministic typing.left matched start
      have sorted := state.sortedBindings distinct (fun _ _ h => h) (Uniform.TypedEquations.declaredOnLeft_of_typing typing)
      exact typing.reduct_wellSorted quiet declared sorted (splices state splice) reduced
    | none =>
      rw [declared] at typed
      obtain ⟨names,checkedType⟩ := Bool.and_eq_true_iff.mp typed
      have typing := ruleTyping_of_check checkedType
      have state := PremiseState.of_match valid deterministic typing.left matched start
      have sorted := state.sortedBindings distinct (fun _ _ h => h)
        (fun entry ins => List.contains_iff_mem.mp (List.all_eq_true.mp names entry ins))
      rw [ReferenceStep.ruleReduct?_of_undeclared declared (typing.keepsCaptures quiet),Option.some.injEq] at reduced
      subst t
      rw [ReferenceStep.captureSites,quiet,LanguageDef.CaptureScope.applyBindingsScoped_congr
        (LanguageDef.CaptureScope.captureSitesOf_nil_alike r.left)]
      exact instantiate_typed sorted typing.right typing.canonical (splices state splice)

theorem fixed_path_preserves {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s)
    (path : Relation.ReflTransGen (ReferenceStep.Fixed.Step env l) s t) : OpenPatternWellSorted l free Γ ty t := by
  induction path with
  | refl => exact start
  | tail _ step ih => exact fixed_reference_preserves checked env ih step

theorem step_reading {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s) :
    ReferenceStep.Fixed.Step env l s t ↔ ReferenceStep.Step env l s t := by
  obtain ⟨checks,uses⟩ := Bool.and_eq_true_iff.mp checked
  refine static_iff ?_ uses env start.2.1
  intro r here
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 r here
  simpa only [Bool.and_eq_true,List.isEmpty_iff] using (Bool.and_eq_true_iff.mp row).1

theorem reference_preserves {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s) (step : ReferenceStep.Step env l s t) :
    OpenPatternWellSorted l free Γ ty t :=
  fixed_reference_preserves checked env start ((step_reading checked env start).mpr step)

theorem path_reading {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s) :
    Relation.ReflTransGen (ReferenceStep.Fixed.Step env l) s t ↔
      Relation.ReflTransGen (ReferenceStep.Step env l) s t := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail pre step ih => exact ih.tail ((step_reading checked env (fixed_path_preserves checked env start pre)).mp step)
  · intro path
    induction path with
    | refl => exact .refl
    | tail pre step ih => exact ih.tail ((step_reading checked env (fixed_path_preserves checked env start ih)).mpr step)

theorem path_preserves {l : LanguageDef.Source} {ty : TypeExpr} (checked : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted l free Γ ty s)
    (path : Relation.ReflTransGen (ReferenceStep.Step env l) s t) : OpenPatternWellSorted l free Γ ty t := by
  induction path with
  | refl => exact start
  | tail _ step ih => exact reference_preserves checked env ih step

/-- The standard directional query can enumerate only well-sorted objects at
the original place, even when the answer pattern is supplied without a type
derivation. Its finite negative verdict excludes all source paths. -/
theorem typed_directional_reach (e : ModuleProgram.Entry) (sort : String)
    (typed : subjectReductionCheck e.language.eraseBinderMetadata (.base sort) = true)
    (equations : e.language.eraseBinderMetadata.isEquationFree = true) (present : sort ∈ e.language.eraseBinderMetadata.typeNames)
    (rows : ∀ r ∈ e.language.eraseBinderMetadata.rewrites, DirectionalRow r)
    (genuine : ∃ r ∈ e.language.eraseBinderMetadata.rewrites, r.bindings.isSome = true ∧ ReferenceStep.readsByCapture r = false) :
    ∃ out, compileAt? e (.base sort) = some out ∧
      ∀ (env : Engine.RelationEnv) (Γ : List TypeExpr) (free : FreeTypeContext) (s t : Pattern),
        OpenPatternWellSorted e.language.eraseBinderMetadata free Γ (.base sort) s →
          (((∃ depth fuel, out.reach env Γ s t fuel depth = .yes) ↔
            Relation.ReflTransGen (ReferenceStep.Step env e.language.eraseBinderMetadata) s t ∧
            OpenPatternWellSorted e.language.eraseBinderMetadata free Γ (.base sort) t) ∧
            (∀ fuel depth, out.reach env Γ s t fuel depth = .no →
              ¬Relation.ReflTransGen (ReferenceStep.Step env e.language.eraseBinderMetadata) s t)) := by
  have valid := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typed).1).1).1
  obtain ⟨out,compiled,_⟩ := directional_coverage e sort valid equations present rows genuine
  refine ⟨out,compiled,?_⟩
  intro env Γ free s t start
  obtain ⟨yes,no⟩ := reach_exact (t := t) compiled env Γ start
  rw [←path_reading typed env start]
  exact ⟨⟨fun hit => ⟨yes.mp hit,fixed_path_preserves typed env start (yes.mp hit)⟩,fun h => yes.mpr h.1⟩,no⟩

#print axioms reference_preserves
#print axioms typed_directional_reach
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
