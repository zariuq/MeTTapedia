module

public import Mettapedia.GSLT.Compilation.ModuleProgram

/-!
# Exact refusal conditions of the public ordinary compiler

A source refusal can arise before a language is read. Once it is read, the
presentation and sort checks account for every refusal. The clauses cannot
fail to lower after those checks pass. The witnesses below locate failures
in the canonical rows of the selected source entry.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ModuleCompilerBoundary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleAligned)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.GSLT.LanguageDef.WellSorted (collectionChoiceCheck)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (relationArgTypes? isCollectionType)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw)
open Mettapedia.GSLT.Compilation.Uniform CompiledGSLT WellFormedCheck
open ModuleProgram (Entry Library)

/-- Every failed presentation check has a witness in the declarations,
rules, equations, relation interface, or supplied constructor labels. -/
theorem presentation_failure_iff (signatures : List LogicRelationDecl)
    (language : LanguageDef.Source) (supply : List String) :
    presentationChecks signatures language supply = false ↔
      (∃ err, err ∈ language.validate) ∨
      (∃ rule ∈ language.rewrites, checkRuleWellFormed signatures language rule = false) ∨
      (∃ equation ∈ language.equations, checkEquationWellFormed signatures language equation = false) ∨
      (∃ rule ∈ language.rewrites, checkRuleCompilable rule = false) ∨
      (∃ equation ∈ language.equations, checkEquationCompilable language equation = false) ∨
      collectionChoiceCheck language.terms = false ∨
      (∃ rule ∈ language.rewrites, ruleAligned rule = false) ∨
      (∃ types, relationArgTypes? signatures "eq" 2 = some types) ∨
      (∃ equation ∈ language.equations, ∃ orientation : Orientation,
        (∃ name, name ∈ DemandRules.freeNames (orientedRule equation orientation).left
          (orientedRule equation orientation).right) ∧
        ∃ constructor ∈ language.terms, constructor.label ∉ supply) := by
  have onOrientations : ∀ orientation : Orientation, orientation ∈ orientations := mem_orientations
  simp only [presentationChecks, checkWellFormed, checkCompilable, checkSuppliesChoices,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, List.all_eq_false, ← Bool.eq_false_iff,
    List.isEmpty_eq_false_iff_exists_mem, Option.isNone_eq_false_iff, Option.isSome_iff_exists,
    onOrientations, true_and, decide_eq_false_iff_not, or_assoc]

/-- The failed sort check has a candidate redex, an equation, or a
collection-typed binder as witness. A candidate is determined by the
checker and need not be an actual matching object term. -/
theorem sort_failure_iff (signatures : List LogicRelationDecl)
    (language : LanguageDef.Source) (type : TypeExpr) :
    sortChecks signatures language type = false ↔
      (∃ rule ∈ language.rewrites, ∃ sort ∈ TypesRedexesCheck.stepSorts language type,
        TypesRedexesCheck.checkRuleRedexesAt signatures language
          (TypesRedexesCheck.stepSorts language type) rule sort = false) ∨
      (∃ equation ∈ language.equations,
        checkEquationOnObjects language (TypesRedexesCheck.stepSorts language type) equation = false) ∨
      (∃ binder ∈ TypedEquations.binderTypes type ++ TypedEquations.grammarBinderTypes language,
        isCollectionType binder = true) := by
  simp only [sortChecks, TypesRedexesCheck.checkTypesRedexesOn, checkBindersClosed,
    Bool.and_eq_false_iff, List.all_eq_false, ← Bool.eq_false_iff, Bool.not_eq_false', or_assoc]

/-- Exactly when a declaration-sensitive equation passes its shape check.
Every emitted orientation uses the existing renaming and preimage clauses. -/
theorem declared_equation_shape_iff {language : LanguageDef.Source} {equation : Equation}
    (declared : readsRaw equation = false) :
    checkEquationCompilable language equation = true ↔
      (∃ orientation : Orientation, EquationRules.orientationEmitted language equation orientation = true) ∧
      ∀ orientation, EquationRules.orientationEmitted language equation orientation = true →
        ∃ spec, (orientedRule equation orientation).bindings = some spec ∧
          DirectLeftMatching.admits (orientedRule equation orientation) = true ∧
          DeclaredTriples.declaredReads (orientedRule equation orientation) spec = true := by
  rw [← equationCompilable_iff_check]
  constructor
  · intro compiled
    refine ⟨compiled.emitted, fun orientation emitted => ?_⟩
    have reads := compiled.declared declared orientation emitted
    cases found : (orientedRule equation orientation).bindings with
    | none => simp [EquationRules.orientationDeclaredReads, found] at reads
    | some spec => exact ⟨spec, rfl, by simpa [EquationRules.orientationDeclaredReads, found] using reads⟩
  · rintro ⟨emitted, reads⟩
    refine ⟨emitted, fun raw => by simp [declared] at raw, fun raw => by simp [declared] at raw, ?_⟩
    intro _ orientation hasClause
    obtain ⟨spec, found, fits⟩ := reads orientation hasClause
    simpa [EquationRules.orientationDeclaredReads, found] using fits

/-- The source reader or one of the two check families accounts for every
non-emission of the public ordinary compiler. -/
theorem not_emitted_iff (library : Library) (m : Module) (type : TypeExpr) (supply : List String)
    (policy : ApplicationPolicy := .nominal) :
    (¬ ∃ out, ModuleProgram.compileAt library m type supply policy = .ok out) ↔
      (∃ reason, ModuleProgram.read library m policy = .error reason) ∨
      ∃ entry : Entry, ModuleProgram.read library m policy = .ok entry ∧
        (presentationChecks entry.signatures entry.language.eraseBinderMetadata supply = false ∨
          sortChecks entry.signatures entry.language.eraseBinderMetadata type = false) := by
  rw [ModuleProgram.accepted_iff library m type supply policy]
  cases read : ModuleProgram.read library m policy with
  | error reason => simp
  | ok entry =>
      cases present : presentationChecks entry.signatures entry.language.eraseBinderMetadata supply <;>
        cases sorted : sortChecks entry.signatures entry.language.eraseBinderMetadata type <;>
        simp [checks, present, sorted]

/-- Lowering cannot be the reason an ordinary entry is refused. -/
theorem no_lowering_failure (library : Library) (m : Module) (type : TypeExpr) (supply : List String)
    (policy : ApplicationPolicy := .nominal) (reason : DemandRules.Refusal) :
    ModuleProgram.compileAt library m type supply policy ≠ .error (.lowering reason) := by
  intro failed
  cases read : ModuleProgram.read library m policy with
  | error err => simp [ModuleProgram.compileAt, read] at failed
  | ok entry =>
      cases present : presentationChecks entry.signatures entry.language.eraseBinderMetadata supply <;>
        cases sorted : sortChecks entry.signatures entry.language.eraseBinderMetadata type <;>
        simp [ModuleProgram.compileAt, Entry.compileAt, read, present, sorted] at failed
      have good : checks entry.signatures entry.language.eraseBinderMetadata type supply = true :=
        by simp [checks, present, sorted]
      obtain ⟨out, emitted⟩ := (ModuleProgram.accepted_iff library m type supply policy).mpr
        ⟨entry, read, good⟩
      simp [ModuleProgram.compileAt, Entry.compileAt, read, present, sorted, failed] at emitted

end Mettapedia.GSLT.Compilation.ModuleCompilerBoundary
