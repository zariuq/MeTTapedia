import Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
import Mettapedia.GSLT.LanguageDef.ContextRenamingTyping

/-!
# Occurrences that rename the binders of their metavariable

A binding declaration (`RuleBindingSpec`) gives each occurrence of a metavariable one argument per dependency. When the
arguments at the binding occurrence name every capture binder once, and the arguments at a use are bound variables,
the value at the use (`DeclaredInstantiation.valueAt?`) is a renaming of the value's bound variables
(`valueAt?_renaming`): the capture binder that the binding occurrence reads as dependency `k` goes to the use's
argument for dependency `k`, and every ambient variable moves under the binders of the use (`occurrenceIndex`).
Weakening is the case of the capture spines (`occurrenceIndex_captureSpine`); the exchange of two binders is the case
of exchanged spines.

Substituting bound variables for bound variables is this renaming (`substitute_bvar`). A renaming keeps the object form
and the binder metadata of a term, and its sort when it keeps the sorts of the binders it moves
(`renameAmbientBVarsAt_wellSorted`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeclaredOccurrences

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding (variableSpine? recoveryAssignment occurrenceAssignment)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bodyAt? valueAt? mapM_bvar)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map lift lift_lift lift_zero
  substitute_comp substitute_id)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt renameAmbientBVarsAt_add_eq_liftBVars)
open Mettapedia.GSLT.LanguageDef.WellSorted

/-! ## Substituting bound variables for bound variables -/

/-- **Substituting bound variables for bound variables is renaming**, under any number of binders. -/
theorem substitute_lift_bvar (rename : ℕ → ℕ) (pattern : Pattern) :
    ∀ depth, substitute (lift depth fun index => .bvar (rename index)) pattern =
      renameAmbientBVarsAt rename depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro depth
      by_cases below : index < depth
      · simp [substitute,
          lift, renameAmbientBVarsAt, below]
      · simp only [substitute,
          lift, renameAmbientBVarsAt, below, if_false, liftBVars,
          ge_iff_le, Nat.zero_le, if_true, Pattern.bvar.injEq]
        omega
  | hfvar _ =>
      intro depth
      simp [substitute, renameAmbientBVarsAt]
  | happly constructor arguments recurse =>
      intro depth
      simp only [substitute,
        substituteList_eq_map, renameAmbientBVarsAt]
      exact congrArg (Pattern.apply constructor)
        (List.map_congr_left fun argument inside => recurse argument inside depth)
  | hlambda binder body recurse =>
      intro depth
      simp only [substitute,
        lift_lift, renameAmbientBVarsAt]
      exact congrArg (Pattern.lambda binder) (recurse (depth + 1))
  | hmultiLambda arity binders body recurse =>
      intro depth
      simp only [substitute,
        lift_lift, renameAmbientBVarsAt]
      exact congrArg (Pattern.multiLambda arity binders) (recurse (depth + arity))
  | hsubst body replacement recurseBody recurseReplacement =>
      intro depth
      simp only [substitute,
        lift_lift, renameAmbientBVarsAt]
      rw [recurseBody (depth + 1), recurseReplacement depth]
  | hcollection kind elements rest recurse =>
      intro depth
      simp only [substitute,
        substituteList_eq_map, renameAmbientBVarsAt]
      exact congrArg (fun elements => Pattern.collection kind elements rest)
        (List.map_congr_left fun element inside => recurse element inside depth)

/-- **Substituting bound variables for bound variables is renaming.** -/
theorem substitute_bvar (rename : ℕ → ℕ) (pattern : Pattern) :
    substitute (fun index => .bvar (rename index)) pattern = renameAmbientBVarsAt rename 0 pattern := by
  simpa only [lift_zero] using substitute_lift_bvar rename pattern 0

/-! ## The binding occurrence -/

/-- The bound variables a list of arguments names, when every argument is one, below `capture`. -/
theorem variableSpine?_map_bvar {capture : ℕ} {binding : List ℕ} (below : ∀ index ∈ binding, index < capture)
    (distinct : binding.Nodup) : variableSpine? capture (binding.map .bvar) = some binding := by
  rw [variableSpine?, mapM_bvar (capture := capture) ?reads binding below]
  · simp [distinct]
  · intro index inside
    simp [inside]

/-- The dependency a capture binder is, at a binding occurrence that names every capture binder once. -/
def recoverIndex (capture : ℕ) (binding : List ℕ) (index : ℕ) : ℕ :=
  if index < capture then binding.idxOf index else index

/-- **The index map of an occurrence**: a value captured under `capture` binders, whose binding occurrence names
capture binder `binding[k]` as dependency `k`, used `depth` binders deep with binder `use[k]` for dependency `k`. A
capture binder goes to the use's binder for its dependency; an ambient index moves under the use's binders. -/
def occurrenceIndex (capture depth : ℕ) (binding use : List ℕ) (index : ℕ) : ℕ :=
  if index < capture then use.getD (binding.idxOf index) 0 else depth + (index - capture)

section Permutation

variable {capture : ℕ} {binding : List ℕ}

theorem mem_of_perm_range (permutation : binding.Perm (List.range capture)) {index : ℕ} (below : index < capture) :
    index ∈ binding :=
  permutation.mem_iff.mpr (List.mem_range.mpr below)

theorem lt_of_perm_range (permutation : binding.Perm (List.range capture)) {index : ℕ} (inside : index ∈ binding) :
    index < capture :=
  List.mem_range.mp (permutation.mem_iff.mp inside)

theorem length_of_perm_range (permutation : binding.Perm (List.range capture)) : binding.length = capture := by
  simpa using permutation.length_eq

theorem idxOf_lt_of_perm_range (permutation : binding.Perm (List.range capture)) {index : ℕ}
    (below : index < capture) :
    binding.idxOf index < capture := by
  have inside := mem_of_perm_range permutation below
  have := List.idxOf_lt_length_of_mem inside
  rwa [length_of_perm_range permutation] at this

/-- Recovering through a binding occurrence that names every capture binder once is a renaming. -/
theorem recoveryAssignment_perm (permutation : binding.Perm (List.range capture)) :
    recoveryAssignment capture capture 0 binding = fun index => .bvar (recoverIndex capture binding index) := by
  funext index
  simp only [recoveryAssignment, recoverIndex]
  by_cases below : index < capture
  · simp [below, mem_of_perm_range permutation below]
  · simp only [below, if_false, Pattern.bvar.injEq]
    omega

/-- At the binding occurrence, a value read back through its dependencies is the value. -/
theorem occurrenceAssignment_recover (permutation : binding.Perm (List.range capture)) (index : ℕ) :
    occurrenceAssignment capture capture (binding.map .bvar) (recoverIndex capture binding index) = .bvar index := by
  simp only [occurrenceAssignment, recoverIndex]
  by_cases below : index < capture
  · have position := idxOf_lt_of_perm_range permutation below
    have inBinding : binding.idxOf index < binding.length := by
      rw [length_of_perm_range permutation]
      exact position
    simp only [below, if_true, position]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inBinding]
    simp [List.getElem_idxOf inBinding]
  · simp only [below, if_false, Pattern.bvar.injEq]
    omega

/-- **The body of a value at a binding occurrence that names every capture binder once** is the value renamed to its
dependencies: no value is refused there. -/
theorem bodyAt?_permutation (permutation : binding.Perm (List.range capture)) (value : Pattern) :
    bodyAt? capture (binding.map .bvar) value =
      some (renameAmbientBVarsAt (recoverIndex capture binding) 0 value) := by
  have spine := variableSpine?_map_bvar (fun index inside => lt_of_perm_range permutation inside)
    (permutation.nodup_iff.mpr List.nodup_range)
  have lengthIs : (binding.map Pattern.bvar).length = capture := by
    rw [List.length_map, length_of_perm_range permutation]
  have recovered : substitute (fun index => occurrenceAssignment capture capture (binding.map .bvar)
      (recoverIndex capture binding index)) value = value := by
    simp only [occurrenceAssignment_recover permutation]
    exact substitute_id value
  unfold bodyAt?
  rw [spine]
  simp only [Option.bind_eq_bind, Option.bind_some, lengthIs, recoveryAssignment_perm permutation]
  rw [substitute_comp]
  simp only [substitute, recovered, if_true]
  rw [substitute_bvar]

/-- **A value at an occurrence whose arguments are bound variables is renamed**, when its binding occurrence names
every capture binder once: by the index map of the occurrence. -/
theorem valueAt?_renaming (permutation : binding.Perm (List.range capture)) {use : List ℕ}
    (lengths : use.length = binding.length) (depth : ℕ) (value : Pattern) :
    valueAt? capture (binding.map .bvar) (use.map .bvar) depth value =
      some (renameAmbientBVarsAt (occurrenceIndex capture depth binding use) 0 value) := by
  have lengthIs : (binding.map Pattern.bvar).length = capture := by
    rw [List.length_map, length_of_perm_range permutation]
  have usesAll : (use.map Pattern.bvar).length = (binding.map Pattern.bvar).length := by
    simp [lengths]
  have composite : ∀ index, substitute (occurrenceAssignment capture depth (use.map .bvar))
      (.bvar (recoverIndex capture binding index)) = .bvar (occurrenceIndex capture depth binding use index) := by
    intro index
    simp only [substitute, occurrenceAssignment, recoverIndex,
      occurrenceIndex]
    by_cases below : index < capture
    · simp only [below, if_true, idxOf_lt_of_perm_range permutation below]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases use[binding.idxOf index]? <;> rfl
    · simp only [below, if_false]
  unfold valueAt?
  rw [bodyAt?_permutation permutation]
  simp only [Option.bind_eq_bind, Option.bind_some, usesAll, if_true, lengthIs]
  rw [← substitute_bvar, substitute_comp]
  simp only [composite]
  rw [substitute_bvar]

end Permutation

/-- **Weakening is the occurrence of the capture spines**: a value captured under `capture` binders and used under
`depth ≥ capture` binders with its capture binders in order moves every index past the added binders. -/
theorem occurrenceIndex_captureSpine {capture depth : ℕ} (fits : capture ≤ depth) :
    occurrenceIndex capture depth (List.range capture) ((List.range capture).map (depth - capture + ·)) =
      (· + (depth - capture)) := by
  funext index
  simp only [occurrenceIndex]
  by_cases below : index < capture
  · have position : (List.range capture).idxOf index = index := by
      have := List.Nodup.idxOf_getElem (List.nodup_range) index (by simpa using below)
      simpa [List.getElem_range] using this
    simp only [below, if_true, position]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range below]
    simp only [Option.map_some, Option.getD_some]
    omega
  · simp only [below, if_false]
    omega

/-- The capture spines rename as weakening does. -/
theorem rename_captureSpine {capture depth : ℕ} (fits : capture ≤ depth) (value : Pattern) :
    renameAmbientBVarsAt (occurrenceIndex capture depth (List.range capture)
        ((List.range capture).map (depth - capture + ·))) 0 value =
      liftBVars 0 (depth - capture) value := by
  rw [occurrenceIndex_captureSpine fits, renameAmbientBVarsAt_add_eq_liftBVars]

/-! ## Renamed terms -/

mutual
  /-- A renaming keeps the object form of a term. -/
  theorem isObjectPattern_rename (rename : ℕ → ℕ) : ∀ (depth : ℕ) (pattern : Pattern),
      isObjectPattern (renameAmbientBVarsAt rename depth pattern) = isObjectPattern pattern
    | depth, .bvar index => by
        by_cases below : index < depth <;> simp [renameAmbientBVarsAt, isObjectPattern, below]
    | _, .fvar _ => by simp [renameAmbientBVarsAt, isObjectPattern]
    | depth, .apply constructor arguments => by
        simp only [renameAmbientBVarsAt, isObjectPattern]
        exact isObjectPatternList_rename rename depth arguments
    | depth, .lambda binder body => by
        simp only [renameAmbientBVarsAt, isObjectPattern]
        exact isObjectPattern_rename rename (depth + 1) body
    | depth, .multiLambda arity binders body => by
        simp only [renameAmbientBVarsAt, isObjectPattern]
        exact isObjectPattern_rename rename (depth + arity) body
    | _, .subst _ _ => by simp [renameAmbientBVarsAt, isObjectPattern]
    | depth, .collection kind elements rest => by
        simp only [renameAmbientBVarsAt, isObjectPattern]
        rw [isObjectPatternList_rename rename depth elements]

  theorem isObjectPatternList_rename (rename : ℕ → ℕ) : ∀ (depth : ℕ) (patterns : List Pattern),
      isObjectPatternList (patterns.map (renameAmbientBVarsAt rename depth)) = isObjectPatternList patterns
    | _, [] => rfl
    | depth, pattern :: patterns => by
        simp only [List.map_cons, isObjectPatternList]
        rw [isObjectPattern_rename rename depth pattern, isObjectPatternList_rename rename depth patterns]
end

mutual
  /-- A renaming keeps the binder metadata of a term. -/
  theorem hasCanonicalBinderMetadata_rename (rename : ℕ → ℕ) : ∀ (depth : ℕ) (pattern : Pattern),
      (renameAmbientBVarsAt rename depth pattern).hasCanonicalBinderMetadata = pattern.hasCanonicalBinderMetadata
    | depth, .bvar index => by
        by_cases below : index < depth <;>
          simp [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata, below]
    | _, .fvar _ => by simp [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
    | depth, .apply constructor arguments => by
        simp only [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
        exact hasCanonicalBinderMetadataList_rename rename depth arguments
    | depth, .lambda binder body => by
        simp only [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
        rw [hasCanonicalBinderMetadata_rename rename (depth + 1) body]
    | depth, .multiLambda arity binders body => by
        simp only [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
        rw [hasCanonicalBinderMetadata_rename rename (depth + arity) body]
    | depth, .subst body replacement => by
        simp only [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
        rw [hasCanonicalBinderMetadata_rename rename (depth + 1) body,
          hasCanonicalBinderMetadata_rename rename depth replacement]
    | depth, .collection kind elements rest => by
        simp only [renameAmbientBVarsAt, Pattern.hasCanonicalBinderMetadata]
        exact hasCanonicalBinderMetadataList_rename rename depth elements

  theorem hasCanonicalBinderMetadataList_rename (rename : ℕ → ℕ) : ∀ (depth : ℕ) (patterns : List Pattern),
      Pattern.hasCanonicalBinderMetadataList (patterns.map (renameAmbientBVarsAt rename depth)) =
        Pattern.hasCanonicalBinderMetadataList patterns
    | _, [] => rfl
    | depth, pattern :: patterns => by
        simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList]
        rw [hasCanonicalBinderMetadata_rename rename depth pattern,
          hasCanonicalBinderMetadataList_rename rename depth patterns]
end

/-- **A renaming that keeps the sorts of the binders it moves keeps an object term of a sort**: its typing, its object
form, its binder metadata and its scope. -/
theorem renameAmbientBVarsAt_wellSorted {language : LanguageDef} {free : FreeTypeContext}
    {source target : List TypeExpr} {type : TypeExpr} {pattern : Pattern}
    (sorted : OpenPatternWellSorted language free source type pattern) (rename : ℕ → ℕ)
    (preserves : PreservesBoundTypes source target rename) :
    OpenPatternWellSorted language free target type (renameAmbientBVarsAt rename 0 pattern) := by
  obtain ⟨typed, canonical, object, -⟩ := sorted
  have renamed : HasType language free target (renameAmbientBVarsAt rename 0 pattern) type :=
    HasType.renameAmbientBVarsAt (inner := []) typed rename preserves
  exact ⟨renamed, by rw [hasCanonicalBinderMetadata_rename]; exact canonical,
    by rw [isObjectPattern_rename]; exact object, renamed.isWellScopedAt⟩

end Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
