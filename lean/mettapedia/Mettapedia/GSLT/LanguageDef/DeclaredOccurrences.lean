module

public import Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
public import Mettapedia.GSLT.LanguageDef.ContextRenamingTyping

/-!
# Occurrences that rename the binders of their metavariable

A binding declaration (`RuleBindingSpec`) gives each occurrence of a metavariable one argument per dependency. When the
arguments at the binding occurrence name every capture binder once, a value in scope is read there as itself renamed to
its dependencies (`recoverValue?_permutation`, `contextualValue?_permutation`); and when the arguments at a use are
bound variables in its context, the instance at the use (`RuleBinding.instantiateValue?`) is a renaming of the value's
bound variables (`instantiateValue?_renaming`): the capture binder that the binding occurrence reads as dependency `k`
goes to the use's argument for dependency `k`, and every ambient variable moves under the binders of the use
(`occurrenceIndex`). Weakening is the case of the capture spines (`occurrenceIndex_captureSpine`); the exchange of two
binders is the case of exchanged spines.

Substituting bound variables for bound variables is this renaming (`substitute_bvar`). A renaming keeps the object form
and the binder metadata of a term, and its sort when it keeps the sorts of the binders it moves
(`renameAmbientBVarsAt_wellSorted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeclaredOccurrences

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (captureDepth)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (variableSpine? recoveryAssignment occurrenceAssignment ContextualValue
  dependencies? recoverValue? recoverValue?_substitute instantiateValue?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? contextualValue? mapM_bvar)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map lift lift_lift lift_zero
  substitute_comp substitute_id substitute_wellScoped)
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
          lift, renameAmbientBVarsAt, below, ite_false, liftBVars,
          ge_iff_le, Nat.zero_le, ite_true, Pattern.bvar.injEq]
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
  · simp only [below, ite_false, Pattern.bvar.injEq]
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
    simp only [below, ite_true, position]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inBinding]
    simp [List.getElem_idxOf inBinding]
  · simp only [below, ite_false, Pattern.bvar.injEq]
    omega

/-- The renaming a binding occurrence that names every capture binder once reads keeps the context of the capture
binders and every ambient context. -/
theorem recoverIndex_lt (permutation : binding.Perm (List.range capture)) {bound index : ℕ}
    (below : index < capture + bound) : recoverIndex capture binding index < capture + bound := by
  unfold recoverIndex
  split
  · have := idxOf_lt_of_perm_range permutation ‹index < capture›
    omega
  · exact below

/-- The renaming of an occurrence whose arguments are bound variables in its context takes the context of the capture
binders and an ambient context into the occurrence's context and the same ambient context. -/
theorem occurrenceIndex_lt (permutation : binding.Perm (List.range capture)) {use : List ℕ}
    (lengths : use.length = binding.length) {depth bound : ℕ} (inContext : ∀ index ∈ use, index < depth + bound)
    {index : ℕ} (below : index < capture + bound) :
    occurrenceIndex capture depth binding use index < depth + bound := by
  unfold occurrenceIndex
  split
  · rename_i inside
    have position : binding.idxOf index < use.length := by
      rw [lengths, length_of_perm_range permutation]
      exact idxOf_lt_of_perm_range permutation inside
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem position, Option.getD_some]
    exact inContext _ (List.getElem_mem position)
  · omega

/-- A renaming that keeps two contexts takes a term well scoped in the first to one well scoped in the second. -/
theorem isWellScopedAt_rename {rename : ℕ → ℕ} {source target : ℕ}
    (keeps : ∀ index, index < source → rename index < target) {value : Pattern}
    (inScope : value.isWellScopedAt source = true) :
    (renameAmbientBVarsAt rename 0 value).isWellScopedAt target = true := by
  rw [← substitute_bvar]
  refine substitute_wellScoped (fun index below => ?_) inScope
  simpa only [Pattern.isWellScopedAt, decide_eq_true_eq] using keeps index below

/-- **A value read through a binding occurrence that names every capture binder once is the value renamed to its
dependencies**, in every ambient context it fits in: no value is refused there. -/
theorem recoverValue?_permutation (permutation : binding.Perm (List.range capture)) {dependencies : List TypeExpr}
    (arity : dependencies.length = capture) {ambient : ℕ} {value : Pattern}
    (inScope : value.isWellScopedAt (capture + ambient) = true) :
    recoverValue? dependencies ambient capture (binding.map .bvar) value =
      some ⟨dependencies, ambient, renameAmbientBVarsAt (recoverIndex capture binding) 0 value⟩ := by
  have spine := variableSpine?_map_bvar (fun index inside => lt_of_perm_range permutation inside)
    (permutation.nodup_iff.mpr List.nodup_range)
  have bodyScoped : (renameAmbientBVarsAt (recoverIndex capture binding) 0 value).isWellScopedAt
      (dependencies.length + ambient) = true := by
    rw [arity]
    exact isWellScopedAt_rename (fun _ below => recoverIndex_lt permutation below) inScope
  have recovered : substitute (occurrenceAssignment dependencies.length capture (binding.map .bvar))
      (renameAmbientBVarsAt (recoverIndex capture binding) 0 value) = value := by
    rw [← substitute_bvar, substitute_comp]
    simp only [substitute, arity, occurrenceAssignment_recover permutation]
    exact substitute_id value
  have read := recoverValue?_substitute (ambient := ambient) spine
    (by rw [length_of_perm_range permutation, arity]) bodyScoped
  rwa [recovered] at read

/-- **The contextual value of a binding whose binding occurrence names every capture binder once** is the value
renamed to its dependencies, placed in every ambient context its reach past its capture binders fits in. -/
theorem contextualValue?_permutation {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {name : String}
    {dependencies : List TypeExpr} {ambient : ℕ} {value : Pattern}
    (captured : (captureDepth name 0 sites).getD 0 = capture)
    (declared : dependencies? spec name = some dependencies)
    (bound : bindingArguments? rule spec capture name = some (binding.map .bvar))
    (permutation : binding.Perm (List.range capture)) (arity : dependencies.length = capture)
    (fits : value.looseBVarRange - capture ≤ ambient) :
    contextualValue? rule spec sites ambient name value =
      some ⟨dependencies, ambient, renameAmbientBVarsAt (recoverIndex capture binding) 0 value⟩ := by
  subst captured
  have inScope : value.isWellScopedAt
      ((captureDepth name 0 sites).getD 0 + (value.looseBVarRange - (captureDepth name 0 sites).getD 0)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  simp only [contextualValue?, ite_eq_left fits, declared, bound, Option.bind_eq_bind, Option.bind_some,
    recoverValue?_permutation permutation arity inScope, Option.pure_def]

/-- **The instance of a value at an occurrence whose arguments are bound variables in its context is the value
renamed** by the index map of the occurrence, when its binding occurrence names every capture binder once. -/
theorem instantiateValue?_renaming (permutation : binding.Perm (List.range capture)) {use : List ℕ}
    (lengths : use.length = binding.length) {dependencies : List TypeExpr} (arity : dependencies.length = capture)
    {ambient depth : ℕ} (inContext : ∀ index ∈ use, index < depth + ambient) {value : Pattern}
    (inScope : value.isWellScopedAt (capture + ambient) = true) :
    instantiateValue? ⟨dependencies, ambient, renameAmbientBVarsAt (recoverIndex capture binding) 0 value⟩ ambient
        depth (use.map .bvar) =
      some (renameAmbientBVarsAt (occurrenceIndex capture depth binding use) 0 value) := by
  subst arity
  have bodyScoped : (renameAmbientBVarsAt (recoverIndex dependencies.length binding) 0 value).isWellScopedAt
      (dependencies.length + ambient) = true :=
    isWellScopedAt_rename (fun _ below => recoverIndex_lt permutation below) inScope
  have argumentsScoped : (use.map Pattern.bvar).all (fun argument => argument.isWellScopedAt (depth + ambient)) =
      true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, Pattern.isWellScopedAt, decide_eq_true_eq]
    exact inContext
  have composite : ∀ index, substitute (occurrenceAssignment dependencies.length depth (use.map .bvar))
      (.bvar (recoverIndex dependencies.length binding index)) =
        .bvar (occurrenceIndex dependencies.length depth binding use index) := by
    intro index
    simp only [substitute, occurrenceAssignment, recoverIndex, occurrenceIndex]
    by_cases below : index < dependencies.length
    · simp only [below, ite_true, idxOf_lt_of_perm_range permutation below]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases use[binding.idxOf index]? <;> rfl
    · simp only [below, ite_false]
  have instance' : substitute (occurrenceAssignment dependencies.length depth (use.map .bvar))
      (renameAmbientBVarsAt (recoverIndex dependencies.length binding) 0 value) =
        renameAmbientBVarsAt (occurrenceIndex dependencies.length depth binding use) 0 value := by
    rw [← substitute_bvar, substitute_comp]
    simp only [composite]
    rw [substitute_bvar]
  have resultScoped : (renameAmbientBVarsAt (occurrenceIndex dependencies.length depth binding use) 0
      value).isWellScopedAt (depth + ambient) = true :=
    isWellScopedAt_rename (fun _ below => occurrenceIndex_lt permutation lengths inContext below) inScope
  unfold instantiateValue?
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_map, lengths,
    length_of_perm_range permutation, bodyScoped, Bool.not_true, argumentsScoped, instance', resultScoped]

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
    simp only [below, ite_true, position]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range below]
    simp only [Option.map_some, Option.getD_some]
    omega
  · simp only [below, ite_false]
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
theorem renameAmbientBVarsAt_wellSorted {language : LanguageDef.Source} {free : FreeTypeContext}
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
