module

public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
public import Mettapedia.OSLF.MeTTaIL.ScopedStepPremise
public import Mettapedia.GSLT.Compilation.Uniform.ScopeClauses

/-!
# Instantiating an unknown that has a scope is clause substitution

An unknown of a rule may stand for a term with a scope (`RuleBinding.ContextualValue`): its body is read in its
dependencies followed by an ambient context. An occurrence `depth` binders below the ambient context supplies a term
for each dependency, and the instance is one simultaneous substitution (`RuleBinding.instantiateValue?`). Beta at any
argument, the instance of a quantified statement, the application of a motive and the instance of a cited lemma are
occurrences of this one operation.

Nameless terms have two operations defined by clauses (`ScopeClauses`): lifting the indices beyond a cutoff, and
instantiating one index (`lift_iff`, `instantiate_iff`). This file relates the two treatments.

* The instance is the body, its ambient indices lifted by the occurrence's depth, with its dependencies instantiated
  one at a time, the last first (`occurrence_eq_instantiateFrom`, `instantiateValue?_eq_some_iff`).
* So the clauses of scopes derive exactly the instance (`instantiateValue?_iff_clauses`): one derivation of a lift,
  then one derivation of an instantiation for each dependency.
* Binder names do not matter: bodies and arguments equal up to binder names have instances equal up to binder names
  (`occurrence_alpha`).
* A body with no ambient index needs no lift (`occurrence_closed`). A body with an ambient index does: placed under
  a binder as it stands, the index is captured by that binder (`Controls.ambient_index_is_lifted`,
  `Controls.unlifted_is_captured`).
* Two dependencies are instantiated at once; the same instantiations in the other order, unlifted, give another
  term (`Controls.exchange_at_once`, `Controls.one_after_the_other_differs`).

The existing results used: `ContextSubstitution.substitute_lift_single` (one index, at every depth),
`CaptureBindingSpec.substitute_shiftAssignment` (a shift is a lift), `ContextSubstitution.substitute_comp`,
`eraseBinderMetadata_substitute`, and the two clause theorems. `CaptureBindingSpec.instantiateValue?_captureSpine` is
the case where every argument is a binder of the capture; here the arguments are arbitrary terms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ContextualInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero instantiateBVarAt
  liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment substitute lift single substitute_comp substitute_id
  substitute_lift_single substitute_wellScoped WellScopedAssignment)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (ContextualValue occurrenceAssignment instantiateValue?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (shiftAssignment substitute_shiftAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode numeral encode_injective)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation (Clause Derives)
open Mettapedia.GSLT.Compilation.Uniform.ScopeClauses (ScopeProgram liftRelation instantiateRelation lift_iff
  instantiate_iff)

/-! ## The dependencies, one at a time -/

/-- Instantiate the dependencies of a body one at a time, the last first: dependency `i` is the index
`position + i`, and each argument lands lifted over the dependencies still to come. -/
def instantiateFrom (position : Nat) : List Pattern → Pattern → Pattern
  | [], body => body
  | argument :: rest, body => instantiateBVarAt position argument (instantiateFrom (position + 1) rest body)

/-- The same instantiations as one assignment. -/
def spineAssignment (position : Nat) : List Pattern → Assignment
  | [] => Pattern.bvar
  | argument :: rest => fun index =>
      substitute (lift position (single argument)) (spineAssignment (position + 1) rest index)

theorem instantiateFrom_eq_substitute : ∀ (arguments : List Pattern) (position : Nat) (body : Pattern),
    instantiateFrom position arguments body = substitute (spineAssignment position arguments) body
  | [], _, body => by simp [instantiateFrom, spineAssignment]
  | argument :: rest, position, body => by
      rw [instantiateFrom, instantiateFrom_eq_substitute rest (position + 1) body, ← substitute_lift_single,
        substitute_comp]
      rfl

/-- Instantiating an index that a lift has moved past only undoes one step of the lift. -/
theorem instantiate_lifted (position : Nat) (argument term : Pattern) :
    substitute (lift position (single argument)) (liftBVars 0 (position + 1) term) = liftBVars 0 position term := by
  rw [← substitute_shiftAssignment term 0 (position + 1), substitute_comp, ← substitute_shiftAssignment term 0 position]
  congr 1
  funext index
  have beyond : ¬ index + (position + 1) < position := by omega
  have next : index + (position + 1) - position = index + 1 := by omega
  simp only [shiftAssignment, Nat.not_lt_zero, ↓reduceIte, substitute, lift, beyond, next, single, liftBVars,
    ge_iff_le, Nat.zero_le]

/-- **The assignment of the instantiations**: an index before the dependencies stays, a dependency becomes its
argument lifted over the indices before it, and an index beyond the dependencies moves down past them. -/
theorem spineAssignment_apply : ∀ (arguments : List Pattern) (position index : Nat),
    spineAssignment position arguments index =
      if index < position then .bvar index
      else if index < position + arguments.length then
        liftBVars 0 position (arguments.getD (index - position) (.bvar 0))
      else .bvar (index - arguments.length)
  | [], position, index => by
      by_cases before : index < position
      · simp [spineAssignment, before]
      · simp [spineAssignment, before]
  | argument :: rest, position, index => by
      show substitute (lift position (single argument)) (spineAssignment (position + 1) rest index) = _
      rw [spineAssignment_apply rest (position + 1) index]
      by_cases before : index < position
      · rw [ite_eq_left (by omega), ite_eq_left before]
        simp [substitute, lift, before]
      · rw [ite_eq_right before]
        by_cases here : index = position
        · subst here
          rw [ite_eq_left (by omega), ite_eq_left (by simp)]
          simp [substitute, lift, single]
        · rw [ite_eq_right (by omega)]
          by_cases inside : index < position + 1 + rest.length
          · rw [ite_eq_left inside, ite_eq_left (by simp only [List.length_cons]; omega), instantiate_lifted]
            have step : index - position = (index - (position + 1)) + 1 := by omega
            rw [step, List.getD_cons_succ]
          · rw [ite_eq_right inside, ite_eq_right (by simp only [List.length_cons]; omega)]
            have beyond : ¬ index - rest.length < position := by omega
            have step : index - rest.length - position = (index - rest.length - position - 1) + 1 := by omega
            simp only [substitute, lift, beyond, ↓reduceIte, List.length_cons]
            rw [step]
            simp only [single, liftBVars, ge_iff_le, Nat.zero_le, ↓reduceIte]
            congr 1
            omega

/-! ## The occurrence substitution -/

/-- **An occurrence's substitution is a lift, then one instantiation for each dependency.** It holds for every body
and all arguments; no scope condition is needed. -/
theorem occurrence_eq_instantiateFrom (depth : Nat) (arguments : List Pattern) (body : Pattern) :
    substitute (occurrenceAssignment arguments.length depth arguments) body =
      instantiateFrom 0 arguments (liftBVars arguments.length depth body) := by
  rw [instantiateFrom_eq_substitute, ← substitute_shiftAssignment body arguments.length depth, substitute_comp]
  congr 1
  funext index
  simp only [occurrenceAssignment, shiftAssignment]
  by_cases dependency : index < arguments.length
  · rw [ite_eq_left dependency, ite_eq_left dependency]
    simp only [substitute]
    rw [spineAssignment_apply, ite_eq_right (by omega), ite_eq_left (by omega), liftBVars_zero]
    rfl
  · rw [ite_eq_right dependency, ite_eq_right dependency]
    simp only [substitute]
    rw [spineAssignment_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

/-- **A body with no ambient index needs no lift.** -/
theorem occurrence_closed (depth : Nat) {arguments : List Pattern} {body : Pattern}
    (closed : body.isWellScopedAt arguments.length = true) :
    substitute (occurrenceAssignment arguments.length depth arguments) body = instantiateFrom 0 arguments body := by
  rw [occurrence_eq_instantiateFrom, liftBVars_eq_self_of_isWellScopedAt closed]

/-- The occurrence's substitution sends the value's context into the occurrence's. -/
theorem occurrenceAssignment_wellScoped {dependencies ambient depth : Nat} {arguments : List Pattern}
    (lengths : arguments.length = dependencies)
    (fits : arguments.all (fun argument => argument.isWellScopedAt (depth + ambient)) = true) :
    WellScopedAssignment (dependencies + ambient) (depth + ambient)
      (occurrenceAssignment dependencies depth arguments) := by
  intro index inside
  simp only [occurrenceAssignment]
  split
  · rename_i dependency
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.all_eq_true.mp fits _ (List.getElem_mem _)
  · simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
    omega

/-- **The instance of a scoped value**, exactly: the contexts agree, each dependency has an argument, the body and
the arguments fit their contexts, and the result is the lifted body with its dependencies instantiated. -/
theorem instantiateValue?_eq_some_iff (value : ContextualValue) (ambient depth : Nat) (arguments : List Pattern)
    (result : Pattern) :
    instantiateValue? value ambient depth arguments = some result ↔
      value.ambient = ambient ∧ arguments.length = value.dependencies.length ∧
        value.body.isWellScopedAt (value.dependencies.length + ambient) = true ∧
        arguments.all (fun argument => argument.isWellScopedAt (depth + ambient)) = true ∧
        result = instantiateFrom 0 arguments (liftBVars arguments.length depth value.body) := by
  constructor
  · intro instantiated
    unfold instantiateValue? at instantiated
    split at instantiated
    · cases instantiated
    rename_i sameAmbient
    split at instantiated
    · cases instantiated
    rename_i lengths
    split at instantiated
    · cases instantiated
    rename_i bodyScoped
    split at instantiated
    · cases instantiated
    rename_i argumentsScoped
    dsimp only at instantiated
    split at instantiated
    · cases instantiated
      have lengths' : arguments.length = value.dependencies.length := by simpa using lengths
      refine ⟨by simpa using sameAmbient, lengths', by simpa using bodyScoped, by simpa using argumentsScoped, ?_⟩
      rw [← lengths', occurrence_eq_instantiateFrom]
    · cases instantiated
  · rintro ⟨sameAmbient, lengths, bodyScoped, argumentsScoped, rfl⟩
    have resultScoped := substitute_wellScoped (occurrenceAssignment_wellScoped lengths argumentsScoped) bodyScoped
    unfold instantiateValue?
    rw [ite_eq_right (by simp [sameAmbient]), ite_eq_right (by simp [lengths]), ite_eq_right (by simp [bodyScoped]),
      ite_eq_right (by simp [argumentsScoped])]
    dsimp only
    rw [ite_eq_left resultScoped, ← lengths, occurrence_eq_instantiateFrom]

/-! ## Against the clauses of scopes -/

section Clauses

variable {R : Relations} {program : List Clause}

/-- The clauses of scopes derive the instantiation of each dependency in turn, the last first. -/
def SpineDerives (R : Relations) (program : List Clause) : Nat → List Pattern → Pattern → Pattern → Prop
  | _, [], body, result => result = body
  | position, argument :: rest, body, result => ∃ middle, SpineDerives R program (position + 1) rest body middle ∧
      Derives R program instantiateRelation (.app (.app (numeral position) (encode argument)) (encode middle))
        (encode result)

theorem spineDerives_iff (scope : ScopeProgram program) : ∀ (arguments : List Pattern) (position : Nat)
    (body result : Pattern),
    SpineDerives R program position arguments body result ↔ result = instantiateFrom position arguments body
  | [], _, _, _ => Iff.rfl
  | argument :: rest, position, body, result => by
      simp only [SpineDerives, instantiateFrom]
      constructor
      · rintro ⟨middle, inner, derived⟩
        rw [(spineDerives_iff scope rest (position + 1) body middle).mp inner] at derived
        exact encode_injective ((instantiate_iff scope position argument _).mp derived)
      · rintro rfl
        exact ⟨_, (spineDerives_iff scope rest (position + 1) body _).mpr rfl,
          (instantiate_iff scope position argument _).mpr rfl⟩

/-- **Firing with a scoped unknown is clause substitution.** Where the value and the arguments fit their contexts,
the instance of the value at an occurrence is exactly what the clauses of scopes derive: the body lifted across the
occurrence's depth, then each dependency instantiated. -/
theorem instantiateValue?_iff_clauses (scope : ScopeProgram program) {value : ContextualValue}
    {ambient depth : Nat} {arguments : List Pattern} (sameAmbient : value.ambient = ambient)
    (lengths : arguments.length = value.dependencies.length)
    (bodyScoped : value.body.isWellScopedAt (value.dependencies.length + ambient) = true)
    (argumentsScoped : arguments.all (fun argument => argument.isWellScopedAt (depth + ambient)) = true)
    (result : Pattern) :
    instantiateValue? value ambient depth arguments = some result ↔
      ∃ lifted,
        Derives R program liftRelation
          (.app (.app (numeral arguments.length) (numeral depth)) (encode value.body)) (encode lifted) ∧
        SpineDerives R program 0 arguments lifted result := by
  rw [instantiateValue?_eq_some_iff]
  constructor
  · rintro ⟨-, -, -, -, rfl⟩
    exact ⟨_, (lift_iff scope _ _ _).mpr rfl, (spineDerives_iff scope _ _ _ _).mpr rfl⟩
  · rintro ⟨lifted, derived, spine⟩
    have isLift := encode_injective ((lift_iff scope _ _ _).mp derived)
    subst isLift
    exact ⟨sameAmbient, lengths, bodyScoped, argumentsScoped, (spineDerives_iff scope _ _ _ _).mp spine⟩

end Clauses

/-! ## Binder names -/

/-- **Binder names do not matter.** Bodies equal up to binder names, with arguments equal up to binder names, have
instances equal up to binder names. -/
theorem occurrence_alpha (dependencies depth : Nat) {first second : List Pattern} {left right : Pattern}
    (sameArguments : first.map Pattern.eraseBinderMetadata = second.map Pattern.eraseBinderMetadata)
    (sameBody : Pattern.AlphaEquiv left right) :
    Pattern.AlphaEquiv (substitute (occurrenceAssignment dependencies depth first) left)
      (substitute (occurrenceAssignment dependencies depth second) right) := by
  unfold Pattern.AlphaEquiv at sameBody ⊢
  rw [eraseBinderMetadata_substitute, eraseBinderMetadata_substitute, sameBody]
  congr 1
  funext index
  simp only [occurrenceAssignment]
  split
  · have each : ∀ arguments : List Pattern, (arguments.getD index (.bvar 0)).eraseBinderMetadata =
        (arguments.map Pattern.eraseBinderMetadata).getD index (.bvar 0) := by
      intro arguments
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases arguments[index]? <;> simp [Pattern.eraseBinderMetadata]
    rw [each first, each second, sameArguments]
  · rfl

/-! ## Controls -/

namespace Controls

/-- The term `g v`, with `v` the innermost ambient index. -/
def gOfAmbient : Pattern := .apply "g" [.bvar 0]

/-- Positive: a value with no dependency, placed one binder below its ambient context, has its ambient index
lifted past that binder. -/
theorem ambient_index_is_lifted :
    instantiateValue? ⟨[], 1, gOfAmbient⟩ 1 1 [] = some (.apply "g" [.bvar 1]) := by
  rw [instantiateValue?_eq_some_iff]
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  simp [instantiateFrom, gOfAmbient, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList]

/-- Negative: the value placed as it stands is a different term, in which the binder of the occurrence has captured
the ambient index. -/
theorem unlifted_is_captured :
    instantiateValue? ⟨[], 1, gOfAmbient⟩ 1 1 [] ≠ some gOfAmbient := by
  rw [ambient_index_is_lifted]
  simp [gOfAmbient]

/-- Positive: beta at a compound argument. The body `f x x` at the argument `g a` is `f (g a) (g a)`. -/
theorem beta_compound :
    instantiateValue? ⟨[.base "D"], 0, .apply "f" [.bvar 0, .bvar 0]⟩ 0 0 [.apply "g" [.apply "a" []]] =
      some (.apply "f" [.apply "g" [.apply "a" []], .apply "g" [.apply "a" []]]) := by
  rw [instantiateValue?_eq_some_iff]
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  simp [instantiateFrom, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList, instantiateBVarAt]

/-- Positive: two dependencies exchanged at once. In the context `u, v`, the body `p c t`, with `t := u` for the
first dependency and `c := v` for the second, is `p v u`. -/
theorem exchange_at_once :
    instantiateValue? ⟨[.base "D", .base "D"], 2, .apply "p" [.bvar 1, .bvar 0]⟩ 2 0 [.bvar 1, .bvar 0] =
      some (.apply "p" [.bvar 0, .bvar 1]) := by
  decide

/-- Negative: the same two instantiations one after the other, the first dependency first and neither argument
lifted over the dependency still to come, give `p v v`. The order and the lift of `instantiateFrom` are needed. -/
theorem one_after_the_other_differs :
    instantiateBVarAt 0 (.bvar 0) (instantiateBVarAt 0 (.bvar 1) (.apply "p" [.bvar 1, .bvar 0])) ≠
      .apply "p" [.bvar 0, .bvar 1] := by
  simp [instantiateBVarAt, liftBVars]

/-- Negative: an argument that mentions an index beyond the occurrence's context has no instance. -/
theorem escaping_argument_refused :
    instantiateValue? ⟨[.base "D"], 0, .bvar 0⟩ 0 0 [.bvar 0] = none := by
  decide

end Controls

end Mettapedia.Logic.TierZero.ContextualInstantiation
