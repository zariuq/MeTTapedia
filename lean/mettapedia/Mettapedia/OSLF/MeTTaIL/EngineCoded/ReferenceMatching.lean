module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.DeclaredInstantiation
public import Mettapedia.OSLF.MeTTaIL.ReferenceMatching

/-!
# The reference match computed on codes

A match through an occurrence reading consults the reading only at the occurrences of its pattern, at each
metavariable occurrence and each collection rest, at its child address and under its binders
(`ReferenceStep.matchPatternReading_congr`). So the reading of a rule may be cut down to the finitely many occurrences
of its left side (`restrictReading`, `leftOccurrences`) without changing the reference match
(`matchRule_eq_restrict`).

At a fixed occurrence the reading of a rule (`ReferenceStep.ruleReading`) is computable on codes as a function of the
subterm met (`ruleReading_computable`): the capture reading lowers the subterm across the binders added since the
capture (`captureReading_computable`), and the declared reading recovers the contextual value of the subterm through
the occurrence's arguments and instantiates it at the binding occurrence (`declaredReading_computable`). A reading cut
down to finitely many occurrences, at each of which it is computable, is computable on codes in all its arguments
(`restrictReading_computable`). Hence the reference match of a rule is computable on codes (`matchRule_computable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (recoveryAssignment variableSpine? arguments? dependencies? ContextualValue
  instantiateValue? recoverValue?)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open CodeComputable

/-! ## Readings cut down to finitely many occurrences -/

/-- **A reading cut down to a list of occurrences**: at a listed occurrence, given by its metavariable, child address
and binder depth, it reads as the reading does; elsewhere it reads nothing. -/
def restrictReading (occurrences : List (String × List ℕ × ℕ)) (reading : OccurrenceReading) : OccurrenceReading :=
  fun name path depth value => if (name, path, depth) ∈ occurrences then reading name path depth value else none

/-- Equality of child addresses is computable on codes. -/
theorem addressEq : CodeComputable₂ fun left right : List ℕ => decide (left = right) :=
  beq_of_injective fun left right same => Encodable.encode_injective (by simpa [code_list] using same)

/-- **A reading cut down to finitely many occurrences is computable on codes** in all its arguments when it is
computable, as a function of the subterm met, at each of them. -/
theorem restrictReading_computable (reading : OccurrenceReading) :
    ∀ occurrences : List (String × List ℕ × ℕ),
      (∀ occurrence ∈ occurrences, CodeComputable (reading occurrence.1 occurrence.2.1 occurrence.2.2)) →
      CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
        restrictReading occurrences reading input.1 input.2.1 input.2.2.1 input.2.2.2
  | [], _ => (const none).of_eq fun _ => by simp [restrictReading]
  | occurrence :: occurrences, computable => by
      have later := restrictReading_computable reading occurrences fun other member =>
        computable other (List.mem_cons_of_mem _ member)
      have test : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
          decide (input.1 = occurrence.1) && decide (input.2.1 = occurrence.2.1) &&
            decide (input.2.2.1 = occurrence.2.2) :=
        CodeComputable.and (CodeComputable.and (stringEq.comp (pair fst (const _)))
          (addressEq.comp (pair (fst.comp snd) (const _)))) (nat_eq (fst.comp (snd.comp snd)) (const _))
      refine (CodeComputable.ite test ((computable occurrence List.mem_cons_self).comp (snd.comp (snd.comp snd)))
        later).of_eq fun input => ?_
      obtain ⟨name, path, depth, value⟩ := input
      obtain ⟨listedName, listedPath, listedDepth⟩ := occurrence
      by_cases hit : name = listedName ∧ path = listedPath ∧ depth = listedDepth
      · obtain ⟨rfl, rfl, rfl⟩ := hit
        simp [restrictReading]
      · have differ : (name, path, depth) ≠ (listedName, listedPath, listedDepth) := fun same =>
          hit (by simpa using same)
        have missed : (decide (name = listedName) && decide (path = listedPath) && decide (depth = listedDepth)) =
            false := by
          simpa [Bool.and_eq_true, and_assoc] using hit
        simp only [missed, Bool.false_eq_true, ite_false, restrictReading, List.mem_cons, differ, false_or]

/-! ## The reading of a rule at an occurrence -/

/-- **The capture reading at an occurrence is computable on codes**, as a function of the subterm met. -/
theorem captureReading_computable (sites : Pattern) (name : String) (path : List ℕ) (depth : ℕ) :
    CodeComputable (captureReading sites name path depth) := by
  by_cases below : (captureDepth name 0 sites).getD 0 ≤ depth
  · exact (lowerBVars?_computable.comp (pair (const (0, depth - (captureDepth name 0 sites).getD 0))
      CodeComputable.id)).of_eq fun value => by simp [captureReading, below]
  · exact (const none).of_eq fun value => by simp [captureReading, below]

/-- The contextual value a subterm met under `depth` binders recovers through distinct local arguments `indices`: its
body read through their inverse, in the ambient context its loose bound variables reach past those binders. -/
def recoveredValue (dependencies : List TypeExpr) (depth : ℕ) (indices : List ℕ) (value : Pattern) :
    ContextualValue :=
  ⟨dependencies, value.looseBVarRange - depth,
    substitute (recoveryAssignment depth dependencies.length (value.looseBVarRange - depth) indices) value⟩

/-- **The declared reading through distinct local arguments**, in normal form: the instance at the binding occurrence
of the recovered contextual value, when the subterm is scoped where it is met and is the instance of that value
there. -/
theorem declaredReading_eq {rule : RewriteRule} {spec : RuleBindingSpec} {name : String} {path : List ℕ}
    {depth : ℕ} {dependencies : List TypeExpr} {arguments binding : List Pattern} {indices : List ℕ}
    (declared : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name .left path = some arguments)
    (bound : bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name = some binding)
    (spine : variableSpine? depth arguments = some indices) (arity : indices.length = dependencies.length)
    (value : Pattern) :
    declaredReading rule spec name path depth value =
      if value.isWellScopedAt (depth + (value.looseBVarRange - depth)) = true ∧
          (instantiateValue? (recoveredValue dependencies depth indices value) (value.looseBVarRange - depth) depth
            arguments == some value) = true
      then instantiateValue? (recoveredValue dependencies depth indices value) (value.looseBVarRange - depth)
        ((captureDepth name 0 rule.left).getD 0) binding
      else none := by
  unfold declaredReading recoverValue? recoveredValue
  simp only [declared, supplied, bound, spine, arity, Option.bind_eq_bind, Option.bind_some, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all

/-- **The declared reading at an occurrence is computable on codes**, as a function of the subterm met. -/
theorem declaredReading_computable (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) (path : List ℕ)
    (depth : ℕ) : CodeComputable (declaredReading rule spec name path depth) := by
  cases declared : dependencies? spec name with
  | none => exact (const none).of_eq fun value => by simp [declaredReading, declared]
  | some dependencies =>
      cases supplied : arguments? rule spec name .left path with
      | none => exact (const none).of_eq fun value => by simp [declaredReading, declared, supplied]
      | some arguments =>
          cases bound : bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name with
          | none =>
              exact (const none).of_eq fun value => by
                simp only [declaredReading, declared, supplied, bound, Option.bind_eq_bind, Option.bind_some,
                  Option.bind_none]
                cases recoverValue? dependencies (value.looseBVarRange - depth) depth arguments value <;> rfl
          | some binding =>
              cases spine : variableSpine? depth arguments with
              | none =>
                  exact (const none).of_eq fun value => by
                    simp [declaredReading, recoverValue?, declared, supplied, bound, spine]
              | some indices =>
                  by_cases arity : indices.length = dependencies.length
                  · have reach : CodeComputable fun value : Pattern => value.looseBVarRange - depth :=
                      nat_sub looseBVarRange_computable (const depth)
                    have body : CodeComputable fun value : Pattern =>
                        substitute (recoveryAssignment depth dependencies.length (value.looseBVarRange - depth)
                          indices) value :=
                      (substitute_computable (recoveryAssignment_images depth dependencies.length indices)).comp
                        (pair reach CodeComputable.id)
                    have instance' : ∀ (at' : ℕ) (supplied' : List Pattern), CodeComputable fun value : Pattern =>
                        instantiateValue? (recoveredValue dependencies depth indices value)
                          (value.looseBVarRange - depth) at' supplied' := fun at' supplied' =>
                      ((instantiateValue?_computable dependencies at' supplied').comp (pair reach body)).of_eq
                        fun _ => rfl
                    have test : CodeComputable fun value : Pattern =>
                        value.isWellScopedAt (depth + (value.looseBVarRange - depth)) &&
                          (instantiateValue? (recoveredValue dependencies depth indices value)
                            (value.looseBVarRange - depth) depth arguments == some value) :=
                      CodeComputable.and (isWellScopedAt_computable.comp (pair (nat_add (const depth) reach)
                        CodeComputable.id)) (optionBEqSome.comp (pair (instance' depth arguments) CodeComputable.id))
                    refine (CodeComputable.ite test (instance' ((captureDepth name 0 rule.left).getD 0) binding)
                      option_none).of_eq fun value => ?_
                    rw [declaredReading_eq declared supplied bound spine arity]
                    split_ifs <;> simp_all
                  · exact (const none).of_eq fun value => by
                      simp [declaredReading, recoverValue?, declared, supplied, bound, spine, arity]

/-- **The reading of a rule at an occurrence is computable on codes**, as a function of the subterm met. -/
theorem ruleReading_computable (rule : RewriteRule) (name : String) (path : List ℕ) (depth : ℕ) :
    CodeComputable (ruleReading rule name path depth) := by
  cases declared : rule.bindings with
  | none =>
      rw [ruleReading_of_undeclared declared]
      exact captureReading_computable rule.left name path depth
  | some spec =>
      rw [ruleReading_of_declared declared]
      exact declaredReading_computable rule spec name path depth

/-! ## The reference match -/

/-- The occurrences of a rule's left side, by metavariable, child address and binder depth. -/
def leftOccurrences (rule : RewriteRule) : List (String × List ℕ × ℕ) :=
  (spineOccurrences (fun _ => 0) .left [] 0 rule.left).map fun entry =>
    (entry.occurrence.name, entry.occurrence.path, entry.depth)

/-- **The reference match reads the rule only at its left occurrences.** -/
theorem matchRule_eq_restrict (rule : RewriteRule) (source : Pattern) :
    matchRule rule source =
      matchPatternReading (· == ·) (restrictReading (leftOccurrences rule) (ruleReading rule)) [] 0 rule.left source :=
  matchPatternReading_congr (· == ·) (fun _ => 0) .left [] 0 rule.left source fun entry inside _ =>
    (ite_eq_left (List.mem_map.mpr ⟨entry, inside, rfl⟩)).symm

/-- **The reference match of a rule is computable on codes.** -/
theorem matchRule_computable (rule : RewriteRule) : CodeComputable (matchRule rule) :=
  ((matchPatternReading_computable (restrictReading_computable (ruleReading rule) (leftOccurrences rule)
      fun occurrence _ => ruleReading_computable rule occurrence.1 occurrence.2.1 occurrence.2.2)).comp
    (pair (const []) (pair (const 0) (pair (const rule.left) CodeComputable.id)))).of_eq fun source =>
    (matchRule_eq_restrict rule source).symm

end Mettapedia.OSLF.MeTTaIL.EngineCoded

#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.matchRule_computable
