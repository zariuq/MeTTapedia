module

public import Mettapedia.OSLF.MeTTaIL.ScopedReduction
public import Mettapedia.OSLF.MeTTaIL.ContextualStepClosedSubsystem

/-!
# Extension of closed scoped subsystems

The head of an instantiated call is unchanged whenever transport succeeds.
Consequently a closed set of operations has the same ordered scoped
alternatives after adding disjoint rules. The argument allows the two
base evaluators to differ because these rules make only internal calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedReduction

open Syntax Match ReferenceStep
open ContextualStep (HasOperationHead CallsWithin BasePremiseEvaluator)

/-- A successful scope transport of a headed call preserves its head. -/
theorem moved_has_head {names : List String} {source target : Pattern} {bindings : Bindings}
    {sites : Pattern} {depth : ℕ} (headed : HasOperationHead names source)
    (moved : applyBindingsMoved? sites bindings depth source = some target) :
    HasOperationHead names target := by
  cases source <;> simp only [HasOperationHead] at headed
  case apply label args =>
    rw [applyBindingsMoved?_apply] at moved
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp moved
    exact headed

theorem premises_eq_of_callsWithin {names : List String} {base₁ base₂ : BasePremiseEvaluator}
    {lang₁ lang₂ : LanguageDef.Source} {first second : Pattern → List Pattern}
    (same : ∀ source, HasOperationHead names source → first source = second source)
    (sites : Pattern) (premises : List Premise) (closed : CallsWithin names premises) (bindings : Bindings) :
    premisesUsing base₁ lang₁ first sites premises bindings =
      premisesUsing base₂ lang₂ second sites premises bindings := by
  induction premises generalizing bindings with
  | nil => rfl
  | cons p rest ih =>
    cases p <;> simp only [CallsWithin] at closed
    case congruence source target =>
      simp only [premisesUsing, premiseUsing, isBase, Bool.false_eq_true, ite_false, stepEndpoints]
      rw [funext (ih closed.2)]
      congr 1
      apply List.flatMap_congr
      intro chosen chosenAt
      rw [same chosen (moved_has_head closed.1 (Option.mem_toList.mp chosenAt))]

/-- Disjoint extension preserves every alternative even at small fuel. -/
theorem rewriteAt_closed_extension
    (names : List String) (original extended : LanguageDef.Source)
    (extra : List RewriteRule) (base₁ base₂ : BasePremiseEvaluator)
    (rules : extended.rewrites = original.rewrites ++ extra)
    (closed : ∀ rule ∈ original.rewrites, CallsWithin names rule.premises)
    (disjoint : ∀ source, HasOperationHead names source → ∀ rule ∈ extra, matchRule rule source = [])
    (fuel : Nat) (source : Pattern) (head : HasOperationHead names source) :
    rewriteAt base₁ original fuel source = rewriteAt base₂ extended fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    simp only [rewriteAt, rules, List.flatMap_append]
    have empty : extra.flatMap
        (fun rule => applyRuleUsing base₂ extended (rewriteAt base₂ extended fuel) rule source) = [] := by
      exact List.flatMap_eq_nil_iff.mpr fun r hr => by simp [applyRuleUsing, disjoint source head r hr]
    rw [empty, List.append_nil]
    apply List.flatMap_congr
    intro rule member
    simp only [applyRuleUsing]
    apply List.flatMap_congr
    intro b _
    rw [premises_eq_of_callsWithin ih _ _ (closed rule member) b]

end Mettapedia.OSLF.MeTTaIL.ScopedReduction
