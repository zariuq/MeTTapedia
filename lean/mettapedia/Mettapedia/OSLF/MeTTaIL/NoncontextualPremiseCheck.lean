module

public import Mettapedia.OSLF.MeTTaIL.ContextualStep

/-! Classify premise lists at the boundary with recursive language steps. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ContextualStep

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Whether a premise is interpreted without recursive language steps: a
freshness or relation-query premise, or a quantified premise whose body is. -/
def noncontextualPremise : Premise → Bool
  | .freshness _ | .relationQuery _ _ => true
  | .forAll _ _ body => noncontextualPremise body
  | .congruence _ _ | .scopedStep _ => false

private theorem cons_of_noncontextualPremise :
    ∀ (premise : Premise), noncontextualPremise premise = true →
      ∀ {rest : List Premise}, NoncontextualPremises rest →
        NoncontextualPremises (premise :: rest)
  | .freshness _, _, _, rest => .freshness rest
  | .relationQuery _ _, _, _, rest => .relationQuery rest
  | .forAll _ _ body, accepted, _, rest =>
      .forAll (cons_of_noncontextualPremise body accepted .nil) rest

theorem check_noncontextualPremises_iff (premises : List Premise) :
    premises.all noncontextualPremise = true ↔ NoncontextualPremises premises := by
  constructor
  · induction premises with
    | nil => exact fun _ => .nil
    | cons premise rest ih =>
      intro accepted
      simp only [List.all_cons, Bool.and_eq_true] at accepted
      exact cons_of_noncontextualPremise premise accepted.1 (ih accepted.2)
  · intro declared
    induction declared with
    | nil => rfl
    | freshness _ checked | relationQuery _ checked =>
      exact checked
    | forAll _ _ body rest =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at body
      simp only [List.all_cons, noncontextualPremise, body, rest, Bool.and_self]

/-- Reflect a check of the actual rule list into the premise guard of the
root-executor equivalence. -/
theorem check_noncontextualRules_iff (rules : List RewriteRule) :
    rules.all (fun rule => rule.premises.all noncontextualPremise) = true ↔
      ∀ rule ∈ rules, NoncontextualPremises rule.premises := by
  rw [List.all_eq_true]
  exact ⟨fun checked rule member => (check_noncontextualPremises_iff _).mp (checked rule member),
    fun guarded rule member => (check_noncontextualPremises_iff _).mpr (guarded rule member)⟩

end Mettapedia.OSLF.MeTTaIL.ContextualStep
