module

public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
public import Mettapedia.OSLF.MeTTaIL.ScopedMatchingInversion

/-!
# Metavariables that depend on no binder

A declaration may say that a metavariable depends on none of the binders around it. The scoped matcher then captures the
term met, lowered past the binders around the occurrence, and only when that term uses none of them
(`captures_closed_iff`); and an occurrence under binders receives the value, lifted past them (`placed_closed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine occurrenceAssignment_captureSpine substitute_shiftAssignment)

/-- **What is recovered without dependencies**: a value of the surrounding context whose lifting is the term met. -/
theorem recovered_closed_iff {ambient depth : ℕ} {met : Pattern} {value : ContextualValue} :
    recoverValue? [] ambient depth [] met = some value ↔
      value = ⟨[], ambient, value.body⟩ ∧ value.body.isWellScopedAt ambient = true ∧
        met = liftBVars 0 depth value.body := by
  have lowered : ∀ body : Pattern, Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute
      (occurrenceAssignment 0 depth []) body = liftBVars 0 depth body := by
    intro body
    have := occurrenceAssignment_captureSpine (capture := 0) (depth := depth) (Nat.zero_le _)
    rw [show captureSpine 0 depth = [] from rfl] at this
    rw [this, substitute_shiftAssignment, Nat.sub_zero]
  constructor
  · intro recovered
    obtain ⟨same, inScope, -, substituted⟩ := recoverValue?_instance recovered
    refine ⟨same, by simpa using inScope, ?_⟩
    rw [← substituted]
    exact lowered _
  · rintro ⟨same, inScope, rfl⟩
    have spine : variableSpine? depth [] = some [] := by simp [variableSpine?]
    have := recoverValue?_substitute (dependencies := []) (ambient := ambient) spine rfl (body := value.body)
      (by simpa using inScope)
    rw [List.length_nil, lowered] at this
    rw [this, ← same]

/-- A value without dependencies is itself, lifted past the binders where it is placed. -/
theorem placed_closed {ambient depth : ℕ} {body : Pattern} (inScope : body.isWellScopedAt ambient = true) :
    instantiateValue? ⟨[], ambient, body⟩ ambient depth [] = some (liftBVars 0 depth body) :=
  recoverValue?_forward _ _ _ _ _ _ (recovered_closed_iff.mpr ⟨rfl, inScope, rfl⟩)

/-- **The first capture of a metavariable that depends on no binder** takes the term met, lowered past the binders around
it; a term that uses one of them is not captured. -/
theorem captures_closed_iff {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : ℕ} {site : RulePatternSite}
    {path : List ℕ} {assignment found : Assignment} {name : String} {met : Pattern}
    (dependencies : dependencies? spec name = some []) (arguments : arguments? rule spec name site path = some [])
    (unbound : lookup assignment name = none) :
    found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment (.fvar name) met ↔
      ∃ body : Pattern, body.isWellScopedAt ambient = true ∧ met = liftBVars 0 depth body ∧
        found = (name, ⟨[], ambient, body⟩) :: assignment := by
  rw [mem_matchAtWith_fvar, captureWith?_literal]
  simp only [capture?, dependencies, arguments, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    recovered_closed_iff, assign, unbound, Option.some.injEq]
  constructor
  · rintro ⟨value, ⟨same, inScope, lifted⟩, rfl⟩
    exact ⟨value.body, inScope, lifted, by rw [← same]⟩
  · rintro ⟨body, inScope, lifted, rfl⟩
    exact ⟨_, ⟨rfl, inScope, lifted⟩, rfl⟩

/-- A bound variable matches itself and captures nothing. -/
theorem mem_matchAtWith_bvar {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth index : ℕ}
    {site : RulePatternSite} {path : List ℕ} {assignment found : Assignment}
    {compare : String → Pattern → Pattern → Bool} {met : Pattern} :
    found ∈ matchAtWith compare rule spec ambient site path depth assignment (.bvar index) met ↔
      met = .bvar index ∧ found = assignment := by
  cases met with
  | bvar actual =>
    by_cases same : index = actual
    · simp [matchAtWith, same]
    · simp [matchAtWith, same, Ne.symm same]
  | _ => simp [matchAtWith]

end Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
