module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypeQueryFrames

/-! The arity obligation in the function-type clause is independent of
unification or the result demand. A free scheme can be tried at many
lengths; exactly one length ever reaches the child checks. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery

open Mettapedia.Logic.LP
open IntrinsicTypeFacts (TypeTerm undefinedType named)

/-- The source `checked_args` relation pairs the reached operands and
domains. Its only omission is a literal `%Undefined%` domain. -/
inductive CheckedOperands : List TypeTerm → List TypeTerm → List (TypeTerm × TypeTerm) → Prop where
  | nil : CheckedOperands [] [] []
  | skipLiteralDomain {operand actuals domains checks} : CheckedOperands actuals domains checks →
      CheckedOperands (operand :: actuals) (undefinedType :: domains) checks
  | visit {operand domain actuals domains checks} : domain ≠ undefinedType → CheckedOperands actuals domains checks →
      CheckedOperands (operand :: actuals) (domain :: domains) ((operand, domain) :: checks)

theorem CheckedOperands.arity {actuals domains : List TypeTerm} {obligations : List (TypeTerm × TypeTerm)}
    (paired : CheckedOperands actuals domains obligations) : actuals.length = domains.length := by
  induction paired with
  | nil => rfl
  | skipLiteralDomain _ ih | visit _ _ ih => exact congrArg Nat.succ ih

private theorem literal_skip (term : TypeTerm) : StableIntrinsicTypeQuery.unchecked term = true ↔ term = undefinedType := by
  cases term with
  | var _ | app _ _ => simp [StableIntrinsicTypeQuery.unchecked, undefinedType, named]
  | const leaf => cases leaf <;> simp [StableIntrinsicTypeQuery.unchecked, undefinedType, named]

theorem CheckedOperands.matches_policy {actuals domains : List TypeTerm} {obligations : List (TypeTerm × TypeTerm)}
    (paired : CheckedOperands actuals domains obligations) : obligations = StableIntrinsicTypeQuery.checkedArguments actuals domains := by
  induction paired with
  | nil => rfl
  | skipLiteralDomain _ ih => simpa [StableIntrinsicTypeQuery.checkedArguments, literal_skip] using ih
  | @visit _ domain _ _ _ checked _ ih =>
    have notSkipped : StableIntrinsicTypeQuery.unchecked domain = false := by
      cases observed : StableIntrinsicTypeQuery.unchecked domain with
      | false => rfl
      | true => exact (checked ((literal_skip domain).mp observed)).elim
    simp [StableIntrinsicTypeQuery.checkedArguments, notSkipped, ih]

theorem checked_operands_exist {actuals domains : List TypeTerm} (arity : actuals.length = domains.length) :
    CheckedOperands actuals domains (StableIntrinsicTypeQuery.checkedArguments actuals domains) := by
  induction actuals generalizing domains with
  | nil =>
    cases domains with
    | nil => exact .nil
    | cons _ _ => simp at arity
  | cons value actuals ih =>
    cases domains with
    | nil => simp at arity
    | cons domain domains =>
      have paired := ih (Nat.succ.inj arity)
      by_cases skipped : domain = undefinedType
      · subst domain
        simpa [StableIntrinsicTypeQuery.checkedArguments, literal_skip] using
          CheckedOperands.skipLiteralDomain (operand := value) paired
      · have mandatory : StableIntrinsicTypeQuery.unchecked domain = false := by
          cases decision : StableIntrinsicTypeQuery.unchecked domain with
          | false => rfl
          | true => exact (skipped ((literal_skip domain).mp decision)).elim
        simpa [StableIntrinsicTypeQuery.checkedArguments, mandatory] using CheckedOperands.visit (operand := value) skipped paired

theorem free_arrow_productive_arity (frame : Frame) (actuals : List TypeTerm) (generatedLength : Nat) :
    (∃ checks, CheckedOperands actuals (frame.freshArrow generatedLength).domains checks) ↔
      generatedLength = actuals.length := by
  constructor
  · rintro ⟨checks, paired⟩
    exact (fresh_arrow_has_requested_arity _ _).symm.trans paired.arity.symm
  · intro length
    have arity : actuals.length = (frame.freshArrow generatedLength).domains.length := by
      rw [fresh_arrow_has_requested_arity, length]
    exact ⟨_, checked_operands_exist arity⟩

theorem free_arrow_has_unbounded_nonproductive_lengths (frame : Frame) (actuals : List TypeTerm) (bound : Nat) :
    ∃ length, bound < length ∧ ∀ checks, ¬ CheckedOperands actuals (frame.freshArrow length).domains checks := by
  refine ⟨max bound actuals.length + 1, by omega, ?_⟩
  intro checks paired
  have same := (free_arrow_productive_arity frame actuals _).mp ⟨checks, paired⟩
  omega

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
