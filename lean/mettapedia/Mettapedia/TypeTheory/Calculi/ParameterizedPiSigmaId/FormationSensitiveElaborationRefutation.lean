module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-! A refusal obtained under a function introduction lifts through the
original checker. The proof follows the normalized function type and uses
the same extension of the checking context at each binder. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveElaboration

variable {Head : Type} {RootCode : Nat → Type}
variable (R : Rules Head) (choices : Choices Head RootCode) [DecidableEq Head]

theorem check_lam_none_of_body_none {n fuel : Nat}
    {ambient : Ctx Head n} {body codomain : Tm Head (n + 1)}
    {expected domain : Tm Head n}
    (view : choices.normalize fuel expected = .pi domain codomain)
    (refused : check R choices fuel (.snoc ambient domain) body codomain = none) :
    check R choices (fuel + 1) ambient (.lam body) expected = none := by
  simp only [check, view]
  cases formation : synth R choices fuel ambient (.pi domain codomain) with
  | none => rfl
  | some witness =>
      rcases witness with ⟨type, _⟩
      cases type <;> simp [refused]

theorem elaborate_none_of_check_none (decoder : StructuralConversionCode.RootDecoder R.computation)
    (search : Choices Head decoder.Code)
    [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
    [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
    {n fuel : Nat} {ambient : Ctx Head n} {term type : Tm Head n}
    (refused : check R search fuel ambient term type = none) :
    elaborate R decoder search fuel ambient term type = none := by
  unfold elaborate
  cases context R search fuel ambient <;> simp [refused]

#print axioms check_lam_none_of_body_none
#print axioms elaborate_none_of_check_none

/-- Follow an expected function type through introductions to test the
body for a refusal. Each step retains the corresponding extended context. -/
def refusesUnderLambdas : Nat → {n : Nat} → Ctx Head n → Tm Head n → Tm Head n → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, _, ambient, .lam body, expected =>
      match choices.normalize fuel expected with
      | .pi domain codomain =>
          refusesUnderLambdas fuel (.snoc ambient domain) body codomain
      | _ => (check R choices (fuel + 1) ambient (.lam body) expected).isNone
  | fuel + 1, _, ambient, term, expected =>
      (check R choices (fuel + 1) ambient term expected).isNone

theorem check_none_of_refusesUnderLambdas {n : Nat} (fuel : Nat)
    (ambient : Ctx Head n) (term expected : Tm Head n)
    (refused : refusesUnderLambdas R choices fuel ambient term expected = true) :
    check R choices fuel ambient term expected = none := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
      cases term <;> try
        exact Option.isNone_iff_eq_none.mp
          (by simpa only [refusesUnderLambdas] using refused)
      rename_i body
      cases view : choices.normalize fuel expected <;> try
        exact Option.isNone_iff_eq_none.mp
          (by simpa only [refusesUnderLambdas, view] using refused)
      apply check_lam_none_of_body_none R choices view
      apply ih
      simpa only [refusesUnderLambdas, view] using refused

#print axioms check_none_of_refusesUnderLambdas


end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveElaboration

