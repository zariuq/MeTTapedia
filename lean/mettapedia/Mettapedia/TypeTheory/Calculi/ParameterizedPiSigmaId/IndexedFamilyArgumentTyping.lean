module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyDeclaration

/-!
# Typing ordered arguments of indexed-family applications

Each argument is checked against the current domain. Substitution in the
codomain supplies the function type for the remaining arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily

variable {Head : Type} {n : Nat} {R : Rules Head} {Γ : Ctx Head n}

/-- The exact residual type of an ordered list of dependent arguments. -/
inductive ArgumentTyping (R : Rules Head) (Γ : Ctx Head n) :
    Tm Head n → List (Tm Head n) → Tm Head n → Prop where
  | nil (type : Tm Head n) : ArgumentTyping R Γ type [] type
  | cons {domain argument result : Tm Head n} {codomain : Tm Head (n + 1)}
      {rest : List (Tm Head n)} :
      HasType R Γ argument domain →
      ArgumentTyping R Γ (inst0 argument codomain) rest result →
      ArgumentTyping R Γ (.pi domain codomain) (argument :: rest) result

theorem ArgumentTyping.append {start middle result : Tm Head n}
    {first second : List (Tm Head n)}
    (left : ArgumentTyping R Γ start first middle)
    (right : ArgumentTyping R Γ middle second result) :
    ArgumentTyping R Γ start (first ++ second) result := by
  induction left with
  | nil => exact right
  | cons typed _ ih => exact .cons typed (ih right)

/-- The syntactic reading of the dependent domains determines the residual
type, even when the typing proofs for an argument can be chosen in several ways. -/
theorem ArgumentTyping.result_eq {start firstResult secondResult : Tm Head n}
    {arguments : List (Tm Head n)}
    (first : ArgumentTyping R Γ start arguments firstResult)
    (second : ArgumentTyping R Γ start arguments secondResult) :
    firstResult = secondResult := by
  induction first generalizing secondResult with
  | nil => cases second; rfl
  | cons _ _ ih =>
      cases second with
      | cons _ tail => exact ih tail

theorem applyArgs_hasType {function start result : Tm Head n}
    {arguments : List (Tm Head n)} (typed : HasType R Γ function start)
    (plan : ArgumentTyping R Γ start arguments result) :
    HasType R Γ (applyArgs function arguments) result := by
  induction plan generalizing function with
  | nil => exact typed
  | cons argument _ ih => exact ih (.appElim typed argument)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily
