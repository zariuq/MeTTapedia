module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Matching
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlaces

/-! # Reading one admitted dependent place out of its filled term

First open the lambdas introduced by the place's explicit local telescope.
Then recover the distinguished variable with the binder-aware pattern
matcher. Checking the complete reconstructed term enforces every surrounding
constructor and ambient variable, including outside the path to the hole.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
variable {H : Type} {n k : Nat}

namespace RelativeBindingTelescope.Locals

def openBody? : {k : Nat} → Locals H n k → Tm H n → Option (Tm H k)
  | _, .empty, term => some term
  | _, .snoc locals _, term => do
    let .lam body ← openBody? locals term | none
    return body

theorem open_close (locals : Locals H n k) (body : Tm H k) :
    locals.openBody? (locals.closeBody body) = some body := by
  induction locals with
  | empty => rfl
  | snoc t _ ih => simp [openBody?, closeBody, ih]

theorem opens_iff (locals : Locals H n k) (term : Tm H n) (body : Tm H k) :
    locals.openBody? term = some body ↔ locals.closeBody body = term := by
  refine ⟨?_, fun eq => eq ▸ locals.open_close body⟩
  induction locals with
  | empty => exact fun h => (Option.some.inj h).symm
  | snoc t _ ih =>
    intro h
    cases before : t.openBody? term with
    | none => simp [openBody?,before] at h
    | some first =>
      cases first <;> simp [openBody?,before] at h
      subst body
      exact ih _ before

end RelativeBindingTelescope.Locals

namespace DependentSignatures.TypedPlace
variable {R : Rules H} {Γ : Ctx H n} [DecidableEq H]

def extract? (p : TypedPlace R Γ) (subject : Tm H n) : Option (Tm H p.scope) := do
  let inner ← p.locals.openBody? subject
  let candidate ← (Matching.values 0 p.body inner).head?
  if p.filled candidate = subject then some candidate else none

theorem extract_filled (p : TypedPlace R Γ) (l : Tm H p.scope) : p.extract? (p.filled l) = some l := by
  have value := Matching.values_subst p.body 0 (subst0 l)
  change Matching.values 0 p.body (inst0 l p.body) = _ at value
  rw [p.single] at value
  unfold extract?
  rw [show p.locals.openBody? (p.filled l) = some (inst0 l p.body) from p.locals.open_close _]
  simp [value,subst0]

theorem extract_iff (p : TypedPlace R Γ) (subject : Tm H n) (l : Tm H p.scope) :
    p.extract? subject = some l ↔ p.filled l = subject := by
  refine ⟨?_,fun eq => eq ▸ p.extract_filled l⟩
  intro found
  cases opened : p.locals.openBody? subject with
  | none => simp [extract?,opened] at found
  | some t =>
    cases hit : (Matching.values 0 p.body t).head? with
    | none => simp [extract?,opened,hit] at found
    | some r =>
      by_cases same : p.filled r = subject
      · have result : r = l := by simpa [extract?,opened,hit,same] using found
        exact result ▸ same
      · simp [extract?,opened,hit,same] at found

theorem filled_injective (p : TypedPlace R Γ) : Function.Injective p.filled := by
  intro x y same
  exact Option.some.inj ((p.extract_filled x).symm.trans ((congrArg p.extract? same).trans (p.extract_filled y)))

end DependentSignatures.TypedPlace
end Mettapedia.GSLT.LanguageDef
