module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks

/-!
# Selecting a publication with an ordinary or specialized poll

Both routes use the same selection driver and authorization test. A
specialized route builds code from the rule entries of the supplied
store and uses the supplied condition service, not an earlier one.
The exactness certificate includes refusal and insufficient allowance.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open FiringSchedule (Publication)

variable {F T V B : Type} [DecidableEq V] (M : Matcher T V B)
  (P : List (RuleWithCondition F T))

structure PublicationSelector where
  select : Answers F T V B → Nat → (Publication V → Bool) → Nat → Store V → Option (Publication V)
  exact : ∀ A fuel grant skip store, select A fuel grant skip store = selectPublication M A P fuel grant skip store

namespace PublicationSelector

def ordinary : PublicationSelector M P where
  select A := selectPublication M A P
  exact _ _ _ _ _ := rfl

def specialized [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (known : AskKey F T B → Bool) : PublicationSelector M P where
  select A fuel grant skip store :=
    let plan := EnteredAsks.compile M A known P store
    selectPublicationBy (FiringCursor.compiled M A P plan) fuel grant skip store
  exact A fuel grant skip store := by
    exact congrArg (fun out : FiringSchedule.Packet F T V B => out.effects.head?)
      (FiringSchedule.follows_exact M A P (EnteredAsks.compile M A known P store)
        fuel grant (FiringSelection.commands skip) (.run 1 store))

variable {M P}

theorem sound (driver : PublicationSelector M P) (A : Answers F T V B)
    (fuel : Nat) (grant : Publication V → Bool) (skip : Nat)
    {store : Store V} {written : Publication V} (ran : driver.select A fuel grant skip store = some written) :
    written.before = store ∧ Fires M A P store written.after ∧ grant written = true :=
  selectPublication_sound M A P fuel grant skip ((driver.exact A fuel grant skip store).symm.trans ran)

theorem eq_ordinary (driver : PublicationSelector M P) : driver = ordinary M P := by
  cases driver with
  | mk select exact =>
    have same : select = (ordinary M P).select := funext fun A => funext fun fuel => funext fun grant =>
      funext fun skip => funext fun store => exact A fuel grant skip store
    unfold ordinary at same ⊢
    cases same
    rfl

end PublicationSelector

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
