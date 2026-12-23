module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Publication

/-! # Constructing the finite library of the input declarations -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised

open Mettapedia.Languages.Lean.Spec
open Revision Revision.Theory Revision.Layout
open Revision.Core (Event replay replayFrom result)

def collect : Theory → Library → List Event → Library
  | _,lib,[] => lib
  | t,lib,e::es => collect (e.next t) (lib.publish t e) es

/-- All the changes in an accepted list are justified in order, even
when a later declaration could by itself hide an earlier mistake. -/
theorem replay_builds {p : AxiomPolicy} {t : Theory} {lib : Library}
    {fuel : Nat} {catalog : List Request} {events : List Event} (prior : Builds p t lib)
    (yes : replayFrom p fuel t lib.laws catalog events) :
    Builds p (result t events) (collect t lib events) := by
  induction events generalizing t lib catalog with
  | nil => exact prior
  | cons e es ih =>
    rw [replayFrom,Bool.and_eq_true] at yes
    obtain ⟨history,exactLib⟩ := prior.exact_library
    have admission := of_check history.valid exactLib.enabled.laws yes.1
    have more : Builds p (e.next t) (lib.publish t e) := by
      rw [Event.next_eq]
      exact .add prior admission
    exact ih more yes.2

theorem from_empty {p : AxiomPolicy} {fuel : Nat} {events : List Event}
    (yes : replay p fuel Theory.empty [] events) :
    Builds p (result Theory.empty events) (collect Theory.empty Library.empty events) :=
  replay_builds (catalog := []) .empty yes

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised
