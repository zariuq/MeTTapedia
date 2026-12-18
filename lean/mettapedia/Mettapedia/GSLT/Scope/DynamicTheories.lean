module

public import Mettapedia.GSLT.Scope.SatisfactionSquares

/-!
# Theories closed under updates: dynamic sentences

States `X` change by labelled updates `act : U → X → X`, and base sentences are
read by `sat : X → Sen → Prop`.  A dynamic sentence `(us, φ)` says that `φ`
holds after performing the updates `us` in order (`dynSat`), as the box formula
`[us]φ` does in deterministic propositional dynamic logic.

* **Satisfaction and the update law coincide on dynamic theories.**  Every
  update satisfies the satisfaction condition, with the sentence translation
  that prefixes it (`dynamic_satisfaction`), and so makes the square of theory
  maps commute (`dynamic_squareCloses`).
* **The dynamic theory map is the coarsest memory.**  Any abstraction that
  determines the base theory and whose kernel is a congruence for every update
  separates at least what the dynamic theory separates
  (`dynamicTheory_coarsest`): the kernel of the dynamic theory is the largest
  congruence inside the kernel of the base theory, as in Nerode's construction
  of the minimal automaton.  This is the deterministic, copy-free counterpart
  of the coarsest joint-step representation of
  `GSLT.Dynamics.ForkExperiments.least`.
* **Changing the available actions** along a relabelling satisfies the
  satisfaction condition (`actions_satisfaction`), and memory varies
  contravariantly: more actions, finer memory (`fewer_actions_coarser`).
* **Counterexample**: the kernel of the base theory alone need not be a
  congruence for an update (`Base.not_squareCloses`): a hidden bit revealed by
  the update.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.DynamicTheories

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Scope.SatisfactionSquares

universe uX uU uU' uSen uY

section Dynamic

variable {X : Type uX} {U : Type uU} {Sen : Type uSen} (act : U → X → X)
  (sat : X → Sen → Prop)

/-- Perform a list of updates in order. -/
def run (us : List U) (x : X) : X := us.foldl (fun state u => act u state) x

/-- **A dynamic sentence holds** when its base sentence holds after its
updates. -/
def dynSat (x : X) (sentence : List U × Sen) : Prop := sat (run act sentence.1 x) sentence.2

/-- Prefix an update to a dynamic sentence. -/
def prefixUpdate (u : U) (sentence : List U × Sen) : List U × Sen := (u :: sentence.1, sentence.2)

/-- **Every update satisfies the satisfaction condition** of the dynamic
language, with the translation that prefixes it. -/
theorem dynamic_satisfaction (u : U) :
    SatisfactionCondition (dynSat act sat) (dynSat act sat) (prefixUpdate u) (act u) :=
  fun _ _ => Iff.rfl

/-- **Hence every update makes the square of dynamic theory maps commute.** -/
theorem dynamic_squareCloses (u : U) :
    SquareCloses (theory (dynSat act sat)) (theory (dynSat act sat)) (act u) :=
  squareCloses_of_satisfaction (dynamic_satisfaction act sat u)

/-- An abstraction that is compatible with every update is preserved by every run. -/
theorem run_preserves {Y : Type uY} {view : X → Y} (supports : ∀ u, Supports view (act u)) :
    ∀ (us : List U) {x y : X}, view x = view y → view (run act us x) = view (run act us y)
  | [], _, _, same => same
  | u :: us, _, _, same => run_preserves supports us ((supports u).constant same)

/-- **The dynamic theory map is the coarsest memory**: an abstraction that determines
the base theory and is compatible with every update identifies only states with the
same dynamic theory. -/
theorem dynamicTheory_coarsest {Y : Type uY} (view : X → Y)
    (base : ∀ ⦃x y : X⦄, view x = view y → theory sat x = theory sat y)
    (supports : ∀ u, Supports view (act u)) {x y : X} (same : view x = view y) :
    theory (dynSat act sat) x = theory (dynSat act sat) y := by
  ext sentence
  exact Set.ext_iff.mp (base (run_preserves act supports sentence.1 same)) sentence.2

end Dynamic

/-! ## Changing the available actions -/

section Actions

variable {X : Type uX} {U : Type uU} {U' : Type uU'} {Sen : Type uSen}
  (relabel : U → U') (act' : U' → X → X) (sat : X → Sen → Prop)

/-- **Restrict a model's actions along a relabelling**: the action `u` acts as
`relabel u`. -/
def restrictActions : U → X → X := fun u => act' (relabel u)

/-- **Translate a dynamic sentence along a relabelling of actions.** -/
def translateActions (sentence : List U × Sen) : List U' × Sen :=
  (sentence.1.map relabel, sentence.2)

theorem run_restrictActions (us : List U) (x : X) :
    run (restrictActions relabel act') us x = run act' (us.map relabel) x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => exact ih (act' (relabel u) x)

/-- **Changing the available actions satisfies the satisfaction condition**: a
dynamic sentence over the restricted actions holds of the restricted model
exactly when its translation holds of the model with all its actions. -/
theorem actions_satisfaction :
    SatisfactionCondition (dynSat (restrictActions relabel act') sat) (dynSat act' sat)
      (translateActions relabel) id := fun x sentence => by
  show sat (run act' (sentence.1.map relabel) x) sentence.2 ↔
    sat (run (restrictActions relabel act') sentence.1 x) sentence.2
  rw [run_restrictActions]

/-- **More actions, finer memory**: states with the same dynamic theory for the
richer actions have the same dynamic theory for the restricted ones. -/
theorem fewer_actions_coarser {x y : X}
    (same : theory (dynSat act' sat) x = theory (dynSat act' sat) y) :
    theory (dynSat (restrictActions relabel act') sat) x =
      theory (dynSat (restrictActions relabel act') sat) y := by
  ext sentence
  exact ((actions_satisfaction relabel act' sat x sentence).symm.trans
    (Set.ext_iff.mp same (translateActions relabel sentence))).trans
      (actions_satisfaction relabel act' sat y sentence)

end Actions

/-! ### Control: the base theory alone -/

namespace Base

/-- Two bits; the only update reveals the hidden second bit. -/
def reveal (_ : Unit) (state : Bool × Bool) : Bool × Bool := (state.2, state.2)

/-- The only base sentence reads the first bit. -/
abbrev reads : Bool × Bool → Unit → Prop := fun state _ => state.1 = true

/-- **The base theory map is not compatible with the update**: `(true, true)` and
`(true, false)` have the same base theory and are separated by revealing. -/
theorem not_squareCloses : ¬ SquareCloses (theory reads) (theory reads) (reveal ()) := by
  intro closes
  have same := closes.constant (x := (true, true)) (y := (true, false)) (by ext; simp [theory])
  have member := congrArg (() ∈ ·) same
  simp [theory, reveal, reads] at member

end Base

end Mettapedia.GSLT.Scope.DynamicTheories
