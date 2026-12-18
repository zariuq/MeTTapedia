module

public import Mettapedia.GSLT.Scope.UpdateSquares
public import Mettapedia.GSLT.Scope.ConsumerDescent

/-!
# Example: which updates descend along a masking abstraction?

A small example for comparing abstraction functions under update; it is not a
candidate language.

States are two bits `(x, y)`.  The masking abstraction reports `(x, x && y)`,
so it hides `y` when `x` is false.  An update descends from one abstraction to
another when the second abstraction of the updated state is a function of the
first abstraction of the original state, on its image (`SquareCloses`: the
square commutes, with the masking abstraction corestricted to its image,
`seeOnto`).  Descent asserts that the abstract update exists, not that it is
computed.

* **The update counts** (`count_full_masked`, `count_masked_masked`,
  `count_masked_full`): of the 256 updates, all descend from the identity
  abstraction to the masking one, 96 from the masking abstraction to itself,
  and 64 from the masking abstraction to the identity.  An update is given by
  its table, as in the tMeTTa experiment (`edit`, `tableOf`).
* **An update that descends and one that does not.**  Flipping `y` descends
  along the mask (`flipY_squareCloses`); setting `x` while keeping `y` does
  not, and the states `(false, false)` and `(false, true)` witness the failure
  (`setX_not_squareCloses`).
* **Dependent families.**  A family whose fibres over the two hidden states
  differ in size admits no descent data along the mask (`no_descent_on_mask`),
  an instance of `ConsumerDescent.Sizes.no_descent`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.MaskedObserverChange

open Mettapedia.GSLT.Scope

/-- Two bits. -/
abbrev State := Bool × Bool

/-- **The masking abstraction**: `y` is visible only when `x` is true. -/
def see (s : State) : State := (s.1, s.1 && s.2)

/-- The attainable reports of the mask. -/
abbrev Report := {r : State // ∃ s, see s = r}

/-- The mask corestricted to its attainable reports. -/
def seeOnto (s : State) : Report := ⟨see s, s, rfl⟩

theorem seeOnto_surjective : Function.Surjective seeOnto := fun ⟨_, s, rfl⟩ => ⟨s, rfl⟩

theorem seeOnto_eq_iff {s t : State} : seeOnto s = seeOnto t ↔ see s = see t :=
  Subtype.ext_iff

/-- Constancy of the new abstraction on the fibres of the old one, as a decidable
test. -/
def Respects (m n : State → State) (f : State → State) : Prop :=
  ∀ s t, m s = m t → n (f s) = n (f t)

instance (m n f : State → State) : Decidable (Respects m n f) := by
  unfold Respects
  infer_instance

/-- **An update descends along the mask exactly when it respects the mask.** -/
theorem squareCloses_iff_respects (n f : State → State) :
    SquareCloses seeOnto n f ↔ Respects see n f := by
  rw [squareCloses_iff_constant seeOnto_surjective n f]
  exact forall_congr' fun s => forall_congr' fun t => imp_congr_left seeOnto_eq_iff

/-- An update given by its table on the four states. -/
def edit (table : State × State × State × State) : State → State
  | (false, false) => table.1
  | (false, true) => table.2.1
  | (true, false) => table.2.2.1
  | (true, true) => table.2.2.2

/-- The table of an update. -/
def tableOf (f : State → State) : State × State × State × State :=
  (f (false, false), f (false, true), f (true, false), f (true, true))

theorem edit_tableOf (f : State → State) : edit (tableOf f) = f := by
  funext s
  rcases s with ⟨_ | _, _ | _⟩ <;> rfl

theorem tableOf_edit (table : State × State × State × State) : tableOf (edit table) = table :=
  rfl

/-- **Every update descends from the identity abstraction to the mask.** -/
theorem count_full_masked :
    (Finset.univ.filter fun table => Respects id see (edit table)).card = 256 := by
  decide +kernel

/-- **96 updates descend from the mask to the mask.** -/
theorem count_masked_masked :
    (Finset.univ.filter fun table => Respects see see (edit table)).card = 96 := by
  decide +kernel

/-- **64 updates descend from the mask to the identity abstraction.** -/
theorem count_masked_full :
    (Finset.univ.filter fun table => Respects see id (edit table)).card = 64 := by
  decide +kernel

/-- Flip the hidden bit. -/
def flipY (s : State) : State := (s.1, !s.2)

/-- Reveal the hidden bit by setting `x`. -/
def setX (s : State) : State := (true, s.2)

/-- **Flipping `y` factors on the mask.** -/
theorem flipY_squareCloses : SquareCloses seeOnto see flipY :=
  (squareCloses_iff_respects see flipY).mpr (by decide)

/-- **Setting `x` does not**: `(false, false)` and `(false, true)` share a
report now and are separated after the edit. -/
theorem setX_not_squareCloses : ¬ SquareCloses seeOnto see setX := fun closes =>
  absurd (closes.constant (x := (false, false)) (y := (false, true)) rfl) (by decide)

/-- A family with a one-point fibre over `(false, false)` and a two-point fibre
over `(false, true)`, two states the mask identifies. -/
def fibre : State → Type
  | (false, true) => Bool
  | _ => Unit

/-- **No descent along the mask**: the family cannot be pulled back from the
reports, because the mask identifies a one-point and a two-point fibre. -/
theorem no_descent_on_mask : ¬ Nonempty (DescentDatum (Setoid.ker see) fibre) := by
  rintro ⟨datum⟩
  have back : ∀ value : fibre (false, true),
      datum.transport (x := (false, false)) (y := (false, true)) rfl
        (datum.transport (x := (false, true)) (y := (false, false)) rfl value) = value :=
    fun value => (datum.transport_trans (x := (false, true)) (y := (false, false))
        (z := (false, true)) rfl rfl value).trans (datum.transport_refl rfl value)
  have middle : datum.transport (x := (false, true)) (y := (false, false)) rfl
      (true : fibre (false, true)) =
      datum.transport (x := (false, true)) (y := (false, false)) rfl
        (false : fibre (false, true)) :=
    Subsingleton.elim (α := Unit) _ _
  exact Bool.noConfusion ((back true).symm.trans ((congrArg _ middle).trans (back false)))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.MaskedObserverChange
