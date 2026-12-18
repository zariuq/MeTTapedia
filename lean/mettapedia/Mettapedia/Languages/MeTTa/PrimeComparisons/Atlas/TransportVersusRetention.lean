module

public import Mettapedia.GSLT.Scope.ConsumerDescent
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-!
# Comparison: coherent transport is not literal retention

Three promises about witnesses are kept apart.

* **Selection**: a finite client selects a valid witness.  It can fail although
  every state has a witness (`ObserverRealizability.inhabited_not_selectable`).
* **Literal retention**: every admitted witness is admitted, under the same
  name, at every state the abstraction identifies
  (`ObserverRealizability.retains_iff`).  A selectable family need not retain
  (`ObserverRealizability.selectable_not_retained`).
* **Coherent transport**: witnesses move along identified states, possibly
  renamed, with transport trivial on reflexivity and satisfying the cocycle
  condition, i.e. descent data (`GSLT.Scope.DescentDatum`).  A dependent family
  descends exactly when it carries such data
  (`GSLT.Scope.nonempty_factorization_iff_descentDatum`).

This module separates the last two: two states the abstraction identifies,
each with exactly one witness, named `0` at one and `1` at the other.  The
witness family carries descent data (`renaming_descends`), and literal
retention fails (`not_retained`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TransportVersusRetention

open Mettapedia.GSLT.Scope
open Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-- The abstraction function that identifies the two states. -/
def blind : Bool → ObserverRealizability.Stream := fun _ _ => false

/-- The only valid witness at a state is its own number. -/
abbrev admits (x : Bool) (a : ℕ) : Prop := a = x.toNat

/-- The witnesses admitted at a state. -/
abbrev Witness (x : Bool) : Type := {a : ℕ // admits x a}

instance (x : Bool) : Subsingleton (Witness x) :=
  ⟨fun first second => Subtype.ext (first.2.trans second.2.symm)⟩

/-- **Coherent transport**: move to the unique witness of the target state. -/
def renameWitness : DescentDatum (Setoid.ker blind) Witness where
  transport := fun {_ y} _ _ => ⟨y.toNat, rfl⟩
  transport_refl := fun _ _ => Subsingleton.elim _ _
  transport_trans := fun _ _ _ => rfl

/-- **The witness family descends along the abstraction.** -/
theorem renaming_descends : Nonempty (DescentDatum (Setoid.ker blind) Witness) :=
  ⟨renameWitness⟩

/-- **Literal retention fails**: the witness `0` is admitted at `false` and not
at `true`, although the abstraction identifies the two states. -/
theorem not_retained : ¬ Retains blind admits := fun retained =>
  absurd (((retains_iff blind admits).mp retained false true rfl 0).mp rfl) (by decide)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TransportVersusRetention
