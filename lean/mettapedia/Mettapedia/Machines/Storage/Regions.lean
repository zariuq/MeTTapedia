module

public import Mathlib.Data.Set.Function

/-!
# Read preservation under store extension

Extension preserves the contents of every live handle. Framing can also
preserve a designated footprint when a private region is released.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Storage.Regions

variable {Handle Value : Type*}

def Extends (before after : Handle → Option Value) : Prop :=
  ∀ ⦃handle value⦄, before handle = some value → after handle = some value

@[refl] theorem Extends.refl (read : Handle → Option Value) : Extends read read := by
  intro _ _ found
  exact found

@[trans] theorem Extends.trans {before middle after : Handle → Option Value}
    (first : Extends before middle) (second : Extends middle after) : Extends before after := by
  intro _ _ found
  exact second (first found)

theorem Extends.lookup {before after : Handle → Option Value} (extension : Extends before after)
    {handle : Handle} {value : Value} (found : before handle = some value) :
    after handle = some value :=
  extension found

theorem Extends.agreesOn {before after : Handle → Option Value} {footprint : Set Handle}
    (extension : Extends before after) (live : ∀ h ∈ footprint, ∃ v, before h = some v) :
    Set.EqOn after before footprint := by
  intro handle member
  obtain ⟨value, stored⟩ := live handle member
  exact (extension stored).trans stored.symm

end Mettapedia.Machines.Storage.Regions
