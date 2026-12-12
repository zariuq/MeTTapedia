module

@[expose] public section

/-! Modifying an array entry by the identity leaves the array unchanged. -/

set_option autoImplicit false

namespace Array

universe u

/-- **Modifying by the identity**: the array is unchanged, at every slot, in range or not. -/
theorem modify_id {α : Type u} (values : Array α) (slot : Nat) : values.modify slot id = values := by
  apply Array.ext_getElem?
  intro address
  simp [Array.getElem?_modify]

end Array
