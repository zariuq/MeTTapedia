module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! A prefix grows by one entry when that entry is set at its length. -/

set_option autoImplicit false

namespace List

/-- **Writing after a prefix**: if `values` is a prefix of `cells` and `cells` has room after it, then
`values` with one more entry is a prefix of `cells` with that entry set at the prefix's length. -/
theorem IsPrefix.concat_set {α : Type*} {values cells : List α} (prefixHeld : values <+: cells)
    (room : values.length < cells.length) (value : α) :
    values ++ [value] <+: cells.set values.length value := by
  apply List.prefix_iff_getElem?.mpr
  intro index inside
  by_cases earlier : index < values.length
  · rw [List.getElem?_set_ne (by omega), List.prefix_iff_getElem?.mp prefixHeld index earlier,
      List.getElem_append_left earlier]
  · have equal : index = values.length := by
      simp only [List.length_append, List.length_singleton] at inside; omega
    subst index
    simp [List.getElem?_set_self room]

end List
