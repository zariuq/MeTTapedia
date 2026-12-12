module

public import Mathlib.Data.List.Nodup

/-!
# Stable duplicate removal

The result of `List.eraseDups` is a duplicate-free sublist. A list is fixed by
this operation exactly when it already has no duplicates.
-/

@[expose] public section

namespace List

variable {α : Type*} [BEq α] [LawfulBEq α]

private theorem eraseDups_sublist_nodup :
    ∀ values : List α, values.eraseDups <+ values ∧ values.eraseDups.Nodup
  | [] => by simp
  | value :: values => by
      rw [eraseDups_cons]
      obtain ⟨sub, distinct⟩ :=
        eraseDups_sublist_nodup (values.filter fun other => !other == value)
      refine ⟨(sub.trans filter_sublist).cons_cons value, nodup_cons.mpr ⟨?_, distinct⟩⟩
      intro member
      simpa using mem_eraseDups.mp member
termination_by values => values.length
decreasing_by exact Nat.lt_succ_of_le (length_filter_le _ _)

theorem eraseDups_sublist (values : List α) : values.eraseDups <+ values :=
  (eraseDups_sublist_nodup values).1

theorem nodup_eraseDups (values : List α) : values.eraseDups.Nodup :=
  (eraseDups_sublist_nodup values).2

theorem eraseDups_eq_self_of_nodup {values : List α} (distinct : values.Nodup) :
    values.eraseDups = values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      obtain ⟨absent, tailDistinct⟩ := nodup_cons.mp distinct
      have kept : (values.filter fun other => !other == value) = values :=
        filter_eq_self.mpr fun other member => by
          simpa using fun equal : other = value => absent (equal ▸ member)
      rw [eraseDups_cons, kept, ih tailDistinct]

theorem length_eraseDups_eq_iff_nodup (values : List α) :
    values.eraseDups.length = values.length ↔ values.Nodup :=
  ⟨fun lengths => (eraseDups_sublist values).eq_of_length lengths ▸ nodup_eraseDups values,
   fun distinct => congrArg length (eraseDups_eq_self_of_nodup distinct)⟩

end List
