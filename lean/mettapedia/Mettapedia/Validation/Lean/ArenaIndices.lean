module

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-!
# Fresh indices in an export

The export reader stores an initial interval in an array and the
remaining keys in a sparse map. Growing the interval must not hide a
previous sparse binding. A successful insertion has the ordinary
finite partial map semantics irrespective of the two representations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ArenaIndices

open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (IndexTable)

variable {α : Type} {t next : IndexTable α} {i j : Nat} {a : α}

theorem fresh (ok : t.insertFresh i a = .ok next) :
    t.get? i = none ∧ ∀ j, next.get? j = if i = j then some a else t.get? j := by
  obtain ⟨dense,sparse⟩ := t
  simp only [IndexTable.insertFresh] at ok
  split at ok
  · rename_i inside
    split at ok
    · contradiction
    · rename_i old
      cases ok
      refine ⟨by simpa [IndexTable.get?,inside] using old,?_⟩
      intro j
      by_cases same : i = j
      · subst j
        simp [IndexTable.get?,inside]
      · simp [IndexTable.get?,same]
        split
        · exact Array.getElem_set_ne inside _ same
        · rfl
  · rename_i outside
    have old : (sparse.contains i) = false → sparse.get? i = none := by
      intro absent
      exact Std.HashMap.getElem?_eq_none (by simpa using absent)
    split at ok
    · rename_i atEnd
      have eq := beq_iff_eq.mp atEnd
      split at ok
      · contradiction
      · rename_i empty
        cases ok
        refine ⟨by simpa [IndexTable.get?,outside] using old (Bool.eq_false_iff.mpr empty),?_⟩
        intro j
        by_cases same : i = j
        · subst j
          simp [IndexTable.get?,eq]
        · by_cases inside : j < dense.size
          · simp [IndexTable.get?,same,inside,show j < dense.size + 1 by omega,
              Array.getElem_push_lt]
          · simp [IndexTable.get?,same,inside,show ¬ j < dense.size + 1 by omega]
    · split at ok
      · contradiction
      · rename_i empty
        cases ok
        refine ⟨by simpa [IndexTable.get?,outside] using old (Bool.eq_false_iff.mpr empty),?_⟩
        intro j
        by_cases same : i = j
        · subst j
          simp [IndexTable.get?,outside]
        · simp [IndexTable.get?,Std.HashMap.getElem?_insert,same]

theorem present (ok : t.insertFresh i a = .ok next) : next.get? i = some a := by
  rw [(fresh ok).2,ite_eq_left rfl]

theorem retained (ok : t.insertFresh i a = .ok next) (diff : i ≠ j) :
    next.get? j = t.get? j := by rw [(fresh ok).2,ite_eq_right diff]

theorem no_shadow (prior : t.get? i = some a) (b : α) : t.insertFresh i b ≠ .ok next := by
  intro ok
  rw [(fresh ok).1] at prior
  contradiction

theorem empty (j : Nat) : ({} : IndexTable α).get? j = none := by
  simp [IndexTable.get?]

theorem initial (a : α) (j : Nat) :
    (IndexTable.initWithZero a).get? j = if j = 0 then some a else none := by
  cases j <;> simp [IndexTable.initWithZero,IndexTable.get?]

/-- An early out-of-order binding at index 2 survives two subsequent
appends at indices 0 and 1. The next append must reject that same key. -/
theorem sparse_control :
    ∃ t u v : IndexTable Nat, ({} : IndexTable Nat).insertFresh 2 17 = .ok t ∧
      t.insertFresh 0 3 = .ok u ∧ u.insertFresh 1 5 = .ok v ∧
      v.get? 2 = some 17 ∧ ∀ w, v.insertFresh 2 91 ≠ .ok w := by
  let t : IndexTable Nat := { sparse := ({} : Std.HashMap Nat Nat).insert 2 17 }
  let u := { t with dense := #[some 3] }
  let v := { t with dense := #[some 3,some 5] }
  have saved : v.get? 2 = some 17 := by simp [v,t,IndexTable.get?]
  refine ⟨t,u,v,?_,?_,?_,saved,fun _ => no_shadow saved 91⟩
  all_goals simp [v,u,t,IndexTable.insertFresh]

end Mettapedia.Validation.Lean.ArenaIndices

