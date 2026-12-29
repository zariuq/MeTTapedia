module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SubstitutionHygiene

/-!
# Simultaneously shadowing received variables

Erasing declarations cannot introduce a new image. Shadowing commutes,
even with repeated declarations and shadowed entries in the assignment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

theorem lookup_erase (x y : Nat) (s : Subst) :
    lookup x (eraseVar y s) = if y = x then none else lookup x s := by
  induction s with
  | nil => simp [eraseVar, lookup]
  | cons pair tail ih =>
    obtain ⟨k,d⟩ := pair
    by_cases h : y = k
    · subst k
      simp only [eraseVar, ↓reduceIte, ih, lookup]
      split_ifs <;> first | rfl | omega
    · simp only [eraseVar, ite_eq_right h, lookup, ih]
      split_ifs <;> first | rfl | omega

theorem lookup_support {x : Nat} {s : Subst} {d : Data} (h : lookup x s = some d) :
    (x,d) ∈ s := by
  induction s with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    simp only [lookup] at h
    split at h
    · rename_i eq
      cases h
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih h)

theorem range_erase (s : Subst) (y : Nat) : rangeVars (eraseVar y s) ⊆ rangeVars s := by
  induction s with
  | nil => exact List.Subset.refl _
  | cons pair tail ih =>
    obtain ⟨k,d⟩ := pair
    change rangeVars (eraseVar y ((k,d)::tail)) ⊆ dataVars d ++ rangeVars tail
    by_cases h : y = k
    · rw [eraseVar, ite_eq_left h]
      exact fun _ hx => List.mem_append_right _ (ih hx)
    · rw [eraseVar, ite_eq_right h]
      change dataVars d ++ rangeVars (eraseVar y tail) ⊆ dataVars d ++ rangeVars tail
      intro z hz
      exact List.mem_append.mpr ((List.mem_append.mp hz).imp_right (fun m => ih m))

theorem erase_comm (x y : Nat) (s : Subst) :
    eraseVar x (eraseVar y s) = eraseVar y (eraseVar x s) := by
  induction s with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨k,d⟩ := pair
    by_cases left : x = k <;> by_cases right : y = k <;> simp_all [eraseVar]

theorem erase_later (x : Nat) (xs : List Nat) (s : Subst) :
    eraseVars xs (eraseVar x s) = eraseVar x (eraseVars xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    change eraseVars ys (eraseVar y (eraseVar x s)) = eraseVar x (eraseVars ys (eraseVar y s))
    rw [erase_comm y x,ih]

theorem erase_block (xs ys : List Nat) (s : Subst) :
    eraseVars (xs ++ ys) s = eraseVars ys (eraseVars xs s) := by
  simp only [eraseVars,List.foldl_append]

theorem range_block (xs : List Nat) (s : Subst) : rangeVars (eraseVars xs s) ⊆ rangeVars s := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    change rangeVars (eraseVars xs (eraseVar x s)) ⊆ rangeVars s
    rw [erase_later]
    exact List.Subset.trans (range_erase _ _) ih

def Apart (s : Subst) (xs : List Nat) := ∀ x ∈ xs, x ∉ rangeVars s

variable {s : Subst} {xs ys : List Nat} {x : Nat}

theorem apart_append : Apart s (xs ++ ys) ↔ Apart s xs ∧ Apart s ys := by
  simp [Apart,or_imp,forall_and]

theorem apart_cons : Apart s (x :: xs) ↔ x ∉ rangeVars s ∧ Apart s xs := by
  simp [Apart,or_imp,forall_and]

theorem Apart.shadow (h : Apart s xs) (ys : List Nat) : Apart (eraseVars ys s) xs :=
  fun i hi hu => h i hi (range_block ys s hu)

theorem Apart.shadow_one (h : Apart s xs) (y : Nat) : Apart (eraseVar y s) xs :=
  fun i hi hu => h i hi (range_erase s y hu)

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene
