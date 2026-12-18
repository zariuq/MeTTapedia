module

public import Mathlib.Data.List.ProdSigma

/-!
# Sharing a choice between two computations

Selecting one occurrence and using it twice retains only the diagonal
blocks of the product obtained by selecting afresh for each use.
The blocks are ordered, and two occurrences of the same value still
have different positions. This gives an exact criterion for moving
a finite choice into two independent uses.
-/

@[expose] public section

set_option autoImplicit false

namespace List.SharedChoice

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

def diagonal (xs : List A) (f : A → List B) (g : A → List C) : List (B × C) :=
  xs.flatMap fun x => f x ×ˢ g x

def independent (xs : List A) (f : A → List B) (g : A → List C) : List (B × C) :=
  xs.flatMap f ×ˢ xs.flatMap g

private theorem prod_mono (as : List B) {bs cs : List C} (h : bs.Sublist cs) :
    (as ×ˢ bs).Sublist (as ×ˢ cs) := by
  induction as with
  | nil => exact .slnil
  | cons a xs ih =>
    rw [List.product_cons,List.product_cons]
    exact (h.map _).append ih

theorem sublist (xs : List A) (f : A → List B) (g : A → List C) :
    (diagonal xs f g).Sublist (independent xs f g) := by
  unfold diagonal independent
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    rw [show (f a ++ xs.flatMap f) ×ˢ (g a ++ xs.flatMap g) =
      (f a ×ˢ (g a ++ xs.flatMap g)) ++
      (xs.flatMap f ×ˢ (g a ++ xs.flatMap g)) from List.flatMap_append]
    exact (prod_mono _ (List.sublist_append_left _ _)).append
      (ih.trans (prod_mono _ (List.sublist_append_right _ _)))

private theorem cross_empty (xs : List A) (f : A → List B) (g : A → List C) (a : A) :
    (f a).length * (xs.flatMap g).length = 0 ∧
      (xs.flatMap f).length * (g a).length = 0 ↔
    ∀ x ∈ xs, (f a = [] ∨ g x = []) ∧ (f x = [] ∨ g a = []) := by
  simp only [Nat.mul_eq_zero,List.length_eq_zero_iff,List.flatMap_eq_nil_iff]
  constructor
  · rintro ⟨l,r⟩ x mem
    exact ⟨l.imp_right (fun h => h x mem),r.imp_left (fun h => h x mem)⟩
  · intro step
    constructor
    · by_cases h : f a = []
      · exact .inl h
      · exact .inr fun x hx => (step x hx).1.resolve_left h
    · by_cases h : g a = []
      · exact .inr h
      · exact .inl fun x hx => (step x hx).2.resolve_right h

/-- Distinct occurrences may not supply opposite sides of a successful
pair. This criterion also covers partial computations. -/
theorem eq_iff (xs : List A) (f : A → List B) (g : A → List C) :
    diagonal xs f g = independent xs f g ↔
      xs.Pairwise (fun i j => (f i = [] ∨ g j = []) ∧ (f j = [] ∨ g i = [])) := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.pairwise_cons,← ih,← cross_empty]
    have lengths : (diagonal (a :: xs) f g).length =
        (f a).length * (g a).length + (diagonal xs f g).length := by
      simp only [diagonal,List.flatMap_cons,List.length_append,List.length_product]
    have all : (independent (a :: xs) f g).length =
        (f a).length * (g a).length + (independent xs f g).length +
        (f a).length * (xs.flatMap g).length + (xs.flatMap f).length * (g a).length := by
      simp only [independent,List.flatMap_cons,List.length_append,List.length_product,
        Nat.add_mul,Nat.mul_add]
      omega
    constructor
    · intro same
      have lower := (sublist xs f g).length_le
      rw [same] at lengths
      refine ⟨⟨by omega, by omega⟩,(sublist xs f g).eq_of_length (by omega)⟩
    · rintro ⟨⟨l,r⟩,same⟩
      apply (sublist _ _ _).eq_of_length
      simp only [lengths,all,l,r,same,Nat.add_zero]

/-- For total alternatives the choice may be duplicated exactly when
there is at most one occurrence, even if several values would be equal. -/
theorem eq_iff_length_le_one (xs : List A) (f : A → List B) (g : A → List C)
    (total : ∀ a ∈ xs, f a ≠ [] ∧ g a ≠ []) :
    diagonal xs f g = independent xs f g ↔ xs.length ≤ 1 := by
  rw [eq_iff]
  match xs with
  | [] | [_] => simp
  | a :: b :: xs =>
    have left := (total a (by simp)).1
    have right := (total b (by simp)).2
    simp [List.pairwise_cons,left,right]

/-- Comparing numbers of occurrences suffices here because shared
answers always form a sublist of the independent enumeration. -/
theorem perm_iff (xs : List A) (f : A → List B) (g : A → List C) :
    (diagonal xs f g).Perm (independent xs f g) ↔
      diagonal xs f g = independent xs f g :=
  ⟨fun h => (sublist xs f g).eq_of_length h.length_eq, fun h => h ▸ .refl _⟩

end List.SharedChoice
