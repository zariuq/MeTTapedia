module

public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Structure

/-!
# The graph of a model of Law 1486

For `x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ z))` write `u → v` when `v = u ⋆ s` for a square `s`. On the elements that
have a predecessor this graph has the five properties of `Net`: there is exactly one path of length two
from any element to any square, at most one to any other element and none from a nonsquare back to
itself, every nonsquare has a square predecessor, and every element has a square successor.

An element without a predecessor (a *source*) gives a *cover*: its successors are nonsquares, each square
has exactly one of them as predecessor, and they have no common successors. An equation of the form
`x ⋆ z = (y ⋆ (x ⋆ z)) ⋆ z` can fail only at a source `z` (`source_of_failure`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-! ## Nets -/

/-- What the graph of a model satisfies; `S` holds for the squares. -/
structure Net {V : Type*} (E : V → V → Prop) (S : V → Prop) : Prop where
  reach : ∀ u s, S s → ∃ x, E u x ∧ E x s
  unique : ∀ u v x y, E u x → E x v → E u y → E y v → x = y
  open_ : ∀ v x, ¬ S v → E v x → ¬ E x v
  entry : ∀ v, ¬ S v → ∃ s, S s ∧ E s v
  exit : ∀ v, ∃ s, S s ∧ E v s

/-- Vertices whose square successors partition the squares and that share no successor. -/
structure Cover {V : Type*} (E : V → V → Prop) (S : V → Prop) {r : ℕ} (X : Fin r → V) : Prop where
  covers : ∀ s, S s → ∃ i, E (X i) s
  apart : ∀ i j v, E (X i) v → E (X j) v → i = j

namespace Net

variable {V : Type*} {E : V → V → Prop} {S : V → Prop}

theorem Cover.injective (N : Net E S) {r : ℕ} {X : Fin r → V} (hX : Cover E S X) :
    Function.Injective X := by
  intro i j h
  obtain ⟨s, _, hs⟩ := N.exit (X i)
  exact hX.apart i j s hs (h ▸ hs)

/-- Permuting a cover. -/
theorem Cover.comp {r : ℕ} {X : Fin r → V} (hX : Cover E S X) (π : Equiv.Perm (Fin r)) :
    Cover E S (X ∘ π) where
  covers s hs := by
    obtain ⟨i, hi⟩ := hX.covers s hs
    exact ⟨π.symm i, by simpa using hi⟩
  apart i j v hi hj := π.injective (hX.apart _ _ v hi hj)

end Net

/-! ## The net of a model -/

variable {M : Type*} {m : M → M → M}

/-- `v = u ⋆ s` for a square `s`. -/
def Arrow (m : M → M → M) (u v : M) : Prop := ∃ z, m u (m z z) = v

/-- The elements with a predecessor. -/
def Entered (m : M → M → M) (v : M) : Prop := ∃ u, Arrow m u v

/-- The middle of a path of length two is the product of its ends. -/
theorem mul_of_path (hm : SatisfiesLaw1486 m) {u x v : M} (h1 : Arrow m u x) (h2 : Arrow m x v) :
    m u v = x := rect_law_1486 hm (P_subset_C hm h1) h2

theorem arrow_mul_sq (hm : SatisfiesLaw1486 m) (u z : M) : Arrow m (m u (m z z)) (m z z) :=
  ⟨m z z, sq_left_absorb hm ⟨z, rfl⟩ u⟩

theorem entered_of_square (hm : SatisfiesLaw1486 m) {s : M} (hs : s ∈ Squares m) : Entered m s := by
  obtain ⟨z, rfl⟩ := hs
  exact ⟨_, arrow_mul_sq hm z z⟩

/-- If an element has a predecessor, it is a successor of each product `y ⋆ x`. So `C_x = P(x)` fails
only at sources. -/
theorem arrow_mul_of_entered (hm : SatisfiesLaw1486 m) {x : M} (hx : Entered m x) (y : M) :
    Arrow m (m y x) x := by
  obtain ⟨u, z, rfl⟩ := hx
  obtain ⟨w, hw⟩ := arrow_mul_sq hm u z
  exact ⟨z, by
    have := hm (m u (m z z)) y w
    rw [hw] at this
    exact this.symm⟩

/-- **The graph of a model is a net** on the elements with a predecessor. -/
theorem net_of_law (hm : SatisfiesLaw1486 m) :
    Net (fun u v : {v // Entered m v} => Arrow m u.1 v.1) (fun v => v.1 ∈ Squares m) where
  reach := by
    rintro ⟨u, hu⟩ ⟨s, hs⟩ ⟨z, rfl⟩
    exact ⟨⟨m u (m z z), u, z, rfl⟩, ⟨z, rfl⟩, arrow_mul_sq hm u z⟩
  unique u v x y h1 h2 h3 h4 :=
    Subtype.ext ((mul_of_path hm h1 h2).symm.trans (mul_of_path hm h3 h4))
  open_ v x hv h1 h2 := hv ⟨x.1, mul_of_path hm h2 h1⟩
  entry v _ := ⟨⟨m v.1 v.1, entered_of_square hm ⟨_, rfl⟩⟩, ⟨_, rfl⟩, arrow_mul_of_entered hm v.2 v.1⟩
  exit := by
    rintro ⟨v, u, z, rfl⟩
    exact ⟨⟨m z z, entered_of_square hm ⟨z, rfl⟩⟩, ⟨z, rfl⟩, arrow_mul_sq hm u z⟩

/-- The successors of a source are not squares. -/
theorem source_succ_not_square (hm : SatisfiesLaw1486 m) {a : M} (ha : ¬ Entered m a) {t : M}
    (h : Arrow m a t) : t ∉ Squares m := by
  rintro ⟨w, rfl⟩
  obtain ⟨z, hz⟩ := h
  exact ha ⟨m a a, w, by rw [← hz]; exact (hm a a z).symm⟩

/-- **The hard equations fail only at sources.** -/
theorem source_of_failure (hm : SatisfiesLaw1486 m) {x y z : M} (h : m x z ≠ m (m y (m x z)) z) :
    ¬ Entered m z := fun hz => h (by
  obtain ⟨w, hw⟩ := arrow_mul_of_entered hm hz x
  exact (rect_law_1486 hm ⟨y, rfl⟩ ⟨w, hw⟩).symm)

#print axioms net_of_law
#print axioms source_of_failure

end Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486
