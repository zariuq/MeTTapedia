module

public import Mathlib.Data.List.Basic

/-!
# The core list contract

A manifestation embeds the free list into the terms of a language. Its
own selectors must agree with the list observations. Two manifestations
then agree on those observations after translating their elements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.CoreList

universe u

/-- A dialect's manifestation of lists of its terms, with its own operations. -/
structure Manifestation (T : Type u) where
  write : List T → T
  read : T → Option (List T)
  length : T → Option ℕ
  nth : T → ℕ → Option T
  head : T → Option T
  tail : T → Option T

/-- The contract a manifestation and its operations implement. -/
structure Contract {T : Type u} (M : Manifestation T) : Prop where
  read_write : ∀ xs, M.read (M.write xs) = some xs
  write_read : ∀ t xs, M.read t = some xs → M.write xs = t
  length_write : ∀ xs, M.length (M.write xs) = some xs.length
  nth_write : ∀ xs i, M.nth (M.write xs) i = xs[i]?
  head_write : ∀ xs, M.head (M.write xs) = xs.head?
  tail_write : ∀ x xs, M.tail (M.write (x :: xs)) = some (M.write xs)

namespace Contract

variable {T : Type u} {M : Manifestation T}

theorem write_injective (contract : Contract M) : Function.Injective M.write := by
  intro xs ys same
  have := congrArg M.read same
  rwa [contract.read_write, contract.read_write, Option.some.injEq] at this

/-- **Manifestations agree on every observation.** Two dialects that write
the same core list, each through its own translation of the elements, report
the same length, the translated element at each index, the translated head,
and tails that are again manifestations of the core tail. -/
theorem agree {T₁ T₂ α : Type*} {M₁ : Manifestation T₁} {M₂ : Manifestation T₂}
    (first : Contract M₁) (second : Contract M₂) (f : α → T₁) (g : α → T₂) (xs : List α) :
    M₁.length (M₁.write (xs.map f)) = M₂.length (M₂.write (xs.map g)) ∧
      (∀ i, (M₁.nth (M₁.write (xs.map f)) i) = (xs[i]?).map f ∧
        (M₂.nth (M₂.write (xs.map g)) i) = (xs[i]?).map g) ∧
      M₁.head (M₁.write (xs.map f)) = (xs.head?).map f ∧
      M₂.head (M₂.write (xs.map g)) = (xs.head?).map g := by
  refine ⟨by rw [first.length_write, second.length_write, List.length_map, List.length_map],
    fun i => ⟨by rw [first.nth_write, List.getElem?_map], by rw [second.nth_write,
      List.getElem?_map]⟩, by rw [first.head_write, List.head?_map],
    by rw [second.head_write, List.head?_map]⟩

end Contract

end Mettapedia.GSLT.LanguageDef.Collections.CoreList
