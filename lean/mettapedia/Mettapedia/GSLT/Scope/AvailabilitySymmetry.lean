module

public import Mettapedia.GSLT.Scope.AvailabilityObservers

/-!
# Which symmetry selects the availability repair, and existence is not monotone

`GSLT.Scope.AvailabilityObservers.Control` exhibits a six-state interface with no greatest safe quotient,
and shows that the memory merging only the twins is the coarsest memory invariant under the side swap,
which fixes each twin.  The interface has two more symmetries: swapping the twins alone, and swapping the
sides and the twins together.

* **Only the side swap fixing the twins does the work** (`no_greatest_diagonal`, `no_greatest_twinSwap`,
  `greatest_full_group`):
  - under the diagonal swap, the two cross pairings, `a` with `b` and `c` with `b'`, or `a` with `b'` and
    `c` with `b`, are both invariant memories, and no invariant memory is coarser than both;
  - under the twin swap, merging the twins with `a` and merging them with `c` are both invariant, and no
    invariant memory is coarser than both;
  - under all the symmetries together, the memory merging only the twins is the coarsest invariant one.
* **Class counts, terminal classes included** (`class_counts`): merging only the twins leaves five classes,
  {a}, {c}, {b, b'}, {a'}, {c'}; each naming repair and each cross pairing leaves four; the coarse marks
  below leave two, {a, b, b', c} and {a', c'}.
* **Existence of a greatest safe quotient is not monotone in the observations** (`existence_not_monotone`):
  on the same interface, marking only whether a state is terminal gives one; distinguishing the two
  terminals destroys it; exposing the availability of the move restores it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.AvailabilitySymmetry

open Mettapedia.GSLT.Scope.DependentInterfaces Mettapedia.GSLT.Scope.CoarsestTypedMemory
open Mettapedia.GSLT.Scope.AvailabilityObservers Mettapedia.GSLT.Scope.AvailabilityObservers.Control

instance : Fintype Spot :=
  ⟨{.a, .b, .b', .c, .a', .c'}, fun spot => by cases spot <;> simp⟩

/-- A relation is invariant under a map of states. -/
def Invariant (symmetry : Spot → Spot) (relation : Spot → Spot → Prop) : Prop :=
  ∀ x y, relation x y → relation (symmetry x) (symmetry y)

/-- The diagonal symmetry: exchange the sides and the twins together. -/
def swapBoth : Spot → Spot
  | .a => .c
  | .c => .a
  | .a' => .c'
  | .c' => .a'
  | .b => .b'
  | .b' => .b

/-- The twin symmetry: exchange the twins only. -/
def swapTwins : Spot → Spot
  | .b => .b'
  | .b' => .b
  | spot => spot

/-- **Both are automorphisms of the interface**: they preserve the offers and the move, the diagonal one
exchanging the marks and the twin one fixing them. -/
theorem automorphisms (spot : Spot) (mark : Mark) :
    ((offers (swapBoth spot) () ↔ offers spot ()) ∧ move () (swapBoth spot) = swapBoth (move () spot) ∧
        (marked (swapBoth spot) (swapMark mark) ↔ marked spot mark)) ∧
      ((offers (swapTwins spot) () ↔ offers spot ()) ∧
        move () (swapTwins spot) = swapTwins (move () spot) ∧
          (marked (swapTwins spot) mark ↔ marked spot mark)) := by
  cases spot <;> cases mark <;> simp [offers, move, marked, swapBoth, swapTwins, swapMark]

/-- Pair `a` with `b` and `c` with `b'`. -/
def crossOne : Spot → Spot
  | .b => .a
  | .b' => .c
  | spot => spot

/-- Pair `a` with `b'` and `c` with `b`. -/
def crossTwo : Spot → Spot
  | .b' => .a
  | .b => .c
  | spot => spot

theorem crossOne_memory : TypedMemory offers move marked (fun x y => crossOne x = crossOne y) := by
  refine TypedMemory.ofView offers move marked ?_ ?_
  · intro x y same φ
    cases x <;> cases y <;> cases φ <;> simp_all [crossOne, marked]
  · intro x y same m offeredX offeredY
    cases x <;> cases y <;> simp_all [crossOne, offers, move]

theorem crossTwo_memory : TypedMemory offers move marked (fun x y => crossTwo x = crossTwo y) := by
  refine TypedMemory.ofView offers move marked ?_ ?_
  · intro x y same φ
    cases x <;> cases y <;> cases φ <;> simp_all [crossTwo, marked]
  · intro x y same m offeredX offeredY
    cases x <;> cases y <;> simp_all [crossTwo, offers, move]

/-- Every typed memory of the original interface separates `a` from `c`. -/
theorem sides_apart {relation : Spot → Spot → Prop} (memory : TypedMemory offers move marked relation) :
    ¬ relation .a .c :=
  apart_move offers move marked memory () (.inl rfl) (.inr rfl)
    (apart_sentence offers move marked memory .left (by simp [marked, move]))

/-- **Under the diagonal swap there is no coarsest invariant memory**: both cross pairings are invariant,
and a memory coarser than both would merge `a` with `c`. -/
theorem no_greatest_diagonal :
    Invariant swapBoth (fun x y => crossOne x = crossOne y) ∧
      Invariant swapBoth (fun x y => crossTwo x = crossTwo y) ∧
      ¬ ∃ greatest : Spot → Spot → Prop, TypedMemory offers move marked greatest ∧
        Invariant swapBoth greatest ∧
        ∀ relation, TypedMemory offers move marked relation → Invariant swapBoth relation →
          ∀ ⦃x y : Spot⦄, relation x y → greatest x y := by
  refine ⟨fun x y same => by cases x <;> cases y <;> simp_all [crossOne, swapBoth],
    fun x y same => by cases x <;> cases y <;> simp_all [crossTwo, swapBoth], ?_⟩
  rintro ⟨greatest, memory, _, contains⟩
  have ab : greatest .a .b := contains _ crossOne_memory
    (fun x y same => by cases x <;> cases y <;> simp_all [crossOne, swapBoth]) rfl
  have cb : greatest .c .b := contains _ crossTwo_memory
    (fun x y same => by cases x <;> cases y <;> simp_all [crossTwo, swapBoth]) rfl
  exact sides_apart memory (memory.equivalence.trans ab (memory.equivalence.symm cb))

/-- **Under the twin swap there is no coarsest invariant memory**: merging the twins with `a` and merging
them with `c` are both invariant. -/
theorem no_greatest_twinSwap :
    ¬ ∃ greatest : Spot → Spot → Prop, TypedMemory offers move marked greatest ∧
        Invariant swapTwins greatest ∧
        ∀ relation, TypedMemory offers move marked relation → Invariant swapTwins relation →
          ∀ ⦃x y : Spot⦄, relation x y → greatest x y := by
  rintro ⟨greatest, memory, _, contains⟩
  have ab : greatest .a .b := contains _ (TypedMemory.ofView offers move marked toA_answers toA_supports)
    (fun x y same => by cases x <;> cases y <;> simp_all [toA, swapTwins]) rfl
  have cb : greatest .c .b := contains _ (TypedMemory.ofView offers move marked toC_answers toC_supports)
    (fun x y same => by cases x <;> cases y <;> simp_all [toC, swapTwins]) rfl
  exact sides_apart memory (memory.equivalence.trans ab (memory.equivalence.symm cb))

/-- **Under all the symmetries together, merging only the twins is the coarsest invariant memory**: an
invariant memory is invariant under the side swap, and so lies inside it. -/
theorem greatest_full_group :
    (TypedMemory offers move marked (fun x y => twin x = twin y) ∧
        Invariant swap (fun x y => twin x = twin y) ∧ Invariant swapTwins (fun x y => twin x = twin y) ∧
          Invariant swapBoth (fun x y => twin x = twin y)) ∧
      ∀ relation, TypedMemory offers move marked relation → Invariant swap relation →
        Invariant swapTwins relation → ∀ ⦃x y : Spot⦄, relation x y → twin x = twin y := by
  refine ⟨⟨TypedMemory.ofView offers move marked twin_answers twin_supports,
    invariant_coarsest.1.2,
    fun x y same => by cases x <;> cases y <;> simp_all [twin, swapTwins],
    fun x y same => by cases x <;> cases y <;> simp_all [twin, swapBoth]⟩, ?_⟩
  intro relation memory sideInvariant _ x y related
  exact invariant_coarsest.2 relation memory sideInvariant related

/-! ## Class counts and the coarse marks -/

/-- Only whether a state is terminal. -/
def terminal (spot : Spot) (_ : Unit) : Prop := spot = .a' ∨ spot = .c'

/-- The terminal mark is determined by the two marks. -/
theorem terminal_of_marked (spot : Spot) :
    terminal spot () ↔ marked spot .left ∨ marked spot .right := by
  cases spot <;> simp [terminal, marked]

/-- Merge the four non-terminal states, and the two terminals. -/
def coarse : Spot → Spot
  | .a' => .a'
  | .c' => .a'
  | _ => .a

/-- **Class counts, terminal classes included.** -/
theorem class_counts :
    (Finset.univ.image twin).card = 5 ∧ (Finset.univ.image toA).card = 4 ∧
      (Finset.univ.image toC).card = 4 ∧ (Finset.univ.image crossOne).card = 4 ∧
      (Finset.univ.image crossTwo).card = 4 ∧ (Finset.univ.image coarse).card = 2 := by
  decide

/-- **With only the terminal mark, a greatest safe quotient exists**: the two classes of `coarse`. -/
theorem coarse_coarsest :
    TypedMemory offers move terminal (fun x y => coarse x = coarse y) ∧
      ∀ relation, TypedMemory offers move terminal relation → ∀ ⦃x y : Spot⦄, relation x y →
        coarse x = coarse y := by
  refine ⟨TypedMemory.ofView offers move terminal ?_ ?_, ?_⟩
  · intro x y same φ
    cases x <;> cases y <;> simp_all [coarse, terminal]
  · intro x y same m offeredX offeredY
    cases x <;> cases y <;> simp_all [coarse, offers, move]
  · intro relation memory x y related
    cases x <;> cases y <;> first
      | rfl
      | (refine absurd related (apart_sentence offers move terminal memory () ?_)
         simp [terminal])

/-- **Existence of a greatest safe quotient is not monotone in the observations**: on the same interface,
the terminal mark gives one, the two marks that refine it give none, and the two marks with the
availability of the move give one again. -/
theorem existence_not_monotone :
    (∃ coarsest : Spot → Spot → Prop, TypedMemory offers move terminal coarsest ∧
        ∀ relation, TypedMemory offers move terminal relation → ∀ ⦃x y : Spot⦄, relation x y →
          coarsest x y) ∧
      (¬ ∃ coarsest : Spot → Spot → Prop, TypedMemory offers move marked coarsest ∧
        ∀ relation, TypedMemory offers move marked relation → ∀ ⦃x y : Spot⦄, relation x y →
          coarsest x y) ∧
      (∃ coarsest : Spot → Spot → Prop, TypedMemory offers move (exposed offers marked) coarsest ∧
        ∀ relation, TypedMemory offers move (exposed offers marked) relation →
          ∀ ⦃x y : Spot⦄, relation x y → coarsest x y) :=
  ⟨⟨_, coarse_coarsest⟩, original_no_coarsest.2.2.2, ⟨_, exposed_coarsest_twin⟩⟩

end Mettapedia.GSLT.Scope.AvailabilitySymmetry
