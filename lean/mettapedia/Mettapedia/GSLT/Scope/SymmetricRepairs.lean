module

public import Mettapedia.GSLT.Scope.AvailabilitySymmetry

/-!
# Repairing a missing greatest safe quotient, and the price of symmetry

Under typed availability a greatest safe quotient exists exactly when mergeability is transitive
(`GSLT.Scope.CoarsestTypedMemory.coarsest_exists_iff`).  A repair adds observations.

* **Adding observations shrinks mergeability** (`mergeable_of_more`), so **a repair must break every
  conflict of the original interface** (`repair_breaks_conflict`): if `x` is not mergeable with `z`, then
  after the repair `x` is not mergeable with `y`, or `y` not with `z`.  The condition is necessary and
  not sufficient: adding observations can also create conflicts
  (`AvailabilitySymmetry.existence_not_monotone`).
* **A greatest safe quotient is invariant under every involutive automorphism of the interface**
  (`coarsest_invariant`), with no invariance assumed: so repairing by observations invariant under a
  symmetry yields an invariant greatest quotient whenever it yields one.
* **The price of symmetry depends on the symmetry** (`Control`).  On the six-state interface every
  greatest quotient of every repair has at least four classes (`Control.four_apart`), and naming one side
  attains four:
  - under the side swap fixing the twins, every repair by invariant observations that yields a greatest
    quotient yields one inside the memory merging only the twins, five classes
    (`Control.side_symmetric_repair_refines_twin`); exposing availability attains five;
  - under the diagonal swap, an invariant observation, separating `{a, b, a'}` from `{c, b', c'}`, yields
    the cross pairing, four classes (`Control.diagonal_symmetric_repair`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.SymmetricRepairs

open Mettapedia.GSLT.Scope.DependentInterfaces Mettapedia.GSLT.Scope.CoarsestTypedMemory
open Mettapedia.GSLT.Scope.AvailabilityObservers Mettapedia.GSLT.Scope.AvailabilityObservers.Control
open Mettapedia.GSLT.Scope.AvailabilitySymmetry

universe uX uM uSen uSen'

section General

variable {X : Type uX} {M : Type uM} {Sen : Type uSen} {Sen' : Type uSen'}
  (avail : X → M → Prop) (step : M → X → X) (sat : X → Sen → Prop) (sat' : X → Sen' → Prop)

/-- **Adding observations shrinks mergeability**: when the new sentences determine the old ones, states
mergeable for the new are mergeable for the old. -/
theorem mergeable_of_more
    (determines : ∀ x y, (∀ ψ, sat' x ψ ↔ sat' y ψ) → ∀ φ, sat x φ ↔ sat y φ) {x y : X}
    (mergeable : Mergeable avail step sat' x y) : Mergeable avail step sat x y :=
  fun u v generatedUV φ => determines u v (mergeable generatedUV) φ

/-- **A repair must break every conflict of the original interface**: if the interface with more
sentences has a greatest safe quotient and `x` is not mergeable with `z`, then after the repair `x` is
not mergeable with `y`, or `y` is not mergeable with `z`. -/
theorem repair_breaks_conflict
    (determines : ∀ x y, (∀ ψ, sat' x ψ ↔ sat' y ψ) → ∀ φ, sat x φ ↔ sat y φ)
    (repaired : ∃ coarsest : X → X → Prop, TypedMemory avail step sat' coarsest ∧
      ∀ relation, TypedMemory avail step sat' relation → ∀ ⦃x y : X⦄, relation x y → coarsest x y)
    {x y z : X} (apart : ¬ Mergeable avail step sat x z) :
    ¬ Mergeable avail step sat' x y ∨ ¬ Mergeable avail step sat' y z := by
  by_contra both
  have first : Mergeable avail step sat' x y := by
    by_contra not_first
    exact both (.inl not_first)
  have second : Mergeable avail step sat' y z := by
    by_contra not_second
    exact both (.inr not_second)
  exact apart (mergeable_of_more avail step sat sat' determines
    ((coarsest_exists_iff avail step sat').mp repaired first second))

/-- **A greatest safe quotient is invariant under every involutive automorphism of the interface**:
an involution of the states that carries offered moves to offered moves, commutes with the moves and
carries sentences to sentences. -/
theorem coarsest_invariant {g : X → X} (involutive : ∀ x, g (g x) = x) {moveMap : M → M}
    {sentenceMap : Sen → Sen} (offered : ∀ x move, avail x move → avail (g x) (moveMap move))
    (steps : ∀ x move, step (moveMap move) (g x) = g (step move x))
    (sentences : ∀ x φ, sat (g x) (sentenceMap φ) ↔ sat x φ)
    {coarsest : X → X → Prop} (memory : TypedMemory avail step sat coarsest)
    (greatest : ∀ relation, TypedMemory avail step sat relation →
      ∀ ⦃x y : X⦄, relation x y → coarsest x y) :
    ∀ x y, coarsest x y → coarsest (g x) (g y) := by
  have pulled : TypedMemory avail step sat (fun x y => coarsest (g x) (g y)) :=
    ⟨⟨fun x => memory.equivalence.refl (g x), fun related => memory.equivalence.symm related,
        fun first second => memory.equivalence.trans first second⟩,
      fun x y related φ =>
        (sentences x φ).symm.trans ((memory.answers related (sentenceMap φ)).trans (sentences y φ)),
      fun x y related move availableX availableY => by
        have moved := memory.closed related (moveMap move) (offered x move availableX)
          (offered y move availableY)
        rwa [steps, steps] at moved⟩
  intro x y related
  have back := greatest _ pulled (x := g x) (y := g y)
  simp only [involutive] at back
  exact back related

end General

/-! ## The price of symmetry on the six-state interface -/

namespace Control

/-- The marks, together with a family of extra observations. -/
def withExtra {E : Type} (extra : Spot → E → Prop) : Spot → Mark ⊕ E → Prop
  | x, .inl mark => marked x mark
  | x, .inr e => extra x e

theorem swap_involutive (spot : Spot) : swap (swap spot) = spot := by
  cases spot <;> rfl

theorem swapBoth_involutive (spot : Spot) : swapBoth (swapBoth spot) = spot := by
  cases spot <;> rfl

/-- **Every greatest safe quotient of every repair has at least four classes**: any typed memory of the
interface keeps `a`, `c`, `a'` and `c'` pairwise apart. -/
theorem four_apart {relation : Spot → Spot → Prop}
    (memory : TypedMemory offers move marked relation) :
    ¬ relation .a .c ∧ ¬ relation .a .a' ∧ ¬ relation .a .c' ∧ ¬ relation .c .a' ∧
      ¬ relation .c .c' ∧ ¬ relation .a' .c' :=
  ⟨sides_apart memory,
    apart_sentence offers move marked memory .left (by simp [marked]),
    apart_sentence offers move marked memory .right (by simp [marked]),
    apart_sentence offers move marked memory .left (by simp [marked]),
    apart_sentence offers move marked memory .right (by simp [marked]),
    apart_sentence offers move marked memory .left (by simp [marked])⟩

/-- A typed memory of a repaired interface is a typed memory of the original one. -/
theorem original_of_repaired {E : Type} {extra : Spot → E → Prop} {relation : Spot → Spot → Prop}
    (memory : TypedMemory offers move (withExtra extra) relation) :
    TypedMemory offers move marked relation :=
  ⟨memory.equivalence, fun _ _ related mark => memory.answers related (.inl mark), memory.closed⟩

/-- **Under the side swap, symmetry costs a class**: if extra observations invariant under the side swap
yield a greatest safe quotient, it lies inside the memory merging only the twins, which has five classes;
naming one side reaches four. -/
theorem side_symmetric_repair_refines_twin {E : Type} (extra : Spot → E → Prop) (extraMap : E → E)
    (symmetric : ∀ x e, extra (swap x) (extraMap e) ↔ extra x e)
    {coarsest : Spot → Spot → Prop} (memory : TypedMemory offers move (withExtra extra) coarsest)
    (greatest : ∀ relation, TypedMemory offers move (withExtra extra) relation →
      ∀ ⦃x y : Spot⦄, relation x y → coarsest x y) :
    ∀ ⦃x y : Spot⦄, coarsest x y → twin x = twin y := by
  have invariant := coarsest_invariant offers move (withExtra extra) swap_involutive
    (moveMap := id) (sentenceMap := Sum.map swapMark extraMap)
    (fun x _ offeredX => by cases x <;> simp_all [offers, swap])
    (fun x _ => by cases x <;> rfl)
    (fun x φ => by
      rcases φ with mark | e
      · exact (swap_automorphism x mark).2.2
      · exact symmetric x e)
    memory greatest
  exact fun x y related =>
    invariant_coarsest.2 coarsest (original_of_repaired memory) invariant related

/-- An observation separating `{a, b, a'}` from `{c, b', c'}`, read positively or negatively. -/
def crossExtra (spot : Spot) : Bool → Prop
  | true => spot = .a ∨ spot = .b ∨ spot = .a'
  | false => ¬ (spot = .a ∨ spot = .b ∨ spot = .a')

/-- **The diagonal swap negates it**, so it is invariant with the reading exchanged. -/
theorem crossExtra_symmetric (x : Spot) (e : Bool) : crossExtra (swapBoth x) (!e) ↔ crossExtra x e := by
  cases x <;> cases e <;> simp [crossExtra, swapBoth]

/-- **Under the diagonal swap, symmetry costs nothing**: the invariant observation yields the cross
pairing as the greatest safe quotient, which has four classes and is invariant. -/
theorem diagonal_symmetric_repair :
    TypedMemory offers move (withExtra crossExtra) (fun x y => crossOne x = crossOne y) ∧
      (∀ relation, TypedMemory offers move (withExtra crossExtra) relation →
        ∀ ⦃x y : Spot⦄, relation x y → crossOne x = crossOne y) ∧
      Invariant swapBoth (fun x y => crossOne x = crossOne y) ∧
      (Finset.univ.image crossOne).card = 4 := by
  refine ⟨TypedMemory.ofView offers move (withExtra crossExtra) ?_ ?_, ?_,
    fun x y same => by cases x <;> cases y <;> simp_all [crossOne, swapBoth], by decide⟩
  · intro x y same φ
    rcases φ with mark | e
    · cases x <;> cases y <;> cases mark <;> simp_all [crossOne, withExtra, marked]
    · cases x <;> cases y <;> cases e <;> simp_all [crossOne, withExtra, crossExtra]
  · intro x y same m offeredX offeredY
    cases x <;> cases y <;> simp_all [crossOne, offers, move]
  · intro relation memory x y related
    cases x <;> cases y <;> first
      | rfl
      | (refine absurd related (apart_sentence offers move (withExtra crossExtra) memory (.inr true) ?_)
         simp [withExtra, crossExtra]; done)
      | (refine absurd related (apart_sentence offers move (withExtra crossExtra) memory (.inl .left) ?_)
         simp [withExtra, marked]; done)
      | (refine absurd related
          (apart_sentence offers move (withExtra crossExtra) memory (.inl .right) ?_)
         simp [withExtra, marked])

end Control

end Mettapedia.GSLT.Scope.SymmetricRepairs
