module

public import Mettapedia.GSLT.Scope.CoarsestTypedMemory

/-!
# Exposing availability restores a greatest safe quotient

Under typed availability a coarsest memory exists exactly when mergeability is transitive
(`GSLT.Scope.CoarsestTypedMemory.coarsest_exists_iff`), and it can fail to exist.  An interface designer
can add observations.  This module asks which additions restore a greatest safe quotient, and how to
choose among them.

* **Exposing the availability of every move always restores one** (`exposed_coarsest`): with the
  availability of each move added to the base sentences, the kernel of the typed dynamic theory is the
  coarsest typed memory.  In a language, this is a typed query "is this move available now?" in the
  signature.
* **A pair of finite interfaces** (`Control`): a symmetric interface with six states has no greatest safe
  quotient (`Control.original_no_coarsest`).  Three single extra observations restore one:
  - naming the state `a` (`Control.namesA_coarsest`);
  - naming the state `c` (`Control.namesC_coarsest`);
  - exposing the availability of the move (`Control.exposed_coarsest_twin`).
* **How to choose** (`Control.one_sided_mirror`, `Control.exposed_is_intersection`,
  `Control.invariant_coarsest`): the two naming observations give mirror-image quotients, exchanged by the
  interface's symmetry and incomparable.  Exposing availability gives their intersection, which is the
  coarsest memory of the original interface invariant under the symmetry.  An invariant memory cannot
  merge the twin states with one side without merging them with the other, and the two sides are
  separated by the move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.AvailabilityObservers

open Mettapedia.GSLT.Scope.DependentInterfaces Mettapedia.GSLT.Scope.CoarsestTypedMemory

universe uX uM uSen

section Exposure

variable {X : Type uX} {M : Type uM} {Sen : Type uSen}
  (avail : X → M → Prop) (step : M → X → X) (sat : X → Sen → Prop)

/-- The base sentences, together with the availability of every move. -/
def exposed : X → Sen ⊕ M → Prop
  | x, .inl φ => sat x φ
  | x, .inr move => avail x move

/-- **Exposing the availability of every move restores a greatest safe quotient**: the kernel of the
typed dynamic theory is the coarsest typed memory for the exposed sentences. -/
theorem exposed_coarsest :
    TypedMemory avail step (exposed avail sat)
        (fun x y => typedTheory avail step sat x = typedTheory avail step sat y) ∧
      ∀ relation, TypedMemory avail step (exposed avail sat) relation → ∀ ⦃x y : X⦄,
        relation x y → typedTheory avail step sat x = typedTheory avail step sat y := by
  constructor
  · refine ⟨⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩, ?_, ?_⟩
    · intro x y same φ
      cases φ with
      | inl φ => exact typedTheory_answers avail step sat same φ
      | inr move => exact (typedTheory_supportsNamed avail step sat same move).1
    · intro x y same move availableX _
      exact (typedTheory_supportsNamed avail step sat same move).2 availableX
  · intro relation memory x y related
    obtain ⟨answers, supports⟩ := memory.view avail step (exposed avail sat)
    have named : SupportsNamed avail step (Quot.mk relation) := fun u v same move =>
      ⟨answers same (.inr move), fun availableU =>
        supports same move availableU ((answers same (.inr move)).mp availableU)⟩
    have baseAnswers : Answers sat (Quot.mk relation) := fun u v same φ => answers same (.inl φ)
    exact typedTheory_coarsest avail step sat baseAnswers named (Quot.sound related)

/-- A typed memory separates states that disagree on a sentence. -/
theorem apart_sentence {relation : X → X → Prop}
    (memory : TypedMemory avail step sat relation) {x y : X} (φ : Sen)
    (differ : ¬ (sat x φ ↔ sat y φ)) : ¬ relation x y :=
  fun related => differ (memory.answers related φ)

/-- A typed memory separates states whose common move leads to separated states. -/
theorem apart_move {relation : X → X → Prop}
    (memory : TypedMemory avail step sat relation) {x y : X} (move : M)
    (availableX : avail x move) (availableY : avail y move)
    (apart : ¬ relation (step move x) (step move y)) : ¬ relation x y :=
  fun related => apart (memory.closed related move availableX availableY)

end Exposure

/-! ## A pair of finite interfaces -/

namespace Control

/-- Six states: `a` and `c` offer the move, which leads to `a'` and `c'`; the twins `b` and `b'` offer
nothing. -/
inductive Spot where
  | a
  | b
  | b'
  | c
  | a'
  | c'
  deriving DecidableEq

/-- The move is offered at `a` and at `c`. -/
def offers (spot : Spot) (_ : Unit) : Prop := spot = .a ∨ spot = .c

/-- The move takes `a` to `a'` and `c` to `c'`. -/
def move : Unit → Spot → Spot
  | _, .a => .a'
  | _, .c => .c'
  | _, spot => spot

/-- The two marks of the ends. -/
inductive Mark where
  | left
  | right
  deriving DecidableEq

/-- `a'` is marked left and `c'` right. -/
def marked (spot : Spot) : Mark → Prop
  | .left => spot = .a'
  | .right => spot = .c'

/-- The symmetry of the interface: exchange the two sides, fix the twins. -/
def swap : Spot → Spot
  | .a => .c
  | .c => .a
  | .a' => .c'
  | .c' => .a'
  | .b => .b
  | .b' => .b'

def swapMark : Mark → Mark
  | .left => .right
  | .right => .left

/-- **The symmetry is an automorphism of the interface.** -/
theorem swap_automorphism (spot : Spot) (mark : Mark) :
    (offers (swap spot) () ↔ offers spot ()) ∧ move () (swap spot) = swap (move () spot) ∧
      (marked (swap spot) (swapMark mark) ↔ marked spot mark) := by
  cases spot <;> cases mark <;> simp [offers, move, marked, swap, swapMark]

/-- An extra observation naming the state `a`. -/
def namesA (spot : Spot) : Mark ⊕ Unit → Prop
  | .inl mark => marked spot mark
  | .inr _ => spot = .a

/-- An extra observation naming the state `c`. -/
def namesC (spot : Spot) : Mark ⊕ Unit → Prop
  | .inl mark => marked spot mark
  | .inr _ => spot = .c

/-- The memory merging the twins with `a`. -/
def toA : Spot → Spot
  | .b => .a
  | .b' => .a
  | spot => spot

/-- The memory merging the twins with `c`. -/
def toC : Spot → Spot
  | .b => .c
  | .b' => .c
  | spot => spot

/-- The memory merging the twins with each other. -/
def twin : Spot → Spot
  | .b' => .b
  | spot => spot

theorem toA_supports : SupportsTyped offers move toA := by
  intro x y same m offeredX offeredY
  cases x <;> cases y <;> simp_all [toA, offers, move]

theorem toC_supports : SupportsTyped offers move toC := by
  intro x y same m offeredX offeredY
  cases x <;> cases y <;> simp_all [toC, offers, move]

theorem twin_supports : SupportsTyped offers move twin := by
  intro x y same m offeredX offeredY
  cases x <;> cases y <;> simp_all [twin, offers, move]

theorem toA_answers : Answers marked toA := by
  intro x y same φ
  cases x <;> cases y <;> cases φ <;> simp_all [toA, marked]

theorem toC_answers : Answers marked toC := by
  intro x y same φ
  cases x <;> cases y <;> cases φ <;> simp_all [toC, marked]

theorem twin_answers : Answers marked twin := by
  intro x y same φ
  cases x <;> cases y <;> cases φ <;> simp_all [twin, marked]

theorem toC_answers_namesA : Answers namesA toC := by
  intro x y same φ
  rcases φ with φ | φ <;> [cases φ; skip] <;> cases x <;> cases y <;> simp_all [toC, namesA, marked]

theorem toA_answers_namesC : Answers namesC toA := by
  intro x y same φ
  rcases φ with φ | φ <;> [cases φ; skip] <;> cases x <;> cases y <;> simp_all [toA, namesC, marked]

theorem twin_answers_exposed : Answers (exposed offers marked) twin := by
  intro x y same φ
  rcases φ with φ | φ <;> [cases φ; skip] <;> cases x <;> cases y <;>
    simp_all [twin, exposed, offers, marked]

/-- **The original interface has no greatest safe quotient**: `a` merges with `b` and `b` with `c`, but
`a` does not merge with `c`. -/
theorem original_no_coarsest :
    Mergeable offers move marked Spot.a Spot.b ∧ Mergeable offers move marked Spot.b Spot.c ∧
      ¬ Mergeable offers move marked Spot.a Spot.c ∧
      ¬ ∃ coarsest : Spot → Spot → Prop, TypedMemory offers move marked coarsest ∧
        ∀ relation, TypedMemory offers move marked relation → ∀ ⦃x y : Spot⦄, relation x y →
          coarsest x y := by
  have ab : Mergeable offers move marked Spot.a Spot.b :=
    (TypedMemory.ofView offers move marked toA_answers toA_supports).mergeable offers move marked
      (show toA .a = toA .b from rfl)
  have bc : Mergeable offers move marked Spot.b Spot.c :=
    (TypedMemory.ofView offers move marked toC_answers toC_supports).mergeable offers move marked
      (show toC .b = toC .c from rfl)
  have notAC : ¬ Mergeable offers move marked Spot.a Spot.c := by
    intro mergeable
    have stepped := generated_closed offers move Spot.a Spot.c
      (generated_base offers move Spot.a Spot.c) () (.inl rfl) (.inr rfl)
    have leftMark := (mergeable stepped .left).mp rfl
    simp [marked, move] at leftMark
  exact ⟨ab, bc, notAC, fun exists_ =>
    notAC ((coarsest_exists_iff offers move marked).mp exists_ ab bc)⟩

/-- **Naming `a` restores a greatest safe quotient**: the one merging the twins with `c`. -/
theorem namesA_coarsest :
    TypedMemory offers move namesA (fun x y => toC x = toC y) ∧
      ∀ relation, TypedMemory offers move namesA relation → ∀ ⦃x y : Spot⦄, relation x y →
        toC x = toC y := by
  refine ⟨TypedMemory.ofView offers move namesA toC_answers_namesA toC_supports, ?_⟩
  intro relation memory x y related
  cases x <;> cases y <;> first
    | rfl
    | (refine absurd related (apart_sentence offers move namesA memory (.inr ()) ?_); simp [namesA]; done)
    | (refine absurd related (apart_sentence offers move namesA memory (.inl .left) ?_); simp [namesA, marked]; done)
    | (refine absurd related (apart_sentence offers move namesA memory (.inl .right) ?_); simp [namesA, marked])

/-- **Naming `c` restores a greatest safe quotient**: the one merging the twins with `a`. -/
theorem namesC_coarsest :
    TypedMemory offers move namesC (fun x y => toA x = toA y) ∧
      ∀ relation, TypedMemory offers move namesC relation → ∀ ⦃x y : Spot⦄, relation x y →
        toA x = toA y := by
  refine ⟨TypedMemory.ofView offers move namesC toA_answers_namesC toA_supports, ?_⟩
  intro relation memory x y related
  cases x <;> cases y <;> first
    | rfl
    | (refine absurd related (apart_sentence offers move namesC memory (.inr ()) ?_); simp [namesC]; done)
    | (refine absurd related (apart_sentence offers move namesC memory (.inl .left) ?_); simp [namesC, marked]; done)
    | (refine absurd related (apart_sentence offers move namesC memory (.inl .right) ?_); simp [namesC, marked])

/-- **Exposing the availability of the move restores a greatest safe quotient**: the one merging only
the twins. -/
theorem exposed_coarsest_twin :
    TypedMemory offers move (exposed offers marked) (fun x y => twin x = twin y) ∧
      ∀ relation, TypedMemory offers move (exposed offers marked) relation →
        ∀ ⦃x y : Spot⦄, relation x y → twin x = twin y := by
  refine ⟨TypedMemory.ofView offers move (exposed offers marked) twin_answers_exposed twin_supports,
    ?_⟩
  intro relation memory x y related
  have acApart : ¬ relation .a .c :=
    apart_move offers move (exposed offers marked) memory () (.inl rfl) (.inr rfl)
      (apart_sentence offers move (exposed offers marked) memory (.inl .left)
        (by simp [exposed, marked, move]))
  have caApart : ¬ relation .c .a := fun related => acApart (memory.equivalence.symm related)
  cases x <;> cases y <;> first
    | rfl
    | exact absurd related acApart
    | exact absurd related caApart
    | (refine absurd related (apart_sentence offers move (exposed offers marked) memory (.inr ()) ?_); simp [exposed, offers]; done)
    | (refine absurd related (apart_sentence offers move (exposed offers marked) memory (.inl .left) ?_); simp [exposed, marked]; done)
    | (refine absurd related (apart_sentence offers move (exposed offers marked) memory (.inl .right) ?_); simp [exposed, marked])

/-- **The two naming repairs are mirror images**, exchanged by the symmetry, and incomparable. -/
theorem one_sided_mirror :
    (∀ x y, toA x = toA y ↔ toC (swap x) = toC (swap y)) ∧
      ¬ (∀ x y, toA x = toA y → toC x = toC y) ∧ ¬ (∀ x y, toC x = toC y → toA x = toA y) := by
  refine ⟨fun x y => by cases x <;> cases y <;> simp [toA, toC, swap], fun included => ?_,
    fun included => ?_⟩
  · exact absurd (included .a .b rfl) (by simp [toC])
  · exact absurd (included .c .b rfl) (by simp [toA])

/-- **Exposing availability gives the intersection of the two naming repairs.** -/
theorem exposed_is_intersection (x y : Spot) :
    twin x = twin y ↔ toA x = toA y ∧ toC x = toC y := by
  cases x <;> cases y <;> simp [twin, toA, toC]

/-- **It is the coarsest memory of the original interface invariant under the symmetry**: an invariant
typed memory merging a twin with one side would merge it with the other, and so merge the two sides,
which the move separates. -/
theorem invariant_coarsest :
    (TypedMemory offers move marked (fun x y => twin x = twin y) ∧
        ∀ x y, twin x = twin y → twin (swap x) = twin (swap y)) ∧
      ∀ relation, TypedMemory offers move marked relation →
        (∀ x y, relation x y → relation (swap x) (swap y)) →
          ∀ ⦃x y : Spot⦄, relation x y → twin x = twin y := by
  refine ⟨⟨TypedMemory.ofView offers move marked twin_answers twin_supports,
    fun x y same => by cases x <;> cases y <;> simp_all [twin, swap]⟩, ?_⟩
  intro relation memory invariant x y related
  have acApart : ¬ relation .a .c :=
    apart_move offers move marked memory () (.inl rfl) (.inr rfl)
      (apart_sentence offers move marked memory .left (by simp [marked, move]))
  cases x <;> cases y <;> first
    | rfl
    | exact absurd related acApart
    | exact absurd (memory.equivalence.symm related) acApart
    | exact absurd (memory.equivalence.trans related (memory.equivalence.symm
        (invariant _ _ related))) acApart
    | exact absurd (memory.equivalence.trans (memory.equivalence.symm related)
        (invariant _ _ related)) acApart
    | exact absurd (memory.equivalence.trans (invariant _ _ related)
        (memory.equivalence.symm related)) acApart
    | exact absurd (memory.equivalence.trans (memory.equivalence.symm (invariant _ _ related))
        related) acApart
    | (refine absurd related (apart_sentence offers move marked memory .left ?_); simp [marked]; done)
    | (refine absurd related (apart_sentence offers move marked memory .right ?_); simp [marked])

end Control

end Mettapedia.GSLT.Scope.AvailabilityObservers
