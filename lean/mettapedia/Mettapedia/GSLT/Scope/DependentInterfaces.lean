module

public import Mettapedia.GSLT.Scope.DynamicTheories

/-!
# Dependent action interfaces: when the available moves depend on the state

An interface offers, at each state `x`, the moves `m` with `avail x m`; taking a move updates the state
by `step m x`, and base sentences are read by `sat`.  The family `{m // avail x m}` is the action family
of an interaction structure in which each move names an action together with its response.  How much a
memory of the state must keep depends on what an observer learns about which moves are available.

* **Availability observed by name** (`SupportsNamed`): states with the same memory offer the same moves,
  and each offered move leads to states with the same memory.  The coarsest such memory exists: the typed
  dynamic theory, which records which move lists are typed at a state and which base sentences hold after
  them (`typedTheory_coarsest`, `typedTheory_answers`, `typedTheory_supportsNamed`).  This is the dynamic
  theory of `GSLT.Scope.DynamicTheories`, with typedness among the observations.
* **Availability enforced by typing** (`SupportsTyped`): only moves offered by both states are compared,
  as when programs are typed against the state they run in.  Every memory supporting named availability
  supports typed availability (`SupportsNamed.typed`).  A coarsest memory then need not exist: two
  compatible memories and no compatible memory coarser than both (`Control.no_coarsest_typed`); both are
  incompatible with named availability (`Control.joins_not_named`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.DependentInterfaces

open Mettapedia.GSLT.Scope.DynamicTheories

universe uX uM uSen uY

section Interfaces

variable {X : Type uX} {M : Type uM} {Sen : Type uSen}
  (avail : X → M → Prop) (step : M → X → X) (sat : X → Sen → Prop)

/-- A list of moves is typed at a state when each move is available where it is taken. -/
inductive Typed : List M → X → Prop
  | nil (x : X) : Typed [] x
  | cons {move : M} {moves : List M} {x : X} :
      avail x move → Typed moves (step move x) → Typed (move :: moves) x

theorem typed_cons_iff {move : M} {moves : List M} {x : X} :
    Typed avail step (move :: moves) x ↔ avail x move ∧ Typed avail step moves (step move x) := by
  constructor
  · intro typed
    cases typed with
    | cons available rest => exact ⟨available, rest⟩
  · rintro ⟨available, rest⟩
    exact .cons available rest

theorem run_cons (move : M) (moves : List M) (x : X) :
    run step (move :: moves) x = run step moves (step move x) := rfl

/-- What an observer who names moves learns of a state: which move lists are typed at it, and which
base sentences hold after them. -/
def typedTheory (x : X) : Set (List M × Option Sen) :=
  {sentence | Typed avail step sentence.1 x ∧
    ∀ φ, sentence.2 = some φ → sat (run step sentence.1 x) φ}

/-- When every move is available everywhere, every move list is typed. -/
theorem typed_of_total (total : ∀ x move, avail x move) (moves : List M) (x : X) :
    Typed avail step moves x := by
  induction moves generalizing x with
  | nil => exact .nil x
  | cons move moves ih => exact .cons (total x move) (ih _)

/-- **When every move is available everywhere, the typed dynamic theory records exactly the dynamic
sentences** of `GSLT.Scope.DynamicTheories`. -/
theorem typedTheory_total (total : ∀ x move, avail x move) (moves : List M) (φ : Sen) (x : X) :
    (moves, some φ) ∈ typedTheory avail step sat x ↔ dynSat step sat x (moves, φ) := by
  constructor
  · rintro ⟨_, holds⟩
    exact holds φ rfl
  · intro holds
    exact ⟨typed_of_total avail step total moves x, fun ψ named => by cases named; exact holds⟩

variable {Y : Type uY}

/-- A memory answers the base sentences. -/
def Answers (view : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, view x = view y → ∀ φ, sat x φ ↔ sat y φ

/-- **Named availability**: states with the same memory offer the same moves, and every offered move
leads to states with the same memory. -/
def SupportsNamed (view : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, view x = view y → ∀ move,
    (avail x move ↔ avail y move) ∧ (avail x move → view (step move x) = view (step move y))

/-- **Typed availability**: every move offered by both of two states with the same memory leads to
states with the same memory; which moves are offered is not observed. -/
def SupportsTyped (view : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, view x = view y → ∀ move, avail x move → avail y move →
    view (step move x) = view (step move y)

/-- A memory supporting named availability supports typed availability. -/
theorem SupportsNamed.typed {view : X → Y} (supports : SupportsNamed avail step view) :
    SupportsTyped avail step view := fun _ _ same move available _ =>
  (supports same move).2 available

/-- **Named availability is kept along every move list**: states with the same memory type the same
move lists and reach states with the same memory. -/
theorem named_run {view : X → Y} (supports : SupportsNamed avail step view) (moves : List M) :
    ∀ {x y : X}, view x = view y →
      (Typed avail step moves x ↔ Typed avail step moves y) ∧
        (Typed avail step moves x → view (run step moves x) = view (run step moves y)) := by
  induction moves with
  | nil =>
      intro x y same
      exact ⟨⟨fun _ => .nil y, fun _ => .nil x⟩, fun _ => same⟩
  | cons move moves ih =>
      intro x y same
      obtain ⟨availIff, stepSame⟩ := supports same move
      refine ⟨?_, fun typed => ?_⟩
      · rw [typed_cons_iff, typed_cons_iff]
        exact ⟨fun ⟨available, rest⟩ =>
            ⟨availIff.mp available, (ih (stepSame available)).1.mp rest⟩,
          fun ⟨available, rest⟩ =>
            ⟨availIff.mpr available, (ih (stepSame (availIff.mpr available))).1.mpr rest⟩⟩
      · obtain ⟨available, rest⟩ := (typed_cons_iff avail step).mp typed
        rw [run_cons, run_cons]
        exact (ih (stepSame available)).2 rest

/-- **The typed dynamic theory is coarser than every memory** that answers the base sentences and
supports named availability. -/
theorem typedTheory_coarsest {view : X → Y} (answers : Answers sat view)
    (supports : SupportsNamed avail step view) {x y : X} (same : view x = view y) :
    typedTheory avail step sat x = typedTheory avail step sat y := by
  ext sentence
  obtain ⟨typedIff, endpoints⟩ := named_run avail step supports sentence.1 same
  constructor
  · rintro ⟨typed, holds⟩
    exact ⟨typedIff.mp typed, fun φ named => (answers (endpoints typed) φ).mp (holds φ named)⟩
  · rintro ⟨typed, holds⟩
    have typedX := typedIff.mpr typed
    exact ⟨typedX, fun φ named => (answers (endpoints typedX) φ).mpr (holds φ named)⟩

/-- **The typed dynamic theory answers the base sentences.** -/
theorem typedTheory_answers : Answers sat (typedTheory avail step sat) := by
  intro x y same φ
  have member := Set.ext_iff.mp same ([], some φ)
  constructor
  · intro holds
    exact (member.mp ⟨.nil x, fun ψ named => by cases named; exact holds⟩).2 φ rfl
  · intro holds
    exact (member.mpr ⟨.nil y, fun ψ named => by cases named; exact holds⟩).2 φ rfl

/-- **And it supports named availability**, so it is the coarsest such memory. -/
theorem typedTheory_supportsNamed : SupportsNamed avail step (typedTheory avail step sat) := by
  intro x y same move
  have member : ∀ moves sentence, (move :: moves, sentence) ∈ typedTheory avail step sat x ↔
      (move :: moves, sentence) ∈ typedTheory avail step sat y := fun moves sentence =>
    Set.ext_iff.mp same (move :: moves, sentence)
  have availIff : avail x move ↔ avail y move := by
    have single := member [] none
    simp only [typedTheory, Set.mem_ofPred_eq, typed_cons_iff] at single
    constructor
    · intro available
      exact (single.mp ⟨⟨available, .nil _⟩, fun φ named => by cases named⟩).1.1
    · intro available
      exact (single.mpr ⟨⟨available, .nil _⟩, fun φ named => by cases named⟩).1.1
  refine ⟨availIff, fun available => ?_⟩
  ext ⟨moves, sentence⟩
  have longer := member moves sentence
  simp only [typedTheory, Set.mem_ofPred_eq, typed_cons_iff, run_cons] at longer ⊢
  constructor
  · rintro ⟨typed, holds⟩
    obtain ⟨⟨_, typedY⟩, holdsY⟩ := longer.mp ⟨⟨available, typed⟩, holds⟩
    exact ⟨typedY, holdsY⟩
  · rintro ⟨typed, holds⟩
    obtain ⟨⟨_, typedX⟩, holdsX⟩ := longer.mpr ⟨⟨availIff.mp available, typed⟩, holds⟩
    exact ⟨typedX, holdsX⟩

end Interfaces

/-! ## Control: no coarsest memory under typed availability -/

namespace Control

/-- Five states: `a` and `c` offer the one move, which leads to `a'` and `c'`; `b` offers nothing. -/
inductive Spot where
  | a
  | b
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

/-- The one base sentence: the state is `c'`. -/
def flagged (spot : Spot) (_ : Unit) : Prop := spot = .c'

/-- The memory identifying `b` with `a`. -/
def joinAB : Spot → Spot
  | .b => .a
  | spot => spot

/-- The memory identifying `b` with `c`. -/
def joinBC : Spot → Spot
  | .b => .c
  | spot => spot

theorem joinAB_answers : Answers flagged joinAB := by
  intro x y same φ
  cases x <;> cases y <;> simp_all [joinAB, flagged]

theorem joinAB_supports : SupportsTyped offers move joinAB := by
  intro x y same m offeredX offeredY
  cases x <;> cases y <;> simp_all [joinAB, offers, move]

theorem joinBC_answers : Answers flagged joinBC := by
  intro x y same φ
  cases x <;> cases y <;> simp_all [joinBC, flagged]

theorem joinBC_supports : SupportsTyped offers move joinBC := by
  intro x y same m offeredX offeredY
  cases x <;> cases y <;> simp_all [joinBC, offers, move]

/-- Every compatible memory separates `a` from `c`: the move offered by both leads to `a'` and `c'`. -/
theorem separates {Y : Type*} {view : Spot → Y} (answers : Answers flagged view)
    (supports : SupportsTyped offers move view) : view .a ≠ view .c := by
  intro same
  have after := supports same () (.inl rfl) (.inr rfl)
  have flaggedA := (answers after ()).mpr rfl
  simp [flagged, move] at flaggedA

/-- **Under typed availability there is no coarsest memory**: identifying `b` with `a` and identifying
`b` with `c` are both compatible, and no compatible memory is coarser than both. -/
theorem no_coarsest_typed :
    ¬ ∃ (Y : Type) (view : Spot → Y), Answers flagged view ∧ SupportsTyped offers move view ∧
      (∀ x y, joinAB x = joinAB y → view x = view y) ∧
        (∀ x y, joinBC x = joinBC y → view x = view y) := by
  rintro ⟨Y, view, answers, supports, coarserAB, coarserBC⟩
  exact separates answers supports ((coarserAB .a .b rfl).trans (coarserBC .b .c rfl))

/-- **Neither memory supports named availability**: `b` offers no move, `a` and `c` do. -/
theorem joins_not_named :
    ¬ SupportsNamed offers move joinAB ∧ ¬ SupportsNamed offers move joinBC := by
  constructor
  · intro supports
    have offered := ((supports (x := .a) (y := .b) rfl ()).1).mp (.inl rfl)
    simp [offers] at offered
  · intro supports
    have offered := ((supports (x := .c) (y := .b) rfl ()).1).mp (.inr rfl)
    simp [offers] at offered

end Control

end Mettapedia.GSLT.Scope.DependentInterfaces
