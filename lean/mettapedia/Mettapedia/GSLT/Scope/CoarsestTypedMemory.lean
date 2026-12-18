module

public import Mettapedia.GSLT.Scope.DependentInterfaces

/-!
# When a coarsest memory exists under typed availability

Under typed availability (`GSLT.Scope.DependentInterfaces.SupportsTyped`) a memory identifies states
that satisfy the same base sentences, and is closed under the moves both identified states offer
(`TypedMemory`).  Such memories need not have a coarsest one
(`DependentInterfaces.Control.no_coarsest_typed`).

* **Identifying two states generates a least congruence** (`generated`): the least equivalence containing
  the pair and closed under the moves both states of a related pair offer.  Two states are *mergeable*
  when that congruence answers the base sentences (`Mergeable`).  Every memory identifies only mergeable
  states (`TypedMemory.mergeable`).
* **A coarsest memory exists exactly when mergeability is transitive** (`coarsest_exists_iff`), and then
  mergeability is the coarsest memory (`mergeable_coarsest`).
* **Memory maps and memory relations agree** (`TypedMemory.ofView`, `TypedMemory.view`).
* **Control** (`Control.not_transitive`, `Control.no_coarsest`): in the five-state control, `b` is
  mergeable with `a` and with `c`, while `a` is not mergeable with `c`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.CoarsestTypedMemory

open Mettapedia.GSLT.Scope.DependentInterfaces

universe uX uM uSen uY

section Memories

variable {X : Type uX} {M : Type uM} {Sen : Type uSen}
  (avail : X → M → Prop) (step : M → X → X) (sat : X → Sen → Prop)

/-- A relation is closed under the moves both related states offer. -/
def CoEnabledClosed (relation : X → X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, relation x y → ∀ move, avail x move → avail y move →
    relation (step move x) (step move y)

/-- Related states satisfy the same base sentences. -/
def RelAnswers (relation : X → X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, relation x y → ∀ φ, sat x φ ↔ sat y φ

/-- **A memory under typed availability**, given by which states it identifies. -/
structure TypedMemory (relation : X → X → Prop) : Prop where
  equivalence : Equivalence relation
  answers : RelAnswers sat relation
  closed : CoEnabledClosed avail step relation

/-- The least equivalence containing `(x, y)` and closed under co-enabled moves. -/
def generated (x y u v : X) : Prop :=
  ∀ relation : X → X → Prop, Equivalence relation → CoEnabledClosed avail step relation →
    relation x y → relation u v

/-- Two states are mergeable when identifying them generates a congruence that answers the base
sentences. -/
def Mergeable (x y : X) : Prop :=
  RelAnswers sat (generated avail step x y)

theorem generated_equivalence (x y : X) : Equivalence (generated avail step x y) where
  refl u := fun _ equivalence _ _ => equivalence.refl u
  symm related := fun relation equivalence closedRelation base =>
    equivalence.symm (related relation equivalence closedRelation base)
  trans first second := fun relation equivalence closedRelation base =>
    equivalence.trans (first relation equivalence closedRelation base)
      (second relation equivalence closedRelation base)

theorem generated_closed (x y : X) : CoEnabledClosed avail step (generated avail step x y) :=
  fun _ _ related move availableU availableV relation equivalence closedRelation base =>
    closedRelation (related relation equivalence closedRelation base) move availableU availableV

theorem generated_base (x y : X) : generated avail step x y x y :=
  fun _ _ _ base => base

/-- The generated congruence lies inside every congruence containing the pair. -/
theorem generated_le {relation : X → X → Prop} (equivalence : Equivalence relation)
    (closedRelation : CoEnabledClosed avail step relation) {x y : X} (related : relation x y)
    {u v : X} (generatedUV : generated avail step x y u v) : relation u v :=
  generatedUV relation equivalence closedRelation related

/-- **Every memory identifies only mergeable states.** -/
theorem TypedMemory.mergeable {relation : X → X → Prop}
    (memory : TypedMemory avail step sat relation) {x y : X} (related : relation x y) :
    Mergeable avail step sat x y :=
  fun _ _ generatedUV =>
    memory.answers (generated_le avail step memory.equivalence memory.closed related generatedUV)

/-- Mergeable states satisfy the same base sentences. -/
theorem Mergeable.answers {x y : X} (mergeable : Mergeable avail step sat x y) (φ : Sen) :
    sat x φ ↔ sat y φ :=
  mergeable (generated_base avail step x y) φ

theorem mergeable_refl (x : X) : Mergeable avail step sat x x := by
  intro u v generatedUV φ
  have same : u = v := generatedUV (· = ·) ⟨fun _ => rfl, fun same => same.symm,
    fun first second => first.trans second⟩ (fun _ _ same move _ _ => congrArg (step move) same) rfl
  rw [same]

theorem mergeable_symm {x y : X} (mergeable : Mergeable avail step sat x y) :
    Mergeable avail step sat y x := by
  intro u v generatedUV φ
  apply mergeable _ φ
  exact generated_le avail step (generated_equivalence avail step x y)
    (generated_closed avail step x y)
    ((generated_equivalence avail step x y).symm (generated_base avail step x y)) generatedUV

/-- Mergeability is closed under co-enabled moves. -/
theorem mergeable_closed : CoEnabledClosed avail step (Mergeable avail step sat) := by
  intro x y mergeable move availableX availableY u v generatedUV φ
  apply mergeable _ φ
  exact generated_le avail step (generated_equivalence avail step x y)
    (generated_closed avail step x y)
    (generated_closed avail step x y (generated_base avail step x y) move availableX availableY)
    generatedUV

/-- **When mergeability is transitive, it is the coarsest memory.** -/
theorem mergeable_coarsest
    (transitive : ∀ ⦃x y z : X⦄, Mergeable avail step sat x y → Mergeable avail step sat y z →
      Mergeable avail step sat x z) :
    TypedMemory avail step sat (Mergeable avail step sat) ∧
      ∀ relation, TypedMemory avail step sat relation →
        ∀ ⦃x y : X⦄, relation x y → Mergeable avail step sat x y :=
  ⟨⟨⟨mergeable_refl avail step sat, mergeable_symm avail step sat, fun first second =>
      transitive first second⟩,
    fun _ _ mergeable φ => mergeable.answers avail step sat φ, mergeable_closed avail step sat⟩,
    fun _ memory _ _ related => memory.mergeable avail step sat related⟩

/-- **A coarsest memory exists exactly when mergeability is transitive.** -/
theorem coarsest_exists_iff :
    (∃ coarsest : X → X → Prop, TypedMemory avail step sat coarsest ∧
        ∀ relation, TypedMemory avail step sat relation → ∀ ⦃x y : X⦄, relation x y → coarsest x y) ↔
      ∀ ⦃x y z : X⦄, Mergeable avail step sat x y → Mergeable avail step sat y z →
        Mergeable avail step sat x z := by
  constructor
  · rintro ⟨coarsest, memory, greatest⟩ x y z first second
    have inCoarsest : ∀ ⦃u v : X⦄, Mergeable avail step sat u v → coarsest u v :=
      fun u v mergeable => greatest _
        ⟨generated_equivalence avail step u v, mergeable, generated_closed avail step u v⟩
        (generated_base avail step u v)
    exact memory.mergeable avail step sat
      (memory.equivalence.trans (inCoarsest first) (inCoarsest second))
  · intro transitive
    exact ⟨_, mergeable_coarsest avail step sat transitive⟩

variable {Y : Type uY}

/-- The kernel of a memory map is a typed memory. -/
theorem TypedMemory.ofView {view : X → Y} (answers : Answers sat view)
    (supports : SupportsTyped avail step view) :
    TypedMemory avail step sat (fun x y => view x = view y) :=
  ⟨⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩,
    fun _ _ same => answers same,
    fun _ _ same move availableX availableY => supports same move availableX availableY⟩

/-- The quotient by a typed memory is a memory map. -/
theorem TypedMemory.view {relation : X → X → Prop}
    (memory : TypedMemory avail step sat relation) :
    Answers sat (Quot.mk relation) ∧ SupportsTyped avail step (Quot.mk relation) := by
  have exact : ∀ {x y : X}, Quot.mk relation x = Quot.mk relation y → relation x y :=
    fun same => memory.equivalence.eqvGen_iff.mp (Quot.eqvGen_exact same)
  exact ⟨fun _ _ same => memory.answers (exact same),
    fun _ _ same move availableX availableY =>
      Quot.sound (memory.closed (exact same) move availableX availableY)⟩

end Memories

/-! ## Control -/

namespace Control

open DependentInterfaces.Control

/-- **In the five-state control mergeability is not transitive**: `a` is mergeable with `b`, `b` with
`c`, and `a` is not mergeable with `c`. -/
theorem not_transitive :
    Mergeable offers move flagged Spot.a Spot.b ∧ Mergeable offers move flagged Spot.b Spot.c ∧
      ¬ Mergeable offers move flagged Spot.a Spot.c := by
  refine ⟨?_, ?_, fun mergeable => ?_⟩
  · exact (TypedMemory.ofView offers move flagged joinAB_answers joinAB_supports).mergeable
      offers move flagged (show joinAB .a = joinAB .b from rfl)
  · exact (TypedMemory.ofView offers move flagged joinBC_answers joinBC_supports).mergeable
      offers move flagged (show joinBC .b = joinBC .c from rfl)
  · have stepped := generated_closed offers move Spot.a Spot.c
      (generated_base offers move Spot.a Spot.c) () (.inl rfl) (.inr rfl)
    have flaggedA := (mergeable stepped ()).mpr rfl
    simp [flagged, move] at flaggedA

/-- **So the control has no coarsest memory**, as `DependentInterfaces.Control.no_coarsest_typed`
shows directly. -/
theorem no_coarsest :
    ¬ ∃ coarsest : Spot → Spot → Prop, TypedMemory offers move flagged coarsest ∧
      ∀ relation, TypedMemory offers move flagged relation → ∀ ⦃x y : Spot⦄, relation x y →
        coarsest x y :=
  fun exists_ => not_transitive.2.2
    ((coarsest_exists_iff offers move flagged).mp exists_ not_transitive.1 not_transitive.2.1)

end Control

end Mettapedia.GSLT.Scope.CoarsestTypedMemory
