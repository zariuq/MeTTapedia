module

public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Seeing a payload and a result at the same firing

One transmitter returns its chosen bit. The other returns the opposite
bit. Each transmitter can send either bit and can return either bit.
A single event test checks whether it can send and return true together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal.Correlation

open HigherOrderBisimulation

inductive Shape : Bool → Bool → Type where
  | transmit : Shape false true

def bits : Vocabulary Bool where
  Skeleton := Shape
  Slot _ := Unit
  interface _ _ := true

abbrev States (_ : Bool) := Bool

def system : System bits States where
  act l input output := output = (input ^^ l.payload ())
  Atom _ := Unit
  observes {i} _ state := i && state

abbrev send : bits.Skeleton false true := Shape.transmit

def pair (bit result : Bool) : Reply States send :=
  reply (X := States) send (fun _ => bit) result

def reader : Reader bits States system.Atom where
  atom {i} _ x := i && x
  list {i j} k x := match (motive := ∀ i j, (k : bits.Skeleton i j) → List (Reply States k))
    i,j,k with
    | _,_,Shape.transmit => [pair false x,pair true (!x)]

theorem pair_ext {a : Reply States send} (b t : Bool)
    (x : a (some ()) = b) (y : a none = t) : a = pair b t := by
  funext p
  rcases p with _ | ⟨⟩
  · exact y
  · exact x

theorem correct : Correct system reader := by
  constructor
  · intros; rfl
  · intro i j k x a
    change Shape i j at k
    cases k
    change a ∈ [pair false x,pair true (!x)] ↔ a none = (x ^^ a (some ()))
    constructor
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl | rfl) <;> cases x <;> rfl
    · intro h
      cases bit : a (some ()) <;> rw [bit] at h
      · exact List.mem_cons.mpr (.inl (pair_ext _ _ bit (by simpa using h)))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (pair_ext _ _ bit (by simpa using h))))

theorem any_position (mode : Bool) (p : Port send) (b : Bool) :
    ∃ a : Reply States send, responds system send mode a ∧ a p = b := by
  cases p with
  | none => exact ⟨pair (mode ^^ b) b,by cases mode <;> cases b <;> rfl,rfl⟩
  | some p => exact ⟨pair b (mode ^^ b),rfl,rfl⟩

def sameEvent : Formula bits system.Atom false :=
  .event send (n := 2) (fun n => if n.val = 0 then some () else none) (fun _ => .atom ())

theorem same_event_test : reader.eval sameEvent false = true ∧ reader.eval sameEvent true = false :=
  by decide +kernel

theorem distinct : ¬ system.Bisimilar false false true := by
  intro similar
  have eq := (correct.adequate false true).mpr similar sameEvent
  rw [same_event_test.1,same_event_test.2] at eq
  contradiction

end Mettapedia.GSLT.HigherOrderModal.Correlation
