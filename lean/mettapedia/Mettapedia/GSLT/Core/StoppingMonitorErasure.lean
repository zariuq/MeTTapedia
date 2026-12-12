module

public import Mettapedia.GSLT.Core.StoppingMonitor

/-! # Forgetting a passive observer

Every base move lifts uniquely once the current memory is known. A strict
section back into the instrumented system needs a coherent choice of memory
at each base state. A one-state loop with a parity observer refutes the
existence of such an inclusion even on its reachable part.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor

open IndexedOperational

universe u v w
variable {S : GSLT.{u}} {A : Type v} {Q : Type w}

theorem unique_memory (r : Reading S A) (m : DFA A Q) {s t : S.Term} (move : S.Step s t) (q : Q) :
    ∃! q', (product r m).Step (s,q) (t,q') :=
  ⟨m.step q (r.read t), ⟨move,rfl⟩, fun _ edge => edge.2⟩

def eraseObserver {Memory : Type u} (r : Reading S A) (m : DFA A Memory) :
    CoveredTranslation (product r m) S where
  mapTerm := Prod.fst
  mapEquiv eq := eq.1
  cover :=
    { mapStep := fun edge => edge.1
      liftStep := fun {x t} edge => ⟨(t,m.step x.2 (r.read t)), ⟨edge,rfl⟩, rfl⟩ }

/-- Precisely when source states can be equipped once and for all with a
memory making their inclusion preserve each move. -/
theorem section_iff (r : Reading S A) (m : DFA A Q) :
    (∃ f : OperationalTranslation S (product r m), ∀ s, (f.mapTerm s).1 = s) ↔
      ∃ value : S.Term → Q,
        (∀ s t, S.Equiv s t → value s = value t) ∧
        ∀ s t, S.Step s t → value t = m.step (value s) (r.read t) := by
  constructor
  · rintro ⟨f, section_⟩
    refine ⟨fun s => (f.mapTerm s).2, fun s t eq => (f.mapEquiv eq).2, ?_⟩
    intro s t move
    have update := (f.mapStep move).2
    rw [section_ t] at update
    exact update
  · rintro ⟨value, invariant, update⟩
    exact ⟨{ mapTerm := fun s => (s,value s)
             mapEquiv := fun eq => ⟨eq,invariant _ _ eq⟩
             mapStep := fun move => ⟨move,update _ _ move⟩ }, fun _ => rfl⟩

def tick : Reading GSLT.tickSystem Unit := ⟨fun _ => (), fun _ => rfl⟩
def parity : DFA Unit Bool := ⟨fun b _ => !b, false, {true}⟩

/-- Both memories occur on an actual execution of the one-state clock. -/
theorem parity_reachable :
    (product tick parity).Step ((),false) ((),true) ∧
      (product tick parity).Step ((),true) ((),false) :=
  ⟨⟨trivial,rfl⟩, ⟨trivial,rfl⟩⟩

/-- The base loop has no self-loop image anywhere in the product. -/
theorem parity_no_inclusion : ¬Nonempty (OperationalTranslation GSLT.tickSystem (product tick parity)) := by
  rintro ⟨f⟩
  have loop := (f.mapStep (show GSLT.tickSystem.Step () () from trivial)).2
  change (f.mapTerm ()).2 = !(f.mapTerm ()).2 at loop
  cases (f.mapTerm ()).2 <;> simp_all

theorem parity_no_definitional_extension :
    ¬Nonempty (DefinitionalExtension GSLT.tickSystem (product tick parity)) :=
  fun ⟨e⟩ => parity_no_inclusion ⟨e.inclusion⟩

end Mettapedia.GSLT.StoppingMonitor
