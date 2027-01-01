module

public import Mettapedia.Machines.TIsa.Places.View

/-!
# Liveness of delayed words

An assignment can change the location of the result. For every other
live name, only the resources of its existing view must survive.
A clobber list is an upper bound on the actual physical writes.
At a join the incoming layouts can differ if both supply the live
values. At an exit we read only the registers observed at that exit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution WordLiveness

variable {P F : Type*}

def Holds (L : Layout P F) (s : State) (m : Machine P F) (live : Finset Reg) : Prop :=
  ∀ r ∈ live, (L r).get m = some (s.registers r)

def Writes (m n : Machine P F) (ks : Finset (Key P F)) : Prop :=
  ∀ k ∉ ks, Same m n k

/-- The clobbers miss the dependencies of each observed value. -/
def Protected (L : Layout P F) (m : Machine P F) (live : Finset Reg)
    (ks : Finset (Key P F)) : Prop :=
  ∀ r ∈ live, Disjoint ((L r).uses m) ks

variable {m n o : Machine P F} {L : Layout P F} {s : State}
    {live : Finset Reg} {ks : Finset (Key P F)}

theorem Holds.restrict (h : Holds L s m live) {need : Finset Reg} (le : need ⊆ live) :
    Holds L s m need :=
  fun r hr => h r (le hr)

theorem Writes.fixed (change : Writes m n ks) {reads : Finset (Key P F)}
    (safe : Disjoint reads ks) : Fixed m n reads :=
  fun k present => change k (Finset.disjoint_left.mp safe present)

theorem Writes.trans [DecidableEq P] [DecidableEq F] {ws : Finset (Key P F)} (a : Writes m n ks) (b : Writes n o ws) :
    Writes m o (ks ∪ ws) := by
  intro k hk
  obtain ⟨i,j⟩ := not_or.mp (mt Finset.mem_union.mpr hk)
  cases k with
  | reg p => exact Eq.trans (a (.reg p) i) (b (.reg p) j)
  | flag f => exact Eq.trans (a (.flag f) i) (b (.flag f) j)
  | byte t => exact Eq.trans (a (.byte t) i) (b (.byte t) j)

theorem no_write (m : Machine P F) : Writes m m ∅ := by
  intro k _
  cases k <;> rfl

theorem protected_empty (L : Layout P F) (m : Machine P F) (live : Finset Reg) :
    Protected L m live ∅ := fun _ _ => Finset.disjoint_empty_right _

/-- Every saved descriptor is still usable after the step. -/
theorem Holds.after (h : Holds L s m live) (change : Writes m n ks)
    (kept : Protected L m live ks) : Holds L s n live := by
  intro v hv
  exact ((L v).frame (change.fixed (kept v hv))).1.symm.trans (h v hv)

/-- This covers an actual register result as well as a delayed result.
The overwritten logical destination is exempt from preservation. -/
theorem assign {dst : Reg} {value : Word} {view : Place P F}
    (h : Holds L s m (live.erase dst)) (change : Writes m n ks)
    (kept : Protected L m (live.erase dst) ks) (produced : view.get n = some value) :
    Holds (Function.update L dst view) (s.write dst value) n live := by
  intro v hv
  by_cases same : v = dst
  · subst v
    simpa [State.write] using produced
  · simpa only [State.write,Function.update_of_ne same] using
      h.after change kept v (Finset.mem_erase.mpr ⟨same,hv⟩)

theorem delay {dst : Reg} {value : Word} {view : Place P F}
    (h : Holds L s m (live.erase dst)) (computed : view.get m = some value) :
    Holds (Function.update L dst view) (s.write dst value) m live :=
  assign h (no_write m) (protected_empty _ _ _) computed

/-- A readback used for comparing continuations. Only the live entries
are guaranteed to be present. The source supplies capability and frame
metadata. Physical memory is read from the target. -/
def readback (s : State) (L : Layout P F) (m : Machine P F) : State :=
  { s with registers := fun r => ((L r).get m).getD 0, memory := m.memory }

theorem Holds.agree (h : Holds L s m live) (data : m.memory = s.memory) :
    Agree live s (readback s L m) := by
  refine ⟨⟨rfl,rfl,data.symm,rfl,rfl⟩,?_⟩
  intro v hv
  simp [readback,h v hv]

theorem continue_at (program : Stmt) (out : Finset Reg)
    (h : Holds L s m (liveBefore program out)) (data : m.memory = s.memory) :
    Observes out (execute s program) (execute (readback s L m) program) :=
  statement_observes program out _ _ (h.agree data)

/-- Incoming edges need not choose the same physical placements. -/
theorem join {L' : Layout P F} {t : State} (program : Stmt) (out : Finset Reg)
    (left : Holds L s m (liveBefore program out)) (leftMem : m.memory = s.memory)
    (right : Holds L' t n (liveBefore program out)) (rightMem : n.memory = t.memory)
    (branch : Bool) :
    Observes out (execute (if branch then s else t) program)
      (execute (if branch then readback s L m else readback t L' n) program) := by
  cases branch
  · exact continue_at program out right rightMem
  · exact continue_at program out left leftMem

end Mettapedia.Machines.TIsa.Places
