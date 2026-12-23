module

public import Mettapedia.Machines.OccupancyGrowth
public import Mettapedia.Machines.ProducerSchedule

/-!
# The two pending reader frontiers

The bitmap uses a fixed universe of ranks. A successful wake sets a
single bit in the appropriate pass. Selecting the first rank from
the current bitmap agrees with the existing minimum-bucket semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy.Schedule

open ProducerSchedule ProducerBitmapLayout

def flags (keys : Finset Nat) : Flags := fun i => decide (i ∈ keys)

structure Queue where
  current : Index
  later : Index

structure Represents (q : Queue) (n : Nat) (p : Pending) : Prop where
  ordered : Valid p
  current : q.current.Valid n (flags p.current)
  later : q.later.Valid n (flags p.later)

def Queue.push (q : Queue) (cursor i : Nat) :=
  if i < cursor then {q with later := q.later.set i true}
  else {q with current := q.current.set i true}

def Queue.remove (q : Queue) (i : Nat) := {q with current := q.current.set i false}
def Queue.rotate (q : Queue) : Queue := ⟨q.later,q.current⟩

variable {q : Queue} {n i : Nat} {p : Pending} {x : Index} {ks : Finset Nat}

theorem loaded (x : Index) (correct : x.Exact (fun _ => false))
    (fits : n ≤ x.capacity) : Represents ⟨x,x⟩ n initial := by
  have fresh : x.Valid n (flags ∅) := by
    refine ⟨?_,?_,fits⟩
    · rw [show flags ∅ = fun _ => false by funext i; simp [flags]]
      exact correct
    · simp [Bounded,flags]
  exact ⟨initial_valid,fresh,fresh⟩

theorem inserted (ks : Finset Nat) (i : Nat) :
    flags (insert i ks) = Function.update (flags ks) i true := by
  funext k
  by_cases same : k = i <;> simp [flags,same]

theorem erased (ks : Finset Nat) (i : Nat) :
    flags (ks.erase i) = Function.update (flags ks) i false := by
  funext k
  by_cases same : k = i <;> simp [flags,same]

theorem Represents.woken (r : Represents q n p) (inside : i < n) :
    Represents (q.push p.cursor i) n (wake p i) := by
  have valid := wake_valid p i r.ordered
  unfold Queue.push
  rw [wake] at valid ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at valid
    exact ⟨valid,r.current,by rw [inserted]; exact r.later.overwrite inside true⟩
  · rename_i h
    rw [ite_eq_right h] at valid
    exact ⟨valid,by rw [inserted]; exact r.current.overwrite inside true,r.later⟩

theorem membership (h : x.Valid n (flags ks)) (i : Nat) :
    i ∈ x.scan n ↔ i ∈ ks := by
  rw [Index.mem h.correct]
  constructor
  · exact fun m => of_decide_eq_true m.2
  · exact fun m => ⟨h.clear i (decide_eq_true m),decide_eq_true m⟩

theorem first (h : x.Valid n (flags ks)) (nonempty : ks.Nonempty) :
    (x.scan n).head? = some (ks.min' nonempty) := by
  obtain ⟨k,hit⟩ := nonempty
  have has := (membership h k).mpr hit
  have sorted := x.ordered n
  have same := membership h
  cases scan : x.scan n with
  | nil => rw [scan] at has; contradiction
  | cons i tail =>
    rw [scan] at sorted same
    have least : ks.min' ⟨k,hit⟩ = i := by
      apply (Finset.min'_eq_iff ks _ i).mpr
      refine ⟨(same i).mp List.mem_cons_self,?_⟩
      intro j m
      rcases List.mem_cons.mp ((same j).mpr m) with eq | later
      · exact le_of_eq eq.symm
      · exact (List.pairwise_cons.mp sorted).1 j later |>.le
    exact congrArg some least.symm

theorem aligned (r : Represents q n p) (available : p.current.Nonempty) (height : Nat) :
    (q.current.scan n).head? = some (descend height p.current available).val := by
  rw [hierarchy_selects_global_minimum]
  exact first r.current available

theorem Represents.served (r : Represents q n p) (available : p.current.Nonempty) :
    let i := p.current.min' available
    Represents (q.remove i) n (removeCurrent p i) := by
  have inside := r.current.clear _ (decide_eq_true (Finset.min'_mem _ available))
  refine ⟨remove_least_valid p available r.ordered,?_,r.later⟩
  simp only [Queue.remove,removeCurrent,erased]
  exact r.current.overwrite inside false

theorem Represents.rotated (r : Represents q n p) (drained : q.current.scan n = []) :
    Represents q.rotate n (advance p) := by
  have none : p.current = ∅ := by
    ext i
    rw [← membership r.current,drained]
    simp
  have unused := r.current
  rw [none] at unused
  exact ⟨advance_valid p,r.later,unused⟩

end Mettapedia.Machines.SparseOccupancy.Schedule
