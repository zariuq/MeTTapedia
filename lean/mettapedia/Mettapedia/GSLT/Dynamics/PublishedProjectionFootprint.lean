module

public import Mettapedia.GSLT.Dynamics.OrderedProjectionRepair

/-! # A linked observation needs evidence of the write and the notices

A local deletion can change several read stamps without writing their
local stores. A notification accounts for one such change at its actual
recipient. This is not permission to infer a notification from a token
change. For each visible member slice the old projection can be updated
only through the actual content edit, irrespective of branch readiness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PublishedProjectionFootprint

open OrderedProjectionRepair

structure Snapshot (Member Stamp Entry : Type*) where
  store : Member → List Entry
  stamp : Member → Stamp

structure Notice (Member Stamp : Type*) where
  recipient : Member
  before : Stamp
  after : Stamp

variable {Member Stamp Entry : Type*} [DecidableEq Member] [DecidableEq Stamp]

def Notice.apply (n : Notice Member Stamp) (s : Snapshot Member Stamp Entry) :
    Option (Snapshot Member Stamp Entry) :=
  if s.stamp n.recipient = n.before ∧ n.after ≠ n.before then
    some { s with stamp := Function.update s.stamp n.recipient n.after }
  else none

def receive (ns : List (Notice Member Stamp)) (s : Snapshot Member Stamp Entry) :
    Option (Snapshot Member Stamp Entry) :=
  ns.foldlM (fun view n => n.apply view) s

theorem notice_store {n : Notice Member Stamp} {s t : Snapshot Member Stamp Entry}
    (done : n.apply s = some t) : t.store = s.store := by
  unfold Notice.apply at done
  split at done
  · cases done
    rfl
  · contradiction

theorem receive_store {ns : List (Notice Member Stamp)} {s t : Snapshot Member Stamp Entry}
    (done : receive ns s = some t) : t.store = s.store := by
  induction ns generalizing s with
  | nil => simpa [receive] using congrArg (Option.map Snapshot.store) done.symm
  | cons n rest ih =>
      simp only [receive,List.foldlM_cons] at done
      cases received : n.apply s with
      | none => simp [received] at done
      | some mid =>
          simp only [received] at done
          exact (ih done).trans (notice_store received)

/-- Compare the complete itinerary, not only the member that wrote.
Repeated visits are allowed. Equality of payload arrays is irrelevant. -/
def stampsAgree (itinerary : List Member) (proof reached : Snapshot Member Stamp Entry) : Bool :=
  itinerary.all fun m => decide (proof.stamp m = reached.stamp m)

omit [DecidableEq Member] in
theorem stampsAgree_exact {itinerary : List Member} {proof reached : Snapshot Member Stamp Entry} :
    stampsAgree itinerary proof reached = true ↔ ∀ m ∈ itinerary, proof.stamp m = reached.stamp m := by
  simp [stampsAgree,List.all_eq_true]

/-- The writer's one new own slice. An import notice updates no such
slice, even when it advances a stamp that a composite read observes. -/
def writeSlice (s : Snapshot Member Stamp Entry) (member : Member) (next : Stamp) (slice : List Entry) :
    Snapshot Member Stamp Entry :=
  ⟨Function.update s.store member slice, Function.update s.stamp member next⟩

def tagged (visit : Member → List (Nat × Entry)) (itinerary : List Member) :
    List (Member × Nat × Entry) :=
  itinerary.flatMap fun member => (visit member).map fun (i,x) => (member,i,x)

def observe (s : Snapshot Member Stamp Entry) (select : Entry → Bool) (itinerary : List Member) :
    List (Member × Nat × Entry) := tagged (fun m => readWord select (s.store m)) itinerary

/-- A physical swap in one contributed slice plus actual notification
events repairs the complete ordered word. The old local slice is an
independent premise, not an equality with the proposed repaired output.
The theorem applies to a dependency's own suffix as well as a root slice. -/
theorem read_after_linked_swap (old : Snapshot Member Stamp Entry) (select : Entry → Bool)
    (source : Member) (next : Stamp) (pre middle : List Entry) (taken tail : Entry)
    (decomposition : old.store source = pre ++ [taken] ++ middle ++ [tail])
    (itinerary : List Member) (notes : List (Notice Member Stamp)) (reached : Snapshot Member Stamp Entry)
    (done : receive notes (writeSlice old source next (pre ++ [tail] ++ middle)) = some reached) :
    observe reached select itinerary = tagged (fun m =>
      if m = source then repairSwap pre.length (pre.length+1+middle.length) (readWord select (old.store m))
      else readWord select (old.store m)) itinerary := by
  have contents := receive_store done
  unfold observe tagged
  rw [contents]
  apply List.flatMap_congr
  intro m _
  by_cases same : m = source
  · subst m
    simp only [writeSlice, Function.update_self, ↓reduceIte, decomposition]
    rw [repairSwap_exact]
  · simp [writeSlice, same]

namespace Controls

def before : Snapshot Nat Nat Nat := ⟨fun m => if m = 1 then [0,7,9] else [m], fun _ => 0⟩

def after : Snapshot Nat Nat Nat := ⟨fun m => if m = 1 then [9,7] else [m],
  fun m => if m ≤ 3 then 1 else 0⟩

/-- Root 0 and importers 2 and 3 obtain new observation stamps from the
same local swap on slice 1. An equally shaped notice for the wrong
recipient cannot cover a missing notice, even though no atom differs. -/
theorem coverage_control :
    let written := writeSlice before 1 1 [9,7]
    let reads := [0,1,2,3]
    (receive [⟨0,0,1⟩,⟨2,0,1⟩,⟨3,0,1⟩] written).any (fun s => stampsAgree reads s after) = true ∧
    (receive [⟨0,0,1⟩,⟨2,0,1⟩] written).any (fun s => stampsAgree reads s after) = false ∧
    (receive [⟨0,0,1⟩,⟨2,0,1⟩,⟨4,0,1⟩] written).any (fun s => stampsAgree reads s after) = false ∧
    observe after (fun _ => true) reads = [(0,0,0),(1,0,9),(1,1,7),(2,0,2),(3,0,3)] := by
  decide +kernel

end Controls
end Mettapedia.GSLT.Dynamics.PublishedProjectionFootprint
