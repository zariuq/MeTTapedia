module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
public import Mettapedia.Logic.LP.RuntimeCheckpointCollection
public import Mettapedia.Logic.LP.RuntimeUnifierPacking
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
import all Mettapedia.Logic.LP.RuntimeCheckpointCollection
import all Mettapedia.Logic.LP.RuntimeUnifierPacking

@[expose] public section

/-!
# Transporting PeTTa graph retries through collection

Each pending task retains its own saved cells and logical operands.
Collection relocates offsets in that task and the current world's
persistent floor. Rebase still restores the live memory, not a saved
copy of the database or global-name state.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCheckpointPacking

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines.CellHeapPacking (rank)
open MainlineRetainedGraph (World HeapMemory rebase atMemory reattachUnifier)
open MainlineGraphReduce (Task AppendChoice)
open MainlineGraphData (Application)
open RuntimeRetainedCheckpoint (Extends rewindSaved)
open RuntimeMemoryPacking (packMemory packed_extends packHeap_read)
open RuntimeCheckpointPacking (Fits pack_rewind_saved)
open RuntimeListCompletion (FreeSpine)

/-- The current database, scope supply and global names do not move.
Only the global addresses and the protected frontier are transported. -/
def packWorld (retained : Finset Nat) (current : World) : World :=
  {world := {current.world with
      memory := packMemory retained current.world.memory
      globals := current.world.globals.map (fun rooted => (rooted.1,rank retained rooted.2))}
   retainedTop := rank retained current.retainedTop}

theorem pack_at_memory (retained : Finset Nat) (current : World) (memory : HeapMemory) :
    packWorld retained (atMemory current memory) =
      atMemory (packWorld retained current) (packMemory retained memory) := by rfl

theorem pack_preserves_persistent_names (retained : Finset Nat) (current : World) :
    (packWorld retained current).world.database = current.world.database ∧
    (packWorld retained current).world.nextScope = current.world.nextScope ∧
    (packWorld retained current).world.globals.map Prod.fst = current.world.globals.map Prod.fst := by
  exact ⟨rfl,rfl,by simp only [packWorld,List.map_map,Function.comp_def]⟩

def packApplication (retained : Finset Nat) (entry : Application Sigma) : Application Sigma :=
  ⟨packMemory retained entry.memory,rank retained entry.head,rank retained entry.arguments,rank retained entry.destination⟩

def packFreeSpine (retained : Finset Nat) (entry : FreeSpine Sigma) (keep : entry.tail ∈ retained) :
    FreeSpine Sigma :=
  ⟨packMemory retained entry.memory,entry.known.map (rank retained),rank retained entry.tail,
    entry.identity,packHeap_read keep entry.free⟩

abbrev packUnifier (retained : Finset Nat) :=
  RuntimeUnifierPacking.packMachine (σ := Sigma.scoped) retained

def unifierRoots : RuntimeUnification.Machine Sigma.scoped → List Nat
  | .running active => (active.agenda ++ active.visited).flatMap fun pair => [pair.1,pair.2]
  | .terminal _ => []

def taskRoots : Task Sigma → List Nat
  | .reduce entry => [entry.head,entry.arguments,entry.destination]
  | .appendChoice choice _ => choice.left.tail :: choice.base :: choice.right :: choice.destination :: choice.left.known
  | .lengthChoice call destination _ => call.arguments.tail :: call.spine :: destination :: call.arguments.known
  | .unifyData destination active => destination :: unifierRoots active
  | .cyclicAppend root => [root]

def Supports (retained : Finset Nat) (task : Task Sigma) : Prop :=
  ∀ address ∈ taskRoots task, address ∈ retained

def packTask (retained : Finset Nat) (task : Task Sigma) (keep : Supports retained task) : Task Sigma :=
  match task with
  | .reduce entry => .reduce (packApplication retained entry)
  | .appendChoice choice length =>
    .appendChoice ⟨rank retained choice.base,packFreeSpine retained choice.left (keep _ List.mem_cons_self),
      rank retained choice.right,rank retained choice.destination⟩ length
  | .lengthChoice call destination length =>
    .lengthChoice ⟨call.head,packFreeSpine retained call.arguments (keep _ List.mem_cons_self),
      rank retained call.spine⟩ (rank retained destination) length
  | .unifyData destination active => .unifyData (rank retained destination) (packUnifier retained active)
  | .cyclicAppend root => .cyclicAppend (rank retained root)

theorem packed_unifier_memory (retained : Finset Nat) (active : RuntimeUnification.Machine Sigma.scoped) :
    MainlineGraphReduce.unifierMemory (packUnifier retained active) =
      packMemory retained (MainlineGraphReduce.unifierMemory active) := by
  cases active with
  | running _ => rfl
  | terminal ended => cases ended <;> rfl

theorem packed_reattach_unifier (retained : Finset Nat) (memory : HeapMemory)
    (active : RuntimeUnification.Machine Sigma.scoped) :
    packUnifier retained (reattachUnifier memory active) =
      reattachUnifier (packMemory retained memory) (packUnifier retained active) := by
  cases active with
  | running _ => rfl
  | terminal ended => cases ended <;> rfl

private theorem reattached_roots (memory : HeapMemory) (active : RuntimeUnification.Machine Sigma.scoped) :
    unifierRoots (reattachUnifier memory active) = unifierRoots active := by
  cases active with
  | running _ => rfl
  | terminal ended => cases ended <;> rfl

private theorem packed_ready {retained : Finset Nat} {current : World} {saved : HeapMemory}
    {ready : {memory // Extends saved memory}} (fits : Fits retained current.world.memory)
    (ran : rewindSaved current.world.memory saved current.retainedTop = .ok ready) :
    ∃ evidence : Extends (packMemory retained saved) (packMemory retained ready.val),
      rewindSaved (packWorld retained current).world.memory (packMemory retained saved)
        (packWorld retained current).retainedTop = .ok ⟨packMemory retained ready.val,evidence⟩ := by
  have moved : (rewindSaved (packWorld retained current).world.memory (packMemory retained saved)
      (packWorld retained current).retainedTop).map Subtype.val = .ok (packMemory retained ready.val) :=
    pack_rewind_saved fits (by rw [ran]; rfl)
  cases movedRetry : rewindSaved (packWorld retained current).world.memory (packMemory retained saved)
      (packWorld retained current).retainedTop with
  | error _ => simp [movedRetry,Except.map] at moved
  | ok answer =>
    simp only [movedRetry,Except.map,Except.ok.injEq] at moved
    rcases answer with ⟨memory,evidence⟩
    dsimp only at moved
    subst memory
    exact ⟨evidence,rfl⟩

/-- Rebase is the existing PeTTa graph retry operation. This law covers
every task alternative, including a free spine whose tail identity is
part of its type and a running unifier with an ordered agenda. -/
theorem packed_rebase {retained : Finset Nat} {current : World} {task ready : Task Sigma} {after : HeapMemory}
    (fits : Fits retained current.world.memory) (keep : Supports retained task)
    (ran : rebase current task = .ok (ready,after)) :
    ∃ supportsReady : Supports retained ready,
      rebase (packWorld retained current) (packTask retained task keep) =
        .ok (packTask retained ready supportsReady,packMemory retained after) := by
  cases task with
  | reduce entry =>
    cases last : rewindSaved current.world.memory entry.memory current.retainedTop with
    | error _ => simp [rebase,last,Bind.bind,Except.bind] at ran
    | ok reached =>
      simp only [rebase,last,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ran
      obtain ⟨_,moved⟩ := packed_ready fits last
      refine ⟨keep,?_⟩
      simp only [packTask,packApplication,rebase,moved,Bind.bind,Except.bind,Pure.pure,Except.pure]
  | appendChoice choice length =>
    cases last : rewindSaved current.world.memory choice.left.memory current.retainedTop with
    | error _ => simp [rebase,last,Bind.bind,Except.bind] at ran
    | ok reached =>
      simp only [rebase,last,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ran
      obtain ⟨_,moved⟩ := packed_ready fits last
      refine ⟨keep,?_⟩
      simp only [packTask,rebase,packFreeSpine,moved,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
  | lengthChoice call destination length =>
    cases last : rewindSaved current.world.memory call.arguments.memory current.retainedTop with
    | error _ => simp [rebase,last,Bind.bind,Except.bind] at ran
    | ok reached =>
      simp only [rebase,last,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ran
      obtain ⟨_,moved⟩ := packed_ready fits last
      refine ⟨keep,?_⟩
      simp only [packTask,rebase,packFreeSpine,moved,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
  | unifyData destination active =>
    cases last : rewindSaved current.world.memory (MainlineGraphReduce.unifierMemory active) current.retainedTop with
    | error _ => simp [rebase,last,Bind.bind,Except.bind] at ran
    | ok reached =>
      simp only [rebase,last,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ran
      obtain ⟨_,moved⟩ := packed_ready fits last
      refine ⟨?_,?_⟩
      · simpa only [Supports,taskRoots,reattached_roots] using keep
      · simp only [packTask,rebase,Bind.bind,Except.bind,Pure.pure,Except.pure,packed_reattach_unifier]
        have through (entry : HeapMemory) (same : entry = packMemory retained (MainlineGraphReduce.unifierMemory active)) :
            (rewindSaved (packWorld retained current).world.memory entry (packWorld retained current).retainedTop).map
              (fun result => (Task.unifyData (rank retained destination)
                (reattachUnifier result.val (packUnifier retained active)),result.val)) =
            .ok (Task.unifyData (rank retained destination)
              (reattachUnifier (packMemory retained reached.val) (packUnifier retained active)),
              packMemory retained reached.val) := by
          subst entry
          rw [moved]
          rfl
        exact through _ (packed_unifier_memory retained active)
  | cyclicAppend root =>
    change Except.ok (.cyclicAppend root,current.world.memory) = .ok (ready,after) at ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨keep,rfl⟩

#print axioms pack_at_memory
#print axioms pack_preserves_persistent_names
#print axioms packed_unifier_memory
#print axioms packed_reattach_unifier
#print axioms packed_rebase

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCheckpointPacking

end
