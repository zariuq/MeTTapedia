module

public import Lean.Elab.Tactic.Omega

/-! # A linked representation of a FIFO of distinct entries

A finite list specifies the queue order. Each represented queue has the list's endpoints,
the corresponding successor path, and membership flags that agree with the list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Storage.IntrusiveQueue

structure Queue where
  first : Option Nat := none
  last : Option Nat := none
  next : Nat → Option Nat := fun _ => none
  queued : Nat → Bool := fun _ => false

/-- Append an entry to the FIFO when it is absent. -/
def Queue.enqueue (queue : Queue) (entry : Nat) : Queue :=
  if queue.queued entry then queue else
    { first := if queue.last.isSome then queue.first else some entry
      last := some entry
      next := fun address => if queue.last = some address then some entry else queue.next address
      queued := fun address => if address = entry then true else queue.queued address }

/-- Remove the first entry and clear its link and membership flag.
The removed entry can subsequently be enqueued again. -/
def Queue.poll (queue : Queue) : Option (Nat × Queue) := do
  let head ← queue.first
  let first := queue.next head
  return (head,{
    first := first
    last := if first.isNone then none else queue.last
    next := fun address => if address = head then none else queue.next address
    queued := fun address => if address = head then false else queue.queued address })

inductive Follows (next : Nat → Option Nat) : Option Nat → List Nat → Prop where
  | nil : Follows next none []
  | cons (entry : Nat) {tail : List Nat} : Follows next (next entry) tail →
      Follows next (some entry) (entry :: tail)

theorem Follows.head {next : Nat → Option Nat} {first : Option Nat} {items : List Nat}
    (chain : Follows next first items) : first = items.head? := by
  cases chain <;> rfl

private theorem Follows.next_mem {next : Nat → Option Nat} {first : Option Nat} {items : List Nat}
    (chain : Follows next first items) {entry follower : Nat} (present : entry ∈ items)
    (link : next entry = some follower) : follower ∈ items := by
  induction chain with
  | nil => simp at present
  | @cons head tail rest ih =>
    rcases List.mem_cons.mp present with own | later
    · subst entry
      have selected := rest.head.symm.trans link
      exact List.mem_cons_of_mem _ (List.mem_of_mem_head? (by rw [selected]; simp))
    · exact List.mem_cons_of_mem _ (ih later)

private theorem Follows.congr {old next : Nat → Option Nat} {first : Option Nat} {items : List Nat}
    (chain : Follows old first items) (kept : ∀ entry ∈ items, old entry = next entry) :
    Follows next first items := by
  induction chain with
  | nil => exact .nil
  | cons entry rest ih =>
    apply Follows.cons
    rw [← kept entry List.mem_cons_self]
    exact ih fun slot inTail => kept slot (List.mem_cons_of_mem _ inTail)

private theorem Follows.extend {next : Nat → Option Nat} {first : Option Nat} {items : List Nat}
    (chain : Follows next first items) (distinct : items.Nodup) {entry : Nat}
    (absent : entry ∉ items) (nullNext : next entry = none) :
    Follows (fun address => if items.getLast? = some address then some entry else next address)
      (if items.getLast?.isSome then first else some entry) (items ++ [entry]) := by
  induction chain with
  | nil =>
    apply Follows.cons
    simp only [List.getLast?_nil,reduceCtorEq,ite_false,nullNext]
    exact .nil
  | @cons head tail rest ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp distinct
    have fresh : entry ∉ tail := fun member => absent (List.mem_cons_of_mem _ member)
    cases tail with
    | nil =>
      have different : head ≠ entry := fun same => absent (by simp [same])
      simp only [List.getLast?_singleton,Option.isSome_some,ite_true,List.cons_append,List.nil_append]
      apply Follows.cons
      simp only [ite_true]
      apply Follows.cons
      simp [different,nullNext]
      exact .nil
    | cons first later =>
      have other : (first :: later).getLast? ≠ some head := by
        intro atHead
        exact outside (List.mem_of_mem_getLast? (by simp [atHead]))
      have link : next head = some first := rest.head
      have found : (first :: later).getLast?.isSome = true := by simp [List.getLast?_cons]
      have follow := ih nodup fresh
      simp only [List.getLast?_cons_cons,found,ite_true,List.cons_append] at follow ⊢
      apply Follows.cons
      simp only [other,ite_false,link]
      simpa only [link] using follow

/-- The C fields represent the complete queue, including absence from
the queue. This rules out stale flags and dangling links in idle rows. -/
structure Queue.Represents (queue : Queue) (items : List Nat) : Prop where
  path : Follows queue.next queue.first items
  last : queue.last = items.getLast?
  flags : ∀ entry, queue.queued entry = decide (entry ∈ items)
  unlinked : ∀ entry, entry ∉ items → queue.next entry = none
  distinct : items.Nodup

theorem Queue.represents_empty : ({} : Queue).Represents [] :=
  ⟨.nil,rfl,fun _ => rfl,fun _ _ => rfl,List.nodup_nil⟩

theorem Queue.Represents.next_mem {queue : Queue} {items : List Nat} (backed : queue.Represents items)
    {entry follower : Nat} (link : queue.next entry = some follower) : follower ∈ items := by
  by_cases present : entry ∈ items
  · exact backed.path.next_mem present link
  · rw [backed.unlinked entry present] at link
    contradiction

theorem Queue.enqueue_refines {queue : Queue} {items : List Nat} (rep : queue.Represents items)
    (entry : Nat) : (queue.enqueue entry).Represents (if entry ∈ items then items else items ++ [entry]) := by
  by_cases already : entry ∈ items
  · simpa [Queue.enqueue,rep.flags entry,already] using rep
  · unfold Queue.enqueue
    simp only [rep.flags entry,already,decide_false,ite_false,rep.last]
    refine ⟨rep.path.extend rep.distinct already (rep.unlinked entry already), by simp,?_,?_,?_⟩
    · intro address
      by_cases new : address = entry
      · simp [new]
      · simp [new,rep.flags address]
    · intro address absent
      have missing : address ∉ items := fun prior => absent (List.mem_append_left _ prior)
      have different : items.getLast? ≠ some address := by
        intro same
        exact missing (List.mem_of_mem_getLast? (by simp [same]))
      simp [different,rep.unlinked address missing]
    · refine List.nodup_append.mpr ⟨rep.distinct,by simp,?_⟩
      intro old present new singleton same
      exact already (same.trans (List.mem_singleton.mp singleton) ▸ present)

/-- Appending a batch of entries keeps the existing queue first and
adds each new entry in order of its first appearance. -/
theorem Queue.enqueueAll_refines {queue : Queue} {items : List Nat} (rep : queue.Represents items)
    (entries : List Nat) :
    (entries.foldl Queue.enqueue queue).Represents
      (entries.foldl (fun items entry => if entry ∈ items then items else items ++ [entry]) items) := by
  induction entries generalizing queue items with
  | nil => exact rep
  | cons entry rest ih => exact ih (Queue.enqueue_refines rep entry)

theorem Queue.poll_empty {queue : Queue} (rep : queue.Represents []) : queue.poll = none := by
  simp [Queue.poll,rep.path.head]

theorem Queue.poll_refines {queue : Queue} {entry : Nat} {tail : List Nat}
    (rep : queue.Represents (entry :: tail)) : ∃ after, queue.poll = some (entry,after) ∧ after.Represents tail := by
  have front : queue.first = some entry := rep.path.head
  have path : Follows queue.next (queue.next entry) tail := by
    have follows : Follows queue.next (some entry) (entry :: tail) := front ▸ rep.path
    cases follows with | cons _ rest => exact rest
  let after : Queue := {
    first := queue.next entry
    last := if (queue.next entry).isNone then none else queue.last
    next := fun address => if address = entry then none else queue.next address
    queued := fun address => if address = entry then false else queue.queued address }
  obtain ⟨absent,distinct⟩ := List.nodup_cons.mp rep.distinct
  refine ⟨after,by simp [Queue.poll,front,after],⟨?_,?_,?_,?_,distinct⟩⟩
  · apply path.congr
    intro address present
    have different : address ≠ entry := fun same => absent (same ▸ present)
    simp [after,different]
  · cases tail with
    | nil => simp [after,path.head]
    | cons first later => simp [after,path.head,rep.last]
  · intro address
    by_cases removed : address = entry
    · simp [after,removed,absent]
    · simp [after,removed,rep.flags address]
  · intro address outside
    by_cases removed : address = entry
    · simp [after,removed]
    · have missing : address ∉ entry :: tail := by simp [removed,outside]
      simp [after,removed,rep.unlinked address missing]

def followsCheck (next : Nat → Option Nat) : Option Nat → List Nat → Bool
  | first,[] => first.isNone
  | first,entry :: rest => first == some entry && followsCheck next (next entry) rest

theorem followsCheck_iff (next : Nat → Option Nat) (first : Option Nat) (items : List Nat) :
    followsCheck next first items = true ↔ Follows next first items := by
  induction items generalizing first with
  | nil =>
    constructor
    · intro checked
      have empty := Option.eq_none_of_isNone checked
      subst first
      exact .nil
    · intro path
      cases path
      rfl
  | cons entry tail ih =>
    simp only [followsCheck,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨rfl,path⟩
      exact .cons entry path
    · intro path
      cases path with | cons _ rest => exact ⟨rfl,rest⟩

end Mettapedia.Machines.Storage.IntrusiveQueue
