module

public import Mettapedia.Machines.Storage.IntrusiveQueue

/-! # Checking the agenda encoded by a captured queue

The array records the captured successor links and membership flags. The check compares their
linked FIFO to the agenda of pending calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.NativeTable

open Mettapedia.Machines.Storage.IntrusiveQueue

structure Link where
  next : Option Nat := none
  queued : Bool := false

structure QueueLayout where
  first : Option Nat
  last : Option Nat
  links : Array Link

def QueueLayout.queue (layout : QueueLayout) : Queue :=
  ⟨layout.first,layout.last,fun index => (layout.links[index]?.getD {}).next,
    fun index => (layout.links[index]?.getD {}).queued⟩

/-- Certify a finite capture of the actual first pointer, last pointer,
next pointers and queued flags against the logical agenda. -/
def QueueLayout.verify (layout : QueueLayout) (items : List Nat) :
    Except String (PLift (layout.queue.Represents items)) := do
  if path : followsCheck layout.queue.next layout.first items = true then
    if final : layout.last = items.getLast? then
      if distinct : items.Nodup then
        if width : ∀ entry ∈ items, entry < layout.links.size then
          if fields : ∀ slot : Fin layout.links.size, layout.queue.queued slot = decide ((slot : Nat) ∈ items) ∧
              ((slot : Nat) ∉ items → layout.queue.next slot = none) then
            have missing (slot : Nat) (outside : ¬ slot < layout.links.size) : layout.links[slot]? = none :=
              Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)
            return ⟨{
              path := (followsCheck_iff ..).mp path
              last := final
              flags := by
                intro slot
                by_cases inside : slot < layout.links.size
                · exact (fields ⟨slot,inside⟩).1
                · have absent : slot ∉ items := fun present => inside (width slot present)
                  simp [QueueLayout.queue,missing slot inside,absent]
              unlinked := by
                intro slot absent
                by_cases inside : slot < layout.links.size
                · exact (fields ⟨slot,inside⟩).2 absent
                · simp [QueueLayout.queue,missing slot inside]
              distinct := distinct }⟩
          else throw "native entry flags or unqueued links disagree with the recorded agenda"
        else throw "native agenda refers outside the captured entry vector"
      else throw "native agenda would visit an entry twice"
    else throw "native tail pointer disagrees with the recorded agenda"
  else throw "native links disagree with the recorded agenda"

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.NativeTable
