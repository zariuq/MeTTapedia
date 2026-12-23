module

public import Mettapedia.Validation.Lean.PeTTa.DeferredReuse

/-!
# PeTTa image calls and the shared node table

Every successful close in the ordinary evaluator certifies a
deferred result. Opening the existing body at a fresh local and then
re-closing it recovers the original node number, including when
either call hits a previously retained image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Abstraction (Slot)

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Program)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Mettapedia.Languages.MeTTa.PeTTa.Serial (Invokes)

variable {h j : Heap} {x : Tree} {i out : Nat} {b : Build} {p : Program}
    {s mid t : State} {value body : Atom} {v : Slot} {xs : List Slot}

theorem close_call (code : Closing.Code p) (memory : Memory p substitution s h)
    (target : Read h.nodes v.id v.tree) (source : Read h.nodes i x) (ok : Represents b x)
    (call : Invokes p s "kernel:image" [closeOp v.level v.id,number i] t [value]) :
    ∃ j out, Growth p substitution s h t j ∧ value = number out ∧
      Read j.nodes out (atSlots b [v]) ∧
      Entry j.nodes i (Frame.empty.enter [key v]) out := by
  obtain ⟨j,o,grow,rfl,form⟩ := code.image memory target source call
  have read : Read j.nodes o (atSlots b [v]) := by
    rw [ok.immediate]
    exact form
  exact ⟨j,o,grow,rfl,read,x,b,source.more grow.nodes,ok,read⟩

theorem repeated_close (code : Closing.Code p) (memory : Memory p substitution s h)
    (target : Read h.nodes v.id v.tree) (source : Read h.nodes i x) (small : x.extent ≤ 0)
    (old : Entry h.nodes i (Frame.empty.enter [key v]) out)
    (call : Invokes p s "kernel:image" [closeOp v.level v.id,number i] t [value]) :
    value = number out ∧ ∃ j, Growth p substitution s h t j := by
  obtain ⟨j,o,grow,rfl,read,_⟩ := close_call code memory target source (delay_ok small) call
  have retained := (old.more grow.nodes).read grow.memory.toStore (source.more grow.nodes)
    (delay_ok small) (Frame.from_names _)
  exact ⟨congrArg number (read.shared retained grow.memory.toStore),_,grow⟩

theorem opening_entry (code : Opening.Code p) (memory : Memory p substitution s h)
    (args : Opening.Present h.nodes (xs.map Slot.ref)) (source : Read h.nodes i x)
    (distinct : (xs.map key).Nodup) (fresh : ∀ v ∈ xs, x.localBound ≤ v.level)
    (call : Invokes p s "kernel:open" [number i,.expression (Opening.refs (xs.map Slot.ref))]
      t [value]) :
    ∃ j o, Growth p substitution s h t j ∧ value = number o ∧
      Entry j.nodes o (Frame.empty.enter (xs.map key)) i := by
  obtain ⟨j,grow,o,y,rfl,result,read⟩ := code.run memory args source call
  rw [show Opening.values (xs.map Slot.ref) = xs.map Slot.tree by
      rw [Opening.values,List.map_map];rfl] at result
  have cover : x.extent ≤ 0 + xs.length := by
    have exactSize := (opens x 0 (xs.map Slot.tree)).mp (by rw [result];rfl)
    simpa using exactSize
  obtain ⟨same,small⟩ := opened_reclosed cover distinct fresh result
  refine ⟨j,o,grow,rfl,y,delay 0 y,read,delay_ok small,?_⟩
  change Read j.nodes i (atSlots (delay 0 y) xs)
  rw [(delay_ok small).immediate,same]
  exact source.more grow.nodes

theorem open_then_close (opening : Opening.Code p) (closing : Closing.Code p)
    (memory : Memory p substitution s h) (target : Read h.nodes v.id v.tree)
    (source : Read h.nodes i x) (fresh : x.localBound ≤ v.level)
    (first : Invokes p s "kernel:open" [number i,.expression [number v.id]] mid [body])
    (second : Invokes p mid "kernel:image" [closeOp v.level v.id,body] t [value]) :
    value = number i ∧ ∃ j, Growth p substitution s h t j := by
  have present : Opening.Present h.nodes ([v].map Slot.ref) := by
    intro entry found
    obtain rfl := List.mem_singleton.mp found
    exact target
  obtain ⟨j,o,grow,rfl,old⟩ := opening_entry opening memory present source (by simp)
    (by simpa using fresh) first
  obtain ⟨y,b,read,ok,result⟩ := old
  obtain ⟨next,other,more,rfl,now,_⟩ := close_call closing grow.memory
    (target.more grow.nodes) read ok second
  exact ⟨congrArg number (now.shared (result.more more.nodes) more.memory.toStore),
    _,grow.trans more⟩

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

