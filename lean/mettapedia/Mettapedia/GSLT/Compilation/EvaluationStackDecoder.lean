module

public import Mettapedia.GSLT.Compilation.EvaluationSortedFrames
public import Mettapedia.GSLT.Compilation.EvaluationSourceTraversal

/-! # Reconstructing the plugged term from a whole physical continuation

The frame tag identifies its constructor and strategy stage. The authored
position table then locates the missing operand. Each successful frame read
removes one continuation entry. The input's own size bounds this traversal.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StackDecoder
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Machine)
open StrictExecution (Node Frames Sig stack)
open Mettapedia.Machines.Refocusing (Context)

def keys (spec : Spec) := spec.orders.flatMap fun row => (List.range row.positions.length).map (row.head,·)

def findFrame (n : Layout) (spec : Spec) (label : String) :=
  (keys spec).find? fun (head,stage) => n.frame head stage == label

private theorem at_stage (n : Layout) (spec : Spec) {head : String} {stage pos : Nat}
    (position : (spec.order head)[stage]? = some pos) : findFrame n spec (n.frame head stage) = some (head,stage) := by
  have present : (head,stage) ∈ keys spec := by
    cases chosen : spec.orders.find? (fun row => row.head == head) with
    | none => simp [Spec.order,chosen] at position
    | some row =>
      have name : row.head = head := eq_of_beq (List.find?_some (p := fun (v : Control.AuthoredEvaluation.Order) => v.head == head) chosen)
      have inside : stage < row.positions.length := (List.getElem?_eq_some_iff.mp (by simpa [Spec.order,chosen] using position)).1
      exact List.mem_flatMap.mpr ⟨row,List.mem_of_find?_eq_some chosen,List.mem_map.mpr ⟨stage,List.mem_range.mpr inside,by rw [name]⟩⟩
  unfold findFrame
  cases h : (keys spec).find? _ with
  | none => exact False.elim ((List.find?_eq_none.mp h) _ present (by simp))
  | some row =>
    obtain ⟨c,i⟩ := row
    have equal : n.frame c i = n.frame head stage := eq_of_beq (List.find?_some (p := fun (x : String × Nat) => n.frame x.1 x.2 == n.frame head stage) h)
    obtain ⟨rfl,rfl⟩ := SourceInventory.frame_injective n equal
    rfl

def advance (n : Layout) (s : Spec) : Pattern → Pattern → Option (Pattern × Pattern)
  | k@(.apply label _),focus =>
    (findFrame n s label).bind (fun key => resumeFrame n s key.1 key.2 k focus)
  | _,_ => none

private theorem advance_packed (n : Layout) (m : Machine) {i j : (Sig m).Kind} (f : (Sig m).Frame i j)
    (outer focus : Pattern) : advance n m.spec (packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) outer) focus = some (f.1.plug focus,outer) := by
  have atSlot : (m.spec.order f.1.con)[f.1.index]? = some f.1.before.length := f.2.1
  change (findFrame n m.spec (n.frame f.1.con f.1.index)).bind _ = _
  rw [at_stage n m.spec atSlot]
  exact resume_packed n m.spec f.1 f.2 outer focus

def loop (n : Layout) (s : Spec) (root : String) : Nat → Pattern → Pattern → Option Pattern
  | 0,_,_ => none
  | fuel+1,k,focus => if k = .apply (n.halt root) [] then some focus else
      (advance n s k focus).bind (fun q => loop n s root fuel q.2 q.1)

def unpack (n : Layout) (s : Spec) (root : String) (k focus : Pattern) := loop n s root (TermView.ofPattern.size k + 1) k focus

private theorem stack_budget (m : Machine) (n : Layout) (root : String) {i : (Sig m).Kind} (ctx : Frames m i) :
    ctx.length ≤ TermView.ofPattern.size (stack m n root ctx) := by
  induction ctx with
  | nil => exact Nat.zero_le _
  | @cons _ _ tail f ih =>
    have mem : stack m n root tail ∈ (f.1.before ++ f.1.after) ++ [stack m n root tail] := by simp
    have smaller : TermView.ofPattern.size (stack m n root tail) < TermView.ofPattern.size (packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) (stack m n root tail)) :=
      TermView.ofPattern.size_arg rfl mem
    exact Nat.succ_le_of_lt (ih.trans_lt smaller)

private theorem reconstruct (m : Machine) (n : Layout) (root : String) {i : (Sig m).Kind} (ctx : Frames m i) :
    ∀ fuel, ctx.length < fuel → ∀ focus, loop n m.spec root fuel (stack m n root ctx) focus = some (ctx.plug focus) := by
  induction ctx with
  | nil =>
    intro fuel enough focus
    cases fuel with
    | zero => omega
    | succ _ => simp [loop,stack,Context.plug]; rfl
  | @cons _ _ tail f ih =>
    intro fuel enough focus
    cases fuel with
    | zero => omega
    | succ budget =>
      let k := stack m n root tail
      let payload := packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) k
      have live : payload ≠ .apply (n.halt root) [] := by simp [payload,packFrame,SourceInventory.frame_ne_halt]
      change loop n m.spec root (budget+1) payload focus = _
      rw [loop,ite_eq_right live,show advance n m.spec payload focus = some (f.1.plug focus,k) from advance_packed n m f k focus]
      change tail.length + 1 < budget + 1 at enough
      exact ih budget (Nat.lt_of_succ_lt_succ enough) (f.1.plug focus)

theorem unpack_stack (m : Machine) (n : Layout) (root : String) {i : (Sig m).Kind} (ctx : Frames m i) (focus : Pattern) :
    unpack n m.spec root (stack m n root ctx) focus = some (ctx.plug focus) :=
  reconstruct m n root ctx _ (Nat.lt_succ_of_le (stack_budget m n root ctx)) focus

/-- Read the payload of a represented control state. Reachability and sorting
are separate requirements for classifying a terminal state. -/
def read (n : Layout) (s : Spec) (root : String) : Pattern → Option Pattern
  | .apply op [v] => if op = n.done_ root then some v else none
  | .apply _ [focus,k] => unpack n s root k focus
  | _ => none

theorem uniform (m : Machine) (n : Layout) (root : String) (q : Node m) :
    read n m.spec root ((StrictExecution.Rendering.uniform m n root).wire q) = some (Node.readback m q) := by
  cases q with
  | scanning s => cases s <;> exact unpack_stack ..
  | ready => exact unpack_stack ..
  | done v => simp [StrictExecution.Rendering.uniform,StrictExecution.Node.wire,Node.readback,value,read]

theorem sorted (m : Machine) (n : Layout) (root : String) (q : Node m) :
    read n m.spec root ((SortedExecution.rendering m n root).wire q) = some (Node.readback m q) := by
  cases q with
  | scanning s => cases s <;> exact unpack_stack ..
  | ready => exact unpack_stack ..
  | done v => simp [SortedExecution.rendering,SortedExecution.wire,Node.readback,value,read]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StackDecoder
