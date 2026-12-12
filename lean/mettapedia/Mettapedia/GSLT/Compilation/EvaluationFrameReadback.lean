module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Reading the operands of an emitted continuation frame

A constructor's strategy stage selects a slot; the stored operands remain in
source order, including for right-to-left evaluation. The decoder reads
the outgoing continuation from the payload and fills the selected slot with
the returning value. Each frame read reconstructs the original guest context.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open AuthoredEvaluation
open Declaration (Slot)

def resumeFrame (n : Layout) (spec : Spec) (head : String) (stage : Nat)
    (payload returned : Pattern) : Option (Pattern × Pattern) := do
  let .apply label fields := payload | none
  guard (label = n.frame head stage)
  let pos ← (spec.order head)[stage]?
  let outer ← fields.getLast?
  let args := fields.dropLast
  guard (pos ≤ args.length)
  return (.apply head (args.take pos ++ returned :: args.drop pos),outer)

/-- The evaluator's position table alone locates the hole. No value or
outgoing continuation is supplied to the decoder by a typing oracle. -/
theorem resume_packed (n : Layout) (spec : Spec) (frame : Slot TermView.ofPattern)
    (licensed : Declaration.Licensed (d := spec.declaration) frame) (outer v : Pattern) :
    resumeFrame n spec frame.con frame.index (packFrame n frame.con frame.index
      (frame.before ++ frame.after) outer) v = some (frame.plug v,outer) := by
  have pos : (spec.order frame.con)[frame.index]? = some frame.before.length := licensed.1
  simp [resumeFrame,packFrame,pos,Declaration.Slot.plug,guard]

/-- At descent the generated schema erases the focused position from the
whole operand vector. Its resulting frame can be read with a different value. -/
theorem resume_erased (n : Layout) (spec : Spec) (head : String) (stage index : Nat)
    (args : List Pattern) (outer v : Pattern) (position : (spec.order head)[stage]? = some index)
    (inside : index < args.length) :
    resumeFrame n spec head stage (packFrame n head stage (args.eraseIdx index) outer) v =
      some (.apply head (args.set index v),outer) := by
  have restored {xs : List Pattern} {i : Nat} (h : i < xs.length) :
      (xs.eraseIdx i).take i ++ v :: (xs.eraseIdx i).drop i = xs.set i v := by
    induction xs generalizing i with
    | nil => simp at h
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [List.eraseIdx,List.set] using congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ h))
  have fits : index ≤ (args.eraseIdx index).length := by simp [List.length_eraseIdx,inside]; omega
  simp [resumeFrame,packFrame,position,fits,restored inside,guard]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
