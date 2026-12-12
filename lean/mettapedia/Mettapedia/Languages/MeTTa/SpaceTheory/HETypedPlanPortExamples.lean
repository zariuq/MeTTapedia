module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.StructuralArguments
public import Mettapedia.Languages.MeTTa.SpaceTheory.HENativeTransformExamples

/-! The same typed `(f)` operand as the HE structural-call example is held at machine entry. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.StructuralArguments (fCall)
open Mettapedia.Languages.MeTTa.HE.KindArgumentCode (hold)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (environment World)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeTransformExamples (code)

def initialWorld : World := fun _ => []

def operand : HEAtomEntry.Request := ⟨[], [], Entry.Value.ofAtom fCall, Atom.expressionType, Frame.empty⟩

theorem read_operand : (operand.read .unmarked).erase = fCall := by
  simp only [operand, HEAtomEntry.Request.read, Frame.read_empty, Entry.Value.erase_ofAtom]

theorem at_its_metatype : hold (operand.read .unmarked).erase operand.expected = true := by
  rw [read_operand]
  decide +kernel

theorem exact_structural_port (reply : Expr) :
    HEAtomOnTransform.operations code environment .unmarked (.deliver : HEAtomOnTransform.Branch).port
      (HEAtomOnTransform.arguments code .deliver operand initialWorld true) reply ↔
    reply = HEAtomOnTransform.replyData .unmarked operand .deliver := by
  have ready : structuralReplies .unmarked .deliver operand = some [HEAtomOnTransform.replyData .unmarked operand .deliver] := by
    simp only [structuralReplies, at_its_metatype, ite_true]
  exact (structural_exact code environment .unmarked .deliver operand initialWorld true reply ready).symm.trans List.mem_singleton

theorem structural_entry_is_not_type_search : structuralReplies .unmarked .cast operand = some [] := by
  simp [structuralReplies, at_its_metatype]

theorem inferred_entry_is_not_an_empty_structural_result :
    structuralReplies .unmarked .cast { operand with expected := .symbol "Number" } = none := by
  have miss : hold (operand.read .unmarked).erase (.symbol "Number") = false := by
    rw [read_operand]
    decide +kernel
  change (if hold (operand.read .unmarked).erase (.symbol "Number") then _ else none) = none
  simp [miss]

theorem delivered_value_is_the_original (reply : Expr)
    (accepted : HEAtomOnTransform.operations code environment .unmarked (.deliver : HEAtomOnTransform.Branch).port
      (HEAtomOnTransform.arguments code .deliver operand initialWorld true) reply) :
    reply = HEAtomOnTransform.replyData .unmarked operand .deliver ∧ (operand.read .unmarked).erase = fCall :=
  ⟨(exact_structural_port reply).mp accepted, read_operand⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts.Examples
