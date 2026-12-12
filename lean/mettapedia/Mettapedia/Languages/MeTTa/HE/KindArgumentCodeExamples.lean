module

public import Mettapedia.Languages.MeTTa.HE.KindArgumentCode
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.StructuralArguments

/-! An actual HE structural call keeps its operand despite an incompatible inferred type. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.KindArgumentCode.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (BindingFrame FrameResult EvalRel)
open Spec.Eval.StructuralArguments (annotatedProgram noGrounded consCall consType fCall annotated_argument_is_held)
open Mettapedia.Machines.ReadOnlyQuery (run)

def historical := TypeCheckDepth.functionQuery consCall consType Atom.undefinedType annotatedProgram Bindings.empty

def kind := function consCall consType Atom.undefinedType annotatedProgram Bindings.empty (rawTypeLookup annotatedProgram)

theorem executable_admits_structural_call : (run (evalMatch 12) kind).answer = .inr [Bindings.empty] := by
  decide +kernel

def isRejected : Sum (List Atom) (List Bindings) → Bool
  | .inl _ => true
  | .inr _ => false

theorem historical_asks_for_the_declared_type : isRejected (run (evalMatch 12) historical).answer = true := by
  decide +kernel

theorem inferred_number_still_needs_a_query : hold fCall (.symbol "Number") = false := rfl

/-- The checker licenses the call, and the HE evaluator observes the literal operand `(f)`,
not the result of running its definition. -/
theorem check_and_evaluate_structural_call :
    (run (evalMatch 12) kind).answer = .inr [Bindings.empty] ∧
      ∀ result : FrameResult,
        EvalRel annotatedProgram noGrounded [] consCall Atom.undefinedType
          (BindingFrame.historical Bindings.empty) result ↔
        result = (.expression [.symbol "x", .symbol "f"], BindingFrame.historical Bindings.empty) :=
  ⟨executable_admits_structural_call, annotated_argument_is_held⟩

end Mettapedia.Languages.MeTTa.HE.KindArgumentCode.Examples
