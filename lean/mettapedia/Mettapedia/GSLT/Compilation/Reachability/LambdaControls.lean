module

public import Mettapedia.GSLT.Compilation.Reachability.Lambda
public import Mettapedia.OSLF.NativeTypes.Instances.Lambda.Controls

/-!
# Reduction below a binder, and a loop

The two inner lambdas discard different variables. Only one result
avoids capture. Disabling the binder rule changes which state is quiet.
A closed self-loop, on the other hand, has no quiet state at all.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Lambda.Controls

open Mettapedia.OSLF.Binding LambdaContextualRung LambdaScopedAuthoringComparison
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.OSLF.NativeTypes.Instances.Lambda.Controls
  (captureSource captureTarget capturedIncorrectly omegaTerm)

def full := reader RelationEnv.empty {}
def weak := reader RelationEnv.empty {lamCong := false}
def start := lamT captureSource
def expected := lamT captureTarget
def captured := lamT capturedIncorrectly

/-- λx. (λy. λz. y) x → λx. λz. x -/
theorem avoiding :
    status (full.evaluate 6 2 (encodeTerm start)) true = .complete ∧
    (full.evaluate 6 2 (encodeTerm start)).forms = [encodeTerm expected] := by
  decide +kernel

theorem no_capture :
    ¬ (referenceStructure RelationEnv.empty
        (Mettapedia.OSLF.NativeTypes.Instances.Lambda.ReferenceAgreement.selectedLanguage {})).sat
      Env.closed (normalForm (encodeTerm captured)) (encodeTerm start) := by
  rw [← full.decides (LambdaReading.encode_state start) avoiding.1 (LambdaReading.encode_state captured),
      avoiding.2, List.mem_singleton]
  decide +kernel

theorem outside :
    status (weak.evaluate 6 1 (encodeTerm start)) true = .complete ∧
    (weak.evaluate 6 1 (encodeTerm start)).forms = [encodeTerm start] := by
  decide +kernel

theorem not_enough :
    status (full.evaluate 0 1 (encodeTerm start)) true = .waiting ∧
    (full.evaluate 0 1 (encodeTerm start)).forms = [] := by
  decide +kernel

theorem cycle :
    status (full.evaluate 6 1 (encodeTerm omegaTerm)) true = .complete ∧
    (full.evaluate 6 1 (encodeTerm omegaTerm)).forms = [] := by
  decide +kernel

end Mettapedia.GSLT.Compilation.Reachability.Lambda.Controls
