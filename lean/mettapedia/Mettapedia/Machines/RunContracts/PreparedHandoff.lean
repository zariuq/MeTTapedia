module

public import Mettapedia.Machines.RegisterReadback
public import Mettapedia.Machines.SourceAccounting
public import Mettapedia.Machines.RunContracts.Completion

/-! A physical pause retains both the source ledger and the reached frame.
Register readback supplies the caller's primitive interpretation at that
boundary. Completion belongs to the consumer's declared demand. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RunContracts.PreparedHandoff

open Mettapedia.Machines
open RegisterCode SourceAccounting

/-- View the result of a portable interval through the ordinary register
executor after a physical pause. The two slices retain the exact source
residual, receipt trace and debit because the source refinement observes
all three. The representation change takes place after that accounting. -/
theorem pause_readback {V W L O P H : Type} {load : V → W}
    {encoded : Sem V L O P H} {ordinary : Sem W L O P H}
    {callEncoded : H → List V → Option V} {callOrdinary : H → List W → Option W}
    (checked : RegisterReadback.Primitives load encoded ordinary callEncoded callOrdinary)
    (code : List (Instr L O P H)) (maximum first later : Nat)
    (state : Compiled (Regs V)) (inRange : state.purse.spent + state.purse.remaining ≤ maximum) :
    let earlier := (compiledCore maximum).runSlice first state
    let retained := (compiledCore maximum).runSlice later earlier.1
    let source := sourceCore.runSlice (first + later) (decode state)
    source.1 = decode retained.1 ∧
      source.2 = earlier.2 + retained.2 ∧
      exec ordinary callOrdinary code (RegisterReadback.frame load source.1.world) =
        (exec encoded callEncoded code retained.1.world).map (RegisterReadback.outcome load) := by
  dsimp only
  have accounting := slice_refines maximum (first + later) state inRange
  rw [split_resume maximum first later state] at accounting
  dsimp only at accounting
  refine ⟨accounting.1, accounting.2, ?_⟩
  rw [accounting.1]
  exact RegisterReadback.exec_exact checked code _

/-- Delivering a deliberately selected firing completes that occurrence
request. The same receipt cannot justify exhaustive enumeration. -/
theorem selected_firing_completes_only_its_demand {A : Type} (firing : A) :
    Completion.ObservationComplete (.prefix 1) [firing]
      (.demandSatisfied : Completion.ProducerStop Unit Unit) ∧
    ¬ Completion.ObservationComplete .exhaustive [firing]
      (.demandSatisfied : Completion.ProducerStop Unit Unit) := by
  refine ⟨.satisfied 1 [firing] rfl, ?_⟩
  intro closed
  cases closed

/-- Source interruption leaves every completion demand outstanding. -/
theorem interruption_is_incomplete {State Fault A : Type} (demand : Completion.Demand)
    (observed : List A) (reason : ResourceInterruption) :
    ¬ Completion.ObservationComplete demand observed
      (.observed (.interrupted reason) : Completion.ProducerStop State Fault) := by
  intro complete
  cases complete

#print axioms pause_readback
#print axioms selected_firing_completes_only_its_demand
#print axioms interruption_is_incomplete

end Mettapedia.Machines.RunContracts.PreparedHandoff
