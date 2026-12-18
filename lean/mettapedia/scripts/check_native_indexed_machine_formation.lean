module

public import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.RuntimeBatches.MachineFormation

public section

/-! Native execution of the indexed machine formation/focus regression panel. -/

def main : IO UInt32 := do
  try
    Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.RuntimeBatches.MachineFormation.check
    return 0
  catch error =>
    IO.eprintln s!"Indexed machine formation failed: {error}"
    return 1
