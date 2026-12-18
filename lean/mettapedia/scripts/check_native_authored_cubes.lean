module

public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch00
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch01
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch02
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch03
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch04
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch05
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch06
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch07
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch08
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch09
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch10
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch11
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch12
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch13
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch14
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch15
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch16
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch17
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch18
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeBatch19

public section

/-! Compiled execution of the complete authored native cube regression schedule. -/

open Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls

private def scheduledActions : List (Nat × IO Unit) :=
  [(CubeBatch00.batchIndex, CubeBatch00.check),
   (CubeBatch01.batchIndex, CubeBatch01.check),
   (CubeBatch02.batchIndex, CubeBatch02.check),
   (CubeBatch03.batchIndex, CubeBatch03.check),
   (CubeBatch04.batchIndex, CubeBatch04.check),
   (CubeBatch05.batchIndex, CubeBatch05.check),
   (CubeBatch06.batchIndex, CubeBatch06.check),
   (CubeBatch07.batchIndex, CubeBatch07.check),
   (CubeBatch08.batchIndex, CubeBatch08.check),
   (CubeBatch09.batchIndex, CubeBatch09.check),
   (CubeBatch10.batchIndex, CubeBatch10.check),
   (CubeBatch11.batchIndex, CubeBatch11.check),
   (CubeBatch12.batchIndex, CubeBatch12.check),
   (CubeBatch13.batchIndex, CubeBatch13.check),
   (CubeBatch14.batchIndex, CubeBatch14.check),
   (CubeBatch15.batchIndex, CubeBatch15.check),
   (CubeBatch16.batchIndex, CubeBatch16.check),
   (CubeBatch17.batchIndex, CubeBatch17.check),
   (CubeBatch18.batchIndex, CubeBatch18.check),
   (CubeBatch19.batchIndex, CubeBatch19.check)]

def main : IO UInt32 := do
  try
    if scheduledActions.map Prod.fst !=
        Mettapedia.OSLF.NativeTypes.Generation.AuthoredPipeline.Controls.cubeBatchIndices then
      throw (IO.userError "Authored cube runtime batch schedule is incomplete or reordered")
    for (_, action) in scheduledActions do
      action
    IO.println s!"Authored cube runtime: {scheduledActions.length} batches passed"
    return 0
  catch error =>
    IO.eprintln s!"Authored cube runtime failed: {error}"
    return 1
