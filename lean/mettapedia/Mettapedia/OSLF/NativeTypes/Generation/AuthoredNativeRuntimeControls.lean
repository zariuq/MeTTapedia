module

public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ConstructorsLambda
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ResponsesLambda
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ProjectionsLambda
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ConstructorsMachine
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ResponsesMachine
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ProjectionsMachine
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ConstructorsLetCase
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ResponsesLetCase
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.ProjectionsLetCase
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
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.CubeCoverage
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.Vocabulary
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.Answers
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.PrimaryReceipts
public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.AdditionalReceipts

/-!
# Complete bounded runtime controls for authored native generation

Every imported control executes assertions through the same public installation.
The finite registry covers each original fixture and every scheduled cube slice.
The runtime coverage control compares the concatenated slices with the generated
catalogue, refusing any future catalogue that cannot fit the schedule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls

open Mettapedia.OSLF.NativeTypes.Generation.AuthoredPipeline.Controls

def constructorFixtureIndices : List Nat :=
  [ConstructorsLambda.fixtureIndex, ConstructorsMachine.fixtureIndex, ConstructorsLetCase.fixtureIndex]

def responseFixtureIndices : List Nat :=
  [ResponsesLambda.fixtureIndex, ResponsesMachine.fixtureIndex, ResponsesLetCase.fixtureIndex]

def projectionFixtureIndices : List Nat :=
  [ProjectionsLambda.fixtureIndex, ProjectionsMachine.fixtureIndex, ProjectionsLetCase.fixtureIndex]

def cubeIndices : List Nat :=
  [CubeBatch00.batchIndex,
   CubeBatch01.batchIndex,
   CubeBatch02.batchIndex,
   CubeBatch03.batchIndex,
   CubeBatch04.batchIndex,
   CubeBatch05.batchIndex,
   CubeBatch06.batchIndex,
   CubeBatch07.batchIndex,
   CubeBatch08.batchIndex,
   CubeBatch09.batchIndex,
   CubeBatch10.batchIndex,
   CubeBatch11.batchIndex,
   CubeBatch12.batchIndex,
   CubeBatch13.batchIndex,
   CubeBatch14.batchIndex,
   CubeBatch15.batchIndex,
   CubeBatch16.batchIndex,
   CubeBatch17.batchIndex,
   CubeBatch18.batchIndex,
   CubeBatch19.batchIndex]

theorem constructors_complete : constructorFixtureIndices = List.range fixtures.length := by decide

theorem responses_complete : responseFixtureIndices = List.range fixtures.length := by decide

theorem projections_complete : projectionFixtureIndices = List.range fixtures.length := by decide

theorem cube_batches_complete : cubeIndices = cubeBatchIndices := by decide

end Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls
