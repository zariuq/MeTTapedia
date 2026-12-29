module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePanel
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# All admissible schedules of the two received policies

The six shuffles appear separately for each of the two accepted
allocations of the guard occurrences. Reading the actual receiving
event addresses recovers the submitted order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Panel

open Origin (Position Request)

def schedules :=
  [[lead,lead,alternate,alternate],[lead,alternate,lead,alternate],
   [lead,alternate,alternate,lead],[alternate,lead,lead,alternate],
   [alternate,lead,alternate,lead],[alternate,alternate,lead,lead]]

def expected := schedules.map (Request.mk 0) ++ schedules.map (Request.mk 2)

def tracks := output.map fun pair =>
  (pair.1,(word pair.2.val).map fun e => e.place.flatMap Origin.indices)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem schedule_test : tracks = expected.map (fun k => (k,k.order)) := by
  kernel_reflexivity

theorem reached : output.map Prod.fst = expected := by
  have eq := congrArg (List.map Prod.fst) schedule_test
  rw [tracks,List.map_map,List.map_map] at eq
  exact eq.trans (List.map_id _)

end Panel

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
