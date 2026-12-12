module

public import Mettapedia.Languages.MeTTa.HE.RecursiveMachine

/-! The source observation of a world and a continuation is independent of its lowering. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EvaluationObservations

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (worldObserve)

structure HEView where
  published : List Result
  finished : Bool

def heView {Context World : Type} (state : WorldConfiguration Context World) : HEView :=
  ⟨state.emitted, (worldObserve state).isSome⟩

def heEmit (a b : HEView) : List Result := b.published.drop a.published.length

end Mettapedia.Languages.MeTTa.SpaceTheory.EvaluationObservations
