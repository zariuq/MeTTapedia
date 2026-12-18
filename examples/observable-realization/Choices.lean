import Mettapedia.Languages.MeTTa.AuthoredSearchFairness
import Mettapedia.TypeTheory.ContextualMultiplicity
import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement

/-!
Run the authored search, compare a count-only higher-order caller,
and contrast isolated alternatives with a shared job.
-/

namespace Choices

open Mettapedia.Languages.MeTTa
open MeTTaAuthoredProgramExecution.Search
open MeTTaFiniteRevisionedKernel.AuthoredActivation.AtomCommands.Conditional.ExpansionBoundary
open AuthoredSearchFairness.Recursion

def searchAt (ticks : ℕ) :=
  run environment askDone ticks (start askDone)

def survey (ticks : ℕ) :=
  let now := searchAt ticks
  (ticks, now.events.map (fun e => target e.value), complete now)

#eval [0,16,32,64,96].map survey
#guard survey 32 = (32, [], false)
#guard survey 64 = (64, [some a], false)
#guard survey 96 = (96, [some a, some a], false)
#guard (searchAt 96).events.map (·.value) =
  [Observation.found (AuthoredSearchFairness.Recursion.result 0),
   Observation.found (AuthoredSearchFairness.Recursion.result 1)]

section Callback
open Mettapedia.TypeTheory.ContextualDependentSequencing.Examples
open Mettapedia.TypeTheory.ContextualMultiplicity
open Mettapedia.TypeTheory.ContextualMultiplicity.Examples
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

def counts (p : Program Bool Bool Nat) :=
  ((runWorlds p false).map (fun w => (w.answer, w.state)),
   (runWorlds (resume allState p agrees) false).length)

#eval (counts indices, counts crossed)
#guard (counts indices).2 = 4
#guard (counts crossed).2 = 2
end Callback

section Commit
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Controls

def both := [takeOne, takeTwo]
def trials := (worlds here {0} both).map answerOf
def live := (scheduled here {0} both).map answerOf
def reversed := (scheduled here {0} both.reverse).map answerOf

#eval (trials, live, reversed)
#guard (trials, live, reversed) = ([1, 2], [1], [2])

#check Settlement.Examples.two_possible
#check Settlement.Examples.same_endings
#check Settlement.Examples.settlement_differs
end Commit

end Choices
