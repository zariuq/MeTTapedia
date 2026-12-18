import Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification
import Mettapedia.GSLT.Dynamics.PolicyMixtureDecoding

/-!
Run the actual typed selectors over occurrence indices, then hide
all but the menu size and the bag of returned label pairs. The
decoder gets no producer or menu as an argument.
-/

open Mettapedia.GSLT.Dynamics.PolicyMixture.Decoding
open Mettapedia.Languages.MeTTa.PrimeComparisons
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration
open Mettapedia.Machines.BranchLocalNeed.NeedReference
open PolarizedNeedProviderWorkload Atlas.SelectorLiveMode

def observeMenu (menu : List Policy) (labels : List ℕ) (fuel : ℕ) : Option (List (ℕ × ℕ)) := do
  let out := MenuIdentification.executed LiveArity.Nested.api0 menu
    (labels.map fun x => cnum x) fuel
  guard (out.all isHalted)
  if menu.isEmpty || labels.isEmpty then return []
  out.mapM fun row => do
    let (a,b) ← ProviderSurface.numbers (nativeResult row)
    return (← labels[a]?, ← labels[b]?)

def exampleMenu : List Policy := [.share,.fresh,.share]

def guess (n : ℕ) (pairs : List (ℕ × ℕ)) : Option (Candidate × ℕ × ℕ) := do
  let (result,data) ← certify n pairs 0 1
  return (result, data.count 0, data.count 1)

#eval observeMenu exampleMenu [0,0,1] 0
#eval observeMenu exampleMenu [0,0,1] 100
#eval (observeMenu exampleMenu [0,0,1] 100).bind (guess 3)
#eval guess 3 [(0,1)]

#guard observeMenu exampleMenu [0,0,1] 0 == none
#guard (observeMenu exampleMenu [0,0,1] 100).bind (guess 3) == some (⟨3,2,1⟩,2,1)
#guard guess 3 [(0,1)] == none
#guard observeMenu [] [0,1] 100 == some []
#guard observeMenu exampleMenu [] 100 == some []

#check MenuIdentification.crossing
#check ProgrammedDemand.same_program
#check certify_iff
#check recovers
