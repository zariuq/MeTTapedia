import Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers

/-!
Run two enumerations of ultimately silent streams. Each finite experiment
keeps one input across all its questions. A query about permanent silence
is evaluated only from the known description of an example, not by timeout.
-/

namespace FiniteExperiments

open Mettapedia.Logic.Metaphysics.Ultrainfinite
open JointObservation Search Sequencing
open Synthesis.Examples (bit)

def showBits (d : ℕ) (x : JointObservation.Tape) : List Bool :=
  (List.range d).map x

def panel (scan : ℕ → JointObservation.Tape) (d : ℕ) :=
  (List.range (2^d)).map (fun i => showBits d (scan i))

#eval (panel bits 3, panel positive 3)
#guard (panel bits 4).toFinset = (panel positive 4).toFinset

def vote (i : ℕ) := (reply (code i) false,reply (code i) true)

#eval (vote 0, vote 8)
#guard vote 0 = (true,true)
#guard vote 8 = (false,true)
#guard (listen 0 3).run (bits 0) = none
#guard (listen 0 3).run (bits 8) = none

open Sequencing.Example

def crossCheck (i j : ℕ) :=
  let check := reject (bit i) (confirm j) disagrees
  let (result,count) : Synthesis.Sparse.Attempt := Synthesis.Sparse.search check (fun _ => none)
  (count, Option.map (fun x : JointObservation.Tape => (x i,x j)) result)

#eval (crossCheck 1000000 1000000, crossCheck 1000000 7)
#guard (crossCheck 1000000 1000000).2 = none
#guard (crossCheck 1000000 7).2 = some (true,false)

open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer

/-- Turn the decision tree into a typed term, then invoke its compiled
dialogue. The numerical answer 1 means a positive first reply and a negative confirmation. -/
def checkProgram (i j : ℕ) :=
  reify ((reject (bit i) (confirm j) disagrees).bind
    fun b => .answer (if b then 0 else 1))

#eval (compile (checkProgram 0 1)).run (bits 1)
#eval (compile (checkProgram 0 0)).run (bits 1)
#guard (compile (checkProgram 0 1)).run (bits 1) = 1
#guard (compile (checkProgram 0 0)).run (bits 1) = 0

#check Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers.operational
#check Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers.judgment

end FiniteExperiments
