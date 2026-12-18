import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveRestoration

/-!
Choose methods, stop, and only then present two candidate articles.
Each answer contains a submitted identity eliminator and a witness.
Compare what the checker, term observer, verdict reader and accounting
observe. This example runs the model's machine, not external services.
-/

open CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId Presentation CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.Languages.MeTTa.PrimeComparisons
open DependentMotiveDemand (openMotive)
open ReviewImplementation (World authority)
open ScopedMotiveReview (good bad revised decision State)
open LiveMotiveHandoff
open Mettapedia.Machines.BranchLocalNeed
open ScopedActionTrace.Handoff (charges)

def choose (ps : Menu) (fuel : ℕ) :=
  startMenu (a := 6) (b := 6) ids authority ps fuel

def submitted (x : Tower.Tm 6) : Option (Bool × Bool) := do
  let .pair term (.pair verdict (.refl proof)) := x | none
  guard (term = proof)
  let expanded := ZFSetOpenMotiveReplay.expanded
  guard (term = ZFSetOpenMotiveReplay.source ∨ term = expanded)
  guard (verdict = decision true ∨ verdict = decision false)
  return (decide (term = expanded),decide (verdict = decision true))

def readRow (s : State 6) : Option ((Bool × Bool) × (Bool × Bool)) := do
  let some ⟨x,_⟩ := ScopedActionTrace.inspect s | none
  let .pair a b := x | none
  guard (MaterialReviewReplay.recover x).isSome
  let (i,u) ← submitted a
  let (j,v) ← submitted b
  return ((i,j),(u,v))

def applyTable (held : List (State 6)) (w : World) := do
  let ss ← runLater openMotive good bad (𝟙 _) w held 180
  guard (ss.all NeedReference.isHalted)
  let pairs ← ss.mapM readRow
  return (pairs.map Prod.fst,pairs.map Prod.snd,charges ss)

def doubleShare := choose [.share,.share] 40
def singleFresh := choose [.fresh] 40
def mixedMenu := choose [.share,.fresh] 40

#eval applyTable doubleShare authority
#eval applyTable singleFresh authority
#eval applyTable doubleShare revised
#eval applyTable singleFresh revised
#eval applyTable mixedMenu revised

def diagonal := [(false,false),(true,true)]
def allPairs := [(false,false),(false,true),(true,false),(true,true)]
def noApprovals (n : ℕ) := List.replicate n (false,false)

#guard applyTable (choose [.share] 0) authority == none
#guard applyTable (choose [] 0) authority == some ([],[],0)
#guard applyTable doubleShare authority ==
  some (diagonal ++ diagonal,[(true,true),(false,false),(true,true),(false,false)],4)
#guard applyTable singleFresh authority ==
  some (allPairs,[(true,true),(true,false),(false,true),(false,false)],6)
#guard applyTable doubleShare revised == some (diagonal ++ diagonal,noApprovals 4,4)
#guard applyTable singleFresh revised == some (allPairs,noApprovals 4,6)
#guard applyTable mixedMenu revised == some (diagonal ++ allPairs,noApprovals 6,8)

#check LiveMotiveComparison.joined
#check LiveMotiveObservers.reconstruct
#check LiveMotiveObservers.witness

-- Two possible Share names, one possible Fresh name.
open LiveMotiveRestoration (recoverCell)

#eval [0,2,4,6,7,8].map (recoverCell 2 1)
#guard recoverCell 2 1 4 == none
#guard recoverCell 2 1 7 == none
#guard recoverCell 2 1 8 == some (8,10)
#check LiveMotiveRestoration.restoration_iff
#check LiveMotiveRestoration.recovered_iff
#eval [4,7,8].map (LiveMotiveRestoration.diagnose 2 1)
#check LiveMotiveRestoration.diagnoses
