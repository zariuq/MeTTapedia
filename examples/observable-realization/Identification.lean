import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity

/-!
Run from the Lean project after building the import. The first
experiment counts states; the second runs the actual polarized
frontier with a live revision at its second demand.
-/

open Mettapedia.Computability.SquareExperiments
open Mettapedia.GSLT.Dynamics.DemandIdentification
open Mettapedia.Languages.MeTTa.PrimeComparisons
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration
open Mettapedia.Machines.BranchLocalNeed.NeedReference

#eval [2,4,16,256].map bit
#eval [0,1,2,3,4,5,6,27,28,29].map fun m => (m,memory m)

open StrategyReadTimes LiveArity LiveArity.Nested
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.PolarizedNeedProviderWorkload

def inspectRevision (a b : Nat) :=
  let out := resume (symbol "old") (List.replicate a (csym "red")) (List.replicate b (csym "blue")) 90
  (out.all isHalted, out.length, (visible out).card, out.map fun s =>
    match nativeResult s with
    | some (.pair x t) => (readName x,(atPair (List.replicate a (csym "red"))
        (List.replicate b (csym "blue")) t).isSome)
    | _ => (none,false))

#eval inspectRevision 1 1
#eval inspectRevision 2 3
#eval inspectRevision 0 3
#check ScopedDemand.cross_cost
#check LiveArity.no_answer_only
#check LiveArity.Nested.revised
#check LiveArity.Nested.direct
