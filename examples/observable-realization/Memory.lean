import Mettapedia.Languages.MeTTa.PrimeComparisons.DemandMemory
import Mettapedia.Languages.MeTTa.PrimeComparisons.IterationPerspectives

/-!
Run from the Lean project. These are the functions used by the
proofs; a state count is not an instruction count.
-/

open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC
open ProofByReflection IterationNormalForms
open Mettapedia.Languages.MeTTa.PrimeComparisons
open Mettapedia.GSLT.Dynamics DemandIdentification
open Mettapedia.Machines.BranchLocalNeed.NeedReference

-- Distinct beta readings, identical behavior. The third term is addition.
#eval [Iteration.identity,numeral 1,twoPlusTwo].map classify
#eval [Iteration.identity,numeral 1,twoPlusTwo].map Iteration.length

-- Run a normalized spine. The original unreduced application is not the answer.
open NativeTransformIteration TowerDTT
#eval execute Nat.succ 0 (eraseTerm (applied twoPlusTwo))
#eval execute Nat.succ 0 (eraseTerm (Normalization.normalize (applied twoPlusTwo)).normalForm)

-- A bounded observer agrees, yet the extra count bit differs.
open Mettapedia.Computability.FiniteIteration (compress)
#eval [61,3781].map (fun n => (n,compress 4 n,bit n))

-- All runs use the same total data service. Compare the lengths of
-- committed frontiers at a fixed fuel; a zero-count marker is explicit.
open DemandMemory
def trials (n : ℕ) :=
  [EffectfulDemandAgreement.Strategy.eager,.lazy,.resample].map (fun s =>
    let out := DemandMemory.run (fun _ x => .value x) s n 150
    (out.all isHalted, out.length))

#eval [0,1,2,4].map trials
#check DemandMemory.identification
#check DemandMemory.named
#check DemandMemory.minimal
#check Exchangeable.three_labels
#check NativeTransformIteration.realized_iff
#check IterationPerspectives.programs
