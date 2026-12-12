module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedProjectionVisit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionProbeTradeoff
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCopyTariff

/-! # Controls for write optimality, refusal and copy/index work -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCostControls
open ProjectionMoveCost (Op run)
open ProjectionMerge (align)
open CheckedProjectionVisit (applyMany)
open NativeProviderContracts.ProjectionMove (Projection readSyncedRows)
open Mettapedia.Algorithms.Compression.CompactDag
open RoundPrefixView (empty)
open RoundPrefixCost (Probe)
open ProjectionProbeTradeoff (Batch)

def yes : CheckedProjectionVisit.Writer Nat := fun xs op =>
  match op with
  | .add a => (true,a::xs)
  | .remove a => if a ∈ xs then (true,xs.erase a) else (false,xs)

/-- The failed backing projection here is intentionally left unusable. -/
def late : CheckedProjectionVisit.Writer Nat := fun xs op =>
  if op = .add 2 then (false,[99]) else yes xs op

theorem refusal_does_not_authorize_a_partial_read :
    let source : Projection Nat := ⟨[0,1],1,true⟩
    let es := ProjectionMergeOptimal.expand (align [(0,1),(1,1)] [(1,1),(2,1),(3,1)])
    let out := applyMany id late source es
    es = [.remove 0,.add 2,.add 3] ∧ out.valid = false ∧ out.published = [99] ∧
      readSyncedRows out [1,2,3] = [1,2,3] := by decide_cbv

theorem rebuilding_can_waste_paired_writes :
    let detour : List (Op Nat) := [.remove 1,.add 1,.remove 0,.add 2]
    let sparse := ProjectionMergeOptimal.expand (align [(0,1),(1,2)] [(1,2),(2,1)])
    let w := fun n : Nat => if n = 1 then 7 else 1
    run ({0,1,1} : Multiset Nat) detour = some {1,1,2} ∧
      run ({0,1,1} : Multiset Nat) sparse = some {1,1,2} ∧
      ProjectionMoveCost.cost w w detour = 16 ∧ ProjectionMoveCost.cost w w sparse = 2 := by decide_cbv

theorem huge_unchanged_population_is_not_a_write :
    let rs := align [(0,10^12),(2,3)] [(0,10^12),(2,1)]
    rs.length = 2 ∧ ProjectionVisitCost.price (fun _ => 1) (fun _ => 1) rs = 2 := by decide_cbv

def key (x : Nat) : Option (Fin 2) := some ⟨x%2,Nat.mod_lt _ (by decide)⟩
def demand (k : Fin 2) (overhead : Nat) : Probe Nat Nat 2 :=
  ⟨empty,some k,fun _ => 5,fun _ => 1,0,overhead⟩
def visit (ps : List (Probe Nat Nat 2)) : Batch Nat Nat 2 :=
  ⟨[(10,0),(11,1),(12,3)],[(0,1),(1,1),(3,1)],by decide_cbv,ps,1,1⟩

theorem scan_and_index_both_earn_a_place :
    let w := fun _ : Nat => 1
    let cheap := visit [demand 0 1]
    let costly := visit [demand 1 12]
    ProjectionProbeTradeoff.projectionCost key w w [] [cheap] = 13 ∧ ProjectionProbeTradeoff.direct [cheap] = 15 ∧
    ProjectionProbeTradeoff.projectionCost key w w [] [costly] = 22 ∧ ProjectionProbeTradeoff.direct [costly] = 15 := by decide_cbv

def graph : Heap :=
  [.leaf [],.leaf [true],.node [] [0,0,1],.node [] [2,0]]
theorem path_depth_does_not_price_index_upkeep :
    AddressedCopyTariff.ancestors graph 3 [0,1] = some [2,3] ∧
      AddressedCopyTariff.ancestors graph 3 [1] = some [2] ∧
      AddressedCopyTariff.ancestors graph 3 [1,0] = none ∧
      (copy? graph 3 [0,1] 1).map (fun r => (r.1.drop graph.length).map (fun n => (Containment.ports n).length)) = some [3,2] := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCostControls
