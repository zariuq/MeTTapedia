module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
import all Mathlib.Data.List.Sort

/-! # Controls separating surplus, witness, and evaluation observations -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapControls
open StableCountGuards (Guard)
open StableCountRuns (Law)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open GuardedOverlapCheck (actual)

def law (take read make : List Nat) (g : Guard Nat := .yes) : Law Nat := ⟨⟨take,read,[],make⟩,g⟩
def w : Nat → Nat | 0 => 4 | 1 => 3 | _ => 1
def absentZ : Guard Nat := .exactly 3 0
def surplus := [law [0] [] [1],law [0] [] [2],law [1] [] [2] absentZ]

theorem invariant_surplus_conflict :
    StableCountGuards.balanced surplus = true ∧
    ¬ DynamicCountRuns.JoinsFrom surplus ({0,3} : Multiset Nat) ∧
    StableCountRuns.Full surplus {1} {2} := by
  refine ⟨by decide_cbv,?_,(DynamicCountRuns.next_exact ..).mp (by decide_cbv)⟩
  intro joins
  let l : Multiset Nat := {1,3}
  let r : Multiset Nat := {2,3}
  have left : l ∈ DynamicCountRuns.next surplus {0,3} := by decide_cbv
  have right : r ∈ DynamicCountRuns.next surplus {0,3} := by decide_cbv
  have noL : DynamicCountRuns.next surplus l = [] := by decide_cbv
  have noR : DynamicCountRuns.next surplus r = [] := by decide_cbv
  have stop {x : Multiset Nat} (none : DynamicCountRuns.next surplus x = []) : Mettapedia.Logic.Relation.IsNormal (StableCountRuns.Full surplus) x := by
    intro y step; have mem := (DynamicCountRuns.next_exact ..).mpr step; simp [none] at mem
  obtain ⟨z,lz,rz⟩ := joins l r (.single ((DynamicCountRuns.next_exact ..).mp left)) (.single ((DynamicCountRuns.next_exact ..).mp right))
  exact (show l ≠ r by decide_cbv) (((stop noL).reflTransGen_eq lz).symm.trans ((stop noR).reflTransGen_eq rz))

def deletion := [law [0] [] [],law [1] [] [2] (.exactly 0 0),law [1] [] [3]]
theorem stable_true_is_not_enough :
    GuardedOverlapCheck.diagnose w deletion = .changingGuard ∧
      DynamicCountRuns.diagnose w deletion {0,1} = .disagree {2} {3} := by decide_cbv

def balancedSwap := [law [0,3] [3,3] [3,2] (.exactly 3 2)]
theorem positive_and_negative_together :
    StableCountGuards.balanced balancedSwap = true ∧
    {3,3,2} ∈ DynamicCountRuns.next balancedSwap {0,3,3} ∧
    DynamicCountRuns.next balancedSwap {0,3} = [] := by decide_cbv

def reader := law [0] [3,3] [2]
def catalyst := law [0,3] [] [2,3]
def lab : Nat → Nat | 0 | 1 => 0 | _ => 3

/-- Two distinct takes share the only read witness at ID 2. In the
endpoint-equivalent catalytic program the combined takes are not distinct;
even one firing no longer leaves that occurrence among its survivors. -/
theorem witnesses_not_writes :
    let xs := [0,1,2]
    let t := GuardedBagSearch.walk lab xs reader
    let u := GuardedBagSearch.walk lab xs catalyst
    (⟨[0],[2,2],[1,2]⟩ ∈ t ∧ ⟨[1],[2,2],[0,2]⟩ ∈ t ∧ ([0]++[1] : List Nat).Nodup) ∧
    (⟨[0,2],[],[1]⟩ ∈ u ∧ ⟨[1,2],[],[0]⟩ ∈ u ∧ ¬([0,2]++[1,2] : List Nat).Nodup) := by decide_cbv

theorem catalyst_endpoints (s t : Multiset Nat) :
    PositiveBagOverlaps.Runs reader.body s t ↔ PositiveBagOverlaps.Runs catalyst.body s t := by
  rw [PositiveBagOverlaps.runs_exact,PositiveBagOverlaps.runs_exact]
  change StableCountGuards.contract _ _ _ ↔ StableCountGuards.contract _ _ _
  rw [StableCountGuards.counts_exact,StableCountGuards.counts_exact]
  apply forall_congr'; intro a
  have lhs : (PositiveBagOverlaps.lower reader.body).1 = (PositiveBagOverlaps.lower catalyst.body).1 := by decide_cbv
  have rhs : (PositiveBagOverlaps.lower reader.body).2.Perm (PositiveBagOverlaps.lower catalyst.body).2 := by decide_cbv
  rw [lhs,rhs.count_eq a]

def atom (s : String) : Pattern := .fvar s
def nested (xs : List Pattern) : Pattern := .collection .hashBag xs none
def sourceKey := nested [atom "a",atom "b"]
def other := nested [atom "b",atom "a"]
def keepRule : Law Pattern := ⟨⟨[sourceKey],[atom "g"],[],[atom "x"]⟩,.yes⟩

theorem nested_equations_and_occurrences :
    GuardedCollectionPublication.outputs canon [keepRule] [sourceKey,other,atom "g"] =
      [[atom "x",other,atom "g"],[atom "x",sourceKey,atom "g"]] := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapControls
