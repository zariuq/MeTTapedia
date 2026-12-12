module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceExplorer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFiringExplorer

/-! # Two words in one class can have different accumulated weights
The event prices form an explicit observer: the right take costs three
while the left token is still present, eleven otherwise. This does not
reinterpret the existential alarm as choosing or counting witnesses. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceControls
open TraceClassWeights WeightedTraceExplorer TraceFiringExplorer JointRound

def price (s : Finset Nat) (i : Nat) (_ : Finset Nat) : Nat :=
  if i = 0 then 2 else if i = 1 then (if 0 ∈ s then 3 else 11) else 5

def product (s : Finset Nat) : List Nat → Option Nat
  | [] => some 1
  | i::xs => do let t ← exampleStep s i; return price s i t * (← product t xs)

theorem unequal_in_one_class :
    TraceProjections.Related apart [2,0,1] [2,1,0] ∧
    product start [2,0,1] = some 110 ∧ product start [2,1,0] = some 30 :=
  ⟨.head 2 (.exchange 0 1 [] rfl),by decide,by decide⟩

theorem full_and_reduced :
    let nodes := weighted exampleStep id price catalogue (TraceFrontiers.pairs apart catalogue) start 3
    total (fun _ => 1) nodes = 280 ∧
      (histories 3 |>.filterMap (product start) |>.sum) = 250 ∧
      (nodes.map Prod.fst).length = 3 := by
  intro nodes
  have law := evaluation price admitted catalogue (fun _ => 1) start (by simp [safe,start,Finset.subset_iff]) 3 0
  have answer : full exampleStep id price catalogue (fun _ => 1) 3 start = 280 := by decide_cbv
  refine ⟨law.trans answer,?_,?_⟩
  · rw [three_classes.1]; decide_cbv
  · change ((weighted _ _ _ _ _ _ _).map Prod.fst).length = _
    rw [forget]
    change (TraceFiringExplorer.frontier 3).length = 3
    calc _ = (histories 3).length := by simp [histories]
         _ = 3 := congrArg List.length three_classes.1

/-- Cancellation is not nonexistence: keep the actual class witness when
its signed total vanishes. -/
theorem zero_still_has_a_witness :
    let input : List (Nat × Int) := [(7,1),(7,-1)]
    (compact id input).map Prod.fst = [7] ∧ total (fun _ => 1) (compact id input) = 0 := by
  intro input
  constructor
  · rw [payloads,TraceFrontiers.empty_table]; decide
  · rw [total_exact]; decide_cbv; intro _ _ _ _ _; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceControls
