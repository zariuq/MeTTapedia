module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceCoverage
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundRuns
public import Mathlib.Data.List.Permutation

/-! # Signed-off prefix reduction for the two consumers and the guarded alarm

Only the two distinct takes commute unconditionally. The alarm may lose its
last witness. All complete successful orders finish in the same occurrence
set, yet three distinct prefix classes must survive. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFiringExplorer
open TraceProjections TraceFrontiers JointRound JointRound.Model
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains.ClosedValues (ground)

def catalogue : List Nat := [0,1,2]
def apart : Independence Nat where
  swap a b := decide (a < 2 ∧ b < 2 ∧ a ≠ b)
  symmetric a b := by simp [and_left_comm,ne_comm]
  diagonal a := by simp

def safe (s : Finset Nat) := s ⊆ {0,1,2}
theorem admitted : Licence apart exampleStep id safe where
  closed := by
    intro s i t live step
    unfold exampleStep at step
    split at step
    · split at step
      · cases step; exact Finset.Subset.trans (Finset.erase_subset ..) live
      · contradiction
    · split at step
      · cases step; exact Finset.insert_subset (by decide : 2 ∈ ({0,1,2} : Finset Nat)) live
      · contradiction
  predicts := by rintro s t _ _ rfl i; rfl
  square := by
    intro s _ a b swap
    obtain ⟨smallA,smallB,ne⟩ : a < 2 ∧ b < 2 ∧ a ≠ b := of_decide_eq_true swap
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      simp [run,exampleStep,smallA,smallB,ha,hb,ne,Ne.symm ne]
    ext i; simp [and_left_comm]

def start : Finset Nat := {0,1}
def frontier (n : Nat) := levels exampleStep catalogue (pairs apart catalogue) start n
def histories (n : Nat) := (frontier n).map fun node => node.history.reverse

/-- Completeness in the actual firing relation, including the knowledge
carried by the kept prefix. A representative does not reuse an old answer
or merely certify a projected control path. -/
theorem represented {w : List Nat} (insideW : ∀ i ∈ w, i ∈ catalogue)
    {k : EquationStore Tree} (known : ground.Models (a := ()) (b := ()) () k)
    {answer : State RuleDomains.ClosedValues.T Nat} (issued : Issued (source start k) w answer) :
    ∃ node ∈ frontier w.length, Related apart node.history.reverse w ∧ node.state = answer.present ∧
      Issued (source start k) node.history.reverse (source node.state (k++node.history.reverse.flatMap delta)) ∧
      answer.knowledge.Perm (k++node.history.reverse.flatMap delta) := by
  have bounded : ∀ i ∈ catalogue, i < 3 := by simp [catalogue]
  obtain ⟨t,reached,rfl⟩ := (run_exact w start k (fun i h => bounded i (insideW i h)) known answer).mp issued
  obtain ⟨node,⟨kept,similar,atEnd⟩,_⟩ := exactly_one admitted catalogue start (by simp [safe,start,Finset.subset_iff])
    w insideW reached
  obtain ⟨_,ran,_⟩ := well_formed exampleStep kept
  have offered := from_catalogue kept
  have forward : Issued (source start k) node.history.reverse (source node.state (k++node.history.reverse.flatMap delta)) :=
    (run_exact _ _ _ (by simpa using fun i h => bounded i (offered i h)) known _).mpr ⟨_,ran,rfl⟩
  have perm {l r : List Nat} (p : Related apart l r) : l.Perm r := by
    induction p with
    | refl => exact .refl _
    | head a _ ih => exact .cons a ih
    | exchange a b w _ => exact .swap b a w
    | trans _ _ l r => exact l.trans r
  exact ⟨node,kept,similar,atEnd,forward,((perm similar).symm.flatMap_right delta).append_left k⟩

private def reference : Nat → List (Node Nat (Finset Nat))
  | 0 => [⟨[],start,registers (pairs apart catalogue) []⟩]
  | k+1 => listFirst Node.signature [] ((reference k).flatMap (extensions exampleStep catalogue (pairs apart catalogue)))

private theorem implementation (n : Nat) : frontier n = reference n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change firstBy _ {} ((frontier k).flatMap _) = _
    rw [ih]
    apply table_exact; simp

theorem three_classes :
    histories 3 = [[0,2,1],[1,2,0],[2,0,1]] ∧
    ((catalogue.permutations.filter fun w => (run exampleStep start w).isSome).length = 4) ∧
    (frontier 3).all (fun n => decide (n.state = {2})) = true := by
  unfold histories
  rw [implementation]
  decide_cbv

theorem order_matters :
    run exampleStep start [0,1,2] = none ∧ run exampleStep start [2,0,1] = some {2} ∧
    ¬Related apart [0,2,1] [1,2,0] := by
  refine ⟨by decide_cbv,by decide_cbv,?_⟩
  intro p
  have fail := agrees_of_swaps p 0 2 (by decide)
  exact (by decide : project 0 2 [0,2,1] ≠ project 0 2 [1,2,0]) fail

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFiringExplorer
