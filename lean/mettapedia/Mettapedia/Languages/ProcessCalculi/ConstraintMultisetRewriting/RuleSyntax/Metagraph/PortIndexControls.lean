module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCountMeaning
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainmentIndex
/-! # One shared leaf, exponentially many matching addresses
The scalar port count and the original identity-path reader meet at the
same result. The reverse index answers only containment. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
open Mettapedia.Algorithms.Compression.CompactDag
open PathMultiplicity

def leaves : Query 1 :=
  ⟨⟨fun _ _ => 0,0,Set.univ⟩,fun _ => true,by simp,fun _ _ => true,fun _ => true,fun _ => false⟩

private theorem append_records (g : Query m) (pre post_ : Heap) (vs : List (Vector Nat m)) :
    foldRecords (countLeaf g) (countNode g) (pre ++ post_) vs =
    (foldRecords (countLeaf g) (countNode g) pre vs).bind (foldRecords (countLeaf g) (countNode g) post_) := by
  induction pre generalizing vs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,foldRecords]
    cases interpret (countLeaf g) (countNode g) vs r <;> simp [ih]

theorem diamond (depth : Nat) :
    ∃ vs, countHeap leaves (doubled depth) = some vs ∧ vs.length = depth+1 ∧
      vs[depth]? = some (Vector.replicate 1 (2^depth)) := by
  induction depth with
  | zero =>
    exact ⟨[countLeaf leaves []],rfl,rfl,by decide +kernel⟩
  | succ k ih =>
    obtain ⟨vs,ok,len,hit⟩ := ih
    let x := Vector.replicate 1 (2^k)
    have add : countNode leaves [] [x,x] = Vector.replicate 1 (2^(k+1)) := by
      apply Vector.ext; intro i lt
      have eq : i = 0 := by omega
      subst i
      simp [countNode,countsBelow,rootCount,leaves,x,pow_succ,Nat.mul_two]
    refine ⟨vs ++ [Vector.replicate 1 (2^(k+1))],?_,by simp [len],?_⟩
    · change foldRecords _ _ _ _ = _
      rw [doubled,append_records,show foldRecords _ _ _ _ = some vs from ok]
      simp [foldRecords,interpret,gather,hit,← add,x]
    · have h : (vs ++ [Vector.replicate 1 (2^(k+1))])[vs.length]? = some (Vector.replicate 1 (2^(k+1))) := by simp
      rwa [len] at h

theorem two_count_observers (d : Nat) :
    ∃ ns vs, counts (doubled d) 0 = some ns ∧ countHeap leaves (doubled d) = some vs ∧
      ns[d]? = some (2^d) ∧ vs[d]? = some (Vector.replicate 1 (2^d)) := by
  obtain ⟨ns,h,_,atN⟩ := diamond_counts d
  obtain ⟨vs,ok,_,atV⟩ := diamond d
  exact ⟨ns,vs,h,ok,atN,atV⟩

theorem containment_is_not_count :
    let h := doubled 2
    let roots : Roots Nat Nat := ⟨{4,7},fun _ => 2⟩
    Containment.containing (Containment.build h) roots 0 = {4,7} ∧
    (counts h 0).bind (·[2]?) = some 4 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
