module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PathMultiplicity
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPresentation

/-! # Counting paths to all presentations of a literal leaf
Physical lookup may count paths to one record. A dialect query asks for
every part whose logical value it matches. The chronological fold visits
records, not every path. Ordered child ports remain separate contributions. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPathCounts
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)
open PathMultiplicity (alternatives)

def leafPaths (hit : BinString → Bool) (x : BinString) : List Path := if hit x then [[]] else []
def leafCount (hit : BinString → Bool) (x : BinString) : Nat := if hit x then 1 else 0
def counts (hit : BinString → Bool) (h : Heap) := foldRecords (leafCount hit) (fun _ => List.sum) h []
def paths (hit : BinString → Bool) (h : Heap) := foldRecords (leafPaths hit) (fun _ => alternatives 0) h []

theorem exact_from (hit : BinString → Bool) (h : Heap) (vs : List (List Path)) :
    foldRecords (leafCount hit) (fun _ => List.sum) h (vs.map List.length) =
      (foldRecords (leafPaths hit) (fun _ => alternatives 0) h vs).map (List.map List.length) := by
  induction h generalizing vs with
  | nil => rfl
  | cons r rs ih =>
    have step : interpret (leafCount hit) (fun _ => List.sum) (vs.map List.length) r =
        (interpret (leafPaths hit) (fun _ => alternatives 0) vs r).map List.length := by
      cases r with
      | leaf s => cases flag : hit s <;> simp [interpret,leafCount,leafPaths,flag]
      | node tag ids =>
        rw [interpret,interpret,gather_map]
        cases g : gather vs ids <;> simp [PathMultiplicity.alternatives_length]
    simp only [foldRecords,step]
    cases get : interpret (leafPaths hit) (fun _ => alternatives 0) vs r with
    | none => rfl
    | some ps => simpa using ih (vs++[ps])

theorem counts_all_paths (hit : BinString → Bool) (h : Heap) :
    counts hit h = (paths hit h).map (List.map List.length) := exact_from hit h []

private theorem append_fold {α : Type} (leaf : BinString → α) (node : BinString → List α → α)
    (h tail : Heap) (vs : List α) :
    foldRecords leaf node (h++tail) vs = (foldRecords leaf node h vs).bind (foldRecords leaf node tail) := by
  induction h generalizing vs with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append,foldRecords]; cases interpret leaf node vs r <;> simp [ih]

/-- Two physical leaves, then an application containing them, then repeated
pairs of equal child handles. The tag is the head; it is not a child port. -/
def doubled (d : Nat) : Heap :=
  match d with
  | 0 => [.leaf [],.leaf [true],.node [] [0,1]]
  | n+1 => doubled n ++ [.node [] [n+2,n+2]]

theorem multiplicity (hit : BinString → Bool) (d : Nat) :
    ∃ vs, counts hit (doubled d) = some vs ∧ vs.length = d+3 ∧
      vs[d+2]? = some ((leafCount hit [] + leafCount hit [true]) * 2^d) := by
  induction d with
  | zero =>
    refine ⟨[leafCount hit [],leafCount hit [true],leafCount hit [] + leafCount hit [true]],?_,rfl,?_⟩ <;>
      simp [counts,doubled,foldRecords,interpret,gather]
  | succ d ih =>
    obtain ⟨vs,ready,len,last⟩ := ih
    let n := (leafCount hit [] + leafCount hit [true]) * 2^d
    refine ⟨vs++[n+n],?_,by simp [len],?_⟩
    · unfold counts at *
      rw [doubled,append_fold,ready]
      simp [foldRecords,interpret,gather,last,n]
    · have h : (vs++[n+n])[vs.length]? = some (n+n) := by simp
      rw [len] at h
      simpa only [n,pow_succ,Nat.mul_two,Nat.mul_add] using h

/-- Two spellings have one logical variable, so both ports count. A
physical-ID query names only the first leaf. This discrepancy is
parametric in depth rather than a single two-child counterexample. -/
theorem physical_vs_logical (d : Nat) :
    ((counts (fun s => decide (s = [])) (doubled d)).bind (fun vs => vs[d+2]?)) = some (2^d) ∧
    ((counts (fun _ => true) (doubled d)).bind (fun vs => vs[d+2]?)) = some (2 * 2^d) := by
  constructor
  · obtain ⟨vs,ok,_,last⟩ := multiplicity (fun s => decide (s = [])) d
    simpa [ok,leafCount] using last
  · obtain ⟨vs,ok,_,last⟩ := multiplicity (fun _ => true) d
    simpa [ok,leafCount] using last

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPathCounts
