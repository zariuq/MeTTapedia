module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RegularParts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PathMultiplicity
public import Mathlib.Computability.DFA

/-! # Count regular port queries without enumerating paths
The finite automaton is supplied, not constructed for free from a regex.
Each record receives a materialized vector with one count per automaton
state. Every port contributes, including duplicate references. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)
open RegularParts (Letter)
open RulePositions
variable {n : Nat}
structure Query (n : Nat) where
  machine : DFA Letter (Fin n)
  final : Fin n → Bool
  accepts : ∀ q, final q = true ↔ q ∈ machine.accept
  port : BinString → Nat → Bool
  leaf : BinString → Bool
  node : BinString → Bool

def rootPaths (test : Bool) : List Path := if test then [[]] else []
def rootCount (test : Bool) := test.toNat

private theorem root_length (b : Bool) : rootCount b = (rootPaths b).length := by cases b <;> rfl

def countsBelow (g : Query n) (tag : BinString) (q : Fin n) : Nat → List (Vector Nat n) → Nat
  | _,[] => 0
  | i,x::xs => (if g.port tag i then x[g.machine.step q (tag,i)] else 0) +
      countsBelow g tag q (i+1) xs

def pathsBelow (g : Query n) (tag : BinString) (q : Fin n) : Nat → List (Fin n → List Path) → List Path
  | _,[] => []
  | i,x::xs => (if g.port tag i then (x (g.machine.step q (tag,i))).map (i::·) else []) ++
      pathsBelow g tag q (i+1) xs

def countLeaf (g : Query n) (bs : BinString) := Vector.ofFn fun q => rootCount (g.final q && g.leaf bs)
def countNode (g : Query n) (tag : BinString) (xs : List (Vector Nat n)) :=
  Vector.ofFn fun q => rootCount (g.final q && g.node tag) + countsBelow g tag q 0 xs

def listLeaf (g : Query n) (bs : BinString) (q : Fin n) := rootPaths (g.final q && g.leaf bs)
def listNode (g : Query n) (tag : BinString) (xs : List (Fin n → List Path)) (q : Fin n) :=
  rootPaths (g.final q && g.node tag) ++ pathsBelow g tag q 0 xs

def enumerate (g : Query n) (t : Tree) := fold (listLeaf g) (listNode g) t
def countHeap (g : Query n) (h : Heap) := foldRecords (countLeaf g) (countNode g) h []
def lengths (f : Fin n → List Path) := Vector.ofFn fun q => (f q).length

private theorem below_exact (g : Query n) (tag : BinString) (q : Fin n) (i : Nat)
    (xs : List (Fin n → List Path)) :
    countsBelow g tag q i (xs.map lengths) = (pathsBelow g tag q i xs).length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases ok : g.port tag i <;> simp [countsBelow,pathsBelow,ok,lengths,ih]

private theorem counts_fold (g : Query n) (t : Tree) :
    fold (countLeaf g) (countNode g) t = lengths (enumerate g t) := by
  cases t with
  | leaf bs =>
    apply Vector.ext; intro i hi
    simp only [fold,countLeaf,enumerate,listLeaf,lengths,Vector.getElem_ofFn,rootCount,rootPaths]
    cases (g.final ⟨i,hi⟩ && g.leaf bs) <;> rfl
  | node tag xs =>
    have kids : xs.map (fold (countLeaf g) (countNode g)) =
        (xs.map (enumerate g)).map lengths := by
      rw [List.map_map]; apply List.map_congr_left
      intro c mem; exact counts_fold g c
    apply Vector.ext; intro i hi
    simp only [fold,kids,countNode,lengths,Vector.getElem_ofFn,enumerate,listNode,
      List.length_append,below_exact]
    exact congrArg (· + (pathsBelow g tag ⟨i,hi⟩ 0 (xs.map (enumerate g))).length) (root_length _)
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem mem; simp_all +arith; omega

theorem count_exact (g : Query n) {h : Heap} {vs : List Tree} (layout : Layout h vs) :
    countHeap g h = some (vs.map fun t => lengths (enumerate g t)) := by
  have eq := foldRecords_unfoldRecords (countLeaf g) (countNode g) h []
  have fn : fold (countLeaf g) (countNode g) = fun t => lengths (enumerate g t) := funext (counts_fold g)
  simpa [countHeap,layout.unfolds,fn] using eq

/-- Number of root tests plus port visits for the vector recurrence, measured
in scalar transitions, not in machine cycles or bit operations. -/
def visits (n : Nat) : Heap → Nat
  | [] => 0
  | .leaf _ :: h => n + visits n h
  | .node _ xs :: h => n * (1+xs.length) + visits n h

def ports : Heap → Nat
  | [] => 0
  | .leaf _ :: h => ports h
  | .node _ xs :: h => xs.length + ports h

theorem visits_exact (h : Heap) (n : Nat) : visits n h = n * (h.length + ports h) := by
  induction h with
  | nil => simp [visits,ports]
  | cons r h ih => cases r <;> simp [visits,ports,ih,Nat.mul_add] <;> omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
