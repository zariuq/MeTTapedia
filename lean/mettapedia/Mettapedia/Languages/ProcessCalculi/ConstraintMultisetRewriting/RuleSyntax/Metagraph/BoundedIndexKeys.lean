module

public import Mettapedia.Algorithms.Compression.CompactDag

/-! # Depth-bounded keys on shared terms

Leaf and constructor admission are supplied by the comparison that needs the
key. A successful record carries the longest constructor path, not just a
Boolean. A reference at a different depth must spend from its own bound.
The ordered roots are observations, including repeated references. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BoundedIndexKeys

open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)

abbrev Admission := BinString → Bool

/-- Reference traversal: a leaf costs no constructor depth. -/
def walk (leafOK nodeOK : Admission) : Nat → Tree → Bool
  | _, .leaf b => leafOK b
  | 0, .node .. => false
  | room + 1, .node k cs => nodeOK k && cs.all (walk leafOK nodeOK room)

def childHeight : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some h :: hs => (childHeight hs).map (max h)

def leafHeight (leafOK : Admission) (b : BinString) : Option Nat :=
  if leafOK b then some 0 else none

def nodeHeight (nodeOK : Admission) (k : BinString) (hs : List (Option Nat)) : Option Nat :=
  if nodeOK k then (childHeight hs).map Nat.succ else none

def fits (room : Nat) : Option Nat → Bool
  | none => false
  | some h => decide (h ≤ room)

private theorem fits_children (room : Nat) (hs : List (Option Nat)) :
    fits room (childHeight hs) = hs.all (fits room) := by
  induction hs with
  | nil => simp [childHeight, fits]
  | cons h hs ih =>
      cases h with
      | none => simp [childHeight, fits]
      | some h =>
          cases tail : childHeight hs with
          | none => simp [childHeight, tail, ← ih, fits]
          | some top => simp [childHeight, tail, ← ih, fits, max_le_iff]

private theorem fits_node_zero (nodeOK : Admission) (k : BinString) (hs : List (Option Nat)) :
    fits 0 (nodeHeight nodeOK k hs) = false := by
  by_cases ok : nodeOK k
  · simp only [nodeHeight, ok, ite_true]
    cases childHeight hs <;> simp [fits]
  · simp [nodeHeight, ok, fits]

private theorem fits_node_succ (nodeOK : Admission) (k : BinString)
    (hs : List (Option Nat)) (room : Nat) :
    fits (room + 1) (nodeHeight nodeOK k hs) = (nodeOK k && hs.all (fits room)) := by
  rw [← fits_children room hs]
  by_cases ok : nodeOK k
  · simp only [nodeHeight, ok, ite_true, Bool.true_and]
    cases childHeight hs <;> simp [fits]
  · simp [nodeHeight, ok, fits]

theorem height_exact (leafOK nodeOK : Admission) (t : Tree) (room : Nat) :
    fits room (fold (leafHeight leafOK) (nodeHeight nodeOK) t) = walk leafOK nodeOK room t := by
  induction t using Tree.rec
    (motive_2 := fun ts => ∀ n,
      (ts.map (fold (leafHeight leafOK) (nodeHeight nodeOK))).all (fits n) =
        ts.all (walk leafOK nodeOK n)) generalizing room with
  | leaf b => cases ok : leafOK b <;> simp [fold, leafHeight, fits, walk, ok]
  | node k ts ih =>
      cases room with
      | zero => simp [fold, fits_node_zero, walk]
      | succ n => simp [fold, fits_node_succ, ih, walk]
  | nil => simp
  | cons t ts head tail => simp [head, tail]

/-- Derive the bound at each root from the shared records. This is the same
ordered answer as inspecting its own tree, without expanding repeated parts. -/
theorem shared_keys_exact (leafOK nodeOK : Admission) (f : Forest) (room : Nat) :
    (evaluate (leafHeight leafOK) (nodeHeight nodeOK) f).map (List.map (fits room)) =
      (unfold f).map (List.map (walk leafOK nodeOK room)) := by
  rw [evaluate_unfold]
  cases unfold f <;> simp [List.map_map, Function.comp_def, height_exact]

def shared : Forest :=
  ⟨[1, 2, 1], [.leaf [], .node [] [0, 0], .node [] [1]]⟩

/-- The same shared part is accepted as a root, not as the only child
of a constructor at this small bound, and then again as a root. -/
theorem repeated_address_different_depth :
    (evaluate (leafHeight (fun _ => true)) (nodeHeight (fun _ => true)) shared).map
      (List.map (fits 1)) = some [true, false, true] ∧
    (evaluate (leafHeight (fun _ => true)) (nodeHeight (fun _ => true)) shared).map
      (List.map (fits 2)) = some [true, true, true] := by decide +kernel

theorem refused_leaf_stays_refused :
    (evaluate (leafHeight (fun _ => false)) (nodeHeight (fun _ => true)) shared).map
      (List.map (fits 20)) = some [false, false, false] := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BoundedIndexKeys
