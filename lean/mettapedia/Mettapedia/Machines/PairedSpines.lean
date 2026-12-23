module

public import Mettapedia.Machines.DemandSummary

/-!
# Comparing aligned subterms once per pair

A comparison key names two subterms in a fixed interpretation. The label
records their heads and the outgoing edges pair the corresponding
arguments. Repeated occurrences may use the same child key. Readback
on the two sides is independent of the comparison procedure.

The special case of repeated unary application has a long common
prefix and a possible disagreement at the leaf. Asking about every
remaining pair independently revisits the common part quadratically.
The demand evaluator shares both affirmative and negative answers.
The cost here counts requests, including hits. Representation, key
construction and the cost of a lookup are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PairedSpines

open DemandSummary

universe u

variable {α : Type u}

/-- The two sides of an aligned comparison have the same arity at
each node. The label must include all locally observable data. -/
inductive Tree (α : Type u) where
  | node (label : α) (children : List (Tree α))

def read (g : Graph (α × α)) (side : α × α → α) (i : Nat) : Tree α :=
  .node (side (g.label i)) ((g.children i).map fun child => read g side child.val)
termination_by i

variable [DecidableEq α]

def combine (pair : α × α) (answers : List Bool) :=
  decide (pair.1 = pair.2) && answers.all id

theorem structural (g : Graph (α × α)) (i : Nat) :
    eager g combine i = true ↔ read g Prod.fst i = read g Prod.snd i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [eager, read, read.eq_1 g Prod.snd i]
    simp only [combine,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_map,id_eq,Tree.node.injEq]
    constructor
    · rintro ⟨head,children⟩
      refine ⟨head,List.map_congr_left fun child mem => ?_⟩
      exact (ih _ child.isLt).mp (children _ ⟨child,mem,rfl⟩)
    · rintro ⟨head,children⟩
      refine ⟨head,?_⟩
      rintro _ ⟨child,mem,rfl⟩
      exact (ih _ child.isLt).mpr ((List.map_inj_left.mp children) child mem)

def compareAll (g : Graph (α × α)) (roots : List Nat) (cache : Cache Bool) :=
  sequence roots (demand g combine) cache

/-- Order and duplicate requests are preserved even when their answers
are read from a shared cache. -/
theorem answers (g : Graph (α × α)) (roots : List Nat) (cache : Cache Bool)
    (sound : Sound g combine cache) :
    List.Forall₂ (fun i answer => answer = true ↔ read g Prod.fst i = read g Prod.snd i)
      roots (compareAll g roots cache).value := by
  rw [compareAll,(sequence_demand_valid g combine roots cache sound).value_eq]
  induction roots with
  | nil => exact .nil
  | cons i _ ih => exact .cons (structural g i) ih

def chain (labels : Nat → α × α) : Graph (α × α) where
  label := labels
  children
    | 0 => []
    | i+1 => [⟨i,Nat.lt_succ_self i⟩]

omit [DecidableEq α] in
theorem reachable_chain (labels : Nat → α × α) (n : Nat) :
    reachable (chain labels) n = Finset.range (n+1) := by
  induction n with
  | zero => rw [reachable]; simp [chain]
  | succ n ih =>
    rw [reachable]
    change insert (n+1) (([⟨n,Nat.lt_succ_self n⟩] : List (Fin (n+1))).toFinset.biUnion
      (fun child => reachable (chain labels) child.val)) = _
    simp [ih,Finset.range_add_one]

theorem linear (labels : Nat → α × α) (n : Nat) (cache : Cache Bool)
    (sound : Sound (chain labels) combine cache) :
    sequenceRequests (List.range (n+1)) (demand (chain labels) combine)
      (demandRequests (chain labels) combine) cache ≤ 2 * (n+1) := by
  apply (sequenceRequests_le_reachable_edges _ _ _ _ sound).trans
  let keys := (List.range (n+1)).toFinset.biUnion (reachable (chain labels))
  have sub : keys ⊆ Finset.range (n+1) := by
    intro i member
    obtain ⟨root,mem,hit⟩ := Finset.mem_biUnion.mp member
    rw [reachable_chain,Finset.mem_range] at hit
    simp only [List.mem_toFinset,List.mem_range] at mem
    exact Finset.mem_range.mpr (by omega)
  have cost : (∑ i ∈ keys, ((chain labels).children i).length) ≤ n+1 := by
    calc
      _ ≤ ∑ _i ∈ keys, 1 := Finset.sum_le_sum (by intro i _; cases i <;> simp [chain])
      _ = keys.card := by simp
      _ ≤ (Finset.range (n+1)).card := Finset.card_le_card sub
      _ = n+1 := Finset.card_range _
  rw [List.length_range, two_mul]
  exact Nat.add_le_add_left cost _

/-- Start with a fresh cache at every request. On a chain each call
must visit its entire tail. -/
theorem cold (labels : Nat → α × α) (n : Nat) :
    demandRequests (chain labels) combine n (fun _ => none) = n+1 := by
  induction n with
  | zero => rw [demandRequests]; rfl
  | succ n ih =>
    rw [demandRequests]
    change 1 + (demandRequests (chain labels) combine n (fun _ => none) + 0) = _
    omega

theorem separate (labels : Nat → α × α) (n : Nat) :
    2 * ((List.range (n+1)).map fun i =>
      demandRequests (chain labels) combine i (fun _ => none)).sum = (n+1)*(n+2) := by
  induction n with
  | zero => simp [cold]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      cold, Nat.mul_add,ih]
    change (n+1)*(n+2) + 2*(n+2) = (n+2)*((n+1)+2)
    rw [← Nat.add_mul, Nat.mul_comm]

def disagree : Nat → Nat × Nat
  | 0 => (1,2)
  | _+1 => (3,3)

theorem mismatch (n : Nat) : eager (chain disagree) combine n = false := by
  induction n with
  | zero => rw [eager]; rfl
  | succ n ih =>
    rw [eager]
    change combine (3,3) [eager (chain disagree) combine n] = false
    rw [ih]
    rfl

theorem repeated_mismatch :
    (compareAll (chain disagree) [3,0,2,3] (fun _ => none)).value =
      [false,false,false,false] ∧
    (compareAll (chain disagree) [3,0,2,3] (fun _ => none)).computed = [0,1,2,3] := by
  decide +kernel

/-- Reusing the same numeric positions after changing a leaf can turn
a negative comparison into a false positive. -/
theorem stale_leaf :
    let cache := (compareAll (chain fun _ => (3,3)) [3] (fun _ => none)).cache
    (compareAll (chain disagree) [3] cache).value = [true] ∧
    (compareAll (chain disagree) [3] (fun _ => none)).value = [false] := by
  decide +kernel

end Mettapedia.Machines.PairedSpines
