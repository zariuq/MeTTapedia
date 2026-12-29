module

public import Mettapedia.Logic.LP.FiniteDependencyClosure
public import Mettapedia.Machines.DemandSummary
public import Mathlib.Data.Finset.Max

/-!
# Resolving demanded rows of a delayed substitution

A binding can read earlier rows. Some rows already have their final
values. Starting with the requested rows that are still deferred,
remove the greatest pending index and add its deferred dependencies.
This collects the least set for the stated dependency relation, even
if the relation is a conservative approximation of the true reads.

The reverse of that order then suffices for evaluation. Dependence is
a set for scheduling, while the algebra still sees ordered children
with their original multiplicities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DescendingDemand

open Mettapedia.Logic.LP.FiniteDependencyClosure

/-- Only these edges can request further work. -/
def next (edges : Nat → Finset Nat) (deferred : Finset Nat) (i : Nat) :=
  edges i ∩ deferred

def Descends (edges : Nat → Finset Nat) (deferred : Finset Nat) : Prop :=
  ∀ i ∈ deferred, ∀ j ∈ next edges deferred i, j < i

variable {edges : Nat → Finset Nat} {deferred roots pending : Finset Nat}

/-- A finite index bound suffices. Empty stretches of the bound do not
take steps. The first element of the list is the last one evaluated. -/
def collect (edges : Nat → Finset Nat) (deferred : Finset Nat) :
    Nat → Finset Nat → List Nat
  | 0, _ => []
  | k+1, work =>
    if h : work.Nonempty then
      let i := work.max' h
      i :: collect edges deferred k (work.erase i ∪ next edges deferred i)
    else []

structure Coverage (edges : Nat → Finset Nat) (deferred work : Finset Nat)
    (bound : Nat) (rows : List Nat) : Prop where
  inside : rows.toFinset ⊆ deferred
  includes : work ⊆ rows.toFinset
  complete : ∀ i ∈ rows.toFinset, next edges deferred i ⊆ rows.toFinset
  least : ∀ target : Finset Nat, work ⊆ target →
    (∀ i ∈ target, next edges deferred i ⊆ target) → rows.toFinset ⊆ target
  decreasing : rows.Pairwise (· > ·)
  bound_ok : ∀ i ∈ rows, i < bound

theorem coverage (down : Descends edges deferred)
    (inside : pending ⊆ deferred) (k : Nat) (bound : ∀ i ∈ pending, i < k) :
    Coverage edges deferred pending k (collect edges deferred k pending) := by
  induction k generalizing pending with
  | zero =>
    have empty : pending = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun i hi => Nat.not_lt_zero i (bound i hi)
    subst pending
    constructor <;> simp [collect]
  | succ k ih =>
    rw [collect]
    split
    · next h =>
      let i := pending.max' h
      have here : i ∈ pending := Finset.max'_mem _ _
      have smaller : ∀ j ∈ pending.erase i ∪ next edges deferred i, j < i := by
        intro j hj
        rcases Finset.mem_union.mp hj with rest | child
        · obtain ⟨neq, mem⟩ := Finset.mem_erase.mp rest
          exact lt_of_le_of_ne (Finset.le_max' _ _ mem) neq
        exact down i (inside here) j child
      have size := bound i here
      have ih' := ih (pending := pending.erase i ∪ next edges deferred i)
        (fun _ hj => (Finset.mem_union.mp hj).elim
          (fun rest => inside (Finset.mem_erase.mp rest).2)
          (fun child => (Finset.mem_inter.mp child).2))
        (fun j hj => lt_of_lt_of_le (smaller j hj) (Nat.le_of_lt_succ size))
      have below : ∀ j ∈ collect edges deferred k
          (pending.erase i ∪ next edges deferred i), j < i := by
        intro j hj
        have sub := ih'.least (Finset.range i ∩ deferred)
          (fun l hl => Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (smaller l hl),
            (Finset.mem_union.mp hl).elim
              (fun rest => inside (Finset.mem_erase.mp rest).2)
              (fun child => (Finset.mem_inter.mp child).2)⟩)
          (by
            intro l hl m hm
            obtain ⟨sm, d⟩ := Finset.mem_inter.mp hl
            exact Finset.mem_inter.mpr ⟨Finset.mem_range.mpr
              (lt_trans (down l d m hm) (Finset.mem_range.mp sm)), (Finset.mem_inter.mp hm).2⟩)
        exact Finset.mem_range.mp (Finset.mem_inter.mp (sub (List.mem_toFinset.mpr hj))).1
      dsimp only
      constructor <;> try rw [List.toFinset_cons]
      · exact Finset.insert_subset (inside here) ih'.inside
      · intro j hj
        by_cases same : j = i
        · exact Finset.mem_insert.mpr (.inl same)
        exact Finset.mem_insert.mpr (.inr (ih'.includes (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨same,hj⟩))))
      · intro j hj l hl
        rcases Finset.mem_insert.mp hj with rfl | rest
        · exact Finset.mem_insert.mpr (.inr (ih'.includes (Finset.mem_union_right _ hl)))
        exact Finset.mem_insert.mpr (.inr (ih'.complete _ rest hl))
      · intro target incl closed
        apply Finset.insert_subset (incl here)
        exact ih'.least target (fun _ hj => (Finset.mem_union.mp hj).elim
          (fun rest => incl (Finset.mem_erase.mp rest).2)
          (fun e => closed i (incl here) e)) closed
      · exact List.pairwise_cons.mpr ⟨below,ih'.decreasing⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | rest
        · exact size
        exact lt_trans (below _ rest) size
    · next h =>
      have empty := Finset.not_nonempty_iff_eq_empty.mp h
      subst pending
      constructor <;> simp

/-- The order computes the same set as unary Horn saturation. Each marked
row is removed exactly once, irrespective of how many paths demand it. -/
theorem exact_rows (down : Descends edges deferred)
    (k : Nat) (bound : ∀ i ∈ roots ∩ deferred, i < k) :
    let rows := collect edges deferred k (roots ∩ deferred)
    let required := within (next edges deferred) deferred (roots ∩ deferred)
    rows.toFinset = required ∧ rows.Nodup ∧ rows.length = required.card := by
  have inside : roots ∩ deferred ⊆ deferred := Finset.inter_subset_right
  have ok := coverage down inside k bound
  have closed : ∀ i ∈ deferred, next edges deferred i ⊆ deferred :=
    fun _ _ => Finset.inter_subset_right
  have eq := Finset.Subset.antisymm
    (ok.least _ (roots_subset_within _ _ _ inside)
      (fun _ => within_closed _ _ _ closed))
    (within_least _ _ _ _ ok.includes ok.complete)
  have unique : (collect edges deferred k (roots ∩ deferred)).Nodup :=
    ok.decreasing.imp (fun lt => ne_of_gt lt)
  refine ⟨eq,unique,?_⟩
  rw [← eq, List.toFinset_card_of_nodup unique]

/-- More possible reads can only increase the work. -/
theorem work_mono {larger : Nat → Finset Nat}
    (small : Descends edges deferred) (large : Descends larger deferred)
    (extra : ∀ i ∈ deferred, edges i ⊆ larger i)
    (k : Nat) (bound : ∀ i ∈ roots ∩ deferred, i < k) :
    (collect edges deferred k (roots ∩ deferred)).length ≤
    (collect larger deferred k (roots ∩ deferred)).length := by
  rw [(exact_rows small k bound).2.2,(exact_rows large k bound).2.2]
  apply Finset.card_le_card
  have closed : ∀ i ∈ deferred, next larger deferred i ⊆ deferred :=
    fun _ _ => Finset.inter_subset_right
  apply within_least _ _ _ _ (roots_subset_within _ _ _ Finset.inter_subset_right)
  intro i hi j hj
  obtain ⟨e, d⟩ := Finset.mem_inter.mp hj
  exact within_closed _ _ _ closed hi (Finset.mem_inter.mpr
    ⟨extra i (within_subset _ _ _ hi) e,d⟩)

open DemandSummary

universe u v
variable {Label : Type u} {Value : Type v}

/-- Traverse in reverse discovery order. The initial function contains
valid values off the deferred set. Its other entries may be arbitrary. -/
def resolve (g : Graph Label) (combine : Label → List Value → Value)
    (initial : Nat → Value) : List Nat → Nat → Value
  | [] => initial
  | i :: rows =>
    let earlier := resolve g combine initial rows
    Function.update earlier i
      (combine (g.label i) ((g.children i).map fun child => earlier child.val))

/-- The extra edges may depend on the layout of the binding rows. They
are never fed to the combining operation. Only actual reads must be covered. -/
def Covers (g : Graph Label) (edges : Nat → Finset Nat) (deferred : Finset Nat) : Prop :=
  ∀ i ∈ deferred, ∀ j ∈ g.children i, j.val ∈ deferred → j.val ∈ edges i

theorem resolve_correct (g : Graph Label) (combine : Label → List Value → Value)
    (initial : Nat → Value)
    (ready : ∀ i ∉ deferred, initial i = eager g combine i)
    (down : Descends edges deferred)
    (covered : Covers g edges deferred)
    (rows : List Nat) (order : rows.Pairwise (· > ·))
    (inside : rows.toFinset ⊆ deferred)
    (closed : ∀ i ∈ rows.toFinset, next edges deferred i ⊆ rows.toFinset) :
    ∀ i, i ∉ deferred ∨ i ∈ rows → resolve g combine initial rows i = eager g combine i := by
  induction rows with
  | nil =>
    intro i hi
    exact ready i (hi.resolve_right (List.not_mem_nil))
  | cons i rows ih =>
    rw [List.pairwise_cons] at order
    rw [List.toFinset_cons] at inside closed
    have d := inside (Finset.mem_insert_self _ _)
    have rest := ih order.2 (fun _ h => inside (Finset.mem_insert_of_mem h))
      (by
        intro j hj l hl
        have mem := closed j (Finset.mem_insert_of_mem hj) hl
        rcases Finset.mem_insert.mp mem with eq | ok
        · subst l
          exact False.elim (Nat.lt_asymm (order.1 j (List.mem_toFinset.mp hj))
            (down j (inside (Finset.mem_insert_of_mem hj)) i hl))
        exact ok)
    intro l hl
    rw [resolve]
    by_cases same : l = i
    · subst l
      rw [Function.update_self, eager]
      congr 1
      refine List.map_congr_left ?_
      intro child member
      apply rest
      by_cases latent : child.val ∈ deferred
      · have included := closed i (Finset.mem_insert_self _ _)
          (Finset.mem_inter.mpr ⟨covered i d child member latent,latent⟩)
        exact .inr (List.mem_toFinset.mp ((Finset.mem_insert.mp included).resolve_left
          (Nat.ne_of_lt child.isLt)))
      exact .inl latent
    · rw [Function.update_of_ne same]
      exact rest l (hl.imp_right fun h => (List.mem_cons.mp h).resolve_left same)

/-- Resolving the masked closure gives exactly the eager values at every
root. This includes a root which was already resolved at entry. -/
theorem roots_exact (g : Graph Label) (combine : Label → List Value → Value)
    (initial : Nat → Value)
    (ready : ∀ i ∉ deferred, initial i = eager g combine i)
    (down : Descends edges deferred)
    (covered : Covers g edges deferred)
    (k : Nat) (bound : ∀ i ∈ roots ∩ deferred, i < k) :
    ∀ i ∈ roots, resolve g combine initial (collect edges deferred k (roots ∩ deferred)) i =
      eager g combine i := by
  have ok := coverage down (pending := roots ∩ deferred) Finset.inter_subset_right k bound
  intro i hi
  apply resolve_correct g combine initial ready down covered _ ok.decreasing ok.inside ok.complete
  by_cases d : i ∈ deferred
  · exact .inr (List.mem_toFinset.mp (ok.includes (Finset.mem_inter.mpr ⟨hi,d⟩)))
  exact .inl d

theorem agrees_with_demand (g : Graph Label) (combine : Label → List Value → Value)
    (initial : Nat → Value)
    (ready : ∀ i ∉ deferred, initial i = eager g combine i)
    (down : Descends edges deferred)
    (covered : Covers g edges deferred)
    (k : Nat) (bound : ∀ i ∈ roots ∩ deferred, i < k)
    (cache : Cache Value) (sound : Sound g combine cache) (i : Nat) (root : i ∈ roots) :
    resolve g combine initial (collect edges deferred k (roots ∩ deferred)) i =
      (demand g combine i cache).value :=
  (roots_exact g combine initial ready down covered k bound i root).trans
    (demand_exact g combine i cache sound).symm

namespace Controls

/-- Two occurrences of row 2 share work. Row 1 is a false positive of
the support summary. Row 0 has already been resolved. -/
def graph : Graph Nat where
  label i := if i = 0 then 5 else i
  children
    | 3 => [⟨2, by decide⟩,⟨2, by decide⟩]
    | 2 => [⟨0, by decide⟩]
    | _ => []

def inputs : Nat → Finset Nat
  | 3 => {1,2}
  | 2 => {0}
  | _ => ∅

def plus (n : Nat) (args : List Nat) := n + args.sum

def initial (i : Nat) := if i = 0 then 5 else 0

theorem alias_still_reads_twice :
    collect inputs {1,2,3} 4 {3} = [3,2,1] ∧
    resolve graph plus initial (collect inputs {1,2,3} 4 {3}) 3 = 17 ∧
    resolve graph plus initial (collect inputs {1,2,3} 4 {3}) 3 =
      resolve graph plus initial [3,2] 3 := by decide

/-- Missing row 2 can change the answer. -/
theorem missing_edge_changes_value :
    resolve graph plus initial (collect (fun _ => {1}) {1,2,3} 4 {3}) 3 ≠
      resolve graph plus initial [3,2] 3 := by decide

theorem upward_edges_can_repeat :
    collect (fun i => if i = 1 then {2} else {1}) {1,2} 4 {1} = [1,2,1,2] := by decide

end Controls

end Mettapedia.Machines.Places.DescendingDemand
