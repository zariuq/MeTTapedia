module

public import Mettapedia.Machines.ImageLastUse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Minimum work with bounded storage for comparison pairs

Expanding a pair pays once for each child occurrence. Even if a leaf
is expanded twice it generates no new visits. Charging one additional
unit for the expansion itself would instead require retaining repeated
leaves as well. The two capacity bounds need not coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L State K : Type}

namespace Reuse
variable [DecidableEq K]

def charged (weight : K → Nat) (k : K) := decide (weight k ≠ 0)

/-- The excess over the sum on distinct keys is exactly the cost of
reopening repeated keys. Zero-weight keys need no retention. -/
theorem charges (weight : K → Nat) (xs : List K) :
    (∑ p ∈ xs.toFinset, weight p) ≤ (xs.map weight).sum ∧
    ((xs.map weight).sum = (∑ p ∈ xs.toFinset, weight p) ↔
      (xs.filter (charged weight)).Nodup) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨le,eq⟩ := ih
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases earlier : p ∈ xs
    · rw [Finset.insert_eq_of_mem (by simpa using earlier)]
      by_cases free : weight p = 0
      · simpa [charged,free] using And.intro le eq
      · have lt : (∑ q ∈ xs.toFinset, weight q) < weight p + (xs.map weight).sum := by omega
        exact ⟨lt.le, by simp [charged,free,earlier,lt.ne']⟩
    · rw [Finset.sum_insert (by simpa using earlier)]
      refine ⟨Nat.add_le_add_left le _, ?_⟩
      rw [Nat.add_left_cancel_iff, eq, List.filter_cons]
      split
      · simp [earlier]
      · rfl

end Reuse

variable {M : Machine T V L} {h : History V State} {s : State}
    {work requests xs : List (V × V)} {space n cap : Nat}

theorem History.Exact.safe (key : h.Exact) (M : Machine T V L) :
    h.hits ⊆ M.earlyRegion := by
  rintro ⟨p,q⟩ found
  obtain rfl := key p q found
  exact M.same_images rfl rfl

namespace Machine
open Reuse

/-- A measured schedule is executable with its counted visits as
fuel. Its work list can never be longer than the remaining visits. -/
theorem Cost.executes (run : M.Cost h s work xs n) (room : n ≤ space) :
    M.walk h space n s work = true := by
  induction run with
  | empty => rfl
  | @hit s p old tail xs n query later ih =>
    have length := later.visits
    have fits : 0 + tail.length ≤ space := by omega
    rw [walk,schedule,query]
    simpa only [List.length_nil,ite_eq_left fits,List.nil_append] using ih (by omega)
  | @visit s p tail children xs n query step later ih =>
    have length := later.visits
    rw [List.length_append] at length
    have fits : children.length + tail.length ≤ space := by omega
    rw [walk,schedule,query]
    simp only [step,ite_eq_left fits]
    exact ih (by omega)

theorem free_at_leaves (M : Machine T V L) : M.FreeLeaves (charged M.edges) := by
  intro p silent children step
  simp [charged,edges,step] at silent
  exact silent

variable [DecidableEq V] {reachable : Finset (V × V)}

theorem Cost.expanded (key : h.Exact) (run : M.Cost h h.start work xs n)
    (graph : ∀ q, q ∈ reachable ↔ M.Reached work q) :
    xs.toFinset = reachable := by
  ext q
  rw [List.mem_toFinset,run.visited_iff key,graph]

theorem Cost.minimum_visits (key : h.Exact) (run : M.Cost h h.start work xs n)
    (graph : ∀ q, q ∈ reachable ↔ M.Reached work q) :
    work.length + (∑ q ∈ reachable, M.edges q) ≤ n ∧
    (n = work.length + (∑ q ∈ reachable, M.edges q) ↔ (xs.filter (charged M.edges)).Nodup) := by
  rw [run.visits, ← run.expanded key graph, Nat.add_left_cancel_iff]
  obtain ⟨lower,tight⟩ := charges M.edges xs
  exact ⟨Nat.add_le_add_left lower _,tight⟩

/-- Count a stack removal as one visit. All exact tables need at
least the displayed amount of fuel on a successful run. -/
theorem visit_bound (key : h.Exact) (ran : M.walk h space n h.start work = true)
    (graph : ∀ q, q ∈ reachable ↔ M.Reached work q) :
    work.length + (∑ q ∈ reachable, M.edges q) ≤ n := by
  obtain ⟨_,_,run,enough⟩ := M.measured h ran
  exact (run.minimum_visits key graph).1.trans enough

theorem Requests.fuel_iff (plan : M.Requests ∅ work requests)
    (graph : ∀ q, q ∈ reachable ↔ M.Reached work q)
    (room : work.length + (∑ q ∈ reachable, M.edges q) ≤ space) :
    (∃ (S : Type) (cache : History V S), cache.Exact ∧ cache.Capacity cap ∧
      M.walk cache space (work.length + ∑ q ∈ reachable, M.edges q) cache.start work = true) ↔
    width (charged M.edges) ∅ requests ≤ cap := by
  rw [← achievable_iff M.free_at_leaves plan]
  constructor
  · rintro ⟨S,cache,key,limit,ran⟩
    obtain ⟨ys,spent,run,bound⟩ := M.measured cache ran
    have facts := run.minimum_visits key graph
    exact ⟨S,cache,ys,spent,key,limit,run,facts.2.mp (Nat.le_antisymm bound facts.1)⟩
  · rintro ⟨S,cache,ys,spent,key,limit,run,once⟩
    have amount := (run.minimum_visits key graph).2.mpr once
    rw [← amount] at room ⊢
    exact ⟨S,cache,key,limit,run.executes room⟩

theorem Requests.once_iff (plan : M.Requests ∅ work requests) :
    (∃ (S : Type) (cache : History V S) (ys : List (V × V)) (spent : Nat),
      cache.Exact ∧ cache.Capacity cap ∧ M.Cost cache cache.start work ys spent ∧
        ys.Nodup) ↔ width (fun _ => true) ∅ requests ≤ cap := by
  simpa using achievable_iff (charge := fun _ => true) (cap := cap) (by simp [FreeLeaves]) plan

end Machine
end Mettapedia.Machines.ImageAgreement
