module

public import Mettapedia.Machines.ImageStack

/-!
# Simultaneously optimal bounds for a fixed order of comparison

The ideal requests are generated from the starting work and the
machine alone. At minimum visit count, every exact-key implementation
requires both the peak stack length and the peak number of live
nonterminal keys. The two lower bounds can be attained together by
an offline eviction policy. Extra visits may allow a smaller table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Machine.Requests

open Reuse

variable {V T L State : Type} [DecidableEq V] {M : Machine T V L} {h : History V State}
  {work xs qs : List (V × V)} {space n cap : Nat}

theorem optimal_schedule (plan : M.Requests ∅ work qs) (key : h.Exact)
    (run : M.Cost h h.start work xs n) (once : (xs.filter (charged M.edges)).Nodup) :
    n = qs.length ∧ (∀ p, p ∈ qs.toFinset ↔ M.Reached work p) ∧
    ∀ room, M.walk h room n h.start work = true ↔ M.peak ∅ work.length qs ≤ room := by
  obtain ⟨requests,shape,spent,members,execution⟩ :=
    run.profile (past := ∅) key once (by simp) (fun p hit => (h.empty p hit).elim)
  obtain rfl := plan.unique shape
  refine ⟨spent, ?_, execution⟩
  intro p
  simpa only [Finset.notMem_empty,false_or,List.mem_toFinset,run.visited_iff key] using
    (members p).symm

theorem measure (plan : M.Requests ∅ work qs) :
    (∀ p, p ∈ qs.toFinset ↔ M.Reached work p) ∧
      qs.length = work.length + (∑ p ∈ qs.toFinset, M.edges p) := by
  obtain ⟨_,_,_,_,exactKey,_,run,once⟩ :=
    (achievable_iff M.free_at_leaves plan).mpr le_rfl
  obtain ⟨spent,graph,_⟩ := optimal_schedule plan exactKey run once
  exact ⟨graph, spent.symm.trans ((run.minimum_visits exactKey graph).2.mpr once)⟩

theorem least_fuel (plan : M.Requests ∅ work qs) (key : h.Exact)
    (ok : M.walk h space n h.start work = true) : qs.length ≤ n := by
  obtain ⟨graph,edges⟩ := plan.measure
  rw [edges]
  exact visit_bound key ok graph

/-- At the least possible number of visits, these are the precise
admissible combinations of table capacity and stack allowance. -/
theorem optimal_iff (plan : M.Requests ∅ work qs) :
    (∃ (S : Type) (cache : History V S), cache.Exact ∧ cache.Capacity cap ∧
      M.walk cache space qs.length cache.start work = true) ↔
      width (charged M.edges) ∅ qs ≤ cap ∧ M.peak ∅ work.length qs ≤ space := by
  constructor
  · rintro ⟨_,cache,key,table,ran⟩
    obtain ⟨_,_,run,bound⟩ := M.measured cache ran
    obtain ⟨graph,length⟩ := plan.measure
    have facts := run.minimum_visits key graph
    rw [length] at bound
    have once := facts.2.mp (Nat.le_antisymm bound facts.1)
    obtain ⟨spent,_,exec⟩ := optimal_schedule plan key run once
    exact ⟨minimum key table M.free_at_leaves plan run once, (exec space).mp (by rwa [spent])⟩
  · rintro ⟨capacity,room⟩
    obtain ⟨S,cache,ys,spent,key,table,run,once⟩ :=
      (achievable_iff M.free_at_leaves plan).mpr capacity
    obtain ⟨time,_,exec⟩ := optimal_schedule plan key run once
    refine ⟨S,cache,key,table,?_⟩
    rw [← time]
    exact (exec space).mpr room

end Mettapedia.Machines.ImageAgreement.Machine.Requests
