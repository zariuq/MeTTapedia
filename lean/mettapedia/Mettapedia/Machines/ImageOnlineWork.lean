module

public import Mettapedia.Machines.ImageOptimality
public import Mathlib.Data.List.Infix

/-!
# Optimal visits before the caller reveals the rest of the batch

At minimum visits each comparison request has a forced continuation
up to a repeated leaf. The table must therefore be able to retain
the union of the demands of all still possible continuations. The
forecast state itself ranges over a finite list defined by the
language. This space is separate from the table of pair identities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

namespace Forecast
variable {K : Type} [DecidableEq K]

/-- At most one state per listed prefix and the empty residual
language for requests that leave the prescribed family. -/
def states (book : List (List K)) : List (List (List K)) :=
  [] :: (book.flatMap List.inits).map fun prior => prior.foldl advance book

theorem reached (book : List (List K)) (prior : List K) :
    prior.foldl advance book ∈ states book := by
  unfold states
  cases h : prior.foldl advance book with
  | nil => exact List.mem_cons_self
  | cons suffix more =>
    have possible : prior ++ suffix ∈ book := after.mp (by rw [h]; exact List.mem_cons_self)
    have listed : prior ∈ book.flatMap List.inits :=
      List.mem_flatMap.mpr ⟨_,possible,(List.mem_inits ..).mpr ⟨suffix,rfl⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨prior,listed,h⟩)

theorem states_size (book : List (List K)) :
    (states book).length = (book.map List.length).sum + book.length + 1 := by
  unfold states
  rw [List.length_cons,List.length_map]
  induction book with
  | nil => rfl
  | cons q rest ih =>
    rw [List.flatMap_cons,List.length_append,List.length_inits,List.map_cons,List.sum_cons,
      List.length_cons]
    omega

end Forecast

open Forecast Reuse

namespace Machine
variable {V T L State : Type} [DecidableEq V] {M : Machine T V L}
    {h : History V State} {cap : Nat} {book : List (List (V × V))}

/-- One fixed policy runs each caller's work list at the minimum
number of visits and with just its corresponding stack allowance. -/
def OptimalOn (M : Machine T V L) (book : List (List (V × V))) (h : History V State) :=
  ∀ qs ∈ book, ∀ work, M.Requests ∅ work qs →
    M.walk h (M.peak ∅ work.length qs) qs.length h.start work = true

theorem optimal_on_iff (key : h.Exact) :
    M.OptimalOn book h ↔ M.Uniform (charged M.edges) book h := by
  constructor
  · intro smallest qs input work plan
    obtain ⟨xs,n,run,bound⟩ := M.measured h (smallest qs input work plan)
    obtain ⟨graph,len⟩ := plan.measure
    rw [len] at bound
    have facts := run.minimum_visits key graph
    exact ⟨xs,n,run,facts.2.mp (Nat.le_antisymm bound facts.1)⟩
  · intro all qs input work plan
    obtain ⟨xs,n,run,once⟩ := all qs input work plan
    obtain ⟨time,_,exec⟩ := plan.optimal_schedule key run once
    rw [← time]
    exact (exec _).mpr le_rfl

theorem uniform_minimum (possible : M.Covers book) :
    (∃ (S : Type) (cache : History V S), cache.Exact ∧ cache.Capacity cap ∧ M.OptimalOn book cache)
      ↔ Fits (charged M.edges) cap ∅ book := by
  rw [← uniform_iff possible M.free_at_leaves]
  constructor
  · rintro ⟨S,cache,key,size,ok⟩
    exact ⟨S,cache,key,size,(optimal_on_iff key).mp ok⟩
  · rintro ⟨S,cache,key,size,ok⟩
    exact ⟨S,cache,key,size,(optimal_on_iff key).mpr ok⟩

end Machine
end Mettapedia.Machines.ImageAgreement
