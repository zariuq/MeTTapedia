module

public import Mettapedia.Machines.ImageOnline

/-!
# Exact table capacity for a fixed order of comparison

With one possible request sequence, prediction reduces to keeping
a charged key until its last use. Future demands supply only eviction
advice. Incorrect advice may lose work but cannot create a hit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

open Forecast Reuse

variable {V T L K : Type}

namespace Forecast

variable [DecidableEq K] {charge : K → Bool} {past : Finset K}
    {allKeys left right : List K} {cap : Nat}

theorem one_tail (parts : allKeys = left ++ right) :
    required charge past (left.foldl advance [allKeys]) = live charge past right := by
  subst allKeys
  ext q
  simp only [required_iff,after,List.mem_singleton,List.append_cancel_left_eq,mem_live]
  simp
  tauto

theorem single_iff :
    Fits charge cap past [allKeys] ↔ width charge past allKeys ≤ cap := by
  rw [width_le]
  constructor
  · intro predicted left right parts
    rw [← one_tail parts]
    exact predicted left
  · intro cuts left
    by_cases used : ∃ rest, allKeys = left ++ rest
    · obtain ⟨rest,eq⟩ := used
      rw [one_tail eq]
      exact cuts left rest eq
    have empty : required charge (past ∪ left.toFinset) (left.foldl advance [allKeys]) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q held
      obtain ⟨_,_,suffix,seen,_⟩ := (required_iff _).mp held
      exact used ⟨suffix,(List.mem_singleton.mp (after.mp seen)).symm⟩
    simp [empty]

end Forecast

namespace Machine.Requests
variable [DecidableEq V] {M : Machine T V L} {cap : Nat} {charge : V × V → Bool}
    {work requests : List (V × V)}

/-- Least offline capacity over all exact-key retention policies. -/
theorem achievable_iff (silent : M.FreeLeaves charge) (plan : M.Requests ∅ work requests) :
    (∃ (S : Type) (cache : History V S) (ys : List (V × V)) (spent : Nat),
      cache.Exact ∧ cache.Capacity cap ∧ M.Cost cache cache.start work ys spent ∧
        (ys.filter charge).Nodup) ↔ width charge ∅ requests ≤ cap := by
  constructor
  · rintro ⟨_,_,_,_,key,space,run,once⟩
    exact minimum key space silent plan run once
  · intro room
    have possible : M.Covers [requests] := by
      intro qs h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨work,plan⟩
    obtain ⟨S,cache,key,space,all⟩ := (uniform_iff possible silent).mpr (single_iff.mpr room)
    obtain ⟨ys,spent,run,once⟩ := all requests List.mem_cons_self work plan
    exact ⟨S,cache,ys,spent,key,space,run,once⟩

end Machine.Requests
end Mettapedia.Machines.ImageAgreement
