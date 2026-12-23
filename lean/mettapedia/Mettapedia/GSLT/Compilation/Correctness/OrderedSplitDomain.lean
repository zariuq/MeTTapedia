module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitRead

/-!
# Exact symbolic domain of the two-phase open job

A field threaded unchanged across both commitments must have the
same interpretation in all three views. This condition on the
argument is necessary and sufficient. No validity assumption on a
child proof is required. The agreeing case includes arbitrarily
large open syntax, subject only to that equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

abbrev f := use front 2
abbrev g := use back 3

def applyEarly := (image front).plan.term
def applyLate := (image back).plan.term

def Stable (u : Pattern) := applyEarly u = chosen.term u ∧ applyLate u = chosen.term u

variable {u : Pattern}

theorem first_branch (u : Pattern) : f.send (branch .source u) = branch .early (applyEarly u) := rfl
theorem last_branch (u : Pattern) : g.send (branch .source u) = branch .late (applyLate u) := rfl
theorem first_box (u : Pattern) : f.send (box .source u) = box .early (applyEarly u) := rfl
theorem last_box (u : Pattern) : g.send (box .source u) = box .late (applyLate u) := rfl
theorem first_leaf (u : Pattern) : f.send (single .source u) = single .early (applyEarly u) := rfl
theorem last_leaf (u : Pattern) : g.send (single .source u) = single .late (applyLate u) := rfl

theorem leaf_fits (ok : Stable u) : (chosen.slot 3 0).Fits (single .source u) := by
  refine ⟨by intro h;contradiction,?_⟩
  change Native.follow (beginAt .early (chosen.term u))
    [f.send (single .source u),g.send (single .source u)] = some (endAt .late (chosen.term u))
  rw [first_leaf,last_leaf,ok.1,ok.2]
  simp [Native.follow,single,beginAt,endAt]

theorem branch_fits (ok : Stable u) : chosen.Fits (branch .source u) := by
  refine ⟨by intro h;contradiction,?_⟩
  change Native.follow (branch .early (chosen.term u)).start
    [f.send (branch .source u),g.send (branch .source u)] = some (branch .late (chosen.term u)).finish
  rw [first_branch,last_branch,ok.1,ok.2]
  simp [Native.follow,branch,inputName,outputName,params,atom]

theorem box_fits : chosen.Fits (box .source u) ↔ Stable u := by
  have yes : chosen.steps (box .source u) ≠ [] := by intro h;contradiction
  rw [Schedule.Fits,Native.Connects,and_iff_right yes]
  change Native.follow (box .early (chosen.term u)).start
    [f.send (box .source u),g.send (box .source u)] = some (box .late (chosen.term u)).finish ↔ _
  rw [first_box,last_box]
  constructor
  · intro connected
    obtain ⟨left,tail⟩ := Native.cons_boundary connected
    obtain ⟨middle,endAt⟩ := Native.cons_boundary tail
    change some (box .late (applyLate u)).finish = some (box .late (chosen.term u)).finish at endAt
    simp [box,Batch.enclosed,Batch.grouped,branch,params] at left endAt
    exact ⟨left,endAt⟩
  · intro ok
    rw [ok.1,ok.2]
    simp [Native.follow,box,Batch.enclosed,branch,inputName,outputName,params,atom]

theorem leaf_sent (ok : Stable u) :
    Schedule.Related .rows (chosen.slot 3 0) earlier later (single .source u) := by
  refine .node (single_panels .source u) ?_ (leaf_fits ok) ?_ ?_
  · intro d part
    change d ∈ [f,g] at part
    rcases List.mem_cons.mp part with rfl | m
    · exact single_panels .early _
    · rw [List.mem_singleton.mp m]
      exact single_panels .late _
  · intro _ _ hit;contradiction
  · intro _ _ hit;contradiction

theorem quick_sent :
    Schedule.Related .rows (chosen.slot 3 1) earlier later (apart .source) := by
  have sent : Schedule.Related .rows chosen earlier later (box .source x) := carried.2.1
  have job : Schedule.Related .rows chosen earlier later (branch .source x) :=
    sent.child (box_panels .source x) (n := 0) rfl List.mem_cons_self
  exact job.child (branch_panels .source x) (n := 1) rfl List.mem_cons_self

theorem covered (u : Pattern) (n : Nat) (ms : List Mark)
    (atN : (record .source u)[n]? = some ms) :
    ∃ d ∈ chosen.phases, d.keep 3 n := by
  have lt : n < 4 := (List.getElem?_eq_some_iff.mp atN).choose
  interval_cases n
  · exact ⟨f,List.mem_cons_self,rfl⟩
  · exact ⟨f,List.mem_cons_self,rfl⟩
  · exact ⟨f,List.mem_cons_self,rfl⟩
  · exact ⟨g,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩

theorem children (ok : Stable u) :
    Native.Scoped.Supplied .rows chosen Batch.source entry.language Batch.target entry.language
      3 (record .source u) := by
  intro n ms atN j c atJ
  have lt : n < 4 := (List.getElem?_eq_some_iff.mp atN).choose
  interval_cases n
  · obtain rfl := Option.some.inj atN
    rw [List.mem_singleton.mp (show c ∈ [single .source u] from List.mem_of_getElem? atJ)]
    exact leaf_sent ok
  · obtain rfl := Option.some.inj atN
    rw [List.mem_singleton.mp (show c ∈ [apart .source] from List.mem_of_getElem? atJ)]
    exact quick_sent
  · obtain rfl := Option.some.inj atN
    exact nomatch (show c ∈ ([] : List Call) from List.mem_of_getElem? atJ)
  · obtain rfl := Option.some.inj atN
    exact nomatch (show c ∈ ([] : List Call) from List.mem_of_getElem? atJ)

theorem local_job (ok : Stable u) :
    Native.Scoped.header .rows chosen Batch.source entry.language Batch.target entry.language
      (branch .source u) = some (3,record .source u) := by
  refine Native.Scoped.header_iff.mpr ⟨branch_panels .source _,branch_fits ok,?_,covered u⟩
  intro d part
  change d ∈ [f,g] at part
  rcases List.mem_cons.mp part with rfl | m
  · exact branch_panels .early _
  · rw [List.mem_singleton.mp m]
    exact branch_panels .late _

theorem job_sent (ok : Stable u) :
    Schedule.Related .rows chosen earlier later (branch .source u) :=
  Native.Scoped.join (local_job ok) (children ok)

theorem local_box (ok : Stable u) :
    Native.Scoped.header .rows chosen Batch.source entry.language Batch.target entry.language
      (box .source u) = some (0,[[.step (branch .source u)]]) := by
  refine Native.Scoped.header_iff.mpr ⟨box_panels .source _,box_fits.mpr ok,?_,?_⟩
  · intro d part
    change d ∈ [f,g] at part
    rcases List.mem_cons.mp part with rfl | m
    · exact box_panels .early _
    · rw [List.mem_singleton.mp m]
      exact box_panels .late _
  · exact fun _ _ _ => ⟨f,List.mem_cons_self,rfl⟩

theorem box_sent : Schedule.Related .rows chosen earlier later (box .source u) ↔ Stable u := by
  refine ⟨fun h => box_fits.mp h.fits,fun ok => Native.Scoped.join (local_box ok) ?_⟩
  intro n ms atN j c atJ
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? atN)
  rw [List.mem_singleton.mp (show c ∈ [branch .source u] from List.mem_of_getElem? atJ)]
  exact job_sent ok

#print axioms children
#print axioms box_sent

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
