module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchDomain

/-!
# Arbitrary installed batches through two receiving commitments

The source witness and the direct and two-phase transports have
exactly the same domain. This includes empty vectors and all
repetitions, without bounding the number of ordered recursive visits.
The phase boundary is Pending on the interpreted vector. Each member
also crosses the Middle boundary in its own local proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

open Native (Route Schedule)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

variable {xs : List Pattern}

def converted (xs : List Pattern) := xs.map (image .direct).plan.term

theorem same (p : Phase) (ok : Good xs) :
    xs.map (image p).plan.term = converted xs := by
  apply List.map_congr_left
  intro x mem
  rcases atom_cases (ok x mem) with rfl | rfl <;> rfl

theorem boundaries (ok : Good xs) :
    route.term (sweep xs) = (image .front).plan.term (sweep xs) ∧
    (image .front).plan.term (finished xs) = .apply "Pending" [vec (converted xs)] ∧
    (image .front).plan.term (finished xs) = (image .back).plan.term (sweep xs) ∧
    (image .back).plan.term (finished xs) = route.term (finished xs) := by
  have eq : route.term = (image .direct).plan.term := rfl
  simp only [eq,start,finish,same _ ok]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fitting {c : Call}
    (l : route.term c.start = (image .front).plan.term c.start)
    (m : (image .front).plan.term c.finish = (image .back).plan.term c.start)
    (r : (image .back).plan.term c.finish = route.term c.finish) : route.Fits c := by
  refine ⟨by simp [Route.steps,route],?_⟩
  change Native.follow (route.term c.start)
    [(image .front).plan.send c,(image .back).plan.send c] = _
  simp [Native.follow,Plan.send,l,m,r]

theorem alignment (ok : Good xs) :
    Route.Aligned .rows route source input.definition (boxed xs) := by
  obtain ⟨l,_,m,r⟩ := boundaries ok
  have atSweep : route.Fits (innerCall xs) := fitting l m r
  have outer : route.Fits (boxed xs) :=
    fitting (congrArg (grouped "Box") l) (congrArg (grouped "Box") m)
      (congrArg (grouped "Box") r)
  refine .node outer (body_whole .direct xs).localCalls ?_
  intro c mem
  rw [List.mem_singleton.mp mem]
  refine .node atSweep (sweep_whole .direct ok 1).localCalls ?_
  intro d hit
  obtain ⟨x,part,rfl⟩ := List.mem_map.mp hit
  refine .node ?_ (discharged .direct (ok x part)).localCalls (fun _ m => nomatch m)
  rcases atom_cases (ok x part) with rfl | rfl
  · exact boundary.2.2.1
  · exact boundary.2.2.2.1

theorem sent_iff :
    Route.Sends .rows route source input.definition target output.definition (boxed xs) ↔ Good xs := by
  refine ⟨fun h => boxed_valid.mp h.source,fun ok => Route.sends_iff.mpr ⟨alignment ok,?_⟩⟩
  intro f part
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl <;> exact linked _ ok

theorem accepts_iff :
    Schedule.accepts .rows route.schedule source input.definition target output.definition
      (boxed xs) ↔
    checkStep source input.definition (boxed xs).start (boxed xs).proof = some (boxed xs).finish := by
  rw [Route.schedule_accepts,Route.accepts_iff,sent_iff,checked_iff]

theorem emitted (ok : Good xs) (order : Nat → Bool) (frames : Control.FrameSet) :
    segment .equational order frames (input.result source).program
      (Route.observation (boxed xs)) (scope (boxed xs).start) (scope (boxed xs).finish) ∧
    ContextualReduction.Trace
      (segment .equational order frames (output.result target).program)
      [Route.observation ((image .front).plan.send (boxed xs)),
       Route.observation ((image .back).plan.send (boxed xs))]
      (scope (route.term (boxed xs).start)) (scope (route.term (boxed xs).finish)) := by
  have issued := Route.emitted input output (boxed xs) source target
    (Route.accepts_iff.mpr (sent_iff.mpr ok)) order order .equational .equational frames frames
  exact ⟨issued.1,issued.2.2⟩

theorem repeated_batches (n : Nat) :
    Schedule.accepts .rows route.schedule source input.definition target output.definition
      (boxed (List.replicate n b)) := by
  rw [accepts_iff,checked_iff]
  intro x mem
  rw [(List.mem_replicate.mp mem).2]
  exact List.mem_cons_of_mem _ List.mem_cons_self

#print axioms accepts_iff
#print axioms emitted
#print axioms repeated_batches

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
