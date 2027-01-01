module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchChecks
public import Mettapedia.GSLT.Compilation.Correctness.OrderedRoutePrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A copied operation through two commitments beneath a binder

Each source Step(x) becomes Pair(x,x), then Middle(x), then Result(x).
The sweep passes through Pending, including when enclosed in Box. The
middle sweep cannot be certified by testing just its exterior terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Native (Route localCalls)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

def phased (p : Phase) := (image p).plan.send trial

def route : Route :=
  ⟨(image .direct).plan.term,(image .direct).plan.natural,[image .front,image .back]⟩

def payload : Call := {sample data with depth := 1}
def recursive (x : Pattern) : Call := ⟨0,.apply "Step" [x],leaf x,ret x⟩

def hierarchy (l : LanguageDef.Source) :=
  [trial,payload,recursive a,recursive b].map (localCalls .rows source l)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem levels :
    hierarchy input.definition =
    [some [payload],some [recursive a,recursive b,recursive a],some [],some []] := by
  apply Option.some.inj
  rw [← pair_eq (fun l _ => hierarchy l)]
  kernel_reflexivity

end

theorem boundary :
    route.Fits trial ∧ route.Fits payload ∧ route.Fits (recursive a) ∧ route.Fits (recursive b) ∧
    (phased .front).finish = grouped "Box" (.apply "Pending" [vec [a,sealedA,a]]) ∧
    (phased .front).finish = (phased .back).start ∧
    ((image .front).plan.send (recursive b)).finish = .apply "Middle" [sealedA] ∧
    ((image .back).plan.send (recursive b)).finish = .apply "Result" [sealedA] := by
  decide +kernel

theorem aligned : Route.Aligned .rows route source input.definition trial := by
  have found := levels
  simp only [hierarchy,List.map_cons,List.map_nil,List.cons.injEq,and_true] at found
  obtain ⟨outer,sweep,first,second⟩ := found
  obtain ⟨outside,inside,aa,bb,_⟩ := boundary
  refine .node outside outer ?_
  intro c mem
  rw [List.mem_singleton.mp mem]
  refine .node inside sweep ?_
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact .node aa first (fun _ m => nomatch m)
  · exact .node bb second (fun _ m => nomatch m)
  · exact .node aa first (fun _ m => nomatch m)

theorem sent : Route.Sends .rows route source input.definition target output.definition trial := by
  refine Route.sends_iff.mpr ⟨aligned,?_⟩
  intro f h
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact Native.accepts_iff.mp (accepted .front).2.1
  · exact Native.accepts_iff.mp (accepted .back).2.1

theorem issued (order : Nat → Bool) (frames : Control.FrameSet) :
    segment .equational order frames (input.result source).program
      (Route.observation trial) (scope trial.start) (scope trial.finish) ∧
    ContextualReduction.Trace
      (segment .equational order frames (output.result target).program)
      [Route.observation (phased .front),Route.observation (phased .back)]
      (scope (route.term trial.start)) (scope (route.term trial.finish)) := by
  have path := Route.emitted input output trial source target (Route.accepts_iff.mpr sent)
    order order .equational .equational frames frames
  exact ⟨path.1,path.2.2⟩

/-- Keep both valid receiving phases and their exterior endpoints,
but leave Step untranslated at the requested observation. -/
def wrong : Route :=
  let p := Plan.templates ((templates .direct).filter (·.symbol != "Step")) id
  Route.mk p.term p.natural route.phases

theorem mismatch :
    wrong.Fits trial ∧ wrong.Fits payload ∧ ¬ wrong.Fits (recursive a) ∧
    (∀ f ∈ wrong.phases, Native.Linked .rows f source input.definition target output.definition trial) ∧
    ¬ Route.accepts .rows wrong source input.definition target output.definition trial := by
  have bad : ¬ wrong.Fits (recursive a) := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,bad,fun _ h => sent.phase h,?_⟩
  intro hit
  have found := levels
  simp only [hierarchy,List.map_cons,List.map_nil,List.cons.injEq,and_true] at found
  have all := (Route.sends_iff.mp (Route.accepts_iff.mp hit)).1
  have inner := all.child found.1 (List.mem_singleton_self _)
  exact bad (inner.child found.2.1 List.mem_cons_self).fits

#print axioms sent
#print axioms issued
#print axioms mismatch

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
