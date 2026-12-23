module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyOpen
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyLineage

/-!
# The installed receiver checks each copy independently

The fresh guard observes the caller's free name, and the same open
argument occupies all four occurrences in the two Pair requests. The
second recursive check takes place in its own frame. Its successful
match must preserve the assignment established by the first check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Split.OpenJob (initial single step fast test leafPremise checkPremise apart answer params
  branch branch_panels job applyEarly applyLate record InputsAt data)
open Substitution (liftBVars liftBVars_zero)

abbrev entryFrame := schematic.start repeatBoth
abbrev afterOne := schematic.next entryFrame
abbrev afterTwo := schematic.next afterOne
abbrev afterThree := schematic.next afterTwo
abbrev afterFour := schematic.next afterThree

def children (u : Pattern) : List Witness :=
  [step .early u,step .early u,fast .early u,.base (initial .early u),.base (initial .early u)]

def callsAt (u : Pattern) : List Native.Mark :=
  [.step (Split.OpenJob.single .early u),.step (Split.OpenJob.single .early u),.step (apart .early),
    answer .early u,answer .early u]

def output (u : Pattern) : Call :=
  ⟨1,.apply "Start" (params .early u),.rule 9 (initial .early u) (children u),
    .apply "Pending" (params .early u)⟩

variable (u : Pattern)

theorem matched : schematic.matchLeft repeatBoth (output u).start = [initial .early u] := by
  change [[("x",liftBVars 0 0 u),_,_]] = _
  rw [liftBVars_zero]
  rfl

theorem reduced : ruleReduct? repeatBoth (initial .early u) .schematic = some (output u).finish := by
  change some (Pattern.apply _ [Split.v,liftBVars 0 0 u,_]) = _
  rw [liftBVars_zero]
  rfl

theorem repeated_step (s : Frame) (atPhase : s = entryFrame ∨ s = afterOne) :
    Native.one .rows Batch.target receiver.definition s (initial .early u) (leafPremise .early)
      (step .early u) = some ([.step (Split.OpenJob.single .early u)],initial .early u) := by
  refine Batch.Uniform.observed (c := Split.OpenJob.single .early u) ?_ ?_ ?_
    (Split.OpenJob.resolved .early u)
  · rcases atPhase with rfl | rfl <;> rfl
  · rcases atPhase with rfl | rfl <;> exact Split.OpenJob.requested .early u
  · rcases atPhase with rfl | rfl <;> exact Split.OpenJob.outputs .early u

theorem quick :
    Native.one .rows Batch.target receiver.definition afterTwo (initial .early u) checkPremise
      (fast .early u) = some ([.step (apart .early)],initial .early u) := by
  apply Batch.Uniform.observed (c := apart .early) <;> rfl

theorem query (s : Frame) (pos : s = afterThree ∨ s = afterFour) :
    Native.one .rows Batch.target receiver.definition s (initial .early u) (test .early)
      (.base (initial .early u)) = some ([answer .early u],initial .early u) := by
  rcases pos with rfl | rfl <;>
    exact Batch.Uniform.answer (leg := some .front) (x := "y") (u := Batch.sealedA) rfl rfl rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)

theorem sequence :
    Native.sequence .rows Batch.target receiver.definition entryFrame (initial .early u)
      repeatBoth.premises (children u) = some (callsAt u,initial .early u) := by
  have one := repeated_step u entryFrame (Or.inl rfl)
  have two := repeated_step u afterOne (Or.inr rfl)
  have three := quick u
  have four := query u afterThree (Or.inl rfl)
  have five := query u afterFour (Or.inr rfl)
  unfold afterFour afterThree afterTwo afterOne at *
  change Native.sequence _ _ _ _ _
    [leafPremise .early,leafPremise .early,checkPremise,test .early,test .early] _ = _
  simp [Native.sequence,children,one,two,three,four,five,callsAt]

theorem read :
    Native.read .rows Batch.target receiver.definition (output u) = some (callsAt u) := by
  have site : receiver.definition.rewrites[9]? = some repeatBoth := by rw [rules];rfl
  have head : initial .early u ∈ schematic.matchLeft repeatBoth (output u).start := by
    rw [matched]
    exact List.mem_cons_self
  change Native.read _ _ _ ⟨1,(output u).start,.rule 9 (initial .early u) (children u),
    (output u).finish⟩ = _
  have seq := sequence u
  unfold entryFrame at seq
  simp [Native.read,site,head,seq,reduced,guard]

theorem sent :
    Native.panels .rows Batch.target receiver.definition (applied.send (branch .source u)) =
      some (applied.image.plan.site 3,applied.deliver 3 (Split.OpenJob.record .source u)) := by
  change Native.panels _ _ _ (output (applyEarly u)) = _
  rw [Native.panels,read]
  rfl

#print axioms repeated_step
#print axioms sequence
#print axioms sent

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob
