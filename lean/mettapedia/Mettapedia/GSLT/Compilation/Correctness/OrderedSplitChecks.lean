module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitJobs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Two unequal siblings and their guard origins

The two successful origin assignments differ at the repeated guards.
Using guard two twice or changing the requested child of Back leaves
both issued witness trees unchanged. The source-relative check detects
both errors. The last three checks replay full formation records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open AuthoredCompilation (Declaration replayAt)
open Batch.Phase (direct front back)

def question : ContextualReduction.Judgment :=
  ⟨.ofList [("external",.base "T")],[],.base "T",.base "T"⟩

def recorded (env : RelationEnv) (d : Declaration) (c : Call) :=
  replayAt env question c.start c.proof c.finish d (Batch.tickets d c) 0

def checks (d : Declaration) :=
  [split d.language chosen,split d.language swapped,split d.language reused,
   split d.language wrong,split d.language chosen Batch.doubled,split d.language chosen Batch.missing,
   Schedule.accepts .native chosen Batch.source d.language Batch.doubled d.language original,
   recorded Batch.source d original,recorded Batch.target d first,recorded Batch.target d last]

open Control.OperatorTemplates.Typing (signature)

def signatures (d : Declaration) :=
  [images direct,images front,images back,wrongImages,exteriorImages].all
    (signature d.language d.language)

def results (d : Declaration) := (checks d,signatures d,split d.language exterior)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem passed_all :
    results entry = ([true,true,false,false,false,false,true,true,true,true],true,false) := by
  apply Option.some.inj
  rw [← Option.map_some (f := results),← installed_eq]
  kernel_reflexivity

theorem tested : checks entry = [true,true,false,false,false,false,true,true,true,true] :=
  (Prod.mk.inj passed_all).1

theorem signatures_pass :
    ∀ action ∈ [images direct,images front,images back,wrongImages,exteriorImages],
      signature entry.language entry.language action :=
  List.all_eq_true.mp (Prod.mk.inj (Prod.mk.inj passed_all).2).1

theorem mismatched_exterior :
    exterior.phases = chosen.phases ∧ exterior.steps original = [first,last] ∧
    exterior.Fits original ∧ exterior.Fits joint ∧ ¬exterior.Fits slow ∧
    ¬split entry.language exterior := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [(Prod.mk.inj (Prod.mk.inj passed_all).2).2]
    decide

theorem checks_pass :
    split entry.language chosen ∧ split entry.language swapped ∧ ¬ split entry.language reused ∧
    ¬ split entry.language wrong ∧ ¬ split entry.language chosen Batch.doubled ∧
    ¬ split entry.language chosen Batch.missing ∧
    Schedule.accepts .native chosen Batch.source entry.language Batch.doubled entry.language original ∧
    (visit Batch.source original).verify 0 ∧ (visit Batch.target first).verify 0 ∧
    (visit Batch.target last).verify 0 := by
  have eq := tested
  simp only [checks,List.cons.injEq,and_true] at eq
  simp only [Bool.not_eq_true]
  exact eq

theorem same_events :
    chosen.steps original = [first,last] ∧ swapped.steps original = [first,last] ∧
    reused.steps original = [first,last] ∧ wrong.steps original = [first,last] := by
  decide +kernel

theorem obligations :
    (chosen.slot 3 0).steps slow =
      [⟨0,.apply "Pair" [x,x],.rule 4 [("x",x)] [],.apply "Mid" [x]⟩,
       ⟨0,.apply "Mid" [x],.rule 5 [("x",x)] [],.apply "Result" [x]⟩] ∧
    (chosen.slot 3 1).steps quick =
      [⟨0,.apply "Check" [v,Batch.sealedA],
         .rule 1 [("y",Batch.sealedA),("v",v)] [.base [("y",Batch.sealedA),("v",v)]],Batch.done⟩] ∧
    (chosen.slot 3 2).phases.length = 1 ∧ (chosen.slot 3 3).phases.length = 1 ∧
    (reused.slot 3 2).phases.length = 2 ∧ (reused.slot 3 3).phases.length = 0 ∧
    (chosen.slot 3 0).Fits slow ∧ ¬ (wrong.slot 3 0).Fits slow := by
  decide +kernel

theorem sheet :
    RuleObservations.positions original.proof = [0,3,2,1] ∧
    RuleObservations.positions first.proof = [0,6,4,1] ∧
    RuleObservations.positions last.proof = [0,7,5] ∧
    first.finish = Batch.grouped "Box" (.apply "Pending" [v,x,Batch.sealedA]) ∧
    first.finish = last.start := by
  decide +kernel

#print axioms signatures_pass
#print axioms mismatched_exterior
#print axioms checks_pass
#print axioms same_events
#print axioms obligations
#print axioms sheet

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
