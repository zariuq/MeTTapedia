module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedDomain

/-!
# The installed client and the two server commitments

Front commits once and visits Use twice. Join converts the middle
representative. Back then commits and visits Use once. The conversion
has no separate event in the observed path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj client server rival law)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open ContextualReduction (segment)
open EvaluationScopedValues (scope)

theorem commitments (order : Nat → Bool) (frames : Control.FrameSet) :
    ScopedContexts.fires .equational order (old.result client).program
      requested.start requested.proof requested.finish ∧
    ContextualReduction.Trace
      (segment .equational order frames (new.result server).program)
      [Native.Route.observation one,Native.Route.observation two] (scope start) (scope stop) := by
  obtain ⟨clientStep,_,history⟩ :=
    accepted.emitted (fun _ => rfl) (fun _ => rfl) order frames
  have eq := congrArg Call.proof (call b)
  change original.proof.witness (index (sites old.entry)) = requested.proof at eq
  rw [eq] at clientStep
  change ContextualReduction.Trace _ ((path.erase.steps (original.call before)).map Native.Route.observation)
    _ _ at history
  rw [steps] at history
  exact ⟨clientStep,history⟩

theorem records :
    Native.Receipts.Run server new.definition (equivalentSetoid server new.definition)
      start one.proof pending copied ∧
    Native.Receipts.Run server new.definition (equivalentSetoid server new.definition)
      resume two.proof stop single := by
  have selected := (accepted.runs (fun _ => rfl) (fun _ => rfl)).2
  unfold path route at selected
  simp only [List.forall_mem_cons] at selected
  have c := call b
  change original.call (index (sites old.entry)) = requested at c
  rw [← retained.1,← retained.2]
  rw [c] at selected
  exact ⟨selected.1,selected.2.1⟩

theorem nonliteral :
    one.finish ≠ two.start ∧
    (equivalentSetoid server new.definition).r one.finish two.start ∧
    ¬Native.Connects start stop [one,two] := by
  exact ⟨by decide +kernel,transition _,by decide +kernel⟩

theorem received (hints next : List Pattern) (order : Nat → Bool)
    (frames : Control.FrameSet) :
    ∃ n, (Native.Copying.Converting.replay client (sites old.entry) server (sites new.entry)
      (TypedConversion.conditional client old.definition hints)
      (TypedConversion.conditional server new.definition next)
      original question path).run n ∧
    ContextualReduction.Trace
      (segment .equational order frames (new.result server).program)
      [Native.Route.observation one,Native.Route.observation two] (scope start) (scope stop) := by
  obtain ⟨n,ok⟩ := eventual hints next
  obtain ⟨_,_,_,history⟩ := Native.Copying.Converting.execute hints next
    (fun _ => rfl) (fun _ => rfl) ok order frames
  change ContextualReduction.Trace _ ((path.erase.steps (original.call before)).map Native.Route.observation)
    _ _ at history
  rw [steps] at history
  exact ⟨n,ok,history⟩

#print axioms commitments
#print axioms records
#print axioms nonliteral
#print axioms received

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
