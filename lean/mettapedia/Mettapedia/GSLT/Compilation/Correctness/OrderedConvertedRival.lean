module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# A second provider issues the same events without the chosen reply

The rival answers with Wrap(C) itself. Both native contractions now
succeed directly. Together with the same boundary equation they issue
the identical path at the erased observation. The original chosen
receipt requires D and is impossible with this provider.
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

def literal (env : RelationEnv) (k : Declaration) :=
  [one,two].map fun c => checkStep env k.language c.start c.proof == some c.finish

def readings (k : Declaration) := (literal server k,literal rival k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem tested : readings new.entry = ([false,false],[true,true]) := by
  apply Option.some.inj
  rw [← Option.map_some (f := readings),← server_eq]
  kernel_reflexivity

theorem issued (order : Nat → Bool) (frames : Control.FrameSet) :
    ContextualReduction.Trace
      (segment .equational order frames (new.result rival).program)
      [Native.Route.observation one,Native.Route.observation two] (scope start) (scope stop) ∧
    ¬Checked rival (equivalentSetoid rival new.definition) := by
  have yes := (Prod.mk.inj tested).2
  simp only [literal,List.map_cons,List.map_nil,List.cons.injEq,and_true,beq_iff_eq,
    checkStep_eq_some_iff] at yes
  have fit : Native.Copying.Converting.Joins (equivalentSetoid rival new.definition)
      start stop [one,two] := by
    refine ⟨by simp,?_⟩
    rw [positions.2.2.2]
    simp [Native.Copying.Converting.Satisfies,transition]
  refine ⟨Native.Copying.Converting.trace fit ?_ order frames,rejected⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact stepValid_equational_of_presentation _ _ yes.1
  · rw [List.mem_singleton.mp m]
    exact stepValid_equational_of_presentation _ _ yes.2

theorem literal_refusal :
    checkStep server new.definition one.start one.proof ≠ some one.finish ∧
    checkStep server new.definition two.start two.proof ≠ some two.finish := by
  have no := (Prod.mk.inj tested).1
  simp only [literal,List.map_cons,List.map_nil,List.cons.injEq,and_true,beq_eq_false_iff_ne] at no
  exact no

#print axioms issued
#print axioms literal_refusal

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
