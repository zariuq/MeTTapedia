module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedCalls

/-!
# Recursive closure of the grouped PeTTa call boundary

The source owns head resolution, non-call evaluation, and body selection.
A body can return an already produced value or hand evaluation a source
expression. In the latter case its nested calls use the same grouped
boundary. The unfolding bound is an observation of this finite model,
not a rejection or a claim about the evaluator's step count.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedRecursive

open MainlineTypeQueryGSLT
open MainlineGroupedCalls (Reached Operations)
open Mettapedia.Logic.ConstraintTypes (Trace)

structure Call where
  head : String
  arguments : List Term

inductive BodyReply where
  | value (value : Term)
  | expression (body : Term)

inductive Exit (World Fault : Type) where
  | unfoldingLimit (world : World) (expression : Term)
  | source (fault : Fault)
  deriving DecidableEq

structure Source (World Fault Effect : Type) where
  view : World → Snapshot
  call : World → Term → Option Call
  ordinary : World → Term → Trace (Reached World) (Exit World Fault) Effect
  enterBody : World → String → List Term → Trace (BodyReply × World) (Exit World Fault) Effect

variable {World Fault Effect : Type}

def operations (source : Source World Fault Effect)
    (reenter : World → Term → Trace (Reached World) (Exit World Fault) Effect) :
    Operations World (Exit World Fault) Effect where
  view := source.view
  evaluate := reenter
  invoke world head arguments :=
    (source.enterBody world head arguments).bind fun (reply, reached) =>
      match reply with
      | .value value => .answer (value,reached) .done
      | .expression body => reenter reached body

inductive Presentation where
  | incremental
  | wholePrefix

def invoke (presentation : Presentation) : Operations World (Exit World Fault) Effect →
    World → String → List Term → Trace (Reached World) (Exit World Fault) Effect :=
  match presentation with
  | .incremental => MainlineGroupedCalls.run
  | .wholePrefix => MainlineGroupedCalls.sourceRun

def evaluate (source : Source World Fault Effect) (presentation : Presentation) :
    Nat → World → Term → Trace (Reached World) (Exit World Fault) Effect
  | 0, world, expression => .fault (.unfoldingLimit world expression)
  | depth + 1, world, expression =>
      match source.call world expression with
      | none => source.ordinary world expression
      | some call => invoke presentation (operations source (evaluate source presentation depth))
          world call.head call.arguments

/-- The local grouped-call correspondence composes under every reached
argument and body. It compares exact finite traces, so no bound is treated
as a completed empty answer and no effect or multiplicity is forgotten. -/
theorem recursive_exact (source : Source World Fault Effect)
    (depth : Nat) (world : World) (expression : Term) :
    evaluate source .wholePrefix depth world expression =
      evaluate source .incremental depth world expression := by
  induction depth generalizing world expression with
  | zero => rfl
  | succ depth ih =>
      simp only [evaluate]
      cases call : source.call world expression with
      | none => rfl
      | some reached =>
          simp only [invoke]
          rw [MainlineGroupedCalls.source_run_exact]
          have smaller : evaluate source .wholePrefix depth = evaluate source .incremental depth := by
            funext w term
            exact ih w term
          rw [smaller]

theorem recursive_multiset (source : Source World Fault Effect)
    (depth : Nat) (world : World) (expression : Term) :
    ((evaluate source .wholePrefix depth world expression).answers : Multiset (Reached World)) =
      ((evaluate source .incremental depth world expression).answers : Multiset (Reached World)) := by
  rw [recursive_exact]

theorem unfolding_limit_is_retained (source : Source World Fault Effect)
    (presentation : Presentation) (world : World) (expression : Term) :
    (evaluate source presentation 0 world expression).terminalFault = some (.unfoldingLimit world expression) :=
  rfl

#print axioms recursive_exact
#print axioms recursive_multiset
#print axioms unfolding_limit_is_retained

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedRecursive
