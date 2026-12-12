module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode

/-!
# Executable offers for already completed raw producer occurrences

The existing body and return rules traverse the retained list. The
catalogue supplies each local plan, including the append and prepend
continuations, without invoking the producer again or evaluating the
completed values.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECompletedNativeBatch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Leaf)
open HENativeOnTransform (Presentation atom)
open ContextualData (taskData)
open Mettapedia.GSLT.Compilation.Uniform.PureContinuationRules (Width)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (Offer)

variable {Context World : Type}

def bodyOffer (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (width : Width) (task : Task) (body : Leaf) (frames : List Continuation)
    (plan : HEBodyEntry.Plan (env.view world scope) env.lookup p task body frames)
    (length : frames.length = width.slots.length) :
    Offer (HEControlOnTransform.operations code env p) :=
  ⟨HEBodyReturnOnTransform.bodyPort width, [atom (code.world world), atom (code.context scope), atom (taskData task)],
    HEBodyReturnOnTransform.replyData body frames, by
      have valid : HEBodyReturnOnTransform.bodyRead code env p width _ _ :=
        ⟨world, scope, task, body, frames, rfl, plan, length, rfl⟩
      cases width <;> exact valid⟩

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (live : List Atom) (names : List String)
    (caller : Option Atom) (original : Entry.Value) : List Result → List (Offer (HEControlOnTransform.operations code env p))
  | [] =>
    let site := Boundary.native original none .completed
    [bodyOffer code env p world scope .direct (.boundaryBatch live names caller site [])
      (.returning []) [] .batchNil rfl]
  | first :: rest =>
    let site := Boundary.native original none .completed
    let current := Task.boundary live names caller site first.1 first.2
    let later := Task.boundaryBatch live names caller site rest
    [bodyOffer code env p world scope .one (.boundaryBatch live names caller site (first :: rest))
       (.work current) [.append later] .batchCons rfl,
     bodyOffer code env p world scope .direct current (.returning [first]) [] .nativeCompletedRaw rfl,
     HELookupBatchCode.appendOffer code env p later [first],
     HELookupBatchCode.prependOffer code env p [first] rest] ++
       offers code env p world scope live names caller original rest

end Mettapedia.Languages.MeTTa.SpaceTheory.HECompletedNativeBatch
