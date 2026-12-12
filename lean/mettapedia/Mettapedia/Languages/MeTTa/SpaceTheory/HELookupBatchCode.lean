module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries

/-!
# Compile a finite batch of directly returned equation bodies

Compile condition answers for the existing invocation, producer and return rules. The batch
declines a body that requires further function evaluation. Its answer table is a list of
licensed offers on one reached world, not executable evaluator control. In particular,
the common machine must still consume each retained occurrence and publish it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (WorldEnvironment Policy Result FunctionPending)
open Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Continuation)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData continuationData)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (Offer)
open HENativeOnTransform (Presentation atom answerField)
open HECheckedLookupPort (Batch ReplyPlan compile enter retry)
open HEInvocationEntry (Input Mode Request continuation)

variable {Context World : Type}

def functionShape : Atom → Bool
  | .expression [.symbol "function", _] => true
  | _ => false

private theorem functionShape_iff (value : Atom) : functionShape value = true ↔ Minimal.IsFunction value := by
  constructor
  · intro yes
    unfold functionShape at yes
    split at yes
    · exact ⟨_, rfl⟩
    · cases yes
  · rintro ⟨body, rfl⟩
    rfl

def needsFunction (p : Policy) (value : Entry.Value) : Bool :=
  functionShape value.erase && (decide (p.reentry = .reinterpret) || decide (value.status = .active))

theorem needsFunction_iff (p : Policy) (value : Entry.Value) : needsFunction p value = true ↔ FunctionPending p value := by
  simp only [needsFunction, FunctionPending, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, functionShape_iff]

def producerOffer (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (task : Task) : Option (Offer (HEControlOnTransform.operations code env p) × Result) :=
  match task with
  | .boundary live names caller .producer value frame =>
    if stopped : needsFunction p value = false then
      let answer : Result := (value, frame)
      some (⟨12, [atom (code.world world), atom (code.context scope), atom (taskData
          (.boundary live names caller .producer value frame))], HEBodyReturnOnTransform.replyData (.returning [answer]) [],
        by
          change HEBodyReturnOnTransform.bodyRead code env p .direct _ _
          have terminal : ¬ FunctionPending p value := by
            rw [← needsFunction_iff, stopped]
            decide
          exact ⟨world, scope, _, _, [], rfl, .producerRaw terminal, rfl, rfl⟩⟩, answer)
    else none
  | _ => none

def appendOffer (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (remaining : Task) (ready : List Result) : Offer (HEControlOnTransform.operations code env p) :=
  ⟨15, [atom (continuationData (.append remaining)), answerField ready],
    HEBodyReturnOnTransform.replyData (.work remaining) [.prepend ready],
    by
      change HEBodyReturnOnTransform.returnRead env.services p .one _ _
      exact ⟨.append remaining, ready, .work remaining, [.prepend ready], rfl, .ordinary .append, rfl, rfl⟩⟩

def prependOffer (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (ready suffix : List Result) : Offer (HEControlOnTransform.operations code env p) :=
  ⟨14, [atom (continuationData (.prepend ready)), answerField suffix],
    HEBodyReturnOnTransform.replyData (.returning (ready ++ suffix)) [],
    by
      change HEBodyReturnOnTransform.returnRead env.services p .direct _ _
      exact ⟨.prepend ready, suffix, .returning (ready ++ suffix), [], rfl, .ordinary .prepend, rfl, rfl⟩⟩

structure Compiled (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy) where
  offers : List (Offer (HEControlOnTransform.operations code env p))
  produced : List Result

/-- Prepare the exact replies to the saved invocation, body and continuation requests.
The caller retains the original snapshot even if this batch is compiled in a new world. -/
def compileRetries (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (current : World) (scope : Context) (input : Input) (caller : Option Atom) (snapshot : Space)
    (batch : Batch snapshot input (.raw caller)) (unifyBudget : Nat) :
    (pending : List EquationWork) → pending.Sublist batch.val → Option (Compiled code env p)
  | [], kept => do
    let done ← retry env p current scope input (.raw caller) snapshot batch [] kept unifyBudget
    return ⟨done.offersAt code .direct, []⟩
  | head :: rest, kept => do
    let chosen ← retry env p current scope input (.raw caller) snapshot batch (head :: rest) kept unifyBudget
    let request := Request.retained input none (head :: rest)
    match continuation p env.dispatch request chosen.reply with
    | some (.work body, _) =>
      let returned ← producerOffer code env p current scope body
      let later ← compileRetries code env p current scope input caller snapshot batch unifyBudget rest
        ((List.Sublist.cons head (List.Sublist.refl rest)).trans kept)
      let ready := [returned.2]
      let resume := (Request.retained input none rest).task
      let before := chosen.offersAt code .one ++ [returned.1, appendOffer code env p resume ready]
      return ⟨before ++ later.offers ++ [prependOffer code env p ready later.produced], ready ++ later.produced⟩
    | _ => none

def compileKnown (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (caller : Option Atom)
    (batch : Batch (env.view world scope) input (.raw caller))
    (unifyBudget : Nat) (ordinary : NonGroundedCallRel env.dispatch input.value.erase) :
    Option (Compiled code env p) := do
  let space := env.view world scope
  let enterPlan := enter env p world scope input (.raw caller) batch (by intro expected absurd; cases absurd) ordinary
  let rest ← compileRetries code env p world scope input caller space batch unifyBudget batch.val (.refl _)
  return { rest with offers := enterPlan.offersAt code .direct ++ rest.offers }

def compileBatch (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (caller : Option Atom) (retained : List String)
    (seed matchBudget unifyBudget : Nat) (ordinary : NonGroundedCallRel env.dispatch input.value.erase) :
    Option (Compiled code env p) := do
  let batch ← compile (env.view world scope) input (.raw caller) retained seed matchBudget
  compileKnown code env p world scope input caller batch unifyBudget ordinary

end Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode
