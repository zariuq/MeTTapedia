module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAtomOnTransform
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOnTransform
public import Mettapedia.Languages.MeTTa.HE.KindArgumentCode

/-!
# Finite typed entry and retained invocation ports

Typed entry supplies at most one delivery when HE admits the operand by kind. The executable
probe declines other cases: it must not report a cast or a type search as empty. A retained
invocation with an empty frontier supplies one plan. Nonempty plans use a finite reply cover,
filtered by the continuation that the existing invocation rule actually builds.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (WorldEnvironment Policy)
open Mettapedia.Languages.MeTTa.HE.KindArgumentCode (hold hold_iff meta_total)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeOnTransform (Presentation atom)
open Mettapedia.GSLT.Compilation.Uniform.StateRulesOnTheStep (fields)

variable {Context World : Type}

theorem structural_action (p : Policy) (request : HEAtomEntry.Request)
    (checked : hold (request.read p).erase request.expected = true) : request.action p .deliver := by
  classical
  unfold HEAtomEntry.Request.action
  by_cases stopped : IsEmptyOrErrorRel (request.read p).erase
  · exact .stopped stopped
  · have cut := (hold_iff ..).mp checked
    exact .pass stopped (meta_total _) (cut.formal_eq.elim Or.inl (fun same => Or.inr (Or.inl same)))

/-- `none` does not answer the port; `some []` is a proof that this branch has no reply. -/
def structuralReplies (p : Policy) (branch : HEAtomOnTransform.Branch) (request : HEAtomEntry.Request) : Option (List Expr) :=
  if hold (request.read p).erase request.expected then
    some (if branch = .deliver then [HEAtomOnTransform.replyData p request .deliver] else [])
  else none

theorem structural_exact (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (branch : HEAtomOnTransform.Branch) (request : HEAtomEntry.Request) (world : World)
    (scope : Context) (reply : Expr) {rows : List Expr} (ready : structuralReplies p branch request = some rows) :
    reply ∈ rows ↔ HEAtomOnTransform.operations code env p branch.port
      (HEAtomOnTransform.arguments code branch request world scope) reply := by
  unfold structuralReplies at ready
  split at ready
  · rename_i checked
    obtain rfl := Option.some.inj ready.symm
    have delivered := structural_action p request checked
    rw [HEAtomOnTransform.operation_exact]
    have forces : ∀ candidate, HEAtomEntry.Licensed env.arguments (env.view world scope) env.lookup p request candidate →
        candidate = .deliver := by
      intro candidate allowed
      have tag := Entry.functional delivered allowed.1
      cases candidate
      · rfl
      all_goals cases tag
    constructor
    · by_cases atDeliver : branch = .deliver
      · intro inside
        simp only [atDeliver, if_true, List.mem_singleton] at inside
        subst branch
        exact ⟨.deliver, rfl, ⟨delivered, trivial⟩, inside⟩
      · simp [atDeliver]
    · rintro ⟨candidate, family, allowed, rfl⟩
      obtain rfl := forces candidate allowed
      change HEAtomOnTransform.Branch.deliver = branch at family
      cases family
      simp
  · cases ready

/-- Test the actual continuation and width emitted by an invocation reply. The world may
change only through the supplied reply, never through the port-width filter. -/
def invocationReplies (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (s : HEInvocationOnTransform.Shape) (request : HEInvocationEntry.Request)
    (cover : List (HEInvocationEntry.Reply × World)) : List Expr :=
  cover.filterMap fun (reply, next) =>
    match HEInvocationEntry.continuation p env.dispatch request reply with
    | none => none
    | some (work, frames) =>
      if frames.length = s.slots.length then
        some (fields (HEInvocationOnTransform.replyFields code next work frames))
      else none

theorem invocation_exact (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (s : HEInvocationOnTransform.Shape) (request : HEInvocationEntry.Request)
    (world : World) (scope : Context) (cover : List (HEInvocationEntry.Reply × World))
    (licensed : ∀ reply next, (reply, next) ∈ cover ↔ HEInvocationEntry.Licensed env p world scope request reply next)
    (data : Expr) : data ∈ invocationReplies code env p s request cover ↔
      HEInvocationOnTransform.operations code env p s.port
        [atom (code.world world), atom (code.context scope), atom (taskData request.task)] data := by
  rw [HEInvocationOnTransform.operation_exact]
  constructor
  · intro inside
    obtain ⟨⟨reply, next⟩, present, visible⟩ := List.mem_filterMap.mp inside
    cases steps : HEInvocationEntry.continuation p env.dispatch request reply with
    | none => simp [steps] at visible
    | some pair =>
      obtain ⟨body, frames⟩ := pair
      simp only [steps] at visible
      split at visible
      · rename_i width
        exact ⟨reply, next, body, frames, (licensed ..).mp present, steps, width, (Option.some.inj visible).symm⟩
      · cases visible
  · rintro ⟨reply, next, body, frames, allowed, planned, width, rfl⟩
    exact List.mem_filterMap.mpr ⟨(reply, next), (licensed ..).mpr allowed, by simp only [planned, width, if_true]⟩

theorem empty_retained_has_one_plan (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : HEInvocationEntry.Input) (expected : Option Atom) :
    ∀ reply next, (reply, next) ∈ ([(.exhausted, world)] : List (HEInvocationEntry.Reply × World)) ↔
      HEInvocationEntry.Licensed env p world scope (.retained input expected []) reply next := by
  intro reply next
  cases reply <;> simp [HEInvocationEntry.Licensed]

theorem empty_retained_direct (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (input : HEInvocationEntry.Input) (expected : Option Atom) :
    invocationReplies code env p .direct (.retained input expected []) [(.exhausted, world)] =
      [fields (HEInvocationOnTransform.replyFields code world (.returning []) [])] := rfl

theorem empty_retained_not_two (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (input : HEInvocationEntry.Input) (expected : Option Atom) :
    invocationReplies code env p .two (.retained input expected []) [(.exhausted, world)] = [] := rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts
