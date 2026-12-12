module

public import Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier
public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-!
# Compute and resume licensed HE lookup plans

The invocation's query is checked at the reached space. Its complete frontier is retained
while its bodies run. To resume one selected occurrence, compute its annotated unification
from that saved work, without looking up the equation again in the new world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (WorldEnvironment Policy Result)
open Spec.Eval.Steps (EquationWork EquationFrontierRel UnifyCandidateRel)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open Mettapedia.GSLT.Compilation.Uniform.StateRulesOnTheStep (fields)
open HEInvocationEntry (Input Mode Request Reply Licensed continuation)
open HENativeOnTransform (Presentation atom)
open HEFocused (Leaf Parent)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer listedRelation)

variable {Context World : Type}

abbrev Batch (space : Space) (input : Input) (mode : Mode) :=
  { work : List EquationWork // EquationFrontierRel space (mode.protect input.live) input.value.erase input.frame.bindings work }

def compile (space : Space) (input : Input) (mode : Mode) (retained : List String) (seed budget : Nat) :
    Option (Batch space input mode) :=
  match computed : CheckedEquationFrontier.query space retained (mode.protect input.live) input.value.erase
      input.frame.bindings seed budget with
  | none => none
  | some work => some ⟨work, CheckedEquationFrontier.query_sound computed⟩

/-- Proofs are erased. The only data supplied by the checked port are an existing reply and world. -/
structure ReplyPlan (env : WorldEnvironment Context World) (policy : Policy) (world : World) (scope : Context)
    (request : Request) where
  reply : Reply
  next : World
  permitted : Licensed env policy world scope request reply next

def enter (env : WorldEnvironment Context World) (policy : Policy) (world : World) (scope : Context)
    (input : Input) (mode : Mode) (batch : Batch (env.view world scope) input mode)
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase) :
    ReplyPlan env policy world scope (.invoke input mode) :=
  ⟨.query batch.val, world, ⟨rfl, safe, ordinary, batch.property⟩⟩

/-- The retained frontier supplies the proof of the stored binding record.
No definition or type assignment is read again when a saved occurrence starts. -/
def resume (env : WorldEnvironment Context World) (policy : Policy) (current : World) (scope : Context)
    (input : Input) (expected : Option Atom) (pending : List EquationWork)
    (retained : ∀ work ∈ pending, UnifyCandidateRel input.value.erase (Entry.Value.ofAtom work.pattern).erase
      input.frame.bindings work.bindings) (budget : Nat) :
    Option (ReplyPlan env policy current scope (.retained input expected pending)) :=
  match pending with
  | [] => some ⟨.exhausted, current, ⟨rfl, rfl⟩⟩
  | first :: rest =>
    let viable := retained first List.mem_cons_self
    match reached : CheckedAnnotatedUnification.renew policy input.frame input.value first budget viable with
    | none => none
    | some frame =>
      some ⟨.use first rest frame, current,
        ⟨rfl, rfl, CheckedAnnotatedUnification.renew_sound policy input.frame input.value first budget viable reached⟩⟩

/-- The old view is only used in the proof that the work was prepared. The target is the
current world, including any changes made by the earlier equation bodies. -/
def retry (env : WorldEnvironment Context World) (policy : Policy) (current : World) (scope : Context)
    (input : Input) (mode : Mode) (snapshot : Space) (batch : Batch snapshot input mode)
    (pending : List EquationWork) (tail : pending.Sublist batch.val) (budget : Nat) :
    Option (ReplyPlan env policy current scope (.retained input mode.expected pending)) :=
  resume env policy current scope input mode.expected pending
    (fun _ member => CheckedAnnotatedUnification.frontier_candidate batch.property (tail.subset member)) budget

theorem retry_keeps_current (env : WorldEnvironment Context World) (policy : Policy) (current : World) (scope : Context)
    (input : Input) (mode : Mode) (snapshot : Space) (batch : Batch snapshot input mode)
    (pending : List EquationWork) (tail : pending.Sublist batch.val) (budget : Nat)
    {plan : ReplyPlan env policy current scope (.retained input mode.expected pending)}
    (accepted : retry env policy current scope input mode snapshot batch pending tail budget = some plan) :
    plan.next = current := by
  cases pending with
  | nil => cases accepted; rfl
  | cons first rest =>
    simp only [retry, resume] at accepted
    split at accepted
    · cases accepted
    · obtain rfl := Option.some.inj accepted.symm
      rfl

theorem resume_eventually (env : WorldEnvironment Context World) (policy : Policy) (current : World) (scope : Context)
    (input : Input) (expected : Option Atom) (pending : List EquationWork)
    (saved : ∀ work ∈ pending, UnifyCandidateRel input.value.erase (Entry.Value.ofAtom work.pattern).erase
      input.frame.bindings work.bindings) :
    ∃ cutoff, ∀ budget, cutoff ≤ budget → ∃ plan,
      resume env policy current scope input expected pending saved budget = some plan := by
  cases pending with
  | nil => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩
  | cons head rest =>
    have viable := saved head List.mem_cons_self
    obtain ⟨cutoff, completed⟩ := CheckedAnnotatedUnification.renew_eventually policy input.frame input.value head viable
    refine ⟨cutoff, fun fuel enough => ?_⟩
    obtain ⟨after, success⟩ := completed fuel enough
    simp only [resume]
    split
    · rename_i notReady
      cases success.symm.trans notReady
    · exact ⟨_, rfl⟩

theorem retry_eventually (env : WorldEnvironment Context World) (policy : Policy) (current : World) (scope : Context)
    (input : Input) (mode : Mode) (snapshot : Space) (batch : Batch snapshot input mode)
    (pending : List EquationWork) (tail : pending.Sublist batch.val) :
    ∃ cutoff, ∀ budget, cutoff ≤ budget → ∃ plan,
      retry env policy current scope input mode snapshot batch pending tail budget = some plan :=
  resume_eventually env policy current scope input mode.expected pending
    (fun _ found => CheckedAnnotatedUnification.frontier_candidate batch.property (tail.subset found))

def ReplyPlan.wire {env : WorldEnvironment Context World} {policy : Policy} {world : World} {scope : Context}
    {request : Request} (code : Presentation Context World) (shape : HEInvocationOnTransform.Shape)
    (chosen : ReplyPlan env policy world scope request) : List Expr :=
  HETypedPlanPorts.invocationReplies code env policy shape request [(chosen.reply, chosen.next)]

theorem ReplyPlan.wire_sound {env : WorldEnvironment Context World} {policy : Policy} {world : World} {scope : Context}
    {request : Request} (code : Presentation Context World) (shape : HEInvocationOnTransform.Shape)
    (chosen : ReplyPlan env policy world scope request) (reply : Expr) (present : reply ∈ chosen.wire code shape) :
    HEInvocationOnTransform.operations code env policy shape.port
      [atom (code.world world), atom (code.context scope), atom (taskData request.task)] reply := by
  obtain ⟨⟨plan, next⟩, picked, encoded⟩ := List.mem_filterMap.mp present
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp picked)
  cases continued : continuation policy env.dispatch request chosen.reply with
  | none => simp [continued] at encoded
  | some result =>
    obtain ⟨leaf, frames⟩ := result
    simp only [continued] at encoded
    split at encoded
    · rename_i width
      exact (HEInvocationOnTransform.operation_exact ..).mpr
        ⟨chosen.reply, chosen.next, leaf, frames, chosen.permitted, continued, width, (Option.some.inj encoded).symm⟩
    · cases encoded

def ReplyPlan.offersAt {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {request : Request} (chosen : ReplyPlan env p world scope request) (code : Presentation Context World)
    (width : HEInvocationOnTransform.Shape) : List (Offer (HEControlOnTransform.operations code env p)) :=
  (chosen.wire code width).attach.map fun offered =>
    ⟨width.port, [atom (code.world world), atom (code.context scope), atom (taskData request.task)], offered.val, by
      have legal := chosen.wire_sound code width _ offered.property
      cases width <;> exact legal⟩

def ReplyPlan.offers {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {request : Request} (chosen : ReplyPlan env p world scope request) (code : Presentation Context World) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  HEInvocationOnTransform.shapes.flatMap (chosen.offersAt code)

theorem ReplyPlan.schedules {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {request : Request} (chosen : ReplyPlan env p world scope request) :
    ∃ body front, continuation p env.dispatch request chosen.reply = some (body, front) := by
  have licensed := chosen.permitted
  generalize chosen.reply = reply at licensed ⊢
  cases request with
  | invoke input mode =>
    cases mode <;> cases reply <;> first
      | exact False.elim licensed
      | exact ⟨_, _, rfl⟩
      | rename_i work; cases work <;> exact ⟨_, _, rfl⟩
  | retained input expected work =>
    cases expected <;> cases reply <;> first | exact False.elim licensed | exact ⟨_, _, rfl⟩

theorem ReplyPlan.fires_in {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {request : Request} (chosen : ReplyPlan env p world scope request) (code : Presentation Context World)
    {body : Leaf} {front : List Continuation} (scheduled : continuation p env.dispatch request chosen.reply = some (body, front))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (all : List (Offer (HEControlOnTransform.operations code env p))) (included : chosen.offers code ⊆ all)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work request.task, stack, parents, emitted⟩}) :
    HEExecutablePorts.EncodedFiring code all physical ⟨chosen.next, scope, body, front ++ stack, parents, emitted⟩ := by
  obtain ⟨width, size⟩ := HEInvocationOnTransform.shape_of_length (HEInvocationEntry.frames_bounded _ _ _ _ _ _ scheduled)
  let reply := fields (HEInvocationOnTransform.replyFields code chosen.next body front)
  have wire : reply ∈ chosen.wire code width := by
    simp [ReplyPlan.wire, HETypedPlanPorts.invocationReplies, scheduled, size, reply]
  let offered : Offer (HEControlOnTransform.operations code env p) :=
    ⟨width.port, [atom (code.world world), atom (code.context scope), atom (taskData request.task)], reply, by
      have legal := chosen.wire_sound code width reply wire
      cases width <;> exact legal⟩
  have listed : listedRelation all width.port
      [atom (code.world world), atom (code.context scope), atom (taskData request.task)] reply := by
    refine ⟨offered, included (List.mem_flatMap.mpr ⟨width, HEInvocationOnTransform.shape_mem width, ?_⟩), rfl, rfl, rfl⟩
    exact List.mem_map.mpr ⟨⟨reply, wire⟩, List.mem_attach _ _, rfl⟩
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have within : HEInvocationOnTransform.rule width ∈ HEControlOnTransform.rules := by
    have localRule : HEInvocationOnTransform.rule width ∈ HEInvocationOnTransform.rules :=
      List.mem_map_of_mem (HEInvocationOnTransform.shape_mem width)
    simp [HEControlOnTransform.rules, localRule]
  apply FinitePortQueries.realizes_listed_step _ fragment ready within
  rw [shown, HEControlOnTransform.encode_invocation, ← HEControlOnTransform.invocation_outcome]
  exact HEInvocationOnTransform.rule_of_point _ code width request world chosen.next scope body front stack parents emitted size listed

end Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort
