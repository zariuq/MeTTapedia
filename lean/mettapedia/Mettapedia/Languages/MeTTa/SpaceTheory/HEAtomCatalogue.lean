module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-!
# A checked catalogue for an HE atom entry

The finite lookup policy determines which replies to list. Each offered
reply is checked by the stated authority. A catalogue can also drive the
same rule in a larger authority whenever its replies are still licensed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEAtomCatalogue

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open HEAtomEntry (Request Reply Licensed)
open HENativeOnTransform (Presentation)
open HEFocused (Focus Parent)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer forRequest listed_forRequest portPoints)

/-- Exhaustive replies at a particular atom entry, relative to its named lookup. -/
structure Catalogue (service : ArgumentService) (space : Space) (p : Policy) (request : Request)
    (view : CastLookup := rawLookup) (action : Entry.Action := .interpret) where
  active : request.action p action
  replies : List Reply
  exact : ∀ reply, reply ∈ replies ↔ Licensed service space view p request reply

@[simp] theorem Catalogue.replies_change_service {before after : ArgumentService} (same : before = after)
    {space : Space} {p : Policy} {request : Request} {view : CastLookup} {action : Entry.Action}
    (catalogue : Catalogue before space p request view action) :
    (same ▸ catalogue : Catalogue after space p request view action).replies = catalogue.replies := by
  cases same
  rfl

/-- Delivery has no type queries or additional name choices. Its single
reply returns the original materialized value with the unchanged frame. -/
def delivery (service : ArgumentService) (space : Space) (view : CastLookup) (p : Policy)
    (request : Request) (active : request.action p .deliver) :
    Catalogue service space p request view .deliver :=
  ⟨active, [.deliver], fun reply => by
    constructor
    · intro member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨active, trivial⟩
    · intro legal
      cases reply with
      | deliver => exact List.mem_singleton_self _
      | cast _ | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ =>
        cases Entry.functional active legal.1⟩

variable {Context World : Type}

def entry (world : World) (scope : Context) (request : Request) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) : Focus Context World :=
  ⟨world, scope, .work request.task, stack, parents, emitted⟩

def resumed (world : World) (scope : Context) (p : Policy) (request : Request) (reply : Reply)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) : Focus Context World :=
  ⟨world, scope, (HEAtomEntry.continuation p request reply).1,
    (HEAtomEntry.continuation p request reply).2 ++ stack, parents, emitted⟩

/-- A checked point is one licensed reply, not a claim that every
possible reply has been enumerated. The same typed rule accepts both. -/
abbrev CheckedReply (env : WorldEnvironment Context World) (world : World) (scope : Context)
    (p : Policy) (request : Request) :=
  { reply : Reply // Licensed env.arguments (env.view world scope) env.lookup p request reply }

def CheckedReply.offer {env : WorldEnvironment Context World} {world : World} {scope : Context} {p : Policy}
    {request : Request} (selected : CheckedReply env world scope p request) (code : Presentation Context World) :
    Offer (HEControlOnTransform.operations code env p) := by
  let branch := HEAtomOnTransform.branchOf selected.val
  refine ⟨branch.port, HEAtomOnTransform.arguments code branch request world scope,
    HEAtomOnTransform.replyData p request selected.val, ?_⟩
  have check := (HEAtomOnTransform.operation_exact code env p branch request world scope _).mpr
    ⟨selected.val, rfl, selected.property, rfl⟩
  revert check
  cases branch <;> intro check <;> exact check

theorem CheckedReply.fires {env : WorldEnvironment Context World} {world : World} {scope : Context} {p : Policy}
    {request : Request} (selected : CheckedReply env world scope p request) (code : Presentation Context World)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (shown : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    HEExecutablePorts.EncodedFiring code [selected.offer code] current
      (resumed world scope p request selected.val stack parents emitted) := by
  let branch := HEAtomOnTransform.branchOf selected.val
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩
  have member : HEAtomOnTransform.rule branch ∈ HEControlOnTransform.rules := by
    simp [HEControlOnTransform.rules, HEAtomOnTransform.rules, HEAtomOnTransform.branch_mem]
  have fired : ∃ next,
      Fires Rows.matcher (Rows.answers (portPoints [selected.offer code])) HEControlOnTransform.rules current next ∧
      Rows.bagOf next = {HEAtomOnTransform.outcomeAtom code p request selected.val world scope stack parents emitted} := by
    apply FinitePortQueries.realizes_listed_step [selected.offer code] fragment ready member
    rw [shown]
    exact HEAtomOnTransform.rule_of_point _ code p request selected.val world scope stack parents emitted
      ⟨selected.offer code, List.mem_singleton_self _, rfl, rfl, rfl⟩
  obtain ⟨next, moved, output⟩ := fired
  exact ⟨next, moved, output.trans (congrArg (fun expr : Expr => ({expr} : Multiset Expr))
    (HEControlOnTransform.typed_outcome p code request selected.val world scope stack parents emitted))⟩

def Catalogue.data {service : ArgumentService} {space : Space} {p : Policy} {request : Request}
    {view : CastLookup} {action : Entry.Action} (catalogue : Catalogue service space p request view action)
    (branch : HEAtomOnTransform.Branch) : List Expr :=
  (catalogue.replies.filter fun reply => HEAtomOnTransform.branchOf reply == branch).map
    (HEAtomOnTransform.replyData p request)

theorem Catalogue.data_exact (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (agrees : env.lookup = view)
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (branch : HEAtomOnTransform.Branch) (reply : Expr) :
    reply ∈ catalogue.data branch ↔ HEAtomOnTransform.operations code env p branch.port
      (HEAtomOnTransform.arguments code branch request world scope) reply := by
  rw [HEAtomOnTransform.operation_exact, agrees]
  simp only [Catalogue.data, List.mem_map, List.mem_filter, beq_iff_eq, catalogue.exact]
  constructor
  · rintro ⟨offered, ⟨licensed, family⟩, eq⟩
    exact ⟨offered, family, licensed, eq.symm⟩
  · rintro ⟨offered, family, licensed, eq⟩
    exact ⟨offered, ⟨licensed, family⟩, eq.symm⟩

def Catalogue.offersAtBy (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action}
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (admitted : ∀ reply, Licensed env.arguments (env.view world scope) view p request reply →
      Licensed env.arguments (env.view world scope) env.lookup p request reply)
    (branch : HEAtomOnTransform.Branch) : List (Offer (HEControlOnTransform.operations code env p)) :=
  forRequest branch.port (HEAtomOnTransform.arguments code branch request world scope)
    (catalogue.data branch) (fun reply present => by
      have result : HEAtomOnTransform.operations code env p branch.port
          (HEAtomOnTransform.arguments code branch request world scope) reply := by
        obtain ⟨candidate, kept, same⟩ := List.mem_map.mp present
        obtain ⟨member, number⟩ := List.mem_filter.mp kept
        exact (HEAtomOnTransform.operation_exact code env p branch request world scope _).mpr
          ⟨candidate, beq_iff_eq.mp number, admitted candidate ((catalogue.exact _).mp member), same.symm⟩
      cases branch <;> exact result)

def Catalogue.offersAt (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (agrees : env.lookup = view)
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (branch : HEAtomOnTransform.Branch) : List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.offersAtBy code env p request world scope (fun _ checked => agrees.symm ▸ checked) branch

def Catalogue.offersBy (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (admitted : ∀ reply, Licensed env.arguments (env.view world scope) view p request reply →
      Licensed env.arguments (env.view world scope) env.lookup p request reply) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  HEAtomOnTransform.branches.flatMap (catalogue.offersAtBy code env p request world scope admitted)

def Catalogue.offers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (agrees : env.lookup = view)
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.offersBy code env p request world scope (fun _ checked => agrees.symm ▸ checked)

theorem Catalogue.firesBy (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (admitted : ∀ reply, Licensed env.arguments (env.view world scope) view p request reply →
      Licensed env.arguments (env.view world scope) env.lookup p request reply)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {reply : Reply} (licensed : Licensed env.arguments (env.view world scope) view p request reply)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    ∃ next,
      Fires Rows.matcher (Rows.answers (portPoints (catalogue.offersBy code env p request world scope admitted)))
        HEControlOnTransform.rules current next ∧
      Rows.bagOf next = {HEAtomOnTransform.outcomeAtom code p request reply world scope stack parents emitted} := by
  let branch := HEAtomOnTransform.branchOf reply
  let offers := catalogue.offersBy code env p request world scope admitted
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩
  have existsRule : HEAtomOnTransform.rule branch ∈ HEControlOnTransform.rules := by
    simp [HEControlOnTransform.rules, HEAtomOnTransform.rules, HEAtomOnTransform.branch_mem]
  apply FinitePortQueries.realizes_listed_step offers fragment ready existsRule
  rw [encoded]
  apply HEAtomOnTransform.rule_of_point
  have present : HEAtomOnTransform.replyData p request reply ∈ catalogue.data branch :=
    List.mem_map.mpr ⟨reply, List.mem_filter.mpr
      ⟨(catalogue.exact _).mpr licensed, by simp [branch]⟩, rfl⟩
  obtain ⟨entry, included, port, args, value⟩ := (listed_forRequest ..).mpr ⟨rfl, rfl, present⟩
  exact ⟨entry, List.mem_flatMap.mpr ⟨branch, HEAtomOnTransform.branch_mem _, included⟩,
    port, args, value⟩

theorem Catalogue.fires (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (agrees : env.lookup = view)
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {reply : Reply} (licensed : Licensed env.arguments (env.view world scope) view p request reply)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    ∃ next,
      Fires Rows.matcher (Rows.answers (portPoints (catalogue.offers code env p request world scope agrees)))
        HEControlOnTransform.rules current next ∧
      Rows.bagOf next = {HEAtomOnTransform.outcomeAtom code p request reply world scope stack parents emitted} :=
  catalogue.firesBy code env p request world scope (fun _ checked => agrees.symm ▸ checked) stack parents emitted
    licensed ready encoded

/-- At a request the checked catalogue covers, the shared machine has exactly
the source entry moves. This is not a claim about a different request or about
full evaluation of the continuations reached here. -/
theorem Catalogue.step_iff (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    {view : CastLookup} {action : Entry.Action} (agrees : env.lookup = view)
    (catalogue : Catalogue env.arguments (env.view world scope) p request view action)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {(HEControlOnTransform.encodeFocus code
      ⟨world, scope, .work request.task, stack, parents, emitted⟩)})
    (next : HEFocused.Focus Context World) :
    HEExecutablePorts.EncodedFiring code (catalogue.offers code env p request world scope agrees) current next ↔
      HEExecutablePorts.Move env p ⟨world, scope, .work request.task, stack, parents, emitted⟩ next := by
  constructor
  · exact HEExecutablePorts.reflects code env p _ ready encoded
  · intro moved
    obtain ⟨reply, licensed, rfl⟩ := (HEAtomEntry.step_iff env p request world scope stack parents emitted next).mp moved
    rw [agrees] at licensed
    obtain ⟨after, fired, exactEncoding⟩ := catalogue.fires code env p request world scope agrees stack parents
      emitted licensed ready encoded
    exact ⟨after, fired, exactEncoding.trans (congrArg (fun word : Expr => ({word} : Multiset Expr))
      (HEControlOnTransform.typed_outcome p code request reply world scope stack parents emitted))⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEAtomCatalogue
