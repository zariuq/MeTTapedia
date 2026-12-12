module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortSchedule

/-!
# Read a certified machine trace as an HE execution

Every machine publication in a finite schedule built with licensed port answers has a source
step, even when the condition service omits unsupported replies. The proof covers the actual
sequence of published stores. This direction does not need coverage of unobserved branches.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace

open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes batches completed reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand observe)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (WorldEnvironment Policy)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.Presentation.Schematic (readsAs_unique)
open RuleSyntax.ComputedConditions (Condition relationGraph)
open Mettapedia.Machines.TIsa.Derivation (Store publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Rows (Fragment matcher answers bagOf exists_readsBag theory_step_of_fires Bindings semantics)
open FinitePortQueries (Offer distinctPoints distinctPoints_sound portPoints portPoints_sound)
open FiringSequence (Recorded AtPublished)
open FiringSchedule (Select follow Publication event)
open HENativeOnTransform (Presentation)
open HEWorldStepRenaming (sourceTheory source_steps_agree)
open EvaluationObservations (heView heEmit)

variable {Context World : Type}

private theorem fragment : Fragment HEControlOnTransform.rules :=
  ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩

theorem reflect_sound_record (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    {list : Condition Nat RuleSyntax.Presentation.Schematic.Tm → Bindings → List Expr}
    (licensed : Sound semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy)))
    {initial final : Store Expr} {effects : List (Publication Expr)}
    (record : Recorded matcher (answers list) HEControlOnTransform.rules initial effects final)
    (soundStore : initial.WellFormed) {entry : WorldConfiguration Context World}
    (entered : bagOf initial = {HEControlOnTransform.encodeFocus code (HEFocused.focus entry)}) :
    ∃ finish, ∃ path : ExecutionPath (sourceTheory env policy) entry finish,
      bagOf final = {HEControlOnTransform.encodeFocus code (HEFocused.focus finish)} ∧
      List.Forall₂ (fun state physical => bagOf physical = {HEControlOnTransform.encodeFocus code (HEFocused.focus state)})
        (nodes path) (initial :: effects.map Publication.after) := by
  induction record generalizing entry with
  | nil store => exact ⟨entry, .refl entry, entered, .cons entered .nil⟩
  | @commit store final tail rule chosen member rest ih =>
    have fired : Fires matcher (answers list) HEControlOnTransform.rules store (event store chosen).after :=
      (fires_iff matcher (answers list) HEControlOnTransform.rules _ _).mpr ⟨(rule, chosen), member, rfl⟩
    obtain ⟨state, reads⟩ := exists_readsBag store soundStore.1
    have shown : HEControlOnTransform.Shows code entry state := by
      change ReadsBag state {HEControlOnTransform.encodeFocus code (HEFocused.focus entry)}
      rw [← entered]
      exact reads
    obtain ⟨next, moved, nextReads⟩ := theory_step_of_fires fragment licensed soundStore reads fired
    obtain ⟨nextSource, nextStep, nextShown⟩ := HEControlOnTransform.reflect_step env policy code shown moved
    have nextBag : bagOf (event store chosen).after = {HEControlOnTransform.encodeFocus code (HEFocused.focus nextSource)} :=
      readsAs_unique nextReads.readsAs.1 nextReads.readsAs.2 nextShown.readsAs.2
    have nextSound := publish_wellFormed soundStore chosen.base
    obtain ⟨last, sourceTail, lastReads, readings⟩ := ih nextSound nextBag
    exact ⟨last, .cons ⟨(source_steps_agree env policy _ _).mpr nextStep⟩ sourceTail, lastReads, .cons entered readings⟩

theorem reflect_record (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    (offers : List (Offer (HEControlOnTransform.operations code env policy)))
    {initial final : Store Expr} {effects : List (Publication Expr)}
    (record : Recorded matcher (answers (distinctPoints offers)) HEControlOnTransform.rules initial effects final)
    (soundStore : initial.WellFormed) {entry : WorldConfiguration Context World}
    (entered : bagOf initial = {HEControlOnTransform.encodeFocus code (HEFocused.focus entry)}) :
    ∃ finish, ∃ path : ExecutionPath (sourceTheory env policy) entry finish,
      bagOf final = {HEControlOnTransform.encodeFocus code (HEFocused.focus finish)} ∧
      List.Forall₂ (fun state physical => bagOf physical = {HEControlOnTransform.encodeFocus code (HEFocused.focus state)})
        (nodes path) (initial :: effects.map Publication.after) :=
  reflect_sound_record env policy code (distinctPoints_sound offers) record soundStore entered

/-- Joined local offers produce a scheduled prefix and a source path for its actual
publications, with all the stores in the planned order. Neither existence nor reflection
requires a globally complete native or fresh-name enumeration. -/
theorem schedule_and_reflect (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    {start finish : Store Expr}
    (localPath : FinitePortQueries.Run (HEControlOnTransform.operations code env policy) HEControlOnTransform.rules start finish)
    (ready : start.WellFormed) (source : WorldConfiguration Context World)
    (shown : bagOf start = {HEControlOnTransform.encodeFocus code (HEFocused.focus source)}) :
    let service := answers (portPoints localPath.combined)
    ∃ capacity fuel choices, ∀ supply, fuel ≤ supply →
      let packet := follow (FiringCursor.ordinary matcher service HEControlOnTransform.rules)
        supply (fun _ => true) choices (.run capacity start)
      (packet.rest = .run 0 finish ∧ packet.todo = [] ∧ packet.effects.map Publication.after = localPath.stores.drop 1) ∧
        ∃ target, ∃ path : ExecutionPath (sourceTheory env policy) source target,
          bagOf finish = {HEControlOnTransform.encodeFocus code (HEFocused.focus target)} ∧
          List.Forall₂ (fun state physical => bagOf physical = {HEControlOnTransform.encodeFocus code (HEFocused.focus state)})
            (nodes path) (start :: packet.effects.map Publication.after) := by
  let service := answers (portPoints localPath.combined)
  obtain ⟨capacity, fuel, choices, schedules⟩ := localPath.schedule
  refine ⟨capacity, fuel, choices, fun supply enough => ⟨schedules supply enough, ?_⟩⟩
  obtain ⟨target, record, returned⟩ := FiringSequence.follows_recorded_from matcher service HEControlOnTransform.rules
    supply (fun _ => true) choices (state := .run capacity start) (.inl rfl) (by
      intro seen picked
      obtain ⟨⟨rule, next⟩, listed, rfl⟩ := List.mem_map.mp picked
      exact ⟨rule, listed⟩)
  rw [(schedules supply enough).1] at returned
  obtain rfl := AtPublished.run returned
  exact reflect_sound_record env policy code (portPoints_sound localPath.combined) record ready shown

#print axioms schedule_and_reflect

theorem reflect_completed_commands (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (offers : List (Offer (HEControlOnTransform.operations code env policy)))
    (plan : SpecializedAsks matcher (answers (distinctPoints offers))) (capacity fuel : Nat)
    (commands : List Select) (allowed : Publication Expr → Bool)
    (start finish : Store Expr) (leftover : Nat) (entry : WorldConfiguration Context World)
    (wellFormed : start.WellFormed) (encoded : bagOf start = {HEControlOnTransform.encodeFocus code (HEFocused.focus entry)})
    (settled : (follow (FiringCursor.compiled matcher (answers (distinctPoints offers)) HEControlOnTransform.rules plan)
        fuel allowed commands (.run capacity start)).rest = .run leftover finish) :
    let packet := follow (FiringCursor.compiled matcher (answers (distinctPoints offers)) HEControlOnTransform.rules plan)
      fuel allowed commands (.run capacity start)
    ∃ last, ∃ path : ExecutionPath (sourceTheory env policy) entry last,
      bagOf finish = {HEControlOnTransform.encodeFocus code (HEFocused.focus last)} ∧
      List.Forall₂ (fun state physical => bagOf physical = {HEControlOnTransform.encodeFocus code (HEFocused.focus state)})
        (nodes path) (start :: packet.effects.map Publication.after) := by
  dsimp only
  obtain ⟨found, ran, published⟩ := FiringSequence.follows_recorded matcher _ HEControlOnTransform.rules
    plan fuel allowed commands capacity start
  rw [settled] at published
  obtain rfl := AtPublished.run published
  exact reflect_record env policy code offers ran wellFormed encoded

/-- A returned execution with the actual ordered correspondence of machine stores to source
states. Carrying a certificate does not require reducing the whole run inside a proof term. -/
structure Completion (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    (entry target : WorldConfiguration Context World) (start : Store Expr) (effects : List (Publication Expr)) : Type where
  path : ∃ sourcePath : ExecutionPath (sourceTheory env policy) entry target,
    List.Forall₂ (fun state physical => bagOf physical = {HEControlOnTransform.encodeFocus code (HEFocused.focus state)})
      (nodes sourcePath) (start :: effects.map Publication.after)
  finished : (heView target).finished = true

theorem Completion.reports {env : WorldEnvironment Context World} {policy : Policy} {code : Presentation Context World}
    {entry target : WorldConfiguration Context World} {start : Store Expr} {effects : List (Publication Expr)}
    (verified : Completion env policy code entry target start effects) (demand : Demand) :
    ∃ trace, reports (completed (sys := sourceTheory env policy) heView (·.finished = true) heEmit entry)
      demand (observe demand trace) := by
  obtain ⟨path, _⟩ := verified.path
  exact ⟨_, _, ⟨target, path, verified.finished, rfl⟩, rfl⟩

/-- Execute the existing scheduler and certify a reached returned encoding. An exhausted or
unsettled search cannot certify completion. Equality here tests the actual serialized store,
not a speculative answer or a second evaluation of the call. -/
def certifyTo (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    (offers : List (Offer (HEControlOnTransform.operations code env policy)))
    (plan : SpecializedAsks matcher (answers (distinctPoints offers))) (capacity fuel : Nat)
    (commands : List Select) (allowed : Publication Expr → Bool) (start : Store Expr)
    (entry target : WorldConfiguration Context World) (wellFormed : start.WellFormed)
    (encoded : bagOf start = {HEControlOnTransform.encodeFocus code (HEFocused.focus entry)})
    (done : (heView target).finished = true) :
    let packet := follow (FiringCursor.compiled matcher (answers (distinctPoints offers)) HEControlOnTransform.rules plan)
      fuel allowed commands (.run capacity start)
    Option (Completion env policy code entry target start packet.effects) :=
  let packet := follow (FiringCursor.compiled matcher (answers (distinctPoints offers)) HEControlOnTransform.rules plan)
    fuel allowed commands (.run capacity start)
  match settled : packet.rest with
  | .run leftover finish =>
    if same : bagOf finish = {HEControlOnTransform.encodeFocus code (HEFocused.focus target)} then
      some ⟨by
        obtain ⟨last, path, reached, paired⟩ := reflect_completed_commands env policy code offers plan capacity fuel commands
          allowed start finish leftover entry wellFormed encoded settled
        have exactTarget : last = target := HEFocused.focusing.injective
          (HEControlOnTransform.encodeFocus_injective code (Multiset.singleton_inj.mp (reached.symm.trans same)))
        subst last
        exact ⟨path, paired⟩, done⟩
    else none
  | _ => none

end Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
