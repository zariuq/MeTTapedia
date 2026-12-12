module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullFiniteAgreement
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastTrace
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Pull plans in recursive HE evaluation

Application selection and value casts use the reached type cursors;
argument evaluation, invocation, and publication use the source's
world relations. A valid stamp protects exactly the plan that issued
the recorded reads.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullWorld

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Spec.Eval Spec.Eval.Completed
open TypeReadSupply (Supply)
open HEWorldCallBoundary (Completion Work completion_single_iff)
open HEPullApplicability (Ports Selection plan plan_exact)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

variable {Context World TypeCursor MatchCursor Key Reply : Type}

def Run (store : Key → Reply) (policy : Policy) (site : CallSite) (ports : Ports TypeCursor MatchCursor Key Reply)
    (thread : Supply) (env : WorldEnvironment Context World) (label : Context) (value : Entry.Value)
    (before : World) (reports : List Result) (after : World) : Prop :=
  HEWorldCallModes.Enters policy site.caller value site.expected .interpret ∧
    (∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) ∧
    ∃ offered final, Selection store policy site ports thread offered final ∧
      Completion env label policy site offered before reports after

theorem committed_reports (store : Key → Reply) (policy : Policy) (site : CallSite)
    (ports : Ports TypeCursor MatchCursor Key Reply) (env : WorldEnvironment Context World) (label : Context)
    (before after : World) (reports : List Result)
    {thread final : Supply} {offered : List (CallOffer Frame)}
    {signature : SelectedTypePolicy} {activation : Frame}
    (selected : Selection store policy site ports thread offered final)
    (invocation : CallOffer.invoke signature activation ∈ offered) :
    Completion env label policy site offered before reports after ↔
      ∃ raw published,
        Work env label policy site (.invoke signature activation) before raw after ∧
        SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase) (raw.map (readResult policy)) published ∧
        reports = published.map (publishResult policy site.expression) := by
  rw [HEPullApplicability.Search.commits selected invocation]
  exact completion_single_iff env label policy site _ before after reports

theorem finite_world_agreement (target : HEPullFiniteAgreement.Target TypeCursor MatchCursor Key Reply)
    (reads : HEOrderedApplicability.Readings target.policy) (families : HEPullFiniteAgreement.Families target reads)
    (covered : ∃ offered, HEOrderedApplicability.Plan reads target.site.expression target.site.operator.erase
      target.site.expected target.site.caller offered)
    (thread : Supply) (env : WorldEnvironment Context World) (label : Context) (value : Entry.Value)
    (before : World) (reports : List Result) (after : World) :
    Run target.store target.policy target.site target.ports thread env label value before reports after ↔
      HEOrderedApplicability.WorldRun (fun _ _ => reads) env label target.site value before reports after := by
  constructor
  · rintro ⟨enters, shape, offered, final, selected, publishes⟩
    have seen := (plan_exact target.store target.policy target.site target.ports thread final offered).mpr selected
    obtain ⟨fuel, seen⟩ := seen
    exact ⟨enters, shape, offered,
      (HEPullFiniteAgreement.batched_plan_iff_pull families thread covered offered).mpr ⟨fuel, final, seen⟩, publishes⟩
  · rintro ⟨enters, shape, offered, eager, publishes⟩
    obtain ⟨final, selected⟩ := HEPullFiniteAgreement.from_batched_plan families eager thread
    exact ⟨enters, shape, offered, final, selected, publishes⟩

theorem validated_pull_reports {Class : Type} [DecidableEq Class] {steps : Nat}
    (snapshots : Cut steps → Key → Reply) (classify : Key → Class) (versions : Cut steps → Class → Nat)
    {earlier later : Cut steps} (discipline : IsVersioning snapshots classify versions) (ordered : earlier ≤ later)
    (policy : Policy) (site : CallSite) (ports : Ports TypeCursor MatchCursor Key Reply) (fuel : Nat)
    (thread final : Supply) (env : WorldEnvironment Context World) (label : Context) (value : Entry.Value)
    (before : World) (reports : List Result) (after : World) (offered : List (CallOffer Frame))
    (enters : HEWorldCallModes.Enters policy site.caller value site.expected .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments))
    (observed : (run (snapshots earlier) (plan policy site ports fuel thread)).answer = (.decided offered, final))
    (valid : StampAgrees versions later
      (takeStamp classify versions earlier (run (snapshots earlier) (plan policy site ports fuel thread)).reads))
    (publishes : Completion env label policy site offered before reports after) :
    Run (snapshots later) policy site ports thread env label value before reports after := by
  have replay := reuse_sound discipline ordered (plan policy site ports fuel thread) valid
  have fresh := (congrArg Observation.answer replay).trans observed
  exact ⟨enters, shape, offered, final,
    (plan_exact (snapshots later) policy site ports thread final offered).mp ⟨fuel, fresh⟩, publishes⟩

/-- Symbolic reads take place in the currently reached context. The input
supply is run-local, not stored in any saved branch frame. Updating only
that supply must not change the answers to any snapshot read. -/
structure Reads (Context World TypeCursor MatchCursor Key Reply : Type) where
  store : World → Context → Key → Reply
  ports : Policy → CallSite → Ports TypeCursor MatchCursor Key Reply
  castPorts : Policy → CastSite → Ports TypeCursor MatchCursor Key Reply
  cast_license (world : World) (label : Context) (policy : Policy) (site : CastSite) :
    HEPullCast.Licensed (store world label) (castPorts policy site) policy site.caller site.expected
  supply : World → Supply
  putSupply : World → Supply → World
  reads_supply (world : World) (names : Supply) : supply (putSupply world names) = names
  keeps_same_supply (world : World) : putSupply world (supply world) = world
  replaces_supply (world : World) (earlier later : Supply) :
    putSupply (putSupply world earlier) later = putSupply world later
  preserves_store (world : World) (names : Supply) (label : Context) :
    store (putSupply world names) label = store world label

def planner (reads : Reads Context World TypeCursor MatchCursor Key Reply) : CallPlanner Context World where
  select := fun label policy site before offers after =>
    ∃ final, Selection (reads.store before label) policy site (reads.ports policy site)
      (reads.supply before) offers final ∧ after = reads.putSupply before final
  castValue := fun label policy site before reports after =>
    ∃ decision final, HEPullCast.CastTrace (reads.store before label) (reads.castPorts policy site)
      site.caller site.value.erase site.expected (reads.supply before) decision final ∧
      reports = HEPullCast.reports site.value site.expected site.caller decision ∧
      after = reads.putSupply before final

def PreservesSpaces (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply) : Prop :=
  ∀ world names label, env.view (reads.putSupply world names) label = env.view world label

theorem plans_iff (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CallSite)
    (before after : World) (offered : List (CallOffer Frame)) :
    env.Plans (planner reads) label policy site before offered after ↔
      ∃ final, Selection (reads.store before label) policy site (reads.ports policy site)
        (reads.supply before) offered final ∧ after = reads.putSupply before final := by
  constructor
  · intro planned
    exact planned.1
  · rintro ⟨final, selected, rfl⟩
    exact ⟨⟨final, selected, rfl⟩, locality before final⟩

theorem casts_iff (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CastSite)
    (before after : World) (reports : List Result) :
    env.Casts (planner reads) label policy site before reports after ↔
      ∃ decision final, HEPullCast.Selection (reads.store before label) (reads.castPorts policy site)
        site.caller site.value.erase site.expected (reads.supply before) decision final ∧
        reports = HEPullCast.reports site.value site.expected site.caller decision ∧
        after = reads.putSupply before final := by
  constructor
  · intro checked
    obtain ⟨decision, final, traced, published, reached⟩ := checked.1
    exact ⟨decision, final, traced.selection, published, reached⟩
  · rintro ⟨decision, final, checked, published, rfl⟩
    exact ⟨⟨decision, final, HEPullCast.selection_iff_trace.mp checked, published, rfl⟩, locality before final⟩

theorem reached_cast_checked (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (label : Context) (policy : Policy) (site : CastSite) (before after : World) (reports : List Result)
    (casted : env.Casts (planner reads) label policy site before reports after) :
    ∃ decision, HEPullCast.CheckedDecision policy site.caller site.expected decision ∧
      reports = HEPullCast.reports site.value site.expected site.caller decision := by
  obtain ⟨decision, _, traced, published, _⟩ := casted.1
  exact ⟨decision, traced.checked (reads.cast_license before label policy site), published⟩

/-- At any cast entry, the recursive evaluation has exactly the completed
pull observation of that value and preserves the reached name supply. -/
theorem recursive_cast_iff (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy)
    (live : List Atom) (scope : List String) (value : Entry.Value) (expected : Atom) (frame : Frame)
    (before after : World) (reports : List Result)
    (entry : HEWorldCallModes.Enters policy frame value expected .cast) :
    let site : CastSite := ⟨live, scope, frame.read policy value, expected, frame⟩
    Stateful.AtomRel env label before live scope value expected frame reports after
      (policy := policy) (planning := some (planner reads)) ↔
    ∃ decision final, HEPullCast.Selection (reads.store before label) (reads.castPorts policy site)
      frame site.value.erase expected (reads.supply before) decision final ∧
      reports = HEPullCast.reports site.value expected frame decision ∧ after = reads.putSupply before final :=
  (HEWorldCallModes.planned_cast_exact entry).trans (casts_iff env reads locality label policy _ before after reports)

/-- Validating the exact read footprint replays a cast at a later world.
The observed program starts with the current protected scope and supply;
the stamp does not authorize reusing a plan for a different request. -/
theorem validated_recursive_cast {Class : Type} [DecidableEq Class] {steps : Nat}
    (snapshots : Cut steps → Key → Reply) (classify : Key → Class) (versions : Cut steps → Class → Nat)
    {earlier later : Cut steps} (discipline : IsVersioning snapshots classify versions) (ordered : earlier ≤ later)
    (env : WorldEnvironment Context World) (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CastSite) (value : Entry.Value)
    (before : World) (fuel : Nat) (decision : HEPullCast.Decision) (final : Supply)
    (storeAt : reads.store before label = snapshots later)
    (materialized : site.caller.read policy value = site.value)
    (entry : HEWorldCallModes.Enters policy site.caller value site.expected .cast)
    (observed : (run (snapshots earlier) (HEPullCast.plan (reads.castPorts policy site)
        site.caller site.value.erase site.expected fuel (reads.supply before))).answer = (.decided decision, final))
    (valid : StampAgrees versions later (takeStamp classify versions earlier
      (run (snapshots earlier) (HEPullCast.plan (reads.castPorts policy site)
        site.caller site.value.erase site.expected fuel (reads.supply before))).reads)) :
    Stateful.AtomRel env label before site.live site.scope value site.expected site.caller
      (HEPullCast.reports site.value site.expected site.caller decision) (reads.putSupply before final)
      (policy := policy) (planning := some (planner reads)) := by
  have replay := reuse_sound discipline ordered (HEPullCast.plan (reads.castPorts policy site)
    site.caller site.value.erase site.expected fuel (reads.supply before)) valid
  have same := (congrArg Observation.answer replay).trans observed
  have selected := (HEPullCast.plan_exact (snapshots later) (reads.castPorts policy site)
    site.caller site.value.erase site.expected (reads.supply before) final decision).mp ⟨fuel, same⟩
  apply (recursive_cast_iff env reads locality label policy site.live site.scope value site.expected site.caller
    before (reads.putSupply before final) _ entry).mpr
  change ∃ chosen reached, HEPullCast.Selection (reads.store before label)
      (reads.castPorts policy ⟨site.live, site.scope, site.caller.read policy value, site.expected, site.caller⟩)
      site.caller (site.caller.read policy value).erase site.expected (reads.supply before) chosen reached ∧
    HEPullCast.reports site.value site.expected site.caller decision =
      HEPullCast.reports (site.caller.read policy value) site.expected site.caller chosen ∧
    reads.putSupply before final = reads.putSupply before reached
  rw [materialized, storeAt]
  cases site
  exact ⟨decision, final, selected, rfl, rfl⟩

/-- The reached call and all of its recursive children use the installed
first-witness service. The second premise is the same recursive source
completion, not an external body oracle. A fresh choice of plan is made on
every interpreted expression at the world actually reached there. -/
theorem recursive_interpretation_iff (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CallSite)
    (value : Entry.Value) (before after : World) (reports : List Result)
    (entry : HEWorldCallModes.Enters policy site.caller value site.expected .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) :
    Stateful.AtomRel env label before site.live site.scope value site.expected site.caller
        reports after (policy := policy) (planning := some (planner reads)) ↔
      ∃ offered final, Selection (reads.store before label) policy site (reads.ports policy site)
        (reads.supply before) offered final ∧
      Completion env label policy site offered (reads.putSupply before final) reports after (some (planner reads)) := by
  rw [HEWorldCallBoundary.planned_entry_iff env label policy site value before after reports (planner reads) entry shape]
  constructor
  · rintro ⟨offered, reached, planned, complete⟩
    obtain ⟨final, selected, rfl⟩ := (plans_iff env reads locality label policy site before reached offered).mp planned
    exact ⟨offered, final, selected, complete⟩
  · rintro ⟨offered, final, selected, complete⟩
    exact ⟨offered, reads.putSupply before final,
      (plans_iff env reads locality label policy site before _ offered).mpr ⟨final, selected, rfl⟩, complete⟩

theorem planning_threads_names_without_changing_reads
    (env : WorldEnvironment Context World) (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CallSite)
    (before after : World) (offered : List (CallOffer Frame))
    (planned : env.Plans (planner reads) label policy site before offered after) :
    ∃ final, Selection (reads.store before label) policy site (reads.ports policy site)
      (reads.supply before) offered final ∧ reads.supply after = final ∧
      ∀ context, reads.store after context = reads.store before context := by
  obtain ⟨final, selected, rfl⟩ := (plans_iff env reads locality label policy site before after offered).mp planned
  exact ⟨final, selected, reads.reads_supply before final, reads.preserves_store before final⟩

/-- The planning step changes only the supply component: replacing the
reached supply by the incoming one recovers the whole incoming world.
Merely preserving the visible space would not rule out an unrelated effect. -/
theorem planning_restores_incoming_world_with_its_supply
    (env : WorldEnvironment Context World) (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (label : Context) (policy : Policy) (site : CallSite) {before after : World} {offered : List (CallOffer Frame)}
    (planned : env.Plans (planner reads) label policy site before offered after) :
    reads.putSupply after (reads.supply before) = before := by
  obtain ⟨_, _, rfl⟩ := planned.1
  rw [reads.replaces_supply, reads.keeps_same_supply]

/-- Once a reached search commits to an invocation, the recursive evaluator
can only complete that invocation. Its outputs, including a body error, go
to publication; they do not reopen the tuple or another applicability witness. -/
theorem recursive_commitment_iff (env : WorldEnvironment Context World)
    (reads : Reads Context World TypeCursor MatchCursor Key Reply)
    (locality : PreservesSpaces env reads) (label : Context) (policy : Policy) (site : CallSite)
    (value : Entry.Value) (before after : World) (reports : List Result)
    {signature : SelectedTypePolicy} {activation : Frame} {final : Supply}
    (selected : Selection (reads.store before label) policy site (reads.ports policy site)
       (reads.supply before) [.invoke signature activation] final)
    (entry : HEWorldCallModes.Enters policy site.caller value site.expected .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) :
    Stateful.AtomRel env label before site.live site.scope value site.expected site.caller reports after
      (policy := policy) (planning := some (planner reads)) ↔
    ∃ raw published,
      Work env label policy site (.invoke signature activation) (reads.putSupply before final) raw after (some (planner reads)) ∧
      SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase) (raw.map (readResult policy)) published ∧
      reports = published.map (publishResult policy site.expression) := by
  rw [recursive_interpretation_iff env reads locality label policy site value before after reports entry shape]
  have complete := completion_single_iff env label policy site (.invoke signature activation)
    (reads.putSupply before final) after reports (some (planner reads))
  constructor
  · rintro ⟨offered, reached, also, walked⟩
    obtain ⟨rfl, rfl⟩ := also.unique selected
    exact complete.mp walked
  · intro walked
    exact ⟨_, _, selected, complete.mpr walked⟩

#print axioms finite_world_agreement
#print axioms committed_reports
#print axioms validated_pull_reports
#print axioms recursive_interpretation_iff
#print axioms recursive_cast_iff
#print axioms reached_cast_checked
#print axioms validated_recursive_cast
#print axioms planning_threads_names_without_changing_reads
#print axioms planning_restores_incoming_world_with_its_supply
#print axioms recursive_commitment_iff

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullWorld
