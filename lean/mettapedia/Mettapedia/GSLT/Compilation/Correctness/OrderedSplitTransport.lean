module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitChecks

/-!
# Typed source, target, support and a provenance counterexample

The very same two receiving records witness both successful routings.
They also verify independently for the failed routings. In particular
one cannot replace occurrence-sensitive transport by validation of a
list of target proofs, even when every formation witness is available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native.Typed (rootOf)
open Native.Schedule (Carried)
open TypedOccurrences (Support)
open Structural (Event)

abbrev earlier := stage Batch.source
abbrev later := stage Batch.target

def p := visit Batch.source original
def qs := [visit Batch.target first,visit Batch.target last]

theorem recorded_visits :
    p.observed ∧ (visit Batch.target first).observed ∧ (visit Batch.target last).observed := by
  obtain ⟨_,_,_,_,_,_,_,a,b,c⟩ := checks_pass
  exact ⟨ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ a,
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ b,
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ c⟩

theorem chain :
    Schedule.Chain later question.free [] (.base "T") (.base "T") [first,last] qs :=
  .cons (p := visit Batch.target first) rfl recorded_visits.2.1
    (.cons (p := visit Batch.target last) rfl recorded_visits.2.2 (.nil _))

theorem carry {r : Schedule} (ok : split entry.language r) (eq : r.steps original = [first,last]) :
    Carried .rows r .id p qs := by
  refine ⟨recorded_visits.1,Schedule.accepts_iff.mp ok,?_⟩
  rw [LanguageDef.WellSorted.FreeTypeContext.map_id,FormationImages.types_id,
    LanguageDef.mapTypeExpr_id,LanguageDef.mapTypeExpr_id]
  change Schedule.Chain later question.free [] (.base "T") (.base "T") (r.steps original) qs
  rw [eq]
  exact chain

theorem carried : Carried .rows chosen .id p qs := carry checks_pass.1 same_events.1

theorem alternatives :
    Carried .rows chosen .id p qs ∧ Carried .rows swapped .id p qs ∧
    ¬Carried .rows reused .id p qs ∧ ¬Carried .rows wrong .id p qs := by
  obtain ⟨_,second,no,other,_⟩ := checks_pass
  exact ⟨carried,carry second same_events.2.1,
    fun h => no (Schedule.accepts_iff.mpr h.2.1),
    fun h => other (Schedule.accepts_iff.mpr h.2.1)⟩

theorem distinct : chosen ≠ swapped := by
  intro eq
  have yes : chosen.phases.map (fun d => d.keep 3 2) = [true,false] := by decide +kernel
  have no : swapped.phases.map (fun d => d.keep 3 2) = [false,true] := by decide +kernel
  rw [eq,no] at yes
  contradiction

theorem endpoints_fail :
    (∀ a ∈ reused.steps original, Event.program later a.event) ∧
    (∀ a ∈ wrong.steps original, Event.program later a.event) ∧
    reused.Fits original ∧ wrong.Fits original ∧
    ¬Schedule.Related .rows reused earlier later original ∧
    ¬Schedule.Related .rows wrong earlier later original := by
  obtain ⟨_,_,no,other,_⟩ := checks_pass
  have yes := carried.2.1
  have each : ∀ a ∈ chosen.steps original, Event.program later a.event :=
    fun a mem => root_program (yes.sound.2 a mem)
  rw [same_events.1] at each
  rw [same_events.2.2.1,same_events.2.2.2]
  exact ⟨each,each,by decide +kernel,by decide +kernel,
    fun h => no (Schedule.accepts_iff.mpr h),fun h => other (Schedule.accepts_iff.mpr h)⟩

theorem visible :
    Event.program earlier p.event ∧
    Native.Route.display (Schedule.block carried.2.1).val = qs.map Stage.Visit.event ∧
    (Schedule.block carried.2.1).val.pathLength _ = 2 :=
  ⟨root_program carried.2.1.sound.1,carried.events,(Schedule.events carried.2.1).2⟩

theorem supported :
    ∃ keys, ∀ G, Support.Retains p.question.free G keys →
      Carried .rows chosen .id (p.under G) (qs.map (fun q => q.under G)) := by
  simpa only [LanguageDef.WellSorted.FreeTypeContext.map_id] using carried.support

theorem recoverable :
    ∃ ports k, ∀ n ≥ k, qs ∈ Schedule.choices .rows chosen .id later p ports n :=
  Schedule.eventual carried

#print axioms carried
#print axioms alternatives
#print axioms endpoints_fail
#print axioms visible
#print axioms supported
#print axioms recoverable

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
