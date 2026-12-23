module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitFurther

/-!
# A typed composite and an obstruction in its middle stage

The original job, its two intermediate records and the final two
records all have concrete typed witnesses. Replaying the composite
as one transport yields the same path as applying both transports in
turn. An alternative composite has identical final events but cannot
factor through the proposed second action.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native.Schedule (Carried)
open Native.Typed (rootOf)
open Structural (Event)

abbrev finalStage := stage provider
def zs := [[visit provider second],[visit provider third]]

theorem next_record (c : Call) (depth : c.depth = 0) (ok : (visit Batch.target c).observed)
    (checked : check entry.language c)
    (verified : (visit provider (more.plan.send c)).verify 0) :
    Carried .rows widen .id (visit Batch.target c) [visit provider (more.plan.send c)] := by
  have same : rootOf (visit Batch.target c) = c := by
    obtain ⟨d,x,w,y⟩ := c
    change d = 0 at depth
    subst d
    rfl
  refine ⟨ok,?_,?_⟩
  · rw [same]
    exact Schedule.accepts_iff.mp checked
  rw [LanguageDef.WellSorted.FreeTypeContext.map_id,FormationImages.types_id,
    LanguageDef.mapTypeExpr_id,LanguageDef.mapTypeExpr_id,widen,Native.Route.scheduled_steps]
  have result : (visit provider (more.plan.send c)).observed :=
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ verified
  obtain ⟨d,x,w,y⟩ := c
  exact .cons (p := visit provider (more.plan.send ⟨d,x,w,y⟩)) rfl result (.nil _)

theorem intermediate : List.Forall₂ (Carried .rows widen .id) qs zs := by
  obtain ⟨sentA,sentB,visitA,visitB,_⟩ := widened
  exact .cons (next_record first rfl recorded_visits.2.1 sentA visitA)
    (.cons (next_record last rfl recorded_visits.2.2 sentB visitB) .nil)

theorem composite : Carried .rows (chosen.comp widen) .id p zs.flatten :=
  carried.compose intermediate

theorem path :
    let source := (rootOf p).block earlier visible.1
    Action.walk (Action.compose (Schedule.action .rows chosen earlier later)
      (Schedule.action .rows widen later finalStage)) source.val =
        some (Schedule.block composite.2.1).val ∧
    Native.Route.display (Schedule.block composite.2.1).val =
      [ (visit provider second).event,(visit provider third).event ] := by
  exact ⟨(carried.routed intermediate visible.1).trans (composite.step visible.1),composite.events⟩

theorem changed :
    first.finish ≠ second.finish ∧
    second.finish = Batch.grouped "Box" (.apply "Pending" [v,x,deep]) ∧
    second.finish = third.start ∧
    chosen.term original.finish ≠ (chosen.comp widen).term original.finish := by
  decide +kernel

theorem second_requires_provider :
    ¬Carried .rows widen .id (visit Batch.target first) [visit Batch.target second] := by
  intro h
  exact widened.2.2.2.2.1 (Schedule.accepts_iff.mpr h.2.1)

theorem detour_carries : Carried .rows (chosen.comp detour) .id p zs.flatten :=
  ⟨carried.1,Schedule.accepts_iff.mp widened.2.2.2.2.2.2.2,composite.2.2⟩

theorem blocked :
    detour.Fits first ∧ detour.Fits last ∧
    ¬ Schedule.Related .rows detour later finalStage first ∧
    ¬ Schedule.Related .rows detour later finalStage last ∧
    ¬ ∀ c ∈ chosen.steps original, Schedule.Aligned .rows Batch.target entry.language detour c := by
  obtain ⟨_,_,_,_,_,no,neither,_⟩ := widened
  refine ⟨by decide +kernel,by decide +kernel,fun h => no (Schedule.accepts_iff.mpr h),
    fun h => neither (Schedule.accepts_iff.mpr h),?_⟩
  intro aligned
  have sent := (Schedule.factor carried.2.1).mpr ⟨detour_carries.2.1,aligned⟩
  have occurs : first ∈ chosen.steps original := by rw [same_events.1];exact List.mem_cons_self
  exact no (Schedule.accepts_iff.mpr (sent first occurs))

#print axioms intermediate
#print axioms composite
#print axioms path
#print axioms detour_carries
#print axioms blocked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
