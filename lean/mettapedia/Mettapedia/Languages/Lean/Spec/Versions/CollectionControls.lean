module

public import Mettapedia.Languages.Lean.Spec.Versions.CollectedHead
public import Mettapedia.Languages.Lean.Spec.Versions.ReuseControls

/-!
# Collection under binders, on the stack and across edits
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.CollectionControls

open Head HeadMachine ReuseControls Mettapedia.Machines.Delayed

def suspend (e : Expr) : State Expr :=
  ⟨.save e [pack aliasTerm,pack (.bvar 0)],[]⟩

/-- Slot zero is dead. Slot one is still needed under the binder,
where the saved free variable must lift by one. -/
theorem capture_avoided :
    support.collect original (suspend (.lam kind (.bvar 2))) =
      ⟨.save (.lam kind (.bvar 2)) [pack original,pack (.bvar 0)],[]⟩ ∧
    Demand.answer (support.collect original (suspend (.lam kind (.bvar 2)))) =
      .lam kind (.bvar 1) := by
  constructor
  · simp [Support.collect,suspend,Support.compact,support,pack,Expr.hasLooseBVar,kind]
  · rw [Demand.answer_eq,← (support.collected _ _).readback]
    rfl

theorem annotation_live :
    Demand.answer (support.collect original (suspend (.lam (.bvar 0) (.bvar 0)))) =
      .lam aliasTerm (.bvar 0) := by
  rw [Demand.answer_eq,← (support.collected _ _).readback]
  rfl

theorem outer_miss :
    Demand.answer (support.collect original (suspend (.bvar 2))) = .bvar 0 ∧
    Demand.answer (load (Expr.bvar 2)) ≠ .bvar 0 := by
  rw [Demand.answer_eq,Demand.answer_eq,← (support.collected _ _).readback,Language.read_load]
  exact ⟨rfl,nofun⟩

theorem argument_live :
    let a : State Expr := ⟨pack original,[.save (.bvar 0) [pack aliasTerm]]⟩
    Demand.answer (support.collect changed a) = .app original aliasTerm := by
  dsimp only
  rw [Demand.answer_eq,← (support.collected _ _).readback]
  rfl

theorem resume_edit :
    let before := (compactRun old 0 .safe 1 original (begin aliasTerm)).answer
    let later := (compactRun edit 0 .safe 2 original before.1).answer
    status 3 (later.1,before.2 + later.2) = .ok changed := by
  have valid : validate edit 0 .safe (compactRun old 0 .safe 1 original (begin aliasTerm)) := by
    rw [validate,← (equivalent old 0 .safe 1 original (begin aliasTerm)).1]
    exact validation.1
  exact (compact_resume original valid 2).symm.trans after

theorem failed_or_exhausted :
    status 1 (compactRun Theory.empty 0 .safe 1 kind (begin aliasTerm)).answer = .out ∧
    status 2 (compactRun Theory.empty 0 .safe 2 kind (begin aliasTerm)).answer = .no := by
  rw [← compact_answer,← compact_answer]
  exact ⟨missing_before.1,missing_before.2.1⟩

end Mettapedia.Languages.Lean.Spec.Revision.CollectionControls
