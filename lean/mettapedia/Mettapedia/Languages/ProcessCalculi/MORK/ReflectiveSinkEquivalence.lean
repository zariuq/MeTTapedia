module

public import Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveSinkObservation

/-! Extensional equality and commutation for ordered reflective sink batches. -/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MORK

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private theorem update_eq_of_endpoints {left right : Option Bool}
    (absent : left.getD false = right.getD false)
    (present : left.getD true = right.getD true) : left = right := by
  cases left with
  | none =>
      cases right with
      | none => rfl
      | some value => cases value <;> contradiction
  | some left =>
      cases right with
      | none => cases left <;> contradiction
      | some right => exact congrArg some absent

/-- Two batches agree in every initial space exactly when their per-atom
membership updates agree. Empty and singleton initial spaces recover the
distinction between keeping membership and writing either Boolean. -/
theorem reflectiveRun_eq_for_all_spaces_iff (rows : List Subst) (first second : List Sink) :
    (∀ space : Space, reflectiveSupportSinkProvider.run rows space first =
      reflectiveSupportSinkProvider.run rows space second) ↔
    ∀ atom, reflectiveBatchMembership rows atom first =
      reflectiveBatchMembership rows atom second := by
  constructor
  · intro agree atom
    have observe (space : Space) :=
      congrArg (fun result : Space => decide (atom ∈ result)) (agree space)
    have empty := observe ∅
    have singleton := observe {atom}
    have absent : decide (atom ∈ (∅ : Space)) = false := by simp
    have present : decide (atom ∈ ({atom} : Space)) = true := by simp
    simp only [decide_mem_reflective_run, absent] at empty
    simp only [decide_mem_reflective_run, present] at singleton
    exact update_eq_of_endpoints empty singleton
  · intro updates space
    ext atom
    have observed : decide (atom ∈ reflectiveSupportSinkProvider.run rows space first) =
        decide (atom ∈ reflectiveSupportSinkProvider.run rows space second) := by
      simp only [decide_mem_reflective_run, updates atom]
    exact decide_eq_decide.mp observed

private theorem orElse_swap_iff (first second : Option Bool) :
    second.orElse (fun _ => first) = first.orElse (fun _ => second) ↔
      ∀ before after, first = some before → second = some after → before = after := by
  cases first <;> cases second <;> simp [Option.orElse, eq_comm]

/-- Changing the order of two batches preserves their final support in every
initial space exactly when the batches never write conflicting values to an atom. -/
theorem reflectiveBatches_commute_iff (rows : List Subst) (first second : List Sink) :
    (∀ space : Space, applyReflectiveSinkBatch space rows (mkTemplate (first ++ second)) =
      applyReflectiveSinkBatch space rows (mkTemplate (second ++ first))) ↔
    ∀ atom before after, reflectiveBatchMembership rows atom first = some before →
      reflectiveBatchMembership rows atom second = some after → before = after := by
  change (∀ space : Space, reflectiveSupportSinkProvider.run rows space (first ++ second) =
    reflectiveSupportSinkProvider.run rows space (second ++ first)) ↔ _
  simp only [reflectiveRun_eq_for_all_spaces_iff, reflectiveBatchMembership_append, orElse_swap_iff]

example : ∀ space : Space, applyReflectiveSinkBatch space [[]]
    (mkTemplate [.add (.symbol "left"), .remove (.symbol "right")]) =
    applyReflectiveSinkBatch space [[]]
      (mkTemplate [.remove (.symbol "right"), .add (.symbol "left")]) := by
  apply (reflectiveBatches_commute_iff [[]] [.add (.symbol "left")] [.remove (.symbol "right")]).mpr
  intro atom before after left right
  change (if atom ∈ ([.symbol "left"] : List Atom) then some true else none) = some before at left
  change (if atom ∈ ([.symbol "right"] : List Atom) then some false else none) = some after at right
  split at left <;> split at right <;> try contradiction
  rename_i leftMember rightMember
  have same := (List.mem_singleton.mp leftMember).symm.trans (List.mem_singleton.mp rightMember)
  have distinct : (.symbol "left" : Atom) ≠ .symbol "right" := by decide +kernel
  exact (distinct same).elim

example (token : Atom) (ground : templateCovered [] token = true) :
    ¬ (∀ space : Space, applyReflectiveSinkBatch space [[]] (mkTemplate [.add token, .remove token]) =
      applyReflectiveSinkBatch space [[]] (mkTemplate [.remove token, .add token])) := by
  intro agree
  have instantiate : instantiateTemplateAtom? [] token = some token := by
    rw [instantiateTemplateAtom_of_covered [] token ground, applySubst_nil]
  have compatible := (reflectiveBatches_commute_iff [[]] [.add token] [.remove token]).mp agree
  have conflict := compatible token true false
    (by simp [reflectiveBatchMembership, reflectiveSinkMembership, stageReflectiveSupportSink,
      instantiate, insertSupport, Sink.atom, Option.orElse])
    (by simp [reflectiveBatchMembership, reflectiveSinkMembership, stageReflectiveSupportSink,
      instantiate, insertSupport, Sink.atom, Option.orElse])
  cases conflict

end Mettapedia.Languages.ProcessCalculi.MORK
