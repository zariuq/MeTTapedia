module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! Existential views of the reference relation, exposing ordered premise
threading and the original child steps. The views preserve existence of the
actual witnesses and add no alternate evaluator or admission policy. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine

variable (environment : RelationEnv) (language : LanguageDef.Source)

namespace Inputs

variable (input : Inputs)

theorem premises_nil_iff (sites : Frame) (initial final : Bindings) :
    (∃ witnesses, PremisesValid input environment language sites initial [] witnesses final) ↔
      initial = final := by
  constructor
  · rintro ⟨witnesses, valid⟩
    cases valid
    rfl
  · rintro rfl
    exact ⟨[], .nil _⟩

theorem premises_cons_iff (sites : Frame) (initial final : Bindings)
    (premise : Premise) (premises : List Premise) :
    (∃ witnesses, PremisesValid input environment language sites initial (premise :: premises) witnesses final) ↔
      ∃ middle, (∃ witness, PremiseValid input environment language sites initial premise witness middle) ∧
        (∃ witnesses, PremisesValid input environment language (input.next sites) middle premises witnesses final) := by
  constructor
  · rintro ⟨witnesses, valid⟩
    cases valid with
    | cons first rest => exact ⟨_, ⟨_,first⟩, ⟨_,rest⟩⟩
  · rintro ⟨middle, ⟨first, firstValid⟩, ⟨rest, restValid⟩⟩
    exact ⟨first :: rest, .cons firstValid restValid⟩

theorem congruence_iff (sites : Frame) (initial final : Bindings) (source target : Pattern) :
    (∃ witness, PremiseValid input environment language sites initial (.congruence source target) witness final) ↔
      ∃ instantiated candidate matched,
        input.request? sites initial (input.level sites (.congruence source target)) source final = some instantiated ∧
        StepWith input .presentation environment language instantiated candidate ∧
        matched ∈ input.outputs sites (input.level sites (.congruence source target)) target candidate
          (input.enter? initial source final) ∧
          input.resolve? initial source matched final = some final := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | base base _ => cases base
    | step endpoints moved child matched merged =>
      simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
      obtain ⟨rfl,rfl⟩ := endpoints
      exact ⟨_,_,_,moved,⟨_,child⟩,matched,merged⟩
  · rintro ⟨instantiated, candidate, matched, moved, ⟨child, childValid⟩, matchedValid, merged⟩
    exact ⟨.premiseStep child candidate matched final, .step rfl moved childValid matchedValid merged⟩

theorem step_rule_iff (source target : Pattern) :
    StepWith input .presentation environment language source target ↔
      ∃ (index : Nat) (rule : RewriteRule), language.rewrites[index]? = some rule ∧
        ∃ initial, initial ∈ input.matchLeft rule source ∧
          ∃ final, (∃ witnesses, PremisesValid input environment language (input.start rule)
            initial rule.premises witnesses final) ∧
            ruleReduct? rule final input = some target := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | rule found matched premises reduced =>
      exact ⟨_,_,found,_,matched,_,⟨_,premises⟩,reduced⟩
  · rintro ⟨index, rule, found, initial, matched, final, ⟨witnesses,premises⟩, reduced⟩
    exact ⟨.rule index initial witnesses, .rule found matched premises reduced⟩

end Inputs

theorem premises_nil_iff (sites : Frame) (initial final : Bindings) :
    (∃ witnesses, PremisesValid environment language sites initial [] witnesses final) ↔
      initial = final :=
  Inputs.premises_nil_iff environment language .schematic sites initial final

theorem premises_cons_iff (sites : Frame) (initial final : Bindings)
    (premise : Premise) (premises : List Premise) :
    (∃ witnesses, PremisesValid environment language sites initial (premise :: premises) witnesses final) ↔
      ∃ middle, (∃ witness, PremiseValid environment language sites initial premise witness middle) ∧
        (∃ witnesses, PremisesValid environment language (Inputs.schematic.next sites) middle premises witnesses final) :=
  Inputs.premises_cons_iff environment language .schematic sites initial final premise premises

theorem congruence_iff (sites : Frame) (initial final : Bindings) (source target : Pattern) :
    (∃ witness, PremiseValid environment language sites initial (.congruence source target) witness final) ↔
      ∃ instantiated candidate matched,
        Inputs.schematic.request? sites initial (Inputs.schematic.level sites (.congruence source target)) source final = some instantiated ∧
        Step environment language instantiated candidate ∧
        matched ∈ Inputs.schematic.outputs sites (Inputs.schematic.level sites (.congruence source target)) target candidate
          (Inputs.schematic.enter? initial source final) ∧
          Inputs.schematic.resolve? initial source matched final = some final :=
  Inputs.congruence_iff environment language .schematic sites initial final source target

theorem step_rule_iff (source target : Pattern) :
    Step environment language source target ↔
      ∃ (index : Nat) (rule : RewriteRule), language.rewrites[index]? = some rule ∧
        ∃ initial, initial ∈ Inputs.schematic.matchLeft rule source ∧
          ∃ final, (∃ witnesses, PremisesValid environment language (Inputs.schematic.start rule)
            initial rule.premises witnesses final) ∧
            ruleReduct? rule final .schematic = some target :=
  Inputs.step_rule_iff environment language .schematic source target

namespace Fixed

theorem premises_nil_iff (sites : Pattern) (initial final : Bindings) :
    (∃ witnesses, PremisesValid environment language sites initial [] witnesses final) ↔
      initial = final :=
  Inputs.premises_nil_iff environment language .literal ⟨sites,none,0⟩ initial final

theorem premises_cons_iff (sites : Pattern) (initial final : Bindings)
    (premise : Premise) (premises : List Premise) :
    (∃ witnesses, PremisesValid environment language sites initial (premise :: premises) witnesses final) ↔
      ∃ middle, (∃ witness, PremiseValid environment language sites initial premise witness middle) ∧
        (∃ witnesses, PremisesValid environment language sites middle premises witnesses final) :=
  Inputs.premises_cons_iff environment language .literal ⟨sites,none,0⟩ initial final premise premises

theorem congruence_iff (sites : Pattern) (initial final : Bindings) (source target : Pattern) :
    (∃ witness, PremiseValid environment language sites initial (.congruence source target) witness final) ↔
      ∃ instantiated candidate matched,
        applyBindingsMoved? sites initial (stepDepth sites (.congruence source target)) source = some instantiated ∧
        Step environment language instantiated candidate ∧
        matched ∈ matchPattern target candidate ∧
          mergeBindings initial matched = some final :=
  Inputs.congruence_iff environment language .literal ⟨sites,none,0⟩ initial final source target

theorem step_rule_iff (source target : Pattern) :
    Step environment language source target ↔
      ∃ (index : Nat) (rule : RewriteRule), language.rewrites[index]? = some rule ∧
        ∃ initial, initial ∈ matchRule rule source ∧
          ∃ final, (∃ witnesses, PremisesValid environment language (captureSites rule)
            initial rule.premises witnesses final) ∧
            ruleReduct? rule final .literal = some target :=
  Inputs.step_rule_iff environment language .literal source target

/-- **A congruence premise at sites that capture every metavariable at the root**: it steps at depth zero, where the
capture convention moves nothing, so its source is instantiated by the scope-correct applier. -/
theorem congruence_iff_atRoot (sites : Pattern) (initial final : Bindings) (source target : Pattern)
    (rooted : ∀ name depth, captureDepth name 0 sites = some depth → depth = 0) :
    (∃ witness, PremiseValid environment language sites initial (.congruence source target) witness final) ↔
      ∃ candidate matched, Step environment language (applyBindingsScoped sites initial 0 source) candidate ∧
        matched ∈ matchPattern target candidate ∧ mergeBindings initial matched = some final := by
  have depth : stepDepth sites (.congruence source target) = 0 := by
    cases source with
    | fvar x =>
        simp only [stepDepth, inPlaceDepth]
        cases found : captureDepth x 0 sites with
        | none => rfl
        | some captured => simpa using rooted x captured found
    | _ => rfl
  have moved : applyBindingsMoved? sites initial (stepDepth sites (.congruence source target)) source =
      some (applyBindingsScoped sites initial 0 source) := by
    rw [depth]
    exact applyBindingsMoved?_of_keepsCaptures (keepsCaptures_of_captureDepth_zero rooted _) initial
  rw [congruence_iff]
  constructor
  · rintro ⟨instantiated, candidate, matched, found, stepped, member, merged⟩
    rw [moved, Option.some.injEq] at found
    subst found
    exact ⟨candidate, matched, stepped, member, merged⟩
  · rintro ⟨candidate, matched, stepped, member, merged⟩
    exact ⟨_, candidate, matched, moved, stepped, member, merged⟩

end Fixed

#print axioms premises_nil_iff
#print axioms premises_cons_iff
#print axioms congruence_iff
#print axioms Fixed.congruence_iff_atRoot
#print axioms step_rule_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
