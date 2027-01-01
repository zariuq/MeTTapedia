module

public import Mettapedia.OSLF.NativeTypes.Product.RhoDepth
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoLabels

/-!
# Asking labelled questions through a proved plain reading

Only a recognized presentation with positive premise fuel, an admitted
subject, and a successful translation can use this path. All other
questions retain their original formula. The checked depth concerns
descent through the resulting formula. The number of frames in a proof
of a raw label is a separate quantity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open GeneratedLogic

/-- All obligations for asking the plain question in place of the named one. -/
structure LabelPlan (language : LanguageDef.Source) (settings : Settings)
    (formula : Formula 0) (subject : Pattern) where
  query : Formula 0
  recognized : language = rhoCalc
  positive : 0 < settings.fuel
  admitted : Rho.domain subject = true
  lowered : Rho.Labels.plain? formula = some query

def labelPlan? (language : LanguageDef.Source) (settings : Settings) (formula : Formula 0)
    (subject : Pattern) : Option (LabelPlan language settings formula subject) :=
  if recognized : language = rhoCalc then
    if positive : 0 < settings.fuel then
      if admitted : Rho.domain subject = true then
        match lowered : Rho.Labels.plain? formula with
        | some query => some ⟨query, recognized, positive, admitted, lowered⟩
        | none => none
      else none
    else none
  else none

/-- The CLI and the matrix runner use the same choice of formula. -/
def prepareLabelled (language : LanguageDef.Source) (settings : Settings) (formula : Formula 0)
    (subject : Pattern) : Formula 0 × Bool :=
  match labelPlan? language settings formula subject with
  | none => (formula, false)
  | some plan => (plan.query, true)

namespace LabelPlan

variable {language : LanguageDef.Source} {settings : Settings} {formula : Formula 0} {subject : Pattern}
    (plan : LabelPlan language settings formula subject) {budget : ℕ} {e : Evidence}

theorem exact (env : RelationEnv) :
    (Rho.Labels.structureOf env).sat Env.closed formula subject ↔
      (referenceStructure env language Rho.reading).sat Env.closed plan.query subject := by
  obtain ⟨_, rfl, _, admitted, lowered⟩ := plan
  exact Rho.Labels.plain_iff env lowered admitted

theorem proved (h : answerWith settings language plan.query subject budget = .proved e) :
    (Rho.Labels.structureOf RelationEnv.empty).sat Env.closed formula subject := by
  apply (plan.exact RelationEnv.empty).mpr
  obtain ⟨_, rfl, positive, _, _⟩ := plan
  exact rho_proved positive h

theorem refuted (h : answerWith settings language plan.query subject budget = .refuted e) :
    ¬ (Rho.Labels.structureOf RelationEnv.empty).sat Env.closed formula subject := by
  intro holds
  have yes := (plan.exact RelationEnv.empty).mp holds
  obtain ⟨_, rfl, positive, _, _⟩ := plan
  exact rho_refuted positive h yes

theorem complete {depth : ℕ} (size : Rho.depth? plan.query = some depth) (enough : depth ≤ budget) :
    let meaning := (Rho.Labels.structureOf RelationEnv.empty).sat Env.closed formula subject
    let result := answerWith settings language plan.query subject budget
    (meaning ↔ ∃ e, result = .proved e) ∧ (¬ meaning ↔ ∃ e, result = .refuted e) := by
  dsimp only
  rw [plan.exact RelationEnv.empty]
  obtain ⟨_, rfl, positive, admitted, _⟩ := plan
  exact rho_answer_complete positive size enough admitted

theorem resumed_complete {depth : ℕ} (size : Rho.depth? plan.query = some depth)
    (enough : depth ≤ budget) {budgets : List ℕ} {answer : Answer}
    (entry : (budget, answer) ∈ answers settings language plan.query subject budgets) :
    let meaning := (Rho.Labels.structureOf RelationEnv.empty).sat Env.closed formula subject
    (meaning ↔ ∃ e, answer = .proved e) ∧ (¬ meaning ↔ ∃ e, answer = .refuted e) := by
  have same : answer = answerWith settings language plan.query subject budget :=
    answers_eq _ _ _ _ _ _ entry
  rw [same]
  exact plan.complete size enough

theorem table_complete (env : RelationEnv) (respects : BagForms.RespectsQueries env)
    (free : BagForms.TuplesSetFree env) {depth : ℕ} (size : Rho.depth? plan.query = some depth)
    (enough : depth ≤ budget) :
    let meaning := (Rho.Labels.structureOf env).sat Env.closed formula subject
    let result := answerIn env respects free settings language plan.query subject budget
    (meaning ↔ ∃ e, result = .proved e) ∧ (¬ meaning ↔ ∃ e, result = .refuted e) := by
  dsimp only
  rw [plan.exact env]
  obtain ⟨_, rfl, positive, admitted, _⟩ := plan
  exact rho_table_complete env respects free positive size enough admitted

theorem table_proved {env : RelationEnv} {respects : BagForms.RespectsQueries env}
    {free : BagForms.TuplesSetFree env}
    (h : answerIn env respects free settings language plan.query subject budget = .proved e) :
    (Rho.Labels.structureOf env).sat Env.closed formula subject := by
  apply (plan.exact env).mpr
  obtain ⟨_, rfl, positive, _, _⟩ := plan
  exact rho_table_proved positive h

theorem table_refuted {env : RelationEnv} {respects : BagForms.RespectsQueries env}
    {free : BagForms.TuplesSetFree env}
    (h : answerIn env respects free settings language plan.query subject budget = .refuted e) :
    ¬ (Rho.Labels.structureOf env).sat Env.closed formula subject := by
  intro holds
  have yes := (plan.exact env).mp holds
  obtain ⟨_, rfl, positive, _, _⟩ := plan
  exact rho_table_refuted positive h yes

end LabelPlan

end Mettapedia.OSLF.NativeTypes.Product
