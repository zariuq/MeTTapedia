module

public import Mettapedia.OSLF.NativeTypes.Product.Query
import all Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoPresentations
import all Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Mathlib.Data.List.Sort

/-!
# ρ at the executable entry point

A positive premise fuel installs the reflective interpretation, including
the default fuel. The positive and negative verdicts below concern that
interpretation, whose rules perform semantic substitution. Their statements
do not assume that the interpretation is the ordinary reference rule action.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

theorem certifiedProfileOf_rho (fuel : ℕ) : certifiedProfileOf rhoCalc fuel = rhoProfile fuel := by
  rw [certifiedProfileOf, certified]
  repeat rw [certifiedProfileOf.go, dite_eq_right (by decide +kernel)]
  rw [certifiedProfileOf.go, dite_eq_left rfl]

theorem rho_reading (extra : ℕ) :
    formsReading (formsOf (flattenScoped rhoCalc) (extra + 1)) = Rho.reading := by
  change formsReading (formsOf rhoCalc (extra + 1)) = _
  rw [formsOf, certifiedProfileOf_rho]
  rfl

theorem rho_table_reading (env : RelationEnv) (respects : BagForms.RespectsQueries env)
    (tuplesFree : BagForms.TuplesSetFree env) (extra : ℕ) :
    tableReading env respects tuplesFree rhoCalc (extra + 1) = Rho.reading := by
  rw [tableReading, certifiedProfileIn, dite_eq_left rfl]
  rfl

theorem rho_table_proved {env : RelationEnv} {respects : BagForms.RespectsQueries env}
    {tuplesFree : BagForms.TuplesSetFree env} {settings : Settings} {formula : Formula 0} {subject : Pattern}
    {budget : ℕ} {evidence : Evidence} (positive : 0 < settings.fuel)
    (answered : answerIn env respects tuplesFree settings rhoCalc formula subject budget = .proved evidence) :
    (referenceStructure env rhoCalc Rho.reading).sat Env.closed formula subject := by
  have holds := answerIn_proved answered
  obtain ⟨extra,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [h, rho_table_reading] at holds
  exact holds

theorem rho_table_refuted {env : RelationEnv} {respects : BagForms.RespectsQueries env}
    {tuplesFree : BagForms.TuplesSetFree env} {settings : Settings} {formula : Formula 0} {subject : Pattern}
    {budget : ℕ} {evidence : Evidence} (positive : 0 < settings.fuel)
    (answered : answerIn env respects tuplesFree settings rhoCalc formula subject budget = .refuted evidence) :
    ¬ (referenceStructure env rhoCalc Rho.reading).sat Env.closed formula subject := by
  have fails := answerIn_refuted answered
  obtain ⟨extra,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [h, rho_table_reading] at fails
  exact fails

theorem rho_proved {settings : Settings} {formula : Formula 0} {subject : Pattern}
    {budget : ℕ} {evidence : Evidence} (positive : 0 < settings.fuel)
    (answered : answerWith settings rhoCalc formula subject budget = .proved evidence) :
    (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed formula subject := by
  have holds := askKnown_proved answered
  obtain ⟨extra,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [h, rho_reading] at holds
  exact holds

theorem rho_refuted {settings : Settings} {formula : Formula 0} {subject : Pattern}
    {budget : ℕ} {evidence : Evidence} (positive : 0 < settings.fuel)
    (answered : answerWith settings rhoCalc formula subject budget = .refuted evidence) :
    ¬ (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed formula subject := by
  have fails := askKnown_refuted answered
  obtain ⟨extra,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [h, rho_reading] at fails
  exact fails

theorem rho_resumed {settings : Settings} {formula : Formula 0} {subject : Pattern}
    {budgets : List ℕ} {entry : ℕ × Answer} (positive : 0 < settings.fuel)
    (member : entry ∈ answers settings rhoCalc formula subject budgets) :
    match entry.2 with
    | .proved _ => (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed formula subject
    | .refuted _ => ¬ (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed formula subject
    | .unknown _ => entry.2 = answerWith settings rhoCalc formula subject entry.1 := by
  have same := answers_eq _ _ _ _ _ entry member
  split
  · rename_i h
    exact rho_proved positive (same.symm.trans h)
  · rename_i h
    exact rho_refuted positive (same.symm.trans h)
  · exact same

open Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.Controls

/-- Every process has a singleton presentation, including zero and composites. -/
theorem rho_single_presentations :
    answerWith {} rhoCalc (.single .hashBag (.empty .hashBag)) zero 3 = .proved .decided ∧
    answerWith {} rhoCalc (.single .hashBag (.is redex)) parallelRedex 3 = .proved .decided ∧
    answerWith {} rhoCalc (.everySingle .hashBag (.isNot redex)) parallelRedex 3 = .refuted .decided := by
  decide +kernel

/-- A name is outside the process collection sort. -/
theorem rho_name_no_single :
    answerWith {} rhoCalc (.single .hashBag .top) channel 3 = .refuted .decided ∧
    answerWith {} rhoCalc (.everySingle .hashBag .bot) channel 3 = .proved .decided := by
  decide +kernel

/-- A duplicate is two occurrences. The universal dual fails at precisely this split. -/
theorem rho_two_equal_components :
    let subject := Pattern.collection .hashBag [output, output] none
    let one : Formula 0 := .single .hashBag (.is output)
    answerWith {} rhoCalc (.split .hashBag one one) subject 4 = .proved .decided ∧
    answerWith {} rhoCalc (.split .hashBag one one) output 4 = .refuted .decided ∧
    answerWith {} rhoCalc (.everySplit .hashBag one.dual one.dual) subject 4 = .refuted .decided := by
  decide +kernel

/-- A reflective communication drops the received name. The resulting zero
still has a singleton presentation. -/
theorem rho_single_after_drop :
    answerWith {} rhoCalc (.possibly .any (.single .hashBag (.empty .hashBag))) reflectiveRedex 4 =
      .proved .decided := by
  decide +kernel

end Mettapedia.OSLF.NativeTypes.Product
