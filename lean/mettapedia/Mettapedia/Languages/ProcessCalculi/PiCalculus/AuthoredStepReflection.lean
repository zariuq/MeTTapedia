module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredCommunication
public import Mettapedia.OSLF.MeTTaIL.MatchReflection

/-!
# Reflecting actual pi rule firings

The independent reduction specification of asynchronous π-calculus communication
(cf. Milner, Parrow & Walker, *A Calculus of Mobile Processes*, Information and
Computation 100(1), 1992; Sangiorgi & Walker, *The π-Calculus*, CUP 2001)
selects occurrences in a parallel bag, performs binder elimination, and descends
through the two active contexts. Occurrence indices distinguish equal messages.
The comparison retains the endpoint supplied by the authored execution, rather
than finding another run.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Interaction

private theorem exchange_match_inv (listener : String) {source : Pattern} {bindings : Bindings}
    (matched : MatchRel
      (.collection .hashBag [.apply listener [.fvar "x", .lambda none (.fvar "body")],
        .apply "PiOut" [.fvar "x", .fvar "z"]] (some "rest")) source bindings) :
    ∃ (elements : List Pattern) (tail : Option String)
      (i : Nat) (hi : i < elements.length)
      (j : Nat) (hj : j < (elements.eraseIdx i).length)
      (channel : Pattern) (binder : Option String) (body datum : Pattern),
      source = .collection .hashBag elements tail ∧
      elements[i] = .apply listener [channel, .lambda binder body] ∧
      (elements.eraseIdx i)[j] = .apply "PiOut" [channel, datum] ∧
      bindings = piCommMatchedBindings channel body datum ((elements.eraseIdx i).eraseIdx j) := by
  cases matched with
  | collection _ bag =>
    cases bag with
    | cons i hi first remaining mergeFirst =>
      obtain ⟨channel, binder, body, firstShape, rfl⟩ :=
        (binary_fvar_lambda_match_iff listener "x" "body" (by decide) _ _).mp first
      cases remaining with
      | cons j hj second last mergeRest =>
        obtain ⟨otherChannel, datum, secondShape, rfl⟩ :=
          (binary_fvar_match_iff "PiOut" "x" "z" (by decide) _ _).mp second
        cases last
        simp only [mergeBindings] at mergeRest; cases mergeRest
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil,
          List.find?_cons, List.find?_nil] at mergeFirst
        simp at mergeFirst; obtain ⟨rfl, rfl⟩ := mergeFirst
        exact ⟨_, _, i, hi, j, hj, _, binder, body, datum, rfl, firstShape, secondShape, rfl⟩

/-- An occurrence-based specification of the three internal rules. Display
metadata and open collection tails are visible only at the raw matcher
boundary; the atomic object fragment below excludes both. -/
inductive PiRawStep : Pattern → Pattern → Prop where
  | comm {elements : List Pattern} {tail : Option String}
      (i : Nat) (hi : i < elements.length)
      (j : Nat) (hj : j < (elements.eraseIdx i).length)
      (channel : Pattern) (binder : Option String) (body datum : Pattern)
      (input : elements[i] = .apply "PiInp" [channel, .lambda binder body])
      (output : (elements.eraseIdx i)[j] = .apply "PiOut" [channel, datum]) :
      PiRawStep (.collection .hashBag elements tail)
        (.collection .hashBag
          (instantiateBVar datum body :: (elements.eraseIdx i).eraseIdx j) none)
  | par {elements : List Pattern} {tail : Option String}
      (i : Nat) (hi : i < elements.length) {target : Pattern}
      (inner : PiRawStep elements[i] target) :
      PiRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (target :: elements.eraseIdx i) none)
  | res (binder : Option String) {source target : Pattern}
      (inner : PiRawStep source target) :
      PiRawStep (.apply "PiNu" [.lambda binder source])
        (.apply "PiNu" [.lambda none target])

private theorem piRawStep_of_stepAt {fuel : Nat} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) piCalc fuel source target) :
    PiRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [piCalc_rewrites] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, channel, binder, body, datum, rfl, atInput, atOutput, rfl⟩ :=
          exchange_match_inv "PiInp" matchRel
        cases premises; rw [piComm_apply_exact] at result; cases result
        exact .comm i hi j hj channel binder body datum atInput atOutput
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ :=
          (hashBag_single_fvar_match_iff "S" "rest" (by decide) _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [piParCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨binder, body, rfl, rfl⟩ := (unary_lambda_match_iff "PiNu" "S" _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [piResCong_apply_exact] at result; cases result
        exact .res binder (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

/-- Every supplied authored endpoint has a reduction derivation in the
independent occurrence specification. -/
theorem piRawStep_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) piCalc source target) :
    PiRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact piRawStep_of_stepAt bounded

/-- Actual matching at two distinct bag occurrences, including non-leading
receivers and equal messages at different positions. -/
theorem piExchange_selected_match (listener : String)
    {elements : List Pattern} {tail : Option String}
    (i : Nat) (hi : i < elements.length)
    (j : Nat) (hj : j < (elements.eraseIdx i).length)
    (channel : Pattern) (binder : Option String) (body datum : Pattern)
    (input : elements[i] = .apply listener [channel, .lambda binder body])
    (output : (elements.eraseIdx i)[j] = .apply "PiOut" [channel, datum]) :
    piCommMatchedBindings channel body datum ((elements.eraseIdx i).eraseIdx j) ∈
      matchPattern (.collection .hashBag
        [.apply listener [.fvar "x", .lambda none (.fvar "body")],
          .apply "PiOut" [.fvar "x", .fvar "z"]] (some "rest"))
        (.collection .hashBag elements tail) :=
  matchPattern_iff_matchRel.mpr (.collection (by decide) (.cons i hi
    ((binary_fvar_lambda_match_iff listener "x" "body" (by decide) _ _).mpr ⟨channel, binder, body, input, rfl⟩)
    (.cons j hj ((binary_fvar_match_iff "PiOut" "x" "z" (by decide) _ _).mpr ⟨channel, datum, output, rfl⟩) .nilRest rfl)
    (by simp [piCommMatchedBindings, mergeBindings])))

/-- The occurrence specification is executable by the actual authored rules. -/
theorem step_of_piRawStep {source target : Pattern} (step : PiRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) piCalc source target := by
  induction step with
  | comm i hi j hj channel binder body datum input output =>
    exact step_zero_premise_rule (rule := piCommRewrite) (by rw [piCalc_rewrites]; simp) rfl
      (matchPattern_iff_matchRel.mp (piExchange_selected_match "PiInp" i hi j hj channel binder body datum input output))
      (piComm_apply_exact channel body datum _)
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := piParCongRewrite) (by rw [piCalc_rewrites]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (piParCong_apply_exact _ _ _)
  | @res binder source target _ ih =>
    exact step_single_congruence_rule (rule := piResCongRewrite) (by rw [piCalc_rewrites]; simp) rfl
      (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (by simp [applyBindings]) rfl ih
      (piResCong_apply_exact source target)

/-- Exact two-sided adequacy for internal execution, before static saturation. -/
theorem pi_step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) piCalc source target ↔ PiRawStep source target :=
  ⟨piRawStep_of_step, step_of_piRawStep⟩

/-- Both comparisons retain the endpoint of the supplied finite execution. -/
theorem pi_path_iff_raw (source target : Pattern) :
    Relation.ReflTransGen (Step (engineBasePremises RelationEnv.empty) piCalc) source target ↔
      Relation.ReflTransGen PiRawStep source target :=
  ⟨Relation.ReflTransGen.mono (fun _ _ => piRawStep_of_step) source target,
   Relation.ReflTransGen.mono (fun _ _ => step_of_piRawStep) source target⟩

end Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
