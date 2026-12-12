module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Synchronous
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredStepReflection

/-!
# Reflecting synchronous π's rule firings

The occurrence specification of synchronous π's three rules (`PiSyncRawStep`,
cf. Milner, *Communicating and Mobile Systems: The π-Calculus*, CUP 1999):
an input and an output on its channel followed by a process, at two occurrences
of a bag, leave the reception beside the process that followed the output; a
step inside a bag; a step under a restriction. The authored rules fire exactly
these steps (`piSync_step_iff_raw`). A replicated process takes part through its
unfolding, a law, not a rule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.Synchronous

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Interaction

theorem piSyncCalc_rewrites : piSyncCalc.rewrites =
    [piSyncCommRewrite, piParCongRewrite, piResCongRewrite] :=
  rfl

private theorem exchange_match_inv (listener : String) {source : Pattern} {bindings : Bindings}
    (matched : MatchRel
      (.collection .hashBag [.apply listener [.fvar "x", .lambda none (.fvar "body")],
        .apply "PiOutK" [.fvar "x", .fvar "z", .fvar "k"]] (some "rest")) source bindings) :
    ∃ (elements : List Pattern) (tail : Option String)
      (i : Nat) (hi : i < elements.length)
      (j : Nat) (hj : j < (elements.eraseIdx i).length)
      (channel : Pattern) (binder : Option String) (body datum continuation : Pattern),
      source = .collection .hashBag elements tail ∧
      elements[i] = .apply listener [channel, .lambda binder body] ∧
      (elements.eraseIdx i)[j] = .apply "PiOutK" [channel, datum, continuation] ∧
      bindings = piSyncMatchedBindings channel body datum continuation ((elements.eraseIdx i).eraseIdx j) := by
  cases matched with
  | collection _ bag =>
    cases bag with
    | cons i hi first remaining mergeFirst =>
      obtain ⟨channel, binder, body, firstShape, rfl⟩ :=
        (binary_fvar_lambda_match_iff listener "x" "body" (by decide) _ _).mp first
      cases remaining with
      | cons j hj second last mergeRest =>
        obtain ⟨otherChannel, datum, continuation, secondShape, rfl⟩ :=
          (ternary_fvar_match_iff "PiOutK" "x" "z" "k" (by decide) (by decide) (by decide) _ _).mp second
        cases last
        simp only [mergeBindings] at mergeRest; cases mergeRest
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil,
          List.find?_cons, List.find?_nil] at mergeFirst
        simp at mergeFirst; obtain ⟨rfl, rfl⟩ := mergeFirst
        exact ⟨_, _, i, hi, j, hj, _, binder, body, datum, continuation, rfl, firstShape, secondShape, rfl⟩

/-- The concrete captures are accepted by the matcher, at any two occurrences. -/
theorem piSyncExchange_selected_match (listener : String)
    {elements : List Pattern} {tail : Option String}
    (i : Nat) (hi : i < elements.length)
    (j : Nat) (hj : j < (elements.eraseIdx i).length)
    (channel : Pattern) (binder : Option String) (body datum continuation : Pattern)
    (input : elements[i] = .apply listener [channel, .lambda binder body])
    (output : (elements.eraseIdx i)[j] = .apply "PiOutK" [channel, datum, continuation]) :
    piSyncMatchedBindings channel body datum continuation ((elements.eraseIdx i).eraseIdx j) ∈
      matchPattern (.collection .hashBag
        [.apply listener [.fvar "x", .lambda none (.fvar "body")],
          .apply "PiOutK" [.fvar "x", .fvar "z", .fvar "k"]] (some "rest"))
        (.collection .hashBag elements tail) :=
  matchPattern_iff_matchRel.mpr (.collection (by decide) (.cons i hi
    ((binary_fvar_lambda_match_iff listener "x" "body" (by decide) _ _).mpr ⟨channel, binder, body, input, rfl⟩)
    (.cons j hj
      ((ternary_fvar_match_iff "PiOutK" "x" "z" "k" (by decide) (by decide) (by decide) _ _).mpr
        ⟨channel, datum, continuation, output, rfl⟩) .nilRest rfl)
    (by simp [piSyncMatchedBindings, mergeBindings])))

/-- Binding application substitutes the carried name into the listener's body and releases the continuation. -/
theorem piSyncComm_apply_exact (channel body datum continuation : Pattern) (rest : List Pattern) :
    applyBindingsForRule piSyncCalc piSyncCommRewrite (piSyncMatchedBindings channel body datum continuation rest) =
      .collection .hashBag (instantiateBVar datum body :: continuation :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [piSyncCommRewrite, piSyncMatchedBindings, applyBindings]

theorem piSyncParCong_apply_exact (source target : Pattern) (rest : List Pattern) :
    applyBindingsForRule piSyncCalc piParCongRewrite
      [("T", target), ("rest", .collection .hashBag rest none), ("S", source)] =
      .collection .hashBag (target :: rest) none :=
  piParCong_apply_exact source target rest

theorem piSyncResCong_apply_exact (source target : Pattern) :
    applyBindingsForRule piSyncCalc piResCongRewrite [("T", target), ("S", source)] =
      .apply "PiNu" [.lambda none target] :=
  piResCong_apply_exact source target

/-- **The occurrence specification of synchronous π's rules.** Display metadata and open collection tails are
visible only at the raw matcher boundary. -/
inductive PiSyncRawStep : Pattern → Pattern → Prop where
  | comm {elements : List Pattern} {tail : Option String}
      (i : Nat) (hi : i < elements.length)
      (j : Nat) (hj : j < (elements.eraseIdx i).length)
      (channel : Pattern) (binder : Option String) (body datum continuation : Pattern)
      (input : elements[i] = .apply "PiInp" [channel, .lambda binder body])
      (output : (elements.eraseIdx i)[j] = .apply "PiOutK" [channel, datum, continuation]) :
      PiSyncRawStep (.collection .hashBag elements tail)
        (.collection .hashBag
          (instantiateBVar datum body :: continuation :: (elements.eraseIdx i).eraseIdx j) none)
  | par {elements : List Pattern} {tail : Option String}
      (i : Nat) (hi : i < elements.length) {target : Pattern}
      (inner : PiSyncRawStep elements[i] target) :
      PiSyncRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (target :: elements.eraseIdx i) none)
  | res (binder : Option String) {source target : Pattern}
      (inner : PiSyncRawStep source target) :
      PiSyncRawStep (.apply "PiNu" [.lambda binder source])
        (.apply "PiNu" [.lambda none target])

private theorem piSyncRawStep_of_stepAt {fuel : Nat} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) piSyncCalc fuel source target) :
    PiSyncRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [piSyncCalc_rewrites] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, channel, binder, body, datum, cont, rfl, atInput, atOutput, rfl⟩ :=
          exchange_match_inv "PiInp" matchRel
        cases premises; rw [piSyncComm_apply_exact] at result; cases result
        exact .comm i hi j hj channel binder body datum cont atInput atOutput
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ :=
          (hashBag_single_fvar_match_iff "S" "rest" (by decide) _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [piSyncParCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨binder, body, rfl, rfl⟩ := (unary_lambda_match_iff "PiNu" "S" _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [piSyncResCong_apply_exact] at result; cases result
        exact .res binder (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

/-- Every authored firing is a step of the occurrence specification. -/
theorem piSyncRawStep_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) piSyncCalc source target) :
    PiSyncRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact piSyncRawStep_of_stepAt bounded

/-- The occurrence specification is executable by the authored rules. -/
theorem step_of_piSyncRawStep {source target : Pattern} (step : PiSyncRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) piSyncCalc source target := by
  induction step with
  | comm i hi j hj channel binder body datum continuation input output =>
    exact step_zero_premise_rule (rule := piSyncCommRewrite) (by rw [piSyncCalc_rewrites]; simp) rfl
      (matchPattern_iff_matchRel.mp
        (piSyncExchange_selected_match "PiInp" i hi j hj channel binder body datum continuation input output))
      (piSyncComm_apply_exact channel body datum continuation _)
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := piParCongRewrite) (by rw [piSyncCalc_rewrites]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (piSyncParCong_apply_exact _ _ _)
  | @res binder source target _ ih =>
    exact step_single_congruence_rule (rule := piResCongRewrite) (by rw [piSyncCalc_rewrites]; simp) rfl
      (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (by simp [applyBindings]) rfl ih
      (piSyncResCong_apply_exact source target)

/-- **Exact two-sided adequacy** of synchronous π's authored rules. -/
theorem piSync_step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) piSyncCalc source target ↔ PiSyncRawStep source target :=
  ⟨piSyncRawStep_of_step, step_of_piSyncRawStep⟩

end Mettapedia.Languages.ProcessCalculi.PiCalculus.Synchronous
