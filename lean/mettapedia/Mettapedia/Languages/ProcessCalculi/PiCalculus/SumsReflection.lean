module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Sums
public import Mettapedia.OSLF.MeTTaIL.MatchReflection

/-!
# The rule firing of the π-calculus with sums, by occurrence

An independent specification of the rules of the π-calculus with guarded sums
(`PiSumRawStep`, cf. Milner, *Communicating and Mobile Systems: The π-Calculus*,
CUP 1999), by occurrence index:

- a communication selects two sums among the components of a parallel composition, an input among the summands of
  the first and an output on the same channel among the summands of the second; the input's body receives the
  output's datum beside the output's continuation, and the other summands of the two sums are discarded;
- a silent step selects a silent summand of a sum and leaves its continuation, the other summands discarded;
- a step happens inside a parallel composition and under a restriction.

The authored rules fire exactly as the specification says (`step_iff_raw`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.Sums

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Interaction

/-- **The firing of the π-calculus with sums, by occurrence.** -/
inductive PiSumRawStep : Pattern → Pattern → Prop where
  /-- `[x(y).P + M] | [x⟨z⟩.K + N] | R ⟶ P[z/y] | K | R` -/
  | comm {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      {guards guards' : List Pattern} {sumTail sumTail' : Option String}
      (k : ℕ) (hk : k < guards.length) (l : ℕ) (hl : l < guards'.length)
      (channel : Pattern) (binder : Option String) (body datum continuation : Pattern)
      (first : elements[i] = .apply "PiSum" [.collection .hashBag guards sumTail])
      (second : (elements.eraseIdx i)[j] = .apply "PiSum" [.collection .hashBag guards' sumTail'])
      (receiving : guards[k] = .apply "PiRecv" [channel, .lambda binder body])
      (sending : guards'[l] = .apply "PiSend" [channel, datum, continuation]) :
      PiSumRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (instantiateBVar datum body :: continuation :: (elements.eraseIdx i).eraseIdx j) none)
  /-- `τ.K + M ⟶ K` -/
  | tau {guards : List Pattern} {sumTail : Option String} (k : ℕ) (hk : k < guards.length) (continuation : Pattern)
      (silent : guards[k] = .apply "PiTau" [continuation]) :
      PiSumRawStep (.apply "PiSum" [.collection .hashBag guards sumTail]) continuation
  /-- A step inside a parallel composition. -/
  | par {elements : List Pattern} {tail : Option String} (i : ℕ) (hi : i < elements.length) {target : Pattern}
      (inner : PiSumRawStep elements[i] target) :
      PiSumRawStep (.collection .hashBag elements tail) (.collection .hashBag (target :: elements.eraseIdx i) none)
  /-- A step under a restriction. -/
  | res (binder : Option String) {source target : Pattern} (inner : PiSumRawStep source target) :
      PiSumRawStep (.apply "PiNu" [.lambda binder source]) (.apply "PiNu" [.lambda none target])

/-! ## Matching the rules -/

/-- The bindings of a communication. -/
def commBindings (channel body datum continuation : Pattern) (others others' rest : List Pattern) : Bindings :=
  [("k", continuation), ("z", datum), ("n", .collection .hashBag others' none), ("rest", .collection .hashBag rest none),
    ("m", .collection .hashBag others none), ("body", body), ("x", channel)]

/-- The bindings of a silent step. -/
def tauBindings (continuation : Pattern) (others : List Pattern) : Bindings :=
  [("m", .collection .hashBag others none), ("k", continuation)]

private theorem recvSum_match_iff (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply "PiSum" [.collection .hashBag [.apply "PiRecv" [.fvar "x", .lambda none (.fvar "body")]]
        (some "m")]) target bindings ↔
      ∃ (guards : List Pattern) (sumTail : Option String) (k : ℕ) (hk : k < guards.length) (channel : Pattern)
        (binder : Option String) (body : Pattern),
        target = .apply "PiSum" [.collection .hashBag guards sumTail] ∧
          guards[k] = .apply "PiRecv" [channel, .lambda binder body] ∧
          bindings = [("m", .collection .hashBag (guards.eraseIdx k) none), ("body", body), ("x", channel)] := by
  rw [apply_hashBag_single_match_iff]
  constructor
  · rintro ⟨guards, sumTail, k, hk, hb, rfl, hfirst, hmerged⟩
    obtain ⟨channel, binder, body, atGuard, rfl⟩ :=
      (binary_fvar_lambda_match_iff "PiRecv" "x" "body" (by decide) _ _).mp hfirst
    simp [mergeBindings, List.find?] at hmerged
    exact ⟨guards, sumTail, k, hk, channel, binder, body, rfl, atGuard, hmerged.symm⟩
  · rintro ⟨guards, sumTail, k, hk, channel, binder, body, rfl, atGuard, rfl⟩
    exact ⟨guards, sumTail, k, hk, _, rfl,
      (binary_fvar_lambda_match_iff "PiRecv" "x" "body" (by decide) _ _).mpr ⟨channel, binder, body, atGuard, rfl⟩,
      by simp [mergeBindings, List.find?]⟩

private theorem sendSum_match_iff (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply "PiSum" [.collection .hashBag [.apply "PiSend" [.fvar "x", .fvar "z", .fvar "k"]] (some "n")])
        target bindings ↔
      ∃ (guards : List Pattern) (sumTail : Option String) (l : ℕ) (hl : l < guards.length)
        (channel datum continuation : Pattern),
        target = .apply "PiSum" [.collection .hashBag guards sumTail] ∧
          guards[l] = .apply "PiSend" [channel, datum, continuation] ∧
          bindings = [("n", .collection .hashBag (guards.eraseIdx l) none), ("z", datum), ("k", continuation),
            ("x", channel)] := by
  rw [apply_hashBag_single_match_iff]
  constructor
  · rintro ⟨guards, sumTail, l, hl, hb, rfl, hfirst, hmerged⟩
    obtain ⟨channel, datum, continuation, atGuard, rfl⟩ :=
      (ternary_fvar_match_iff "PiSend" "x" "z" "k" (by decide) (by decide) (by decide) _ _).mp hfirst
    simp [mergeBindings, List.find?] at hmerged
    exact ⟨guards, sumTail, l, hl, channel, datum, continuation, rfl, atGuard, hmerged.symm⟩
  · rintro ⟨guards, sumTail, l, hl, channel, datum, continuation, rfl, atGuard, rfl⟩
    exact ⟨guards, sumTail, l, hl, _, rfl,
      (ternary_fvar_match_iff "PiSend" "x" "z" "k" (by decide) (by decide) (by decide) _ _).mpr
        ⟨channel, datum, continuation, atGuard, rfl⟩,
      by simp [mergeBindings, List.find?]⟩

private theorem comm_match_iff (source : Pattern) (bindings : Bindings) :
    MatchRel piSumCommRewrite.left source bindings ↔
      ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
        (hj : j < (elements.eraseIdx i).length) (guards guards' : List Pattern) (sumTail sumTail' : Option String)
        (k : ℕ) (hk : k < guards.length) (l : ℕ) (hl : l < guards'.length) (channel : Pattern)
        (binder : Option String) (body datum continuation : Pattern),
        source = .collection .hashBag elements tail ∧
          elements[i] = .apply "PiSum" [.collection .hashBag guards sumTail] ∧
          (elements.eraseIdx i)[j] = .apply "PiSum" [.collection .hashBag guards' sumTail'] ∧
          guards[k] = .apply "PiRecv" [channel, .lambda binder body] ∧
          guards'[l] = .apply "PiSend" [channel, datum, continuation] ∧
          bindings = commBindings channel body datum continuation (guards.eraseIdx k) (guards'.eraseIdx l)
            ((elements.eraseIdx i).eraseIdx j) := by
  constructor
  · intro matched
    simp only [piSumCommRewrite] at matched
    cases matched with
    | collection _ bag =>
      cases bag with
      | cons i hi first remaining mergedFirst =>
        obtain ⟨guards, sumTail, k, hk, channel, binder, body, atFirst, atInput, rfl⟩ :=
          (recvSum_match_iff _ _).mp first
        cases remaining with
        | cons j hj second last mergedSecond =>
          obtain ⟨guards', sumTail', l, hl, channel', datum, continuation, atSecond, atOutput, rfl⟩ :=
            (sendSum_match_iff _ _).mp second
          cases last
          simp [mergeBindings, List.find?] at mergedSecond; subst mergedSecond
          simp [mergeBindings, List.find?] at mergedFirst; obtain ⟨rfl, rfl⟩ := mergedFirst
          exact ⟨_, _, i, hi, j, hj, guards, guards', sumTail, sumTail', k, hk, l, hl, channel, binder, body, datum,
            continuation, rfl, atFirst, atSecond, atInput, atOutput, rfl⟩
  · rintro ⟨elements, tail, i, hi, j, hj, guards, guards', sumTail, sumTail', k, hk, l, hl, channel, binder, body,
      datum, continuation, rfl, atFirst, atSecond, atInput, atOutput, rfl⟩
    exact .collection (by decide) (.cons i hi
      ((recvSum_match_iff _ _).mpr ⟨guards, sumTail, k, hk, channel, binder, body, atFirst, atInput, rfl⟩)
      (MatchBagRel.cons (bs := [("rest", .collection .hashBag ((elements.eraseIdx i).eraseIdx j) none),
          ("n", .collection .hashBag (guards'.eraseIdx l) none), ("z", datum), ("k", continuation),
          ("x", channel)]) j hj
        ((sendSum_match_iff _ _).mpr ⟨guards', sumTail', l, hl, channel, datum, continuation, atSecond, atOutput, rfl⟩)
        .nilRest (by simp [mergeBindings, List.find?]))
      (by simp [mergeBindings, List.find?, commBindings]))

private theorem tau_match_iff (source : Pattern) (bindings : Bindings) :
    MatchRel piSumTauRewrite.left source bindings ↔
      ∃ (guards : List Pattern) (sumTail : Option String) (k : ℕ) (hk : k < guards.length) (continuation : Pattern),
        source = .apply "PiSum" [.collection .hashBag guards sumTail] ∧ guards[k] = .apply "PiTau" [continuation] ∧
          bindings = tauBindings continuation (guards.eraseIdx k) := by
  simp only [piSumTauRewrite]
  rw [apply_hashBag_single_match_iff]
  constructor
  · rintro ⟨guards, sumTail, k, hk, hb, rfl, hfirst, hmerged⟩
    obtain ⟨continuation, atSilent, rfl⟩ := (unary_fvar_match_iff "PiTau" "k" _ _).mp hfirst
    simp [mergeBindings, List.find?] at hmerged
    exact ⟨guards, sumTail, k, hk, continuation, rfl, atSilent, hmerged.symm⟩
  · rintro ⟨guards, sumTail, k, hk, continuation, rfl, atSilent, rfl⟩
    exact ⟨guards, sumTail, k, hk, _, rfl,
      (unary_fvar_match_iff "PiTau" "k" _ _).mpr ⟨continuation, atSilent, rfl⟩,
      by simp [mergeBindings, List.find?, tauBindings]⟩

/-! ## What the rules leave -/

theorem comm_apply_exact (channel body datum continuation : Pattern) (others others' rest : List Pattern) :
    applyBindingsForRule piSumCalc piSumCommRewrite
        (commBindings channel body datum continuation others others' rest) =
      .collection .hashBag (instantiateBVar datum body :: continuation :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [piSumCommRewrite, commBindings, applyBindings]

theorem tau_apply_exact (continuation : Pattern) (others : List Pattern) :
    applyBindingsForRule piSumCalc piSumTauRewrite (tauBindings continuation others) = continuation := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [piSumTauRewrite, tauBindings, applyBindings]

theorem parCong_apply_exact (source target : Pattern) (rest : List Pattern) :
    applyBindingsForRule piSumCalc piParCongRewrite
      [("T", target), ("rest", .collection .hashBag rest none), ("S", source)] =
      .collection .hashBag (target :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [piParCongRewrite, piCalc, applyBindings]

theorem resCong_apply_exact (source target : Pattern) :
    applyBindingsForRule piSumCalc piResCongRewrite [("T", target), ("S", source)] =
      .apply "PiNu" [.lambda none target] := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [piResCongRewrite, piCalc, applyBindings]

/-! ## Adequacy -/

private theorem raw_of_stepAt {fuel : ℕ} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) piSumCalc fuel source target) :
    PiSumRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [piSumCalc_rewrites] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, _, _, _, _, k, hk, l, hl, ch, bnd, body, datum, cont, rfl, at1, at2, atIn, atOut, rfl⟩ :=
          (comm_match_iff _ _).mp matchRel
        cases premises; rw [comm_apply_exact] at result; cases result
        exact .comm i hi j hj k hk l hl ch bnd body datum cont at1 at2 atIn atOut
      · obtain ⟨_, _, k, hk, cont, rfl, atSilent, rfl⟩ := (tau_match_iff _ _).mp matchRel
        cases premises; rw [tau_apply_exact] at result; subst result
        exact .tau k hk _ atSilent
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ :=
          (hashBag_single_fvar_match_iff "S" "rest" (by decide) _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [parCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨binder, body, rfl, rfl⟩ := (unary_lambda_match_iff "PiNu" "S" _ _).mp matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [resCong_apply_exact] at result; cases result
        exact .res binder (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

/-- **Every firing of the authored rules is a firing of the specification.** -/
theorem raw_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) piSumCalc source target) : PiSumRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact raw_of_stepAt bounded

/-- **Every firing of the specification is a firing of the authored rules.** -/
theorem step_of_raw {source target : Pattern} (step : PiSumRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) piSumCalc source target := by
  induction step with
  | @comm elements tail i hi j hj guards guards' sumTail sumTail' k hk l hl ch bnd body datum cont first second rec snd =>
    exact step_zero_premise_rule (rule := piSumCommRewrite) (by rw [piSumCalc_rewrites]; simp) rfl
      ((comm_match_iff _ _).mpr ⟨_, _, i, hi, j, hj, _, _, _, _, k, hk, l, hl, ch, bnd, body, datum, cont, rfl,
        first, second, rec, snd, rfl⟩)
      (comm_apply_exact ch body datum cont (guards.eraseIdx k) (guards'.eraseIdx l) ((elements.eraseIdx i).eraseIdx j))
  | @tau guards sumTail k hk cont silent =>
    exact step_zero_premise_rule (rule := piSumTauRewrite) (by rw [piSumCalc_rewrites]; simp) rfl
      ((tau_match_iff _ _).mpr ⟨_, _, k, hk, cont, rfl, silent, rfl⟩)
      (tau_apply_exact cont (guards.eraseIdx k))
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := piParCongRewrite) (by rw [piSumCalc_rewrites]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (parCong_apply_exact _ _ _)
  | @res binder source target _ ih =>
    exact step_single_congruence_rule (rule := piResCongRewrite) (by rw [piSumCalc_rewrites]; simp) rfl
      (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (by simp [applyBindings]) rfl ih
      (resCong_apply_exact source target)

/-- **The authored rules fire exactly as the specification says.** -/
theorem step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) piSumCalc source target ↔ PiSumRawStep source target :=
  ⟨raw_of_step, step_of_raw⟩

end Mettapedia.Languages.ProcessCalculi.PiCalculus.Sums
