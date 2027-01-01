module

public import Mettapedia.Languages.ProcessCalculi.CCS.LanguageDef
public import Mettapedia.Languages.ProcessCalculi.Ambient.MobileAmbientsReflection

/-!
# The rule firing of CCS, by occurrence

An independent specification of Milner's CCS reaction rules (`CCSRawStep`,
cf. Milner, *Communication and Concurrency*, Prentice Hall 1989), by occurrence
index:

- a reaction selects two sums among the components of a parallel composition, an action among the summands of the
  first and the co-action on the same name among the summands of the second, and releases both continuations into
  the composition, the other summands of the two sums discarded;
- a silent step selects a silent summand of a sum and leaves its continuation, the other summands discarded;
- a step happens inside a parallel composition and under a restriction.

The authored rules fire exactly as the specification says (`step_iff_raw`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.CCS

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.Languages.ProcessCalculi.Ambient.Mobile (binary_match_iff)

/-- **The firing of CCS, by occurrence.** -/
inductive CCSRawStep : Pattern → Pattern → Prop where
  /-- `(a.P + M) | (~a.Q + N) | R ⟶ P | Q | R` -/
  | react {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      {guards guards' : List Pattern} {sumTail sumTail' : Option String}
      (k : ℕ) (hk : k < guards.length) (l : ℕ) (hl : l < guards'.length)
      (name continuation continuation' : Pattern)
      (first : elements[i] = .apply "CSum" [.collection .hashBag guards sumTail])
      (second : (elements.eraseIdx i)[j] = .apply "CSum" [.collection .hashBag guards' sumTail'])
      (acting : guards[k] = .apply "CAct" [name, continuation])
      (coacting : guards'[l] = .apply "CCoAct" [name, continuation']) :
      CCSRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (continuation :: continuation' :: (elements.eraseIdx i).eraseIdx j) none)
  /-- `τ.P + M ⟶ P` -/
  | tau {guards : List Pattern} {sumTail : Option String} (k : ℕ) (hk : k < guards.length) (continuation : Pattern)
      (silent : guards[k] = .apply "CTau" [continuation]) :
      CCSRawStep (.apply "CSum" [.collection .hashBag guards sumTail]) continuation
  /-- A step inside a parallel composition. -/
  | par {elements : List Pattern} {tail : Option String} (i : ℕ) (hi : i < elements.length) {target : Pattern}
      (inner : CCSRawStep elements[i] target) :
      CCSRawStep (.collection .hashBag elements tail) (.collection .hashBag (target :: elements.eraseIdx i) none)
  /-- A step under a restriction. -/
  | res (binder : Option String) {source target : Pattern} (inner : CCSRawStep source target) :
      CCSRawStep (.apply "CNu" [.lambda binder source]) (.apply "CNu" [.lambda none target])

/-! ## Matching the rules -/

/-- The bindings of a reaction. -/
def reactBindings (name continuation continuation' : Pattern) (others others' rest : List Pattern) : Bindings :=
  [("q", continuation'), ("n", .collection .hashBag others' none), ("rest", .collection .hashBag rest none),
    ("m", .collection .hashBag others none), ("p", continuation), ("a", name)]

/-- The bindings of a silent step. -/
def tauBindings (continuation : Pattern) (others : List Pattern) : Bindings :=
  [("m", .collection .hashBag others none), ("p", continuation)]

theorem sum_match_iff (guard nameVar continuationVar othersVar : String)
    (distinct : nameVar ≠ continuationVar) (fresh : othersVar ≠ continuationVar ∧ othersVar ≠ nameVar)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply "CSum" [.collection .hashBag [.apply guard [.fvar nameVar, .fvar continuationVar]]
        (some othersVar)]) target bindings ↔
      ∃ (guards : List Pattern) (sumTail : Option String) (k : ℕ) (hk : k < guards.length) (name continuation : Pattern),
        target = .apply "CSum" [.collection .hashBag guards sumTail] ∧ guards[k] = .apply guard [name, continuation] ∧
          bindings = [(othersVar, .collection .hashBag (guards.eraseIdx k) none), (continuationVar, continuation),
            (nameVar, name)] := by
  have continuationFresh : (continuationVar == othersVar) = false := beq_eq_false_iff_ne.mpr fresh.1.symm
  have nameFresh : (nameVar == othersVar) = false := beq_eq_false_iff_ne.mpr fresh.2.symm
  rw [apply_hashBag_single_match_iff]
  constructor
  · rintro ⟨guards, sumTail, k, hk, hb, rfl, hfirst, hmerged⟩
    obtain ⟨name, continuation, atGuard, rfl⟩ :=
      (binary_match_iff guard nameVar continuationVar distinct _ _).mp hfirst
    simp [mergeBindings, List.find?, continuationFresh, nameFresh] at hmerged
    exact ⟨guards, sumTail, k, hk, name, continuation, rfl, atGuard, hmerged.symm⟩
  · rintro ⟨guards, sumTail, k, hk, name, continuation, rfl, atGuard, rfl⟩
    exact ⟨guards, sumTail, k, hk, _, rfl,
      (binary_match_iff guard nameVar continuationVar distinct _ _).mpr ⟨name, continuation, atGuard, rfl⟩,
      by simp [mergeBindings, List.find?, continuationFresh, nameFresh]⟩

theorem react_match_iff (source : Pattern) (bindings : Bindings) :
    MatchRel ccsReactRewrite.left source bindings ↔
      ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
        (hj : j < (elements.eraseIdx i).length) (guards guards' : List Pattern) (sumTail sumTail' : Option String)
        (k : ℕ) (hk : k < guards.length) (l : ℕ) (hl : l < guards'.length) (name continuation continuation' : Pattern),
        source = .collection .hashBag elements tail ∧
          elements[i] = .apply "CSum" [.collection .hashBag guards sumTail] ∧
          (elements.eraseIdx i)[j] = .apply "CSum" [.collection .hashBag guards' sumTail'] ∧
          guards[k] = .apply "CAct" [name, continuation] ∧ guards'[l] = .apply "CCoAct" [name, continuation'] ∧
          bindings = reactBindings name continuation continuation' (guards.eraseIdx k) (guards'.eraseIdx l)
            ((elements.eraseIdx i).eraseIdx j) := by
  constructor
  · intro matched
    simp only [ccsReactRewrite] at matched
    cases matched with
    | collection _ bag =>
      cases bag with
      | cons i hi first remaining mergedFirst =>
        obtain ⟨guards, sumTail, k, hk, name, continuation, atFirst, atAction, rfl⟩ :=
          (sum_match_iff "CAct" "a" "p" "m" (by decide) (by decide) _ _).mp first
        cases remaining with
        | cons j hj second last mergedSecond =>
          obtain ⟨guards', sumTail', l, hl, name', continuation', atSecond, atCoaction, rfl⟩ :=
            (sum_match_iff "CCoAct" "a" "q" "n" (by decide) (by decide) _ _).mp second
          cases last
          simp [mergeBindings, List.find?] at mergedSecond; subst mergedSecond
          simp [mergeBindings, List.find?] at mergedFirst; obtain ⟨rfl, rfl⟩ := mergedFirst
          exact ⟨_, _, i, hi, j, hj, guards, guards', sumTail, sumTail', k, hk, l, hl, name, continuation,
            continuation', rfl, atFirst, atSecond, atAction, atCoaction, rfl⟩
  · rintro ⟨elements, tail, i, hi, j, hj, guards, guards', sumTail, sumTail', k, hk, l, hl, name, continuation,
      continuation', rfl, atFirst, atSecond, atAction, atCoaction, rfl⟩
    exact .collection (by decide) (.cons i hi
      ((sum_match_iff "CAct" "a" "p" "m" (by decide) (by decide) _ _).mpr
        ⟨guards, sumTail, k, hk, name, continuation, atFirst, atAction, rfl⟩)
      (MatchBagRel.cons (bs := [("rest", .collection .hashBag ((elements.eraseIdx i).eraseIdx j) none),
          ("n", .collection .hashBag (guards'.eraseIdx l) none), ("q", continuation'), ("a", name)]) j hj
        ((sum_match_iff "CCoAct" "a" "q" "n" (by decide) (by decide) _ _).mpr
          ⟨guards', sumTail', l, hl, name, continuation', atSecond, atCoaction, rfl⟩)
        .nilRest (by simp [mergeBindings, List.find?])) (by simp [mergeBindings, List.find?, reactBindings]))

theorem unary_match_iff (label var : String) (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.fvar var]) target bindings ↔
      ∃ argument, target = .apply label [argument] ∧ bindings = [(var, argument)] :=
  unary_fvar_match_iff label var target bindings

theorem tau_match_iff (source : Pattern) (bindings : Bindings) :
    MatchRel ccsTauRewrite.left source bindings ↔
      ∃ (guards : List Pattern) (sumTail : Option String) (k : ℕ) (hk : k < guards.length) (continuation : Pattern),
        source = .apply "CSum" [.collection .hashBag guards sumTail] ∧ guards[k] = .apply "CTau" [continuation] ∧
          bindings = tauBindings continuation (guards.eraseIdx k) := by
  simp only [ccsTauRewrite]
  rw [apply_hashBag_single_match_iff]
  constructor
  · rintro ⟨guards, sumTail, k, hk, hb, rfl, hfirst, hmerged⟩
    obtain ⟨continuation, atSilent, rfl⟩ := (unary_match_iff "CTau" "p" _ _).mp hfirst
    simp [mergeBindings, List.find?] at hmerged
    exact ⟨guards, sumTail, k, hk, continuation, rfl, atSilent, hmerged.symm⟩
  · rintro ⟨guards, sumTail, k, hk, continuation, rfl, atSilent, rfl⟩
    exact ⟨guards, sumTail, k, hk, _, rfl,
      (unary_match_iff "CTau" "p" _ _).mpr ⟨continuation, atSilent, rfl⟩,
      by simp [mergeBindings, List.find?, tauBindings]⟩

theorem par_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel (.collection .hashBag [.fvar "S"] (some "rest")) source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length),
      source = .collection .hashBag elements tail ∧
      bindings = [("rest", .collection .hashBag (elements.eraseIdx i) none), ("S", elements[i])] :=
  (hashBag_single_fvar_match_iff "S" "rest" (by decide) source bindings).mp matched

theorem restriction_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel (.apply "CNu" [.lambda none (.fvar "S")]) source bindings) :
    ∃ binder body, source = .apply "CNu" [.lambda binder body] ∧ bindings = [("S", body)] :=
  (unary_lambda_match_iff "CNu" "S" source bindings).mp matched

/-! ## What the rules leave -/

theorem react_apply_exact {language : LanguageDef.Source} (name continuation continuation' : Pattern) (others others' rest : List Pattern) :
    applyBindingsForRule language ccsReactRewrite
        (reactBindings name continuation continuation' others others' rest) =
      .collection .hashBag (continuation :: continuation' :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [ccsReactRewrite, reactBindings, applyBindings]

theorem tau_apply_exact {language : LanguageDef.Source} (continuation : Pattern) (others : List Pattern) :
    applyBindingsForRule language ccsTauRewrite (tauBindings continuation others) = continuation := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [ccsTauRewrite, tauBindings, applyBindings]

theorem parCong_apply_exact {language : LanguageDef.Source} (source target : Pattern) (rest : List Pattern) :
    applyBindingsForRule language ccsParCongRewrite
      [("T", target), ("rest", .collection .hashBag rest none), ("S", source)] =
      .collection .hashBag (target :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [ccsParCongRewrite, applyBindings]

theorem resCong_apply_exact {language : LanguageDef.Source} (source target : Pattern) :
    applyBindingsForRule language ccsResCongRewrite [("T", target), ("S", source)] =
      .apply "CNu" [.lambda none target] := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [ccsResCongRewrite, applyBindings]

/-! ## Adequacy -/

section Adequacy

variable {language : LanguageDef.Source}
  (rewritesIs : language.rewrites = [ccsReactRewrite, ccsTauRewrite, ccsParCongRewrite, ccsResCongRewrite])

include rewritesIs in
private theorem raw_of_stepAt_of {fuel : ℕ} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) language fuel source target) :
    CCSRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [rewritesIs] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, _, _, _, _, k, hk, l, hl, name, cont, cont', rfl, at1, at2, atAct, atCo, rfl⟩ :=
          (react_match_iff _ _).mp matchRel
        cases premises; rw [react_apply_exact] at result; cases result
        exact .react i hi j hj k hk l hl name cont cont' at1 at2 atAct atCo
      · obtain ⟨_, _, k, hk, cont, rfl, atSilent, rfl⟩ := (tau_match_iff _ _).mp matchRel
        cases premises; rw [tau_apply_exact] at result; subst result
        exact .tau k hk _ atSilent
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ := par_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [parCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨binder, body, rfl, rfl⟩ := restriction_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [resCong_apply_exact] at result; cases result
        exact .res binder (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

include rewritesIs in
/-- **Every firing of the authored rules is a firing of the specification.** -/
theorem raw_of_step_of {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) language source target) : CCSRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact raw_of_stepAt_of rewritesIs bounded

include rewritesIs in
/-- **Every firing of the specification is a firing of the authored rules.** -/
theorem step_of_raw_of {source target : Pattern} (step : CCSRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) language source target := by
  induction step with
  | @react elements tail i hi j hj guards guards' sumTail sumTail' k hk l hl name cont cont' first second act coact =>
    exact step_zero_premise_rule (rule := ccsReactRewrite) (by rw [rewritesIs]; simp) rfl
      ((react_match_iff _ _).mpr ⟨_, _, i, hi, j, hj, _, _, _, _, k, hk, l, hl, name, cont, cont', rfl,
        first, second, act, coact, rfl⟩)
      (react_apply_exact name cont cont' (guards.eraseIdx k) (guards'.eraseIdx l) ((elements.eraseIdx i).eraseIdx j))
  | @tau guards sumTail k hk cont silent =>
    exact step_zero_premise_rule (rule := ccsTauRewrite) (by rw [rewritesIs]; simp) rfl
      ((tau_match_iff _ _).mpr ⟨_, _, k, hk, cont, rfl, silent, rfl⟩)
      (tau_apply_exact cont (guards.eraseIdx k))
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := ccsParCongRewrite) (by rw [rewritesIs]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (parCong_apply_exact _ _ _)
  | @res binder source target _ ih =>
    exact step_single_congruence_rule (rule := ccsResCongRewrite) (by rw [rewritesIs]; simp) rfl
      (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (by simp [applyBindings]) rfl ih
      (resCong_apply_exact source target)

include rewritesIs in
/-- **The authored rules fire exactly as the specification says**, in any language with CCS's rules. -/
theorem step_iff_raw_of (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) language source target ↔ CCSRawStep source target :=
  ⟨raw_of_step_of rewritesIs, step_of_raw_of rewritesIs⟩

end Adequacy

/-- **The authored rules of CCS fire exactly as the specification says.** -/
theorem step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) ccsCalc source target ↔ CCSRawStep source target :=
  step_iff_raw_of ccsCalc_rewrites source target

theorem raw_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) ccsCalc source target) : CCSRawStep source target :=
  raw_of_step_of ccsCalc_rewrites step

theorem step_of_raw {source target : Pattern} (step : CCSRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) ccsCalc source target :=
  step_of_raw_of ccsCalc_rewrites step

end Mettapedia.Languages.ProcessCalculi.CCS
