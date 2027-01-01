module

public import Mettapedia.Languages.ProcessCalculi.Ambient.Full
public import Mettapedia.Languages.ProcessCalculi.Ambient.MobileAmbientsReflection

/-!
# The rule firings of mobile ambients with restriction, by occurrence

An independent specification of the six rules of `ambientNuCalc` (`AmbNuRawStep`),
extending the mobile ambients reflection (`MobileAmbientsReflection`) with
restriction congruence (Cardelli & Gordon, *Mobile Ambients*, TCS 240(1), 2000).
Occurrence indices tell equal components apart. The authored rules fire exactly
as the specification says (`step_iff_raw`), so the specification can stand in
for the matcher in proofs about the calculus.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Full

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.Languages.ProcessCalculi.Ambient.Mobile (amb par)

/-- **The firings of mobile ambients, by occurrence.** -/
inductive AmbNuRawStep : Pattern → Pattern → Prop where
  /-- `open n.P | n[Q] | R ⟶ P | Q | R`. -/
  | «open» {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      (name process content : Pattern)
      (capability : elements[i] = .apply "AOpen" [name, process])
      (boundary : (elements.eraseIdx i)[j] = amb name content) :
      AmbNuRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (process :: content :: (elements.eraseIdx i).eraseIdx j) none)
  /-- `n[in m.P | R] | m[S] | T ⟶ m[n[P | R] | S] | T`. -/
  | enter {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      (name target process host : Pattern) {inner : List Pattern} {innerTail : Option String}
      (k : ℕ) (hk : k < inner.length)
      (mover : elements[i] = amb name (.collection .hashBag inner innerTail))
      (capability : inner[k] = .apply "AIn" [target, process])
      (destination : (elements.eraseIdx i)[j] = amb target host) :
      AmbNuRawStep (.collection .hashBag elements tail)
        (.collection .hashBag
          (amb target (.collection .hashBag
            [amb name (.collection .hashBag (process :: inner.eraseIdx k) none), host] none) ::
            (elements.eraseIdx i).eraseIdx j) none)
  /-- `m[n[out m.P | R] | S] ⟶ n[P | R] | m[S]`. -/
  | exit {contents : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < contents.length) (name parent process : Pattern)
      {inner : List Pattern} {innerTail : Option String} (k : ℕ) (hk : k < inner.length)
      (mover : contents[i] = amb name (.collection .hashBag inner innerTail))
      (capability : inner[k] = .apply "AOut" [parent, process]) :
      AmbNuRawStep (amb parent (.collection .hashBag contents tail))
        (.collection .hashBag
          [amb name (.collection .hashBag (process :: inner.eraseIdx k) none),
            amb parent (.collection .hashBag (contents.eraseIdx i) none)] none)
  /-- A component of a parallel composition reduces. -/
  | par {elements : List Pattern} {tail : Option String} (i : ℕ) (hi : i < elements.length) {target : Pattern}
      (inner : AmbNuRawStep elements[i] target) :
      AmbNuRawStep (.collection .hashBag elements tail) (.collection .hashBag (target :: elements.eraseIdx i) none)
  /-- A process reduces under a restriction. -/
  | res (binder : Option String) {source target : Pattern} (inner : AmbNuRawStep source target) :
      AmbNuRawStep (.apply "ANu" [.lambda binder source]) (.apply "ANu" [.lambda none target])
  /-- The content of an ambient reduces. -/
  | ambient (name : Pattern) {content target : Pattern} (inner : AmbNuRawStep content target) :
      AmbNuRawStep (amb name content) (amb name target)

/-! ## Shared rule bindings, exact application, and matcher lemmas -/

/-- The bindings of an opening. -/
def openBindings := Mobile.openBindings

/-- The bindings of an entry. -/
def inBindings := Mobile.inBindings

/-- The bindings of an exit. -/
def outBindings := Mobile.outBindings

theorem open_apply_exact {language : LanguageDef.Source} (name process content : Pattern) (rest : List Pattern) :
    applyBindingsForRule language openRule (openBindings name process content rest) =
      .collection .hashBag (process :: content :: rest) none :=
  Mobile.open_apply_exact name process content rest

theorem in_apply_exact {language : LanguageDef.Source} (name target process host : Pattern) (inner rest : List Pattern) :
    applyBindingsForRule language inRule (inBindings name target process host inner rest) =
      .collection .hashBag
        (amb target (.collection .hashBag [amb name (.collection .hashBag (process :: inner) none), host] none) ::
          rest) none :=
  Mobile.in_apply_exact name target process host inner rest

theorem out_apply_exact {language : LanguageDef.Source} (name parent process : Pattern) (inner rest : List Pattern) :
    applyBindingsForRule language outRule (outBindings name parent process inner rest) =
      .collection .hashBag
        [amb name (.collection .hashBag (process :: inner) none), amb parent (.collection .hashBag rest none)] none :=
  Mobile.out_apply_exact name parent process inner rest

theorem parCong_apply_exact {language : LanguageDef.Source} (source target : Pattern) (rest : List Pattern) :
    applyBindingsForRule language parCongRule
      [("T", target), ("rest", .collection .hashBag rest none), ("S", source)] =
      .collection .hashBag (target :: rest) none :=
  Mobile.parCong_apply_exact source target rest

theorem resCong_apply_exact {language : LanguageDef.Source} (source target : Pattern) :
    applyBindingsForRule language resCongRule [("T", target), ("S", source)] =
      .apply "ANu" [.lambda none target] := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [resCongRule, applyBindings]

theorem ambCong_apply_exact {language : LanguageDef.Source} (name source target : Pattern) :
    applyBindingsForRule language ambCongRule [("T", target), ("S", source), ("n", name)] = amb name target :=
  Mobile.ambCong_apply_exact name source target

theorem open_matchRel {elements : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
    (name process content : Pattern)
    (capability : elements[i] = .apply "AOpen" [name, process])
    (boundary : (elements.eraseIdx i)[j] = amb name content) :
    MatchRel openRule.left (.collection .hashBag elements tail)
      (openBindings name process content ((elements.eraseIdx i).eraseIdx j)) :=
  Mobile.open_matchRel i hi j hj name process content capability boundary

theorem in_matchRel {elements : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
    (name target process host : Pattern) {inner : List Pattern} {innerTail : Option String}
    (k : ℕ) (hk : k < inner.length)
    (mover : elements[i] = amb name (.collection .hashBag inner innerTail))
    (capability : inner[k] = .apply "AIn" [target, process])
    (destination : (elements.eraseIdx i)[j] = amb target host) :
    MatchRel inRule.left (.collection .hashBag elements tail)
      (inBindings name target process host (inner.eraseIdx k) ((elements.eraseIdx i).eraseIdx j)) :=
  Mobile.in_matchRel i hi j hj name target process host k hk mover capability destination

theorem out_matchRel {contents : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < contents.length) (name parent process : Pattern)
    {inner : List Pattern} {innerTail : Option String} (k : ℕ) (hk : k < inner.length)
    (mover : contents[i] = amb name (.collection .hashBag inner innerTail))
    (capability : inner[k] = .apply "AOut" [parent, process]) :
    MatchRel outRule.left (amb parent (.collection .hashBag contents tail))
      (outBindings name parent process (inner.eraseIdx k) (contents.eraseIdx i)) :=
  Mobile.out_matchRel i hi name parent process k hk mover capability

/-- A binary constructor over two metavariables matches its own terms. -/
theorem binary_match_iff (label first second : String) (distinct : first ≠ second) (target : Pattern)
    (bindings : Bindings) :
    MatchRel (.apply label [.fvar first, .fvar second]) target bindings ↔
      ∃ x y, target = .apply label [x, y] ∧ bindings = [(second, y), (first, x)] :=
  Mobile.binary_match_iff label first second distinct target bindings

/-- An ambient whose content is a bag holding a capability matches its own terms. -/
theorem ambientCapability_match_iff (capability : String) (target : Pattern) (bindings : Bindings) :
    MatchRel (amb (.fvar "n") (par [.apply capability [.fvar "m", .fvar "p"]] (some "inner"))) target bindings ↔
      ∃ (name parent process : Pattern) (inner : List Pattern) (innerTail : Option String) (k : ℕ)
        (hk : k < inner.length),
        target = amb name (.collection .hashBag inner innerTail) ∧ inner[k] = .apply capability [parent, process] ∧
          bindings = [("m", parent), ("p", process), ("inner", .collection .hashBag (inner.eraseIdx k) none),
            ("n", name)] :=
  Mobile.ambientCapability_match_iff capability target bindings

theorem open_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel openRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
      (hj : j < (elements.eraseIdx i).length) (name process content : Pattern),
      source = .collection .hashBag elements tail ∧ elements[i] = .apply "AOpen" [name, process] ∧
        (elements.eraseIdx i)[j] = amb name content ∧
        bindings = openBindings name process content ((elements.eraseIdx i).eraseIdx j) :=
  Mobile.open_match_inv matched

theorem in_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel inRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
      (hj : j < (elements.eraseIdx i).length) (name target process host : Pattern) (inner : List Pattern)
      (innerTail : Option String) (k : ℕ) (hk : k < inner.length),
      source = .collection .hashBag elements tail ∧ elements[i] = amb name (.collection .hashBag inner innerTail) ∧
        inner[k] = .apply "AIn" [target, process] ∧ (elements.eraseIdx i)[j] = amb target host ∧
        bindings = inBindings name target process host (inner.eraseIdx k) ((elements.eraseIdx i).eraseIdx j) :=
  Mobile.in_match_inv matched

theorem out_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel outRule.left source bindings) :
    ∃ (contents : List Pattern) (tail : Option String) (i : ℕ) (hi : i < contents.length)
      (name parent process : Pattern) (inner : List Pattern) (innerTail : Option String) (k : ℕ)
      (hk : k < inner.length),
      source = amb parent (.collection .hashBag contents tail) ∧
        contents[i] = amb name (.collection .hashBag inner innerTail) ∧ inner[k] = .apply "AOut" [parent, process] ∧
        bindings = outBindings name parent process (inner.eraseIdx k) (contents.eraseIdx i) :=
  Mobile.out_match_inv matched

theorem parCong_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel parCongRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length),
      source = .collection .hashBag elements tail ∧
        bindings = [("rest", .collection .hashBag (elements.eraseIdx i) none), ("S", elements[i])] :=
  Mobile.parCong_match_inv matched

theorem ambCong_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel ambCongRule.left source bindings) :
    ∃ name content, source = amb name content ∧ bindings = [("S", content), ("n", name)] :=
  Mobile.ambCong_match_inv matched

theorem resCong_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel resCongRule.left source bindings) :
    ∃ binder body, source = .apply "ANu" [.lambda binder body] ∧ bindings = [("S", body)] :=
  (unary_lambda_match_iff "ANu" "S" source bindings).mp matched

/-! ## The rules fire as specified -/

private theorem raw_of_stepAt {fuel : ℕ} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) ambientNuCalc fuel source target) :
    AmbNuRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [ambientNuCalc_rewrites] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, name, target, process, host, _, _, k, hk, rfl, atMover, atCap, atDest, rfl⟩ :=
          in_match_inv matchRel
        cases premises; rw [in_apply_exact] at result; cases result
        exact .enter i hi j hj name target process host k hk atMover atCap atDest
      · obtain ⟨_, _, i, hi, name, parent, process, _, _, k, hk, rfl, atMover, atCap, rfl⟩ := out_match_inv matchRel
        cases premises; rw [out_apply_exact] at result; cases result
        exact .exit i hi name parent process k hk atMover atCap
      · obtain ⟨_, _, i, hi, j, hj, name, process, content, rfl, atCap, atBnd, rfl⟩ := open_match_inv matchRel
        cases premises; rw [open_apply_exact] at result; cases result
        exact .open i hi j hj name process content atCap atBnd
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ := parCong_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [parCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨binder, body, rfl, rfl⟩ := resCong_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [resCong_apply_exact] at result; cases result
        exact .res binder (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨name, content, rfl, rfl⟩ := ambCong_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [ambCong_apply_exact] at result; cases result
        exact .ambient name (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

/-- **Every firing of the authored rules is a firing of the specification.** -/
theorem raw_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) ambientNuCalc source target) : AmbNuRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact raw_of_stepAt bounded

/-- **Every firing of the specification is a firing of the authored rules.** -/
theorem step_of_raw {source target : Pattern} (step : AmbNuRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) ambientNuCalc source target := by
  induction step with
  | «open» i hi j hj name process content capability boundary =>
    exact step_zero_premise_rule (rule := openRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      (open_matchRel i hi j hj name process content capability boundary) (open_apply_exact name process content _)
  | enter i hi j hj name target process host k hk mover capability destination =>
    exact step_zero_premise_rule (rule := inRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      (in_matchRel i hi j hj name target process host k hk mover capability destination)
      (in_apply_exact name target process host _ _)
  | exit i hi name parent process k hk mover capability =>
    exact step_zero_premise_rule (rule := outRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      (out_matchRel i hi name parent process k hk mover capability) (out_apply_exact name parent process _ _)
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := parCongRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (parCong_apply_exact _ _ _)
  | @res binder source target _ ih =>
    exact step_single_congruence_rule (rule := resCongRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (by simp [applyBindings]) rfl ih
      (resCong_apply_exact source target)
  | @ambient name content target _ ih =>
    exact step_single_congruence_rule (rule := ambCongRule) (by rw [ambientNuCalc_rewrites]; simp) rfl
      ((binary_match_iff "AAmb" "n" "S" (by decide) _ _).mpr ⟨name, content, rfl, rfl⟩)
      (by simp [applyBindings]) rfl ih (ambCong_apply_exact name content target)

/-- **The authored rules fire exactly as the specification says.** -/
theorem step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) ambientNuCalc source target ↔ AmbNuRawStep source target :=
  ⟨raw_of_step, step_of_raw⟩

end Mettapedia.Languages.ProcessCalculi.Ambient.Full
