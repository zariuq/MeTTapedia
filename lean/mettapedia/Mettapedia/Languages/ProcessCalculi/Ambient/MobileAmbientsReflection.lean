module

public import Mettapedia.Languages.ProcessCalculi.Ambient.MobileAmbients
public import Mettapedia.OSLF.MeTTaIL.MatchReflection

/-!
# The rule firings of mobile ambients, by occurrence

An independent specification of the five rules (`AmbientRawStep`) of Cardelli
and Gordon's mobile ambients (*Mobile Ambients*, Theoretical Computer Science
240(1), 2000): a step selects occurrences in parallel bags and rebuilds the
bags around them, and descends into a component of a bag or the content of an
ambient. Occurrence indices tell equal components apart. The authored rules
fire exactly as the specification says (`step_iff_raw`), so the specification
can stand in for the matcher in proofs about the calculus.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Mobile

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchReflection
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine

/-- **The firings of mobile ambients, by occurrence.** -/
inductive AmbientRawStep : Pattern → Pattern → Prop where
  /-- `open n.P | n[Q] | R ⟶ P | Q | R`. -/
  | «open» {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      (name process content : Pattern)
      (capability : elements[i] = .apply "AOpen" [name, process])
      (boundary : (elements.eraseIdx i)[j] = amb name content) :
      AmbientRawStep (.collection .hashBag elements tail)
        (.collection .hashBag (process :: content :: (elements.eraseIdx i).eraseIdx j) none)
  /-- `n[in m.P | R] | m[S] | T ⟶ m[n[P | R] | S] | T`. -/
  | enter {elements : List Pattern} {tail : Option String}
      (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
      (name target process host : Pattern) {inner : List Pattern} {innerTail : Option String}
      (k : ℕ) (hk : k < inner.length)
      (mover : elements[i] = amb name (.collection .hashBag inner innerTail))
      (capability : inner[k] = .apply "AIn" [target, process])
      (destination : (elements.eraseIdx i)[j] = amb target host) :
      AmbientRawStep (.collection .hashBag elements tail)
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
      AmbientRawStep (amb parent (.collection .hashBag contents tail))
        (.collection .hashBag
          [amb name (.collection .hashBag (process :: inner.eraseIdx k) none),
            amb parent (.collection .hashBag (contents.eraseIdx i) none)] none)
  /-- A component of a parallel composition reduces. -/
  | par {elements : List Pattern} {tail : Option String} (i : ℕ) (hi : i < elements.length) {target : Pattern}
      (inner : AmbientRawStep elements[i] target) :
      AmbientRawStep (.collection .hashBag elements tail) (.collection .hashBag (target :: elements.eraseIdx i) none)
  /-- The content of an ambient reduces. -/
  | ambient (name : Pattern) {content target : Pattern} (inner : AmbientRawStep content target) :
      AmbientRawStep (amb name content) (amb name target)

theorem ambientCalc_rewrites :
    ambientCalc.rewrites = [openRule, inRule, outRule, parCongRule, ambCongRule] := rfl

/-! ## The bindings of each rule

The rule applier reads no language, so each application below holds in every language. -/

/-- The bindings of an opening. -/
def openBindings (name process content : Pattern) (rest : List Pattern) : Bindings :=
  [("q", content), ("rest", .collection .hashBag rest none), ("p", process), ("n", name)]

/-- The bindings of an entry. -/
def inBindings (name target process host : Pattern) (inner rest : List Pattern) : Bindings :=
  [("s", host), ("rest", .collection .hashBag rest none), ("m", target), ("p", process),
    ("inner", .collection .hashBag inner none), ("n", name)]

/-- The bindings of an exit. -/
def outBindings (name parent process : Pattern) (inner rest : List Pattern) : Bindings :=
  [("n", name), ("inner", .collection .hashBag inner none), ("p", process),
    ("rest", .collection .hashBag rest none), ("m", parent)]

theorem open_apply_exact {language : LanguageDef.Source} (name process content : Pattern) (rest : List Pattern) :
    applyBindingsForRule language openRule (openBindings name process content rest) =
      .collection .hashBag (process :: content :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [openRule, par, openBindings, applyBindings]

theorem in_apply_exact {language : LanguageDef.Source} (name target process host : Pattern) (inner rest : List Pattern) :
    applyBindingsForRule language inRule (inBindings name target process host inner rest) =
      .collection .hashBag
        (amb target (.collection .hashBag [amb name (.collection .hashBag (process :: inner) none), host] none) ::
          rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [inRule, par, amb, inBindings, applyBindings]

theorem out_apply_exact {language : LanguageDef.Source} (name parent process : Pattern) (inner rest : List Pattern) :
    applyBindingsForRule language outRule (outBindings name parent process inner rest) =
      .collection .hashBag
        [amb name (.collection .hashBag (process :: inner) none), amb parent (.collection .hashBag rest none)] none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [outRule, par, amb, outBindings, applyBindings]

theorem parCong_apply_exact {language : LanguageDef.Source} (source target : Pattern) (rest : List Pattern) :
    applyBindingsForRule language parCongRule
      [("T", target), ("rest", .collection .hashBag rest none), ("S", source)] =
      .collection .hashBag (target :: rest) none := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [parCongRule, par, applyBindings]

theorem ambCong_apply_exact {language : LanguageDef.Source} (name source target : Pattern) :
    applyBindingsForRule language ambCongRule [("T", target), ("S", source), ("n", name)] = amb name target := by
  rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide +kernel)]
  simp [ambCongRule, amb, applyBindings]

/-! ## The matcher at selected occurrences -/

/-- A binary constructor over two metavariables matches its own terms. -/
theorem binary_match_iff (label first second : String) (distinct : first ≠ second) (target : Pattern)
    (bindings : Bindings) :
    MatchRel (.apply label [.fvar first, .fvar second]) target bindings ↔
      ∃ x y, target = .apply label [x, y] ∧ bindings = [(second, y), (first, x)] :=
  binary_fvar_match_iff label first second distinct target bindings

/-- An ambient whose content is a bag holding a capability matches its own terms. -/
theorem ambientCapability_match_iff (capability : String) (target : Pattern) (bindings : Bindings) :
    MatchRel (amb (.fvar "n") (par [.apply capability [.fvar "m", .fvar "p"]] (some "inner"))) target bindings ↔
      ∃ (name parent process : Pattern) (inner : List Pattern) (innerTail : Option String) (k : ℕ)
        (hk : k < inner.length),
        target = amb name (.collection .hashBag inner innerTail) ∧ inner[k] = .apply capability [parent, process] ∧
          bindings = [("m", parent), ("p", process), ("inner", .collection .hashBag (inner.eraseIdx k) none),
            ("n", name)] := by
  constructor
  · intro matched
    simp only [amb, par] at matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons nameMatch tail merged =>
        cases nameMatch
        cases tail with
        | cons contentMatch last mergedLast =>
          cases last
          cases contentMatch with
          | collection _ bag =>
            cases bag with
            | cons k hk capabilityMatch remaining mergedCapability =>
              obtain ⟨parent, process, atCapability, rfl⟩ :=
                (binary_match_iff capability "m" "p" (by decide) _ _).mp capabilityMatch
              cases remaining
              simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil] at mergedLast merged mergedCapability
              simp [List.find?] at mergedCapability
              subst mergedCapability
              cases mergedLast
              simp [List.find?] at merged
              exact ⟨_, parent, process, _, _, k, hk, rfl, atCapability, merged.symm⟩
  · rintro ⟨name, parent, process, inner, innerTail, k, hk, rfl, atCapability, rfl⟩
    have contentMatch : MatchRel (par [.apply capability [.fvar "m", .fvar "p"]] (some "inner"))
        (.collection .hashBag inner innerTail)
        [("inner", .collection .hashBag (inner.eraseIdx k) none), ("p", process), ("m", parent)] :=
      .collection (by decide) (.cons k hk
        ((binary_match_iff capability "m" "p" (by decide) _ _).mpr ⟨parent, process, atCapability, rfl⟩) .nilRest
        (by simp [mergeBindings, List.find?]))
    simp only [amb, par] at contentMatch ⊢
    exact .apply (.cons .fvar (.cons contentMatch .nil rfl) (by simp [mergeBindings, List.find?])) rfl

theorem open_matchRel {elements : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
    (name process content : Pattern)
    (capability : elements[i] = .apply "AOpen" [name, process])
    (boundary : (elements.eraseIdx i)[j] = amb name content) :
    MatchRel openRule.left (.collection .hashBag elements tail)
      (openBindings name process content ((elements.eraseIdx i).eraseIdx j)) :=
  .collection (by decide) (.cons i hi
    ((binary_match_iff "AOpen" "n" "p" (by decide) _ _).mpr ⟨name, process, capability, rfl⟩)
    (.cons j hj ((binary_match_iff "AAmb" "n" "q" (by decide) _ _).mpr ⟨name, content, boundary, rfl⟩) .nilRest rfl)
    (by simp [openBindings, mergeBindings]))

theorem in_matchRel {elements : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < elements.length) (j : ℕ) (hj : j < (elements.eraseIdx i).length)
    (name target process host : Pattern) {inner : List Pattern} {innerTail : Option String}
    (k : ℕ) (hk : k < inner.length)
    (mover : elements[i] = amb name (.collection .hashBag inner innerTail))
    (capability : inner[k] = .apply "AIn" [target, process])
    (destination : (elements.eraseIdx i)[j] = amb target host) :
    MatchRel inRule.left (.collection .hashBag elements tail)
      (inBindings name target process host (inner.eraseIdx k) ((elements.eraseIdx i).eraseIdx j)) :=
  .collection (by decide) (.cons i hi
    ((ambientCapability_match_iff "AIn" _ _).mpr ⟨name, target, process, inner, innerTail, k, hk, mover, capability, rfl⟩)
    (.cons j hj ((binary_match_iff "AAmb" "m" "s" (by decide) _ _).mpr ⟨target, host, destination, rfl⟩) .nilRest rfl)
    (by simp [inBindings, mergeBindings]))

theorem out_matchRel {contents : List Pattern} {tail : Option String}
    (i : ℕ) (hi : i < contents.length) (name parent process : Pattern)
    {inner : List Pattern} {innerTail : Option String} (k : ℕ) (hk : k < inner.length)
    (mover : contents[i] = amb name (.collection .hashBag inner innerTail))
    (capability : inner[k] = .apply "AOut" [parent, process]) :
    MatchRel outRule.left (amb parent (.collection .hashBag contents tail))
      (outBindings name parent process (inner.eraseIdx k) (contents.eraseIdx i)) := by
  simp only [outRule, amb, par]
  exact .apply (.cons .fvar (.cons (.collection (by decide) (.cons i hi
    ((ambientCapability_match_iff "AOut" _ _).mpr ⟨name, parent, process, inner, innerTail, k, hk, mover, capability, rfl⟩)
    .nilRest rfl)) .nil rfl) (by simp [outBindings, mergeBindings])) rfl

/-! ## What the matcher finds -/

theorem open_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel openRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
      (hj : j < (elements.eraseIdx i).length) (name process content : Pattern),
      source = .collection .hashBag elements tail ∧ elements[i] = .apply "AOpen" [name, process] ∧
        (elements.eraseIdx i)[j] = amb name content ∧
        bindings = openBindings name process content ((elements.eraseIdx i).eraseIdx j) := by
  simp only [openRule, par] at matched
  cases matched with
  | collection _ bag =>
    cases bag with
    | cons i hi first remaining mergedFirst =>
      obtain ⟨name, process, atCapability, rfl⟩ := (binary_match_iff "AOpen" "n" "p" (by decide) _ _).mp first
      cases remaining with
      | cons j hj second last mergedSecond =>
        obtain ⟨name', content, atBoundary, rfl⟩ :=
          (binary_match_iff "AAmb" "n" "q" (by decide) _ _).mp (by simpa [amb] using second)
        cases last
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil] at mergedSecond mergedFirst
        simp [List.find?] at mergedSecond; subst mergedSecond
        simp [List.find?] at mergedFirst; obtain ⟨rfl, rfl⟩ := mergedFirst
        exact ⟨_, _, i, hi, j, hj, name, process, content, rfl, atCapability, by simpa [amb] using atBoundary, rfl⟩

theorem in_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel inRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length) (j : ℕ)
      (hj : j < (elements.eraseIdx i).length) (name target process host : Pattern) (inner : List Pattern)
      (innerTail : Option String) (k : ℕ) (hk : k < inner.length),
      source = .collection .hashBag elements tail ∧ elements[i] = amb name (.collection .hashBag inner innerTail) ∧
        inner[k] = .apply "AIn" [target, process] ∧ (elements.eraseIdx i)[j] = amb target host ∧
        bindings = inBindings name target process host (inner.eraseIdx k) ((elements.eraseIdx i).eraseIdx j) := by
  simp only [inRule] at matched
  cases matched with
  | collection _ bag =>
    cases bag with
    | cons i hi first remaining mergedFirst =>
      obtain ⟨name, target, process, inner, innerTail, k, hk, atMover, atCapability, rfl⟩ :=
        (ambientCapability_match_iff "AIn" _ _).mp first
      cases remaining with
      | cons j hj second last mergedSecond =>
        obtain ⟨target', host, atDestination, rfl⟩ :=
          (binary_match_iff "AAmb" "m" "s" (by decide) _ _).mp (by simpa [amb] using second)
        cases last
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil] at mergedSecond mergedFirst
        simp [List.find?] at mergedSecond; subst mergedSecond
        simp [List.find?] at mergedFirst; obtain ⟨rfl, rfl⟩ := mergedFirst
        exact ⟨_, _, i, hi, j, hj, name, target, process, host, inner, innerTail, k, hk, rfl, atMover, atCapability,
          by simpa [amb] using atDestination, rfl⟩

theorem out_match_inv {source : Pattern} {bindings : Bindings} (matched : MatchRel outRule.left source bindings) :
    ∃ (contents : List Pattern) (tail : Option String) (i : ℕ) (hi : i < contents.length)
      (name parent process : Pattern) (inner : List Pattern) (innerTail : Option String) (k : ℕ)
      (hk : k < inner.length),
      source = amb parent (.collection .hashBag contents tail) ∧
        contents[i] = amb name (.collection .hashBag inner innerTail) ∧ inner[k] = .apply "AOut" [parent, process] ∧
        bindings = outBindings name parent process (inner.eraseIdx k) (contents.eraseIdx i) := by
  simp only [outRule, amb, par] at matched
  cases matched with
  | apply args _ =>
    cases args with
    | @cons _ parentTerm _ _ _ _ _ parentMatch tail merged =>
      cases parentMatch
      cases tail with
      | cons contentMatch last mergedLast =>
        cases last
        simp only [mergeBindings, List.foldlM_nil] at mergedLast; cases mergedLast
        cases contentMatch with
        | collection _ bag =>
          cases bag with
          | cons i hi first remaining mergedFirst =>
            obtain ⟨name, parent', process, inner, innerTail, k, hk, atMover, atCapability, rfl⟩ :=
              (ambientCapability_match_iff "AOut" _ _).mp (by simpa [amb, par] using first)
            cases remaining
            simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil] at mergedFirst
            simp [List.find?] at mergedFirst; subst mergedFirst
            by_cases same : parentTerm = parent'
            · subst same
              simp [mergeBindings, List.find?] at merged; subst merged
              exact ⟨_, _, i, hi, name, parentTerm, process, inner, innerTail, k, hk, rfl, atMover, atCapability, rfl⟩
            · simp [mergeBindings, List.find?, same] at merged

theorem parCong_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel parCongRule.left source bindings) :
    ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length),
      source = .collection .hashBag elements tail ∧
        bindings = [("rest", .collection .hashBag (elements.eraseIdx i) none), ("S", elements[i])] :=
  (hashBag_single_fvar_match_iff "S" "rest" (by decide) source bindings).mp matched

theorem ambCong_match_inv {source : Pattern} {bindings : Bindings}
    (matched : MatchRel ambCongRule.left source bindings) :
    ∃ name content, source = amb name content ∧ bindings = [("S", content), ("n", name)] := by
  obtain ⟨name, content, rfl, rfl⟩ := (binary_match_iff "AAmb" "n" "S" (by decide) _ _).mp
    (by simpa [ambCongRule, amb] using matched)
  exact ⟨name, content, rfl, rfl⟩

/-! ## The rules fire as specified -/

private theorem raw_of_stepAt {fuel : ℕ} {source target : Pattern}
    (step : StepAt (engineBasePremises RelationEnv.empty) ambientCalc fuel source target) :
    AmbientRawStep source target := by
  induction fuel using Nat.strong_induction_on generalizing source target with
  | ind fuel ih =>
    cases step with
    | @rule innerFuel source target rule initial final member matching premises result =>
      rw [ambientCalc_rewrites] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [matchPatternForRule_eq_syntactic] at matching
      have matchRel := matchPattern_iff_matchRel.mp matching
      rcases member with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨_, _, i, hi, j, hj, name, process, content, rfl, atCap, atBnd, rfl⟩ := open_match_inv matchRel
        cases premises; rw [open_apply_exact] at result; cases result
        exact .open i hi j hj name process content atCap atBnd
      · obtain ⟨_, _, i, hi, j, hj, name, target, process, host, _, _, k, hk, rfl, atMover, atCap, atDest, rfl⟩ :=
          in_match_inv matchRel
        cases premises; rw [in_apply_exact] at result; cases result
        exact .enter i hi j hj name target process host k hk atMover atCap atDest
      · obtain ⟨_, _, i, hi, name, parent, process, _, _, k, hk, rfl, atMover, atCap, rfl⟩ := out_match_inv matchRel
        cases premises; rw [out_apply_exact] at result; cases result
        exact .exit i hi name parent process k hk atMover atCap
      · obtain ⟨elements, tail, i, hi, rfl, rfl⟩ := parCong_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [parCong_apply_exact] at result; cases result
        exact .par i hi (ih innerFuel (by omega) (by simpa [applyBindings] using inner))
      · obtain ⟨name, content, rfl, rfl⟩ := ambCong_match_inv matchRel
        obtain ⟨candidate, inner, rfl⟩ := premisesAt_congruence_ST_inv rfl premises
        rw [ambCong_apply_exact] at result; cases result
        exact .ambient name (ih innerFuel (by omega) (by simpa [applyBindings] using inner))

/-- **Every firing of the authored rules is a firing of the specification.** -/
theorem raw_of_step {source target : Pattern}
    (step : Step (engineBasePremises RelationEnv.empty) ambientCalc source target) : AmbientRawStep source target := by
  obtain ⟨fuel, bounded⟩ := step
  exact raw_of_stepAt bounded

/-- **Every firing of the specification is a firing of the authored rules.** -/
theorem step_of_raw {source target : Pattern} (step : AmbientRawStep source target) :
    Step (engineBasePremises RelationEnv.empty) ambientCalc source target := by
  induction step with
  | «open» i hi j hj name process content capability boundary =>
    exact step_zero_premise_rule (rule := openRule) (by rw [ambientCalc_rewrites]; simp) rfl
      (open_matchRel i hi j hj name process content capability boundary) (open_apply_exact name process content _)
  | enter i hi j hj name target process host k hk mover capability destination =>
    exact step_zero_premise_rule (rule := inRule) (by rw [ambientCalc_rewrites]; simp) rfl
      (in_matchRel i hi j hj name target process host k hk mover capability destination)
      (in_apply_exact name target process host _ _)
  | exit i hi name parent process k hk mover capability =>
    exact step_zero_premise_rule (rule := outRule) (by rw [ambientCalc_rewrites]; simp) rfl
      (out_matchRel i hi name parent process k hk mover capability) (out_apply_exact name parent process _ _)
  | @par elements tail i hi target _ ih =>
    exact step_single_congruence_rule (rule := parCongRule) (by rw [ambientCalc_rewrites]; simp) rfl
      (.collection (by decide) (.cons i hi .fvar .nilRest rfl)) (by simp [applyBindings]) rfl ih
      (parCong_apply_exact _ _ _)
  | @ambient name content target _ ih =>
    exact step_single_congruence_rule (rule := ambCongRule) (by rw [ambientCalc_rewrites]; simp) rfl
      ((binary_match_iff "AAmb" "n" "S" (by decide) _ _).mpr ⟨name, content, rfl, rfl⟩)
      (by simp [applyBindings]) rfl ih (ambCong_apply_exact name content target)

/-- **The authored rules fire exactly as the specification says.** -/
theorem step_iff_raw (source target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) ambientCalc source target ↔ AmbientRawStep source target :=
  ⟨raw_of_step, step_of_raw⟩

end Mettapedia.Languages.ProcessCalculi.Ambient.Mobile
