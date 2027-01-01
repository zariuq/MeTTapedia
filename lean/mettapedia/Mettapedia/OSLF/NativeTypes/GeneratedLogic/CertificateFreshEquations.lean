module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CertificateEquations

/-!
# Certificates for equations with binders

The first-order equation check (`Certificate.equationCheck`) refuses equations with binders. An equation with binders
captures each metavariable under the binders around it on the matched side, and the scoped instantiation puts its value
under the binders around each use on the other side. In an orientation that is read (`ReferenceStep.readsOriented`)
these are at least as many, and the value is lifted across the added ones.

**Tables** (`captureSpec`): read from one side to the other, a metavariable denotes a function of the binders it is
captured under. A model passes the check for an equation (`Certificate.binderEquationCheck`) when, in each orientation
that is read, both sides have one value under every table, read the way the scoped instantiation reads them
(`outerValuation`). The η-law `Lam (λx. App F x) = F` is read from `F` to its expansion, so its tables give `F` a value
that does not depend on `x`.

Every instance of a checked equation keeps the value, at every environment of the bound variables around it
(`Certificate.direction_eval_eq`), so a model that passes the checks respects every reading of the equations
(`respectsEquations_of_binderEquationsValid`), and terms it tells apart are not equivalent.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.MatchSpec (matchPattern_sound BindingsExtends)
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern)

variable {A : Type}

/-! ## Tables -/

/-- The depth at which a side captures a metavariable. -/
def capturedAt (matched : Pattern) (name : String) : ℕ := (captureDepth name 0 matched).getD 0

/-- The metavariables of the matched side, each at the depth it is captured at. -/
def captureSpec (matched : Pattern) : List (String × ℕ) :=
  ((occurrences 0 matched).map (·.1)).dedup.map fun name => (name, capturedAt matched name)

/-- **The shape a check needs**: both sides in scope, every metavariable of the matched side at the depth it is captured
at, and the instantiated side using only metavariables and rest variables of the matched side, each under at least the
binders it was captured under. -/
def captureShape (matched instantiated : Pattern) : Bool :=
  matched.isWellScopedAt 0 && instantiated.isWellScopedAt 0 &&
    (occurrences 0 matched).all (fun entry => captureDepth entry.1 0 matched == some entry.2) &&
    (occurrences 0 instantiated).all (fun entry => (captureDepth entry.1 0 matched).any (decide <| · ≤ entry.2)) &&
    (restVars instantiated).all (· ∈ restVars matched)

theorem captureSpec_keys (matched : Pattern) : ((captureSpec matched).map Prod.fst).Nodup := by
  simp only [captureSpec, List.map_map]
  have : (Prod.fst ∘ fun name : String => (name, capturedAt matched name)) = id := rfl
  rw [this, List.map_id]
  exact List.nodup_dedup _

theorem mem_captureSpec {matched : Pattern} {entry : String × ℕ} (inside : entry ∈ occurrences 0 matched) :
    (entry.1, capturedAt matched entry.1) ∈ captureSpec matched := by
  simp only [captureSpec, List.mem_map, List.mem_dedup]
  exact ⟨entry.1, ⟨entry, inside, rfl⟩, rfl⟩

namespace Certificate

variable [DecidableEq A] (certificate : Certificate A)

/-- **One orientation of an equation holds in the model**: under every table, read the way the scoped instantiation
reads it, the two sides have one value. -/
def directionCheck (matched instantiated : Pattern) : Bool :=
  captureShape matched instantiated &&
    (tables certificate.elements (captureSpec matched)).all fun table =>
      eval certificate.model (outerValuation (capturedAt matched)
          (tableValuation certificate.model certificate.elements table)) [] matched ==
        eval certificate.model (outerValuation (capturedAt matched)
          (tableValuation certificate.model certificate.elements table)) [] instantiated

/-- **An equation, possibly with binders, holds in the model**: the ordinary matcher reads it, and it holds in each
orientation that is read. -/
def binderEquationCheck (equation : Equation) : Bool :=
  readsRaw equation &&
    (!readsOriented equation .forward || directionCheck certificate equation.left equation.right) &&
    (!readsOriented equation .reverse || directionCheck certificate equation.right equation.left)

/-- **The model respects the language's equations**: its collection laws, and every authored equation in each orientation
that is read. -/
def binderEquationsValid (language : LanguageDef.Source) : Bool :=
  collectionLawsValid certificate language && language.equations.all (binderEquationCheck certificate)

variable {certificate}

theorem binderEquationsValid_collectionLaws {language : LanguageDef.Source}
    (checked : binderEquationsValid certificate language = true) : collectionLawsValid certificate language = true := by
  simp only [binderEquationsValid, Bool.and_eq_true] at checked
  exact checked.1

theorem binderEquationsValid_equation {language : LanguageDef.Source}
    (checked : binderEquationsValid certificate language = true) {equation : Equation}
    (member : equation ∈ language.equations) :
    readsRaw equation = true ∧
      (readsOriented equation .forward = true → directionCheck certificate equation.left equation.right = true) ∧
      (readsOriented equation .reverse = true → directionCheck certificate equation.right equation.left = true) := by
  simp only [binderEquationsValid, Bool.and_eq_true, List.all_eq_true] at checked
  have this := checked.2 equation member
  simp only [binderEquationCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1.1, fun read => this.1.2.resolve_left (by simp [read]), fun read => this.2.resolve_left (by simp [read])⟩

/-! ## Instances keep the value -/

/-- The scoped instantiation reads the depth a metavariable of the matched side is captured at there. -/
theorem captureDepth_sites {matched : Pattern} {premises : List Premise} {name : String} {captured : ℕ}
    (found : captureDepth name 0 matched = some captured) :
    captureDepth name 0 (captureSitesOf matched premises) = some captured := by
  obtain ⟨rest, same⟩ := captureSitesOf_head matched premises
  rw [same]
  simp [captureDepth, captureDepthList, found]

/-- **One orientation of a checked equation keeps the value** of its instances at every environment. -/
theorem direction_eval_eq (commutes : LeftCommutes certificate.model) {matched instantiated : Pattern}
    (checked : directionCheck certificate matched instantiated = true) {premises : List Premise}
    {source : Pattern} {initial final : Bindings} (matchedAt : initial ∈ matchPattern matched source)
    (extension : BindingsExtends initial final) (object : isObjectPattern source = true) (outer : List A) :
    eval certificate.model (stateValuation certificate.model) outer source =
      eval certificate.model (stateValuation certificate.model) outer
        (applyBindingsScoped (captureSitesOf matched premises) final 0 instantiated) := by
  simp only [directionCheck, captureShape, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    Option.any_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨matchedScoped, instantiatedScoped⟩, matchedDepths⟩, instantiatedCaptured⟩, restsCovered⟩, agree⟩ :=
    checked
  have relation := matchPattern_sound matchedAt
  have instantiatedBound : RestsBound final instantiated := fun entry inside =>
    restsBound_of_matchRel relation final extension entry (restsCovered entry inside)
  have sourceValue : eval certificate.model (stateValuation certificate.model) outer source =
      eval certificate.model (bindingValuation certificate.model final) outer matched := by
    rw [← eval_of_matchRel certificate.model commutes relation object final extension outer]
    exact eval_applyBindings certificate.model final matched (restsBound_of_matchRel relation final extension) outer
  have targetValue : eval certificate.model (stateValuation certificate.model) outer
        (applyBindingsScoped (captureSitesOf matched premises) final 0 instantiated) =
      eval certificate.model (scopedValuation certificate.model (captureSitesOf matched premises) final outer.length)
        outer instantiated :=
    eval_applyBindingsScoped certificate.model (captureSitesOf matched premises) final outer instantiated
      instantiatedBound []
  have shiftLeft := eval_shift certificate.model (bindingValuation certificate.model final) outer matched []
    matchedScoped
  have shiftRight := eval_shift certificate.model
    (scopedValuation certificate.model (captureSitesOf matched premises) final outer.length) outer instantiated []
    instantiatedScoped
  simp only [List.nil_append] at shiftLeft shiftRight
  rw [sourceValue, targetValue, shiftLeft, shiftRight]
  obtain ⟨table, tableMember, realizes⟩ := exists_table certificate.model certificate.elements certificate.complete
    (shiftValuation (bindingValuation certificate.model final) outer) (captureSpec matched) (captureSpec_keys matched)
  let read := outerValuation (capturedAt matched) (tableValuation certificate.model certificate.elements table)
  have leftAgree : eval certificate.model (shiftValuation (bindingValuation certificate.model final) outer) []
      matched = eval certificate.model read [] matched :=
    eval_congr certificate.model matched [] fun entry inside inner length => by
      have member := mem_captureSpec inside
      have depthIs : capturedAt matched entry.1 = entry.2 := by simp [capturedAt, matchedDepths entry inside]
      simp only [read, outerValuation, depthIs, length, Nat.sub_self, List.drop_zero]
      rw [depthIs] at member
      rw [realizes (entry.1, entry.2) member inner (by omega), List.take_of_length_le (by omega)]
  have rightAgree : eval certificate.model
        (shiftValuation (scopedValuation certificate.model (captureSitesOf matched premises) final outer.length) outer)
        [] instantiated = eval certificate.model read [] instantiated :=
    eval_congr certificate.model instantiated [] fun entry inside inner length => by
      obtain ⟨captured, found, deeper⟩ := instantiatedCaptured entry inside
      have member := mem_captureSpec (mem_occurrences_of_captureDepth entry.1 0 matched captured found)
      have depthIs : capturedAt matched entry.1 = captured := by simp [capturedAt, found]
      simp only [read, outerValuation, shiftValuation, scopedValuation, captureDepth_sites found, depthIs]
      rw [depthIs] at member
      rw [realizes (entry.1, captured) member _ (by simp; omega), List.take_of_length_le (by simp; omega)]
      simp only [shiftValuation, bindingValuation]
      cases bound : final.find? (·.1 == entry.1) with
      | none => rfl
      | some pair =>
        obtain ⟨_, value⟩ := pair
        simp only [List.length_append]
        rw [show inner.length + outer.length - outer.length - captured = inner.length - captured by omega,
          List.drop_append_of_le_length (by omega)]
  rw [leftAgree, rightAgree]
  exact agree table tableMember

/-- **The authored instances of a checked language keep the value**, at every environment. -/
theorem binder_authored_eval_eq {relEnv : RelationEnv} {language : LanguageDef.Source}
    (contextual : certificate.contextualValid language = true)
    (checked : binderEquationsValid certificate language = true) {source target : Pattern}
    (instance_ : AuthoredEquation relEnv language source target) (object : isObjectPattern source = true)
    (outer : List A) :
    eval certificate.model (stateValuation certificate.model) outer source =
      eval certificate.model (stateValuation certificate.model) outer target := by
  have commutes := Mettapedia.OSLF.Framework.FiniteModels.Certificate.preorder_commutes
    (Mettapedia.OSLF.Framework.FiniteModels.Certificate.contextual_preorder contextual)
  cases instance_ with
  | forward member read matched premises =>
    exact direction_eval_eq commutes ((binderEquationsValid_equation checked member).2.1 read) matched
      (premisesValid_extends premises) object outer
  | reverse member read matched premises =>
    exact direction_eval_eq commutes ((binderEquationsValid_equation checked member).2.2 read) matched
      (premisesValid_extends premises) object outer
  | declared member notRaw _ =>
    exact absurd (binderEquationsValid_equation checked member).1 (by simp [notRaw])
  | premised member notRaw _ _ =>
    exact absurd (binderEquationsValid_equation checked member).1 (by simp [notRaw])

end Certificate

/-- **A model that passes the checks respects every reading of the equations.** -/
theorem respectsEquations_of_binderEquationsValid [DecidableEq A] {certificate : Certificate A} {relEnv : RelationEnv}
    {language : LanguageDef.Source} (contextual : certificate.contextualValid language = true)
    (checked : Certificate.binderEquationsValid certificate language = true) (reading : LanguageReading := .syntax) :
    RespectsEquations certificate relEnv language reading := by
  intro first second equivalent
  induction equivalent with
  | rel _ _ step =>
    obtain ⟨firstObject, -, step⟩ := step
    cases readingStep_toSyntax step with
    | @inContext context redex contractum generator =>
      have same : ∀ outer, eval certificate.model (stateValuation certificate.model) outer redex =
          eval certificate.model (stateValuation certificate.model) outer contractum := by
        rcases generator with authored | derived
        · exact Certificate.binder_authored_eval_eq contextual checked authored (object_of_fill context firstObject)
        · exact Certificate.derived_eval_eq contextual (Certificate.binderEquationsValid_collectionLaws checked) derived
      exact eval_fill_congr certificate.model (stateValuation certificate.model) same context []
  | refl => rfl
  | symm _ _ _ previous => exact previous.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- **Terms the model tells apart are not equivalent** in a reading the model respects. -/
theorem not_objectEquivalent_of_value [DecidableEq A] {certificate : Certificate A} {relEnv : RelationEnv}
    {language : LanguageDef.Source} {reading : LanguageReading} (respects : RespectsEquations certificate relEnv language reading)
    {first second : Pattern} (apart : value certificate.model first ≠ value certificate.model second) :
    ¬ ObjectEquivalent relEnv language reading first second :=
  fun equivalent => apart (respects first second equivalent)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
