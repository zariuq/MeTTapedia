module

public import Mettapedia.OSLF.MeTTaIL.RigidSorts
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.TypedReadingDomain
public import Mettapedia.Languages.ProcessCalculi.CCS.Steps
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Certificates

/-!
# Canonical forms for CCS with its restriction laws and sums

`ccsCalc`'s static theory is its parallel bag and its sums together with ν of inaction, exchange of restrictions,
scope extrusion and the empty sum. Its canonical form (the restriction-block theory's at CCS's blocks) decides that
theory on object processes, and here it becomes the canonical forms the front door takes, in the typed reading
(`reading`: each law between two object terms of one sort, their free variables names of the name sort):

- **The domain**: object processes with no free bound variable, their free variables names. A typed object has one
  sort (`sort_unique`): a name, a guard, or a process. So the reading relates the domain only to the domain.
- **Equivalent to the canonical form, through processes**: soundness gives a chain of laws through processes
  (`objectEquivalent_of_sortedEquiv`).
- **Same canonical form**: completeness, since the typed reading is part of the static theory.
- **Coherent for plain steps**: a reaction or a silent step of a process is matched by a step of its canonical form,
  to a contractum with the same canonical form (`Steps.simulation`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSForms

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (Admissible)
open Mettapedia.Languages.ProcessCalculi.CCS (ccsCalc CCSRawStep step_iff_raw)
open Mettapedia.Languages.ProcessCalculi.CCS.Steps (typed_of_raw)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (BaseContext SortedEquiv ProcEquiv canon_sound canon_complete
  equationEquiv_isObject equationStep_iff step_isObject)
open Mettapedia.Languages.ProcessCalculi.CCS.Blocks (ccsBlock ccsBlockLanguage)

/-- **CCS's reading**: the typed reading, each law between two object terms of one sort whose free variables are names
of the name sort; the rules by the reference relation. -/
def reading : LanguageReading := { equations := .typed .raw .empty .sorts (some "Name") }

/-- The context of the free names. -/
abbrev names : FreeTypeContext := EquationReading.nameContext (some "Name")

theorem names_context : BaseContext names [] :=
  ⟨fun _ _ found => ⟨"Name", by simpa [names, EquationReading.nameContext] using found.symm⟩,
    fun _ member => by simp at member⟩

/-- **Object processes with no free bound variable**, their free variables names. Typing reads no binder display
name, and neither does the domain. -/
def domain (term : Pattern) : Bool :=
  checkHasType ccsCalc names [] term (.base "Proc") && isObjectPattern term && checkScopeSafeAt 0 term

/-- **The canonical form**: the block canonical form on the domain, the term itself elsewhere. -/
def canon (term : Pattern) : Pattern :=
  if domain term then Mettapedia.GSLT.LanguageDef.RestrictionBlocks.canon ccsBlock term else term

theorem typed_of_domain {term : Pattern} (admitted : domain term = true) :
    HasType ccsCalc names [] term (.base "Proc") ∧ isObjectPattern term = true := by
  simp only [domain, Bool.and_eq_true] at admitted
  exact ⟨(checkHasType_eq_true_iff admitted.1.2).mp admitted.1.1, admitted.1.2⟩

theorem domain_of_typed {term : Pattern} (typed : HasType ccsCalc names [] term (.base "Proc"))
    (object : isObjectPattern term = true) : domain term = true := by
  simp only [domain, Bool.and_eq_true]
  exact ⟨⟨(checkHasType_eq_true_iff object).mpr typed, object⟩, by simpa [checkScopeSafeAt] using typed.isWellScopedAt⟩

/-- **A typed object has one sort**: a free name has the name sort, a constructor's label determines its sort, and a
bag is a process. -/
theorem sort_unique {term : Pattern} {first second : String} (firstTyped : HasType ccsCalc names [] term (.base first))
    (secondTyped : HasType ccsCalc names [] term (.base second)) (object : isObjectPattern term = true) :
    first = second := by
  refine object_base_sort_unique ?_ ?_ firstTyped secondTyped object
  · intro _ _ member member' label
    exact congrArg GrammarRule.category (ccsBlockLanguage.rule_eq_of_label member member' label)
  · intro _ _ _ _ _ left right
    exact (ccsBlockLanguage.bag_members left).2.1.trans (ccsBlockLanguage.bag_members right).2.1.symm

private theorem typedDomain : TypedReadingDomain ccsCalc (some "Name") "Proc"
    (fun term => domain term = true) where
  typed := fun {_} accepted => (typed_of_domain accepted).1
  ofTyped := @domain_of_typed
  sortUnique := @sort_unique

/-- **A step of the reading relates the domain only to the domain**, both ways. -/
theorem domain_iff_of_step {relEnv : RelationEnv} {first second : Pattern}
    (step : ObjectStep relEnv ccsCalc reading first second) : domain first = true ↔ domain second = true := by
  exact typedDomain.step_iff step

theorem domain_iff_of_equivalent {relEnv : RelationEnv} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv ccsCalc reading first second) : domain first = true ↔ domain second = true := by
  exact typedDomain.equivalent_iff equivalent

/-- **A chain through processes, from an object, is an equivalence of the reading.** -/
theorem objectEquivalent_of_sortedEquiv (relEnv : RelationEnv) {first second : Pattern}
    (equivalent : ProcEquiv ccsCalc ccsBlock names [] first second) :
    isObjectPattern first = true → ObjectEquivalent relEnv ccsCalc reading first second := by
  intro admitted
  refine eqvGen_map_on_domain (P := IsObject) ?_ ?_ equivalent admitted
  · intro _ _ edge
    change (isObjectPattern _ = true ↔ isObjectPattern _ = true)
    rw [step_isObject (block := ccsBlock) edge.step]
  · intro _ target step firstObject
    have secondObject : IsObject target := by
      change isObjectPattern target = true
      rwa [← step_isObject (block := ccsBlock) step.step]
    exact objectStep_of_typed_base ⟨⟨firstObject, step.firstTyped, by simp⟩, ⟨secondObject, step.secondTyped, by simp⟩,
      disciplinedStep_raw_iff.mpr ((equationStep_iff (block := ccsBlock) relEnv _).mpr step.step)⟩

/-- **Every reading's equivalence is part of the static theory.** -/
theorem equationEquiv_of_objectEquivalent {relEnv : RelationEnv} {anyReading : LanguageReading} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv ccsCalc anyReading first second) :
    EquationEquiv (engineBasePremises RelationEnv.empty) ccsCalc first second :=
  Relation.EqvGen.mono (fun _ _ step => (equationStep_iff (block := ccsBlock) relEnv _).mp step) _ _
    equivalent.equivalent

theorem profile : ReferenceProfile ccsCalc := profile_of_aligned (by decide)

private theorem rigidChannels : RigidArguments.supported ccsCalc ["Name"] := by decide

private theorem fixed_iff_raw {source target : Pattern} :
    Fixed.Step RelationEnv.empty ccsCalc source target ↔ CCSRawStep source target :=
  (contextualStep_iff_step RelationEnv.empty ccsCalc profile).symm.trans (step_iff_raw source target)

theorem of_raw {source target : Pattern} (step : CCSRawStep source target) :
    (∃ witness, StepValid RelationEnv.empty ccsCalc source witness target) :=
  RigidArguments.includedStep profile rigidChannels (fixed_iff_raw.mpr step)

/-- On object processes, the reference steps of `ccsCalc` are the steps of its occurrence specification. -/
theorem reference_iff_raw {source target : Pattern} (admitted : domain source = true) :
    (∃ witness, StepValid RelationEnv.empty ccsCalc source witness target) ↔ CCSRawStep source target :=
  (RigidArguments.step_iff RelationEnv.empty profile rigidChannels
    (typed_of_domain admitted).1 (typed_of_domain admitted).2).symm.trans fixed_iff_raw

theorem admissible_of_typed {term : Pattern} (typed : HasType ccsCalc names [] term (.base "Proc"))
    (canonical : term.hasCanonicalBinderMetadata = true) (object : isObjectPattern term = true) :
    Admissible ccsCalc names [] (.base "Proc") term :=
  ⟨typed, canonical, object⟩

/-- **The block canonical form gives canonical forms** on object processes, in the typed reading. -/
theorem canonical : Canonical RelationEnv.empty ccsCalc canon domain reading where
  object admitted := (typed_of_domain admitted).2
  admitted_canon {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    obtain ⟨canonTyped, equivalent⟩ := canon_sound (block := ccsBlock) names_context typed
    unfold canon
    rw [ite_eq_left admitted]
    exact domain_of_typed canonTyped
      (by rw [← equationEquiv_isObject (block := ccsBlock) equivalent.toEquationEquiv]; exact object)
  invariant admitted equivalent := (domain_iff_of_equivalent equivalent).mp admitted
  stepsAdmitted {redex witness contractum} admitted _ valid _ := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    have raw := (reference_iff_raw (target := contractum) admitted).mp ⟨witness, valid⟩
    obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw typed object
    exact domain_of_typed steppedTyped steppedObject
  equivalent {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    obtain ⟨canonTyped, equivalent⟩ := canon_sound (block := ccsBlock) names_context typed
    unfold canon
    rw [ite_eq_left admitted]
    exact objectEquivalent_of_sortedEquiv RelationEnv.empty equivalent object
  same {first second} admitted equivalent := by
    have secondAdmitted := (domain_iff_of_equivalent equivalent).mp admitted
    unfold canon
    rw [ite_eq_left admitted, ite_eq_left secondAdmitted]
    exact canon_complete (block := ccsBlock) (typed_of_domain admitted).2 (equationEquiv_of_objectEquivalent equivalent)
  closed {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    unfold canon
    rw [ite_eq_left admitted]
    have before := typed.isWellScopedAt
    have after := (canon_sound (block := ccsBlock) names_context typed).1.isWellScopedAt
    simp only [List.length_nil] at before after
    rw [before, after]

/-- **Coherence for plain steps**: a step from any process equivalent to a canonical one is matched, up to canonical
form, by a step listed at it, wherever the fuel lists its steps. -/
theorem coherentPlain (fuel : ℕ) :
    CoherentPlain RelationEnv.empty ccsCalc fuel canon domain List.singleton reading :=
  coherentPlain_of_simulation canonical fun {redex witness contractum} _ admitted valid => by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    have raw := (reference_iff_raw admitted).mp ⟨witness, valid⟩
    obtain ⟨contractum', raw', same⟩ :=
      Mettapedia.Languages.ProcessCalculi.CCS.Steps.simulation names_context raw typed object
    obtain ⟨witness', valid'⟩ := of_raw raw'
    obtain ⟨canonTyped, canonEquivalent⟩ := canon_sound (block := ccsBlock) names_context typed
    have canonObject : isObjectPattern (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.canon ccsBlock redex) = true := by
      rw [← equationEquiv_isObject (block := ccsBlock) canonEquivalent.toEquationEquiv]
      exact object
    have contractumAdmitted : domain contractum = true := by
      obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw typed object
      exact domain_of_typed steppedTyped steppedObject
    have contractum'Admitted : domain contractum' = true := by
      obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw' canonTyped canonObject
      exact domain_of_typed steppedTyped steppedObject
    refine ⟨witness', contractum', ?_, ?_⟩
    · unfold canon
      rw [ite_eq_left admitted]
      exact valid'
    · unfold canon
      rw [ite_eq_left contractumAdmitted, ite_eq_left contractum'Admitted]
      exact same

/-- **CCS's canonical forms, as the front door takes them**: in the typed reading, coherent for plain steps. -/
def forms (fuel : ℕ) : CanonicalForms RelationEnv.empty ccsCalc fuel where
  reading := reading
  canon := canon
  domain := domain
  canonical := canonical
  labels := plainLabel
  coherent := CoherentPlain.on (coherentPlain fuel)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSForms
