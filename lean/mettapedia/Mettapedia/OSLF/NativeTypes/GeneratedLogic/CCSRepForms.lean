module

public import Mettapedia.OSLF.MeTTaIL.RigidSorts
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.TypedReadingDomain
public import Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationObjects
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Certificates

/-!
# Canonical forms for CCS with replication

`ccsRepCalc`'s static theory is its bag and the multisets of its sums together with ν of inaction, exchange of
restrictions, scope extrusion, the empty sum and the laws of replication. Its canonical form (the replication theory's
at CCS's blocks) decides that theory on object processes, and here it becomes the canonical forms the front door
takes, in the typed reading (`reading`: each law between two object terms of one sort, their free variables names of
the name sort):

- **The domain**: object processes with no free bound variable, their free variables names. A typed object has one
  sort (`sort_unique`), so the reading relates the domain only to the domain.
- **Equivalent to the canonical form, through processes**: soundness gives a chain of laws, and every chain of laws
  between object processes runs through object processes (`objectEquivalent_of_equationEquiv`).
- **Same canonical form**: completeness, since the typed reading is part of the static theory.
- **Coherent for plain steps**: a step of a process is matched by a step of a presentation of its canonical form, an
  unfolding of its replicated components, to a contractum with the same canonical form
  (`ReplicatedSteps.presented`). Every presentation is a process with that canonical form.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSRepForms

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (Admissible)
open Mettapedia.Languages.ProcessCalculi.CCS (CCSRawStep)
open Mettapedia.Languages.ProcessCalculi.CCS.Replicated (ccsRepCalc ccsRepBlock ccsRepReplicationLanguage
  ccsRepBlockSignature)
open Mettapedia.Languages.ProcessCalculi.CCS.Blocks (ccsBlock)
open Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps (typed_of_raw)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (BaseContext SortedEquiv ProcEquiv canonR canonR_sound
  canonR_complete equationStep_iff_replication restrictionsBind_of_typed isObject_canonR
  replicationPresentations replicationPresentations_admitted ObjectChain objectChain_of_equationEquiv)

/-- **The reading of CCS with replication**: the typed reading, each law between two object terms of one sort whose
free variables are names of the name sort; the rules by the reference relation. -/
def reading : LanguageReading := { equations := .typed .raw .empty .sorts (some "Name") }

/-- The context of the free names. -/
abbrev names : FreeTypeContext := EquationReading.nameContext (some "Name")

theorem names_context : BaseContext names [] :=
  ⟨fun _ _ found => ⟨"Name", by simpa [names, EquationReading.nameContext] using found.symm⟩,
    fun _ member => by simp at member⟩

/-- **Object processes with no free bound variable**, their free variables names. Typing reads no binder display
name, and neither does the domain. -/
def domain (term : Pattern) : Bool :=
  checkHasType ccsRepCalc names [] term (.base "Proc") && isObjectPattern term && checkScopeSafeAt 0 term

/-- **The canonical form**: the canonical form with replication on the domain, the term itself elsewhere. -/
def canon (term : Pattern) : Pattern :=
  if domain term then canonR ccsRepBlock term else term

/-- **The presentations of a state**: its unfoldings within the presentation depth of its canonical block, the
redexes having two parts. -/
def presentations (state : Pattern) : List Pattern := replicationPresentations ccsRepBlock 2 state

theorem typed_of_domain {term : Pattern} (admitted : domain term = true) :
    HasType ccsRepCalc names [] term (.base "Proc") ∧ isObjectPattern term = true := by
  simp only [domain, Bool.and_eq_true] at admitted
  exact ⟨(checkHasType_eq_true_iff admitted.1.2).mp admitted.1.1, admitted.1.2⟩

theorem domain_of_typed {term : Pattern} (typed : HasType ccsRepCalc names [] term (.base "Proc"))
    (object : isObjectPattern term = true) : domain term = true := by
  simp only [domain, Bool.and_eq_true]
  exact ⟨⟨(checkHasType_eq_true_iff object).mpr typed, object⟩, by simpa [checkScopeSafeAt] using typed.isWellScopedAt⟩

/-- **A typed object has one sort**: a free name has the name sort, and a constructor makes terms of its own sort. -/
theorem sort_unique {term : Pattern} {first second : String} (firstTyped : HasType ccsRepCalc names [] term (.base first))
    (secondTyped : HasType ccsRepCalc names [] term (.base second)) (object : isObjectPattern term = true) :
    first = second := by
  refine object_base_sort_unique ?_ ?_ firstTyped secondTyped object
  · intro _ _ member member' label
    exact congrArg GrammarRule.category (ccsRepBlockSignature.rule_eq_of_label member member' label)
  · intro _ _ _ _ _ left right
    exact (ccsRepBlockSignature.bag_members left).2.1.trans (ccsRepBlockSignature.bag_members right).2.1.symm

private theorem typedDomain : TypedReadingDomain ccsRepCalc (some "Name") "Proc"
    (fun term => domain term = true) where
  typed := fun {_} accepted => (typed_of_domain accepted).1
  ofTyped := @domain_of_typed
  sortUnique := @sort_unique

/-- **A step of the reading relates the domain only to the domain**, both ways. -/
theorem domain_iff_of_step {relEnv : RelationEnv} {first second : Pattern}
    (step : ObjectStep relEnv ccsRepCalc reading first second) : domain first = true ↔ domain second = true := by
  exact typedDomain.step_iff step

theorem domain_iff_of_equivalent {relEnv : RelationEnv} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv ccsRepCalc reading first second) : domain first = true ↔ domain second = true := by
  exact typedDomain.equivalent_iff equivalent

/-- **A chain of laws through object processes is an equivalence of the reading.** -/
theorem objectEquivalent_of_objectChain (relEnv : RelationEnv) {first second : Pattern}
    (chain : ObjectChain ccsRepCalc names [] (.base "Proc") first second) :
    ObjectEquivalent relEnv ccsRepCalc reading first second := by
  refine Relation.EqvGen.mono ?_ _ _ chain
  intro _ _ edge
  obtain ⟨step, firstObject, secondObject⟩ := edge
  exact objectStep_of_typed_base ⟨⟨firstObject, step.firstTyped, by simp⟩, ⟨secondObject, step.secondTyped, by simp⟩,
    disciplinedStep_raw_iff.mpr ((equationStep_iff_replication (block := ccsRepBlock) relEnv _).mpr step.step)⟩

/-- **Equivalent object processes are equivalent in the reading**: a chain of laws between them, read through its
object reading, passes through object processes only. -/
theorem objectEquivalent_of_equationEquiv (relEnv : RelationEnv) {first second : Pattern}
    (firstTyped : HasType ccsRepCalc names [] first (.base "Proc"))
    (secondTyped : HasType ccsRepCalc names [] second (.base "Proc"))
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (equivalent : EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc first second) :
    ObjectEquivalent relEnv ccsRepCalc reading first second :=
  objectEquivalent_of_objectChain relEnv (objectChain_of_equationEquiv (block := ccsRepBlock) names_context firstTyped
    secondTyped firstObject secondObject equivalent)

/-- **Every reading's equivalence is part of the static theory.** -/
theorem equationEquiv_of_objectEquivalent {relEnv : RelationEnv} {anyReading : LanguageReading} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv ccsRepCalc anyReading first second) :
    EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc first second :=
  Relation.EqvGen.mono (fun _ _ step => (equationStep_iff_replication (block := ccsRepBlock) relEnv _).mp step) _ _
    equivalent.equivalent

theorem profile : ReferenceProfile ccsRepCalc := profile_of_aligned (by decide)

private theorem rigidChannels : RigidArguments.supported ccsRepCalc ["Name"] := by decide

private theorem fixed_iff_raw {source target : Pattern} :
    Fixed.Step RelationEnv.empty ccsRepCalc source target ↔ CCSRawStep source target :=
  (contextualStep_iff_step RelationEnv.empty ccsRepCalc profile).symm.trans
    (Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps.step_iff_raw source target)

theorem of_raw {source target : Pattern} (step : CCSRawStep source target) :
    (∃ witness, StepValid RelationEnv.empty ccsRepCalc source witness target) :=
  RigidArguments.includedStep profile rigidChannels (fixed_iff_raw.mpr step)

/-- On object processes, the reference steps of `ccsRepCalc` are the steps of its occurrence specification. -/
theorem step_iff_raw {source target : Pattern} (admitted : domain source = true) :
    (∃ witness, StepValid RelationEnv.empty ccsRepCalc source witness target) ↔ CCSRawStep source target :=
  (RigidArguments.step_iff RelationEnv.empty profile rigidChannels
    (typed_of_domain admitted).1 (typed_of_domain admitted).2).symm.trans fixed_iff_raw

theorem admissible_of_typed {term : Pattern} (typed : HasType ccsRepCalc names [] term (.base "Proc"))
    (canonical : term.hasCanonicalBinderMetadata = true) (object : isObjectPattern term = true) :
    Admissible ccsRepCalc names [] (.base "Proc") term :=
  ⟨typed, canonical, object⟩

/-- **The canonical form with replication gives canonical forms** on closed object processes, in the typed
reading. -/
theorem canonical : Canonical RelationEnv.empty ccsRepCalc canon domain reading where
  object admitted := (typed_of_domain admitted).2
  admitted_canon {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    unfold canon
    rw [ite_eq_left admitted]
    exact domain_of_typed (canonR_sound (block := ccsRepBlock) names_context typed).1
      (isObject_canonR (block := ccsRepBlock) object)
  invariant admitted equivalent := (domain_iff_of_equivalent equivalent).mp admitted
  stepsAdmitted {redex witness contractum} admitted _ valid _ := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    have raw := (step_iff_raw (target := contractum) admitted).mp ⟨witness, valid⟩
    obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw typed object
    exact domain_of_typed steppedTyped steppedObject
  equivalent {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    obtain ⟨canonTyped, equivalent⟩ := canonR_sound (block := ccsRepBlock) names_context typed
    unfold canon
    rw [ite_eq_left admitted]
    exact objectEquivalent_of_equationEquiv RelationEnv.empty typed canonTyped object
      (isObject_canonR (block := ccsRepBlock) object) equivalent.toEquationEquiv
  same {first second} admitted equivalent := by
    have secondAdmitted := (domain_iff_of_equivalent equivalent).mp admitted
    obtain ⟨firstTyped, firstObject⟩ := typed_of_domain admitted
    obtain ⟨-, secondObject⟩ := typed_of_domain secondAdmitted
    unfold canon
    rw [ite_eq_left admitted, ite_eq_left secondAdmitted]
    exact canonR_complete (block := ccsRepBlock) firstObject secondObject
      (restrictionsBind_of_typed (block := ccsRepBlock) first firstTyped) (equationEquiv_of_objectEquivalent equivalent)
  closed {term} admitted := by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    unfold canon
    rw [ite_eq_left admitted]
    have before := typed.isWellScopedAt
    have after := (canonR_sound (block := ccsRepBlock) names_context typed).1.isWellScopedAt
    simp only [List.length_nil] at before after
    rw [before, after]

/-- **A presentation of a process's canonical form is a process with that canonical form.** -/
theorem presentation_process {state shown : Pattern} (stateIn : domain state = true)
    (presented : shown ∈ presentations (canon state)) : domain shown = true ∧ canon shown = canon state := by
  obtain ⟨typed, object⟩ := typed_of_domain stateIn
  obtain ⟨canonTyped, canonEquivalent⟩ := canonR_sound (block := ccsRepBlock) names_context typed
  have canonObject := isObject_canonR (block := ccsRepBlock) object
  unfold canon at presented ⊢
  rw [ite_eq_left stateIn] at presented ⊢
  obtain ⟨shownTyped, shownObject, shownCanon⟩ :=
    replicationPresentations_admitted (block := ccsRepBlock) names_context canonTyped canonObject 2 shown presented
  have shownIn := domain_of_typed shownTyped shownObject
  refine ⟨shownIn, ?_⟩
  rw [ite_eq_left shownIn, shownCanon]
  exact canonR_complete (block := ccsRepBlock) (base := engineBasePremises RelationEnv.empty) canonObject object
    (restrictionsBind_of_typed (block := ccsRepBlock) _ canonTyped)
    (Relation.EqvGen.symm _ _ canonEquivalent.toEquationEquiv)

/-- **Coherence for plain steps**: a step from any process equivalent to a canonical one is matched, up to canonical
form, by a step listed at a presentation of it, wherever the fuel lists their steps. -/
theorem coherentPlain (fuel : ℕ) :
    CoherentPlain RelationEnv.empty ccsRepCalc fuel canon domain presentations reading :=
  coherentPlain_of_presented_simulation canonical fun {redex witness contractum} _ admitted valid => by
    obtain ⟨typed, object⟩ := typed_of_domain admitted
    have raw := (step_iff_raw admitted).mp ⟨witness, valid⟩
    obtain ⟨shown, presented, contractum', raw', equivalent⟩ :=
      Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps.presented names_context raw typed object
    obtain ⟨witness', valid'⟩ := of_raw raw'
    obtain ⟨shownTyped, shownObject, -⟩ :=
      replicationPresentations_admitted (block := ccsRepBlock) names_context
        (canonR_sound (block := ccsRepBlock) names_context typed).1 (isObject_canonR (block := ccsRepBlock) object) 2 shown
        presented
    have contractumAdmitted : domain contractum = true := by
      obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw typed object
      exact domain_of_typed steppedTyped steppedObject
    have contractum'Admitted : domain contractum' = true := by
      obtain ⟨steppedTyped, steppedObject⟩ := typed_of_raw raw' shownTyped shownObject
      exact domain_of_typed steppedTyped steppedObject
    refine ⟨shown, ?_, witness', contractum', valid', ?_⟩
    · unfold canon presentations
      rw [ite_eq_left admitted]
      exact presented
    · unfold canon
      rw [ite_eq_left contractum'Admitted, ite_eq_left contractumAdmitted]
      exact canonR_complete (block := ccsRepBlock) (typed_of_domain contractum'Admitted).2
        (typed_of_domain contractumAdmitted).2
        (restrictionsBind_of_typed (block := ccsRepBlock) _ (typed_of_domain contractum'Admitted).1) equivalent

/-- **The canonical forms of CCS with replication, as the front door takes them**: in the typed reading, with the
unfoldings of replicated components as the presentations of a state, coherent for plain steps. -/
def forms (fuel : ℕ) : CanonicalForms RelationEnv.empty ccsRepCalc fuel where
  reading := reading
  canon := canon
  domain := domain
  canonical := canonical
  presentations := presentations
  labels := plainLabel
  coherent := CoherentPlain.on (coherentPlain fuel)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSRepForms
