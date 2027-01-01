module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
public import Mettapedia.OSLF.NativeTypes.Instances.Rho.TypedEquations
public import Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical

/-!
# ρ through canonical forms, in its own reading

ρ is read with its equations as the typed judgment between closed terms of a sort that keep its scope policy (a
quotation seals what it quotes), and its rules through its reflection profile: matching modulo canonical names and
semantic substitution (`reading`). In this reading:

- **The admitted processes are ρ's closed carrier** (`domain`, `admitted_iff`): closed processes, sealed. The
  carrier is closed under the equivalence, since a step of the typed judgment between terms of one sort keeps the
  sort, which a process determines (`invariant`), and under ρ's steps (`stepsAdmitted`).
- **Canonicalization gives canonical forms on the carrier** (`canonical`): every admitted process is equivalent to its
  canonical form through sealed processes, and equivalent terms have one canonical form.
- **The forms are coherent for plain steps at all positive fuels** (`coherentPlainAt`): a step from any process equivalent to a
  canonical one is matched, up to canonical form, by a communication at the top of the canonical bag. This is the
  completeness of ρ's canonical stepper.

So the front door decides ρ's behavioural formulas over closed canonical regions (`forms`), and its verdicts are
about ρ's own semantics. The executable orders parallel components by their prefix-free serializations
(`lexCanon`). This keeps the same equivalence classes as the library's numeric encoding (`lexCanon_eq_iff`) and the
same typed, sealed domain (`admitted_lexCanon`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Rho

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.ScopedPattern (binderSafeAt isWellScopedAt_of_binderSafeAt)
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax (ProcWellSorted FreeSortContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.ReflectionExtension (rhoReflectionProfile)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefCanonicalSection
  (canonicalize_proc_hasSort canonicalize_name_hasSort canonicalize_isObjectPattern
    canonicalize_hasCanonicalBinderMetadata canonicalize_hasCanonicalBinderMetadata_iff)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedContextualStep
  (RhoStep RhoStepAt rhoRuleInterpretation rhoBasePremises rhoStep_preserves_closed rhoComm_match_shape
    rhoParCong_match_shape)
open Mettapedia.OSLF.NativeTypes.Instances.Rho.TypedEquations
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)

/-! ## ρ's reading -/

/-- **ρ's reading**: its equations as the typed judgment between closed terms of an element type (a sort, or the type
of a constructor's parameter) that keep its scope policy; its rules through its reflection profile. -/
def reading : LanguageReading where
  equations := .typed .raw rhoReflectionProfile .elements none
  rules := .interpreted rhoRuleInterpretation rhoBasePremises

/-! ## ρ's elements -/

/-- **The admitted processes**: ρ's closed carrier. -/
abbrev process : Pattern → Bool := Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.admit

/-- **The admitted names**: closed names, sealed. -/
def name (term : Pattern) : Bool :=
  checkOpenPatternWellSorted rhoCalc FreeTypeContext.empty [] TypeExpr.name term && binderSafeAt "NQuote" 0 term

/-- **The admitted continuations**: abstractions of a process over one name, sealed, with no binder name. -/
def continuation : Pattern → Bool
  | .lambda none body =>
    checkOpenPatternWellSorted rhoCalc FreeTypeContext.empty [TypeExpr.name] TypeExpr.proc body &&
      binderSafeAt "NQuote" 1 body
  | _ => false

/-- **ρ's admitted elements**: its closed processes, names and input continuations, sealed. -/
def domain (term : Pattern) : Bool :=
  process term || name term || continuation term

/-- **An admitted process** is a closed object of sort `Proc`, sealed, without binder display names: ρ's carrier is
canonical, and typing reads no display name. -/
theorem process_iff {term : Pattern} :
    process term = true ↔
      HasSort rhoCalc FreeTypeContext.empty [] term "Proc" ∧ isObjectPattern term = true ∧ Sealed 0 term ∧
        term.hasCanonicalBinderMetadata = true := by
  simp only [process, Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.admit, Bool.and_eq_true,
    checkOpenPatternWellSorted_eq_true_iff, OpenPatternWellSorted]
  constructor
  · rintro ⟨⟨typed, canonical, object, -⟩, sealed⟩
    exact ⟨typed, object, sealed, canonical⟩
  · rintro ⟨typed, object, sealed, canonical⟩
    exact ⟨⟨typed, canonical, object, isWellScopedAt_of_binderSafeAt "NQuote" sealed⟩, sealed⟩

/-- **An admitted name** is a closed object of sort `Name`, sealed, without binder display names. -/
theorem name_iff {term : Pattern} :
    name term = true ↔
      HasSort rhoCalc FreeTypeContext.empty [] term "Name" ∧ isObjectPattern term = true ∧ Sealed 0 term ∧
        term.hasCanonicalBinderMetadata = true := by
  simp only [name, Bool.and_eq_true, checkOpenPatternWellSorted_eq_true_iff, OpenPatternWellSorted]
  constructor
  · rintro ⟨⟨typed, canonical, object, -⟩, sealed⟩
    exact ⟨typed, object, sealed, canonical⟩
  · rintro ⟨typed, object, sealed, canonical⟩
    exact ⟨⟨typed, canonical, object, isWellScopedAt_of_binderSafeAt "NQuote" sealed⟩, sealed⟩

/-- **An admitted continuation** abstracts a formed process without binder display names over one name. -/
theorem continuation_lambda_iff {body : Pattern} :
    continuation (.lambda none body) = true ↔
      Good FreeTypeContext.empty [TypeExpr.name] 1 body ∧ body.hasCanonicalBinderMetadata = true := by
  simp only [continuation, Bool.and_eq_true, checkOpenPatternWellSorted_eq_true_iff, OpenPatternWellSorted]
  constructor
  · rintro ⟨⟨typed, canonical, object, -⟩, sealed⟩
    exact ⟨⟨object, typed, sealed⟩, canonical⟩
  · rintro ⟨⟨object, typed, sealed⟩, canonical⟩
    exact ⟨⟨typed, canonical, object, isWellScopedAt_of_binderSafeAt "NQuote" sealed⟩, sealed⟩

theorem continuation_cases {term : Pattern} (admitted : continuation term = true) :
    ∃ body, term = .lambda none body ∧ Good FreeTypeContext.empty [TypeExpr.name] 1 body ∧
      body.hasCanonicalBinderMetadata = true := by
  match term, admitted with
  | .lambda none body, admitted => exact ⟨body, rfl, continuation_lambda_iff.mp admitted⟩

/-- A lambda has no sort. -/
theorem not_hasSort_lambda {free : FreeTypeContext} {bound : List TypeExpr} {binder : Option String}
    {body : Pattern} {sort : String} : ¬ HasSort rhoCalc free bound (.lambda binder body) sort := by
  intro typed
  change HasType rhoCalc free bound (.lambda binder body) (.base sort) at typed
  generalize typeEquality : TypeExpr.base sort = type at typed
  generalize patternEquality : Pattern.lambda binder body = pattern at typed
  cases typed <;> first | (cases patternEquality; done) | cases typeEquality

/-- **A term formed at the type of input continuations abstracts a formed process over one name.** -/
theorem lambda_of_arrow {term : Pattern}
    (formed : Formed rhoCalc FreeTypeContext.empty [] (.arrow TypeExpr.name TypeExpr.proc) (Sealed 0) term) :
    ∃ binder body, term = .lambda binder body ∧ Good FreeTypeContext.empty [TypeExpr.name] 1 body := by
  obtain ⟨object, typed, sealed⟩ := formed
  generalize typeEquality : TypeExpr.arrow TypeExpr.name TypeExpr.proc = type at typed
  cases typed with
  | lambda bodyTyped =>
    cases typeEquality
    exact ⟨_, _, rfl, by simpa [isObjectPattern] using object, bodyTyped, by simpa [Sealed, binderSafeAt] using sealed⟩
  | bvar lookup => simp at lookup
  | fvar lookup => simp [FreeTypeContext.empty] at lookup
  | subst => simp [isObjectPattern] at object
  | multiLambda => cases typeEquality
  | constructor => cases typeEquality
  | collection => cases typeEquality
  | collectionConstructor => cases typeEquality

/-- An admitted continuation is formed at the type of input continuations. -/
theorem formed_of_continuation {term : Pattern} (admitted : continuation term = true) :
    Formed rhoCalc FreeTypeContext.empty [] (.arrow TypeExpr.name TypeExpr.proc) (Sealed 0) term := by
  obtain ⟨body, rfl, good, -⟩ := continuation_cases admitted
  exact ⟨by simpa [isObjectPattern] using good.object, .lambda good.typed,
    by simpa [Sealed, binderSafeAt] using good.formed⟩

/-- **A collection of ρ with a sort is a process**: only the parallel constructor is a bare collection. -/
theorem collection_sort {free : FreeTypeContext} {bound : List TypeExpr} {kind : CollType} {elements : List Pattern}
    {rest : Option String} {sort : String} (typed : HasSort rhoCalc free bound (.collection kind elements rest) sort) :
    sort = "Proc" ∧ kind = .hashBag := by
  change HasType rhoCalc free bound (.collection kind elements rest) (.base sort) at typed
  generalize typeEquality : TypeExpr.base sort = type at typed
  generalize patternEquality : Pattern.collection kind elements rest = pattern at typed
  cases typed with
  | collectionConstructor member shape =>
    cases typeEquality
    cases patternEquality
    simp only [rhoCalc, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [GrammarRule.bareParams, TypeExpr.proc, TypeExpr.name, TypeExpr.baseType, TypeExpr.bag]
  | _ => first | (cases patternEquality; done) | cases typeEquality

/-- **An admitted collection is a parallel bag of processes.** -/
theorem process_of_collection {kind : CollType} {elements : List Pattern} {rest : Option String}
    (admitted : domain (.collection kind elements rest) = true) :
    process (.collection kind elements rest) = true ∧ kind = .hashBag ∧ rest = none := by
  simp only [domain, Bool.or_eq_true] at admitted
  rcases admitted with (admitted | admitted) | admitted
  · obtain ⟨typed, object, -⟩ := process_iff.mp admitted
    simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    exact ⟨admitted, (collection_sort typed).2, object.1⟩
  · obtain ⟨typed, -, -⟩ := name_iff.mp admitted
    exact absurd (collection_sort typed).1 (by decide)
  · simp [continuation] at admitted

theorem domain_of_process {term : Pattern} (admitted : process term = true) : domain term = true := by
  simp [domain, admitted]

/-- **An admitted element is formed, sealed, at one of ρ's element types.** -/
theorem formed_of_domain {term : Pattern} (admitted : domain term = true) :
    Formed rhoCalc FreeTypeContext.empty [] TypeExpr.proc (Sealed 0) term ∨
      Formed rhoCalc FreeTypeContext.empty [] TypeExpr.name (Sealed 0) term ∨
      Formed rhoCalc FreeTypeContext.empty [] (.arrow TypeExpr.name TypeExpr.proc) (Sealed 0) term := by
  simp only [domain, Bool.or_eq_true] at admitted
  rcases admitted with (admitted | admitted) | admitted
  · obtain ⟨typed, object, sealed, -⟩ := process_iff.mp admitted
    exact Or.inl ⟨object, typed, sealed⟩
  · obtain ⟨typed, object, sealed, -⟩ := name_iff.mp admitted
    exact Or.inr (Or.inl ⟨object, typed, sealed⟩)
  · exact Or.inr (Or.inr (formed_of_continuation admitted))

theorem sealed_iff_scopeSafe {term : Pattern} :
    Sealed 0 term ↔ Mettapedia.GSLT.LanguageDef.ReflectiveWellSorted.ReflectiveScopeSafeAt rhoReflectionProfile 0 term :=
  (Mettapedia.Languages.ProcessCalculi.RhoCalculus.ClosedCarrierAgreement.rho_scopeSafe_iff term).symm

/-- An admitted process in the form ρ's step theory reads. -/
theorem procWellSorted_of_process {term : Pattern} (admitted : process term = true) :
    ProcWellSorted rhoReflectivePresentation
      FreeSortContext.empty [] term ∧ binderSafeAt "NQuote" 0 term = true :=
  (Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefRewriteSystem.rhoClosedTermWellSorted_process_iff
    term).mp ((Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.admit_exact term).mp admitted)

theorem process_of_procWellSorted {term : Pattern}
    (typed : ProcWellSorted rhoReflectivePresentation
      FreeSortContext.empty [] term) (sealed : binderSafeAt "NQuote" 0 term = true) : process term = true :=
  (Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.admit_exact term).mpr
    ((Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefRewriteSystem.rhoClosedTermWellSorted_process_iff
      term).mpr ⟨typed, sealed⟩)

/-- Canonicalization keeps a binder. -/
theorem canonicalize_lambda (binder : Option String) (body : Pattern) :
    canonicalize (.lambda binder body) = .lambda binder (canonicalize body) := by
  simp [canonicalize]

/-! ## The elements under the equivalence -/

/-- **ρ's judgment types**: its sorts, bags of processes, and the type of input continuations. -/
theorem judged_cases {type : TypeExpr} (judged : JudgmentTypes.elements.Admits rhoCalc type) :
    (∃ sort, type = .base sort) ∨ type = .collection .hashBag TypeExpr.proc ∨
      type = .arrow TypeExpr.name TypeExpr.proc := by
  rcases judged with base | ⟨rule, member, param, paramMember, typeOf⟩
  · exact Or.inl base
  · simp only [rhoCalc, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at paramMember <;>
      (rcases paramMember with rfl | rfl) <;>
      simp [parameterType?, TypeExpr.funType] at typeOf <;> subst typeOf <;>
      simp [TypeExpr.proc, TypeExpr.name, TypeExpr.baseType, TypeExpr.bag]

/-- The judgment type of processes. -/
theorem judged_proc : JudgmentTypes.elements.Admits rhoCalc TypeExpr.proc := Or.inl ⟨"Proc", rfl⟩

/-- The judgment type of names. -/
theorem judged_name : JudgmentTypes.elements.Admits rhoCalc TypeExpr.name := Or.inl ⟨"Name", rfl⟩

/-- The judgment type of input continuations. -/
theorem judged_continuation : JudgmentTypes.elements.Admits rhoCalc (.arrow TypeExpr.name TypeExpr.proc) :=
  Or.inr (by decide)

variable {relEnv : RelationEnv}

/-- **Equivalent terms have one canonical form**, in every reading. -/
theorem canonicalize_eq_of_objectEquivalent {anyReading : LanguageReading} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv rhoCalc anyReading first second) :
    canonicalize first = canonicalize second :=
  canonicalize_eq_of_equivalent (rhoCalc_linear.iff_onePass.mpr equivalent.equivalent)

/-- **A step of ρ's equivalence is between terms formed, sealed, at one judgment type.** -/
theorem step_formed {first second : Pattern} (step : ObjectStep relEnv rhoCalc reading first second) :
    ∃ type, ((∃ sort, type = .base sort) ∨ type = .collection .hashBag TypeExpr.proc ∨
        type = .arrow TypeExpr.name TypeExpr.proc) ∧
      Formed rhoCalc FreeTypeContext.empty [] type (Sealed 0) first ∧
      Formed rhoCalc FreeTypeContext.empty [] type (Sealed 0) second := by
  obtain ⟨-, -, type, judged, firstFormed, secondFormed, -⟩ := step
  exact ⟨type, judged_cases judged, ⟨firstFormed.object, firstFormed.typed, sealed_iff_scopeSafe.mpr firstFormed.formed⟩,
    ⟨secondFormed.object, secondFormed.typed, sealed_iff_scopeSafe.mpr secondFormed.formed⟩⟩

/-- A term formed as a bag of processes is a parallel bag. -/
theorem bag_of_formed {term : Pattern}
    (formed : Formed rhoCalc FreeTypeContext.empty [] (.collection .hashBag TypeExpr.proc) (Sealed 0) term) :
    ∃ elements, term = .collection .hashBag elements none := by
  obtain ⟨object, typed, -⟩ := formed
  generalize typeEquality : TypeExpr.collection .hashBag TypeExpr.proc = type at typed
  cases typed with
  | collection elementsTyped =>
    cases typeEquality
    rename_i elements rest
    simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    obtain ⟨rfl, -⟩ := object
    exact ⟨elements, rfl⟩
  | bvar lookup => simp at lookup
  | fvar lookup => simp [FreeTypeContext.empty] at lookup
  | subst => simp [isObjectPattern] at object
  | lambda => cases typeEquality
  | multiLambda => cases typeEquality
  | constructor => cases typeEquality
  | collectionConstructor => cases typeEquality

/-- A term formed as a bag of processes, without binder display names, is a process. -/
theorem process_of_bag {term : Pattern}
    (formed : Formed rhoCalc FreeTypeContext.empty [] (.collection .hashBag TypeExpr.proc) (Sealed 0) term)
    (canonical : term.hasCanonicalBinderMetadata = true) :
    process term = true ∧ ∃ elements, term = .collection .hashBag elements none := by
  obtain ⟨object, typed, sealed⟩ := formed
  generalize typeEquality : TypeExpr.collection .hashBag TypeExpr.proc = type at typed
  cases typed with
  | collection elementsTyped =>
    cases typeEquality
    rename_i elements rest
    simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    obtain ⟨rfl, objects⟩ := object
    have good := bag_good (good_of_elements elementsTyped objects (sealed_collection.mp sealed))
    exact ⟨process_iff.mpr ⟨good.typed, good.object, good.formed, canonical⟩, elements, rfl⟩
  | bvar lookup => simp at lookup
  | fvar lookup => simp [FreeTypeContext.empty] at lookup
  | subst => simp [isObjectPattern] at object
  | lambda => cases typeEquality
  | multiLambda => cases typeEquality
  | constructor => cases typeEquality
  | collectionConstructor => cases typeEquality

/-- A process is not a name. -/
theorem not_name_of_process {term : Pattern} (admitted : process term = true) : name term = false := by
  cases nameAdmitted : name term
  · rfl
  · obtain ⟨processTyped, object, -⟩ := process_iff.mp admitted
    obtain ⟨nameTyped, -, -⟩ := name_iff.mp nameAdmitted
    exact absurd (sort_unique object processTyped nameTyped) (by decide)

/-- A continuation has no sort. -/
theorem not_sorted_of_lambda {binder : Option String} {body : Pattern} :
    process (.lambda binder body) = false ∧ name (.lambda binder body) = false := by
  constructor
  · cases admitted : process (.lambda binder body)
    · rfl
    · exact absurd (process_iff.mp admitted).1 not_hasSort_lambda
  · cases admitted : name (.lambda binder body)
    · rfl
    · exact absurd (name_iff.mp admitted).1 not_hasSort_lambda

/-- A term with a sort is no continuation. -/
theorem not_continuation_of_sorted {term : Pattern} {sort : String}
    (typed : HasSort rhoCalc FreeTypeContext.empty [] term sort) : continuation term = false := by
  cases admitted : continuation term
  · rfl
  · obtain ⟨body, rfl, -, -⟩ := continuation_cases admitted
    exact absurd typed not_hasSort_lambda

/-- **A step of ρ's equivalence keeps each kind of element, both ways**: processes, names and continuations. -/
theorem kinds_of_step {first second : Pattern} (step : ObjectStep relEnv rhoCalc reading first second) :
    (process first = true ↔ process second = true) ∧ (name first = true ↔ name second = true) ∧
      (continuation first = true ↔ continuation second = true) := by
  have same := canonicalize_eq_of_objectEquivalent (Relation.EqvGen.rel _ _ step)
  -- equivalent terms have one canonical form, and a canonical form carries the display names of its term
  have sameCanonical : first.hasCanonicalBinderMetadata = true ↔ second.hasCanonicalBinderMetadata = true := by
    rw [← canonicalize_hasCanonicalBinderMetadata_iff, same, canonicalize_hasCanonicalBinderMetadata_iff]
  obtain ⟨type, kind, firstFormed, secondFormed⟩ := step_formed step
  rcases kind with ⟨sort, rfl⟩ | rfl | rfl
  · have sorted : ∀ {one other : Pattern} {target : String},
        Formed rhoCalc FreeTypeContext.empty [] (.base sort) (Sealed 0) one →
        Formed rhoCalc FreeTypeContext.empty [] (.base sort) (Sealed 0) other →
        (one.hasCanonicalBinderMetadata = true → other.hasCanonicalBinderMetadata = true) →
        (HasSort rhoCalc FreeTypeContext.empty [] one target ∧ isObjectPattern one = true ∧ Sealed 0 one ∧
          one.hasCanonicalBinderMetadata = true) →
        HasSort rhoCalc FreeTypeContext.empty [] other target ∧ isObjectPattern other = true ∧ Sealed 0 other ∧
          other.hasCanonicalBinderMetadata = true := by
      rintro one other target oneFormed otherFormed transfer ⟨typed, object, -, canonical⟩
      have equal := sort_unique object oneFormed.typed typed
      subst equal
      exact ⟨otherFormed.typed, otherFormed.object, otherFormed.formed, transfer canonical⟩
    refine ⟨⟨fun admitted => process_iff.mpr (sorted firstFormed secondFormed sameCanonical.mp
          (process_iff.mp admitted)),
        fun admitted => process_iff.mpr (sorted secondFormed firstFormed sameCanonical.mpr
          (process_iff.mp admitted))⟩,
      ⟨fun admitted => name_iff.mpr (sorted firstFormed secondFormed sameCanonical.mp (name_iff.mp admitted)),
        fun admitted => name_iff.mpr (sorted secondFormed firstFormed sameCanonical.mpr (name_iff.mp admitted))⟩,
      ?_⟩
    rw [not_continuation_of_sorted firstFormed.typed, not_continuation_of_sorted secondFormed.typed]
  · have bagProcess : ∀ {one : Pattern},
        Formed rhoCalc FreeTypeContext.empty [] (.collection .hashBag TypeExpr.proc) (Sealed 0) one →
        (process one = true ↔ one.hasCanonicalBinderMetadata = true) := fun formed =>
      ⟨fun admitted => (process_iff.mp admitted).2.2.2, fun canonical => (process_of_bag formed canonical).1⟩
    have processes : process first = true ↔ process second = true :=
      (bagProcess firstFormed).trans (sameCanonical.trans (bagProcess secondFormed).symm)
    obtain ⟨firstElements, rfl⟩ := bag_of_formed firstFormed
    obtain ⟨secondElements, rfl⟩ := bag_of_formed secondFormed
    have noName : ∀ {elements : List Pattern}, name (.collection .hashBag elements none) = false := by
      intro elements
      cases admitted : name (.collection .hashBag elements none)
      · rfl
      · exact absurd (collection_sort (name_iff.mp admitted).1).1 (by decide)
    refine ⟨processes, ?_, ?_⟩
    · rw [noName, noName]
    · simp [continuation]
  · obtain ⟨firstBinder, firstBody, rfl, firstGood⟩ := lambda_of_arrow firstFormed
    obtain ⟨secondBinder, secondBody, rfl, secondGood⟩ := lambda_of_arrow secondFormed
    rw [canonicalize_lambda, canonicalize_lambda] at same
    obtain ⟨rfl, -⟩ := Pattern.lambda.inj same
    refine ⟨?_, ?_, ?_⟩
    · rw [not_sorted_of_lambda.1, not_sorted_of_lambda.1]
    · rw [not_sorted_of_lambda.2, not_sorted_of_lambda.2]
    · cases firstBinder with
      | none =>
          have bodies : firstBody.hasCanonicalBinderMetadata = true ↔
              secondBody.hasCanonicalBinderMetadata = true := by
            simpa [Pattern.hasCanonicalBinderMetadata] using sameCanonical
          exact ⟨fun admitted => continuation_lambda_iff.mpr
              ⟨secondGood, bodies.mp (continuation_lambda_iff.mp admitted).2⟩,
            fun admitted => continuation_lambda_iff.mpr
              ⟨firstGood, bodies.mpr (continuation_lambda_iff.mp admitted).2⟩⟩
      | some _ => simp [continuation]

theorem kinds_of_equivalent {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv rhoCalc reading first second) :
    (process first = true ↔ process second = true) ∧ (name first = true ↔ name second = true) ∧
      (continuation first = true ↔ continuation second = true) := by
  induction equivalent with
  | rel _ _ step => exact kinds_of_step step
  | refl => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | symm _ _ _ same => exact ⟨same.1.symm, same.2.1.symm, same.2.2.symm⟩
  | trans _ _ _ _ _ first second =>
    exact ⟨first.1.trans second.1, first.2.1.trans second.2.1, first.2.2.trans second.2.2⟩

/-- **The admitted elements are closed under ρ's equivalence.** -/
theorem invariant {first second : Pattern} (admitted : domain first = true)
    (equivalent : ObjectEquivalent relEnv rhoCalc reading first second) : domain second = true := by
  obtain ⟨processes, names, continuations⟩ := kinds_of_equivalent equivalent
  simp only [domain, Bool.or_eq_true] at admitted ⊢
  rcases admitted with (admitted | admitted) | admitted
  · exact Or.inl (Or.inl (processes.mp admitted))
  · exact Or.inl (Or.inr (names.mp admitted))
  · exact Or.inr (continuations.mp admitted)

/-- **So are the admitted processes.** -/
theorem process_invariant {first second : Pattern} (admitted : process first = true)
    (equivalent : ObjectEquivalent relEnv rhoCalc reading first second) : process second = true :=
  (kinds_of_equivalent equivalent).1.mp admitted

/-- **A chain of ρ's typed equations at a judgment type, between closed sealed terms, is equivalence in ρ's
reading.** -/
theorem objectEquivalent_of_chain {type : TypeExpr} (judged : JudgmentTypes.elements.Admits rhoCalc type)
    {first second : Pattern} (chain : Chain relEnv FreeTypeContext.empty [] type 0 first second) :
    ObjectEquivalent relEnv rhoCalc reading first second := by
  refine Relation.EqvGen.mono (fun one other step => ?_) _ _ chain
  obtain ⟨oneFormed, otherFormed, disciplined⟩ := step
  exact ⟨oneFormed.object, otherFormed.object, type, judged,
    ⟨oneFormed.object, oneFormed.typed, sealed_iff_scopeSafe.mp oneFormed.formed⟩,
    ⟨otherFormed.object, otherFormed.typed, sealed_iff_scopeSafe.mp otherFormed.formed⟩, disciplined⟩

/-- An input continuation is equivalent to the abstraction of its body's canonical form, through sealed
continuations. -/
theorem chain_continuation {binder : Option String} {body : Pattern}
    (good : Good FreeTypeContext.empty [TypeExpr.name] 1 body) :
    Chain relEnv FreeTypeContext.empty [] (.arrow TypeExpr.name TypeExpr.proc) 0 (.lambda binder body)
      (.lambda binder (canonicalize body)) :=
  TypedEquivalent.fill (.lambda binder .hole) (fun _ formed =>
    ⟨by simpa [OneHoleContext.fill, isObjectPattern] using formed.object, .lambda formed.typed,
      by simpa [OneHoleContext.fill, Sealed, binderSafeAt] using formed.formed⟩)
    (typed_canonicalize_proc (relEnv := relEnv) good.typed good.object good.formed)

/-- **An admitted element is equivalent to its canonical form**, through sealed terms of its type. -/
theorem equivalent_canonicalize {term : Pattern} (admitted : domain term = true) :
    ObjectEquivalent relEnv rhoCalc reading term (canonicalize term) := by
  simp only [domain, Bool.or_eq_true] at admitted
  rcases admitted with (admitted | admitted) | admitted
  · obtain ⟨typed, object, sealed, -⟩ := process_iff.mp admitted
    exact objectEquivalent_of_chain judged_proc (typed_canonicalize_proc (relEnv := relEnv) typed object sealed)
  · obtain ⟨typed, object, sealed, -⟩ := name_iff.mp admitted
    exact objectEquivalent_of_chain judged_name (typed_canonicalize_name (relEnv := relEnv) typed object sealed)
  · obtain ⟨body, rfl, good, -⟩ := continuation_cases admitted
    rw [canonicalize_lambda]
    exact objectEquivalent_of_chain judged_continuation (chain_continuation (relEnv := relEnv) good)

/-- **On admitted elements, ρ's equivalence is canonical equality.** -/
theorem objectEquivalent_iff {first second : Pattern} (firstAdmitted : domain first = true)
    (secondAdmitted : domain second = true) :
    ObjectEquivalent relEnv rhoCalc reading first second ↔ canonicalize first = canonicalize second := by
  constructor
  · exact canonicalize_eq_of_objectEquivalent
  · intro same
    have toCanonical := equivalent_canonicalize (relEnv := relEnv) firstAdmitted
    have fromCanonical := equivalent_canonicalize (relEnv := relEnv) secondAdmitted
    rw [same] at toCanonical
    exact .trans _ _ _ toCanonical (.symm _ _ fromCanonical)

theorem process_canonicalize {term : Pattern} (admitted : process term = true) :
    process (canonicalize term) = true := by
  obtain ⟨typed, object, sealed, canonical⟩ := process_iff.mp admitted
  exact process_iff.mpr ⟨canonicalize_proc_hasSort typed object, canonicalize_isObjectPattern object,
    Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalTyping.canonicalize_binderSafeAt _ _ sealed,
    canonicalize_hasCanonicalBinderMetadata canonical⟩

theorem admitted_canonicalize {term : Pattern} (admitted : domain term = true) :
    domain (canonicalize term) = true := by
  simp only [domain, Bool.or_eq_true] at admitted
  rcases admitted with (admitted | admitted) | admitted
  · exact domain_of_process (process_canonicalize admitted)
  · obtain ⟨typed, object, sealed, canonical⟩ := name_iff.mp admitted
    have canonName := name_iff.mpr ⟨canonicalize_name_hasSort typed object, canonicalize_isObjectPattern object,
      Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalTyping.canonicalize_binderSafeAt _ _ sealed,
      canonicalize_hasCanonicalBinderMetadata canonical⟩
    simp [domain, canonName]
  · obtain ⟨body, rfl, good, canonical⟩ := continuation_cases admitted
    have canonGood : Good FreeTypeContext.empty [TypeExpr.name] 1 (canonicalize body) :=
      ⟨canonicalize_isObjectPattern good.object, canonicalize_proc_hasSort good.typed good.object,
        Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalTyping.canonicalize_binderSafeAt _ _ good.formed⟩
    simp [domain, canonicalize_lambda,
      continuation_lambda_iff.mpr ⟨canonGood, canonicalize_hasCanonicalBinderMetadata canonical⟩]

theorem closed_of_admitted {term : Pattern} (admitted : domain term = true) : term.isWellScopedAt 0 = true := by
  rcases formed_of_domain admitted with formed | formed | formed <;>
    exact isWellScopedAt_of_binderSafeAt "NQuote" formed.formed

theorem closed_of_process {term : Pattern} (admitted : process term = true) : term.isWellScopedAt 0 = true :=
  closed_of_admitted (domain_of_process admitted)

/-- **A ρ step starts at a bag.** -/
theorem rhoStep_collection {source target : Pattern} (step : RhoStep source target) :
    ∃ elements rest, source = .collection .hashBag elements rest := by
  obtain ⟨fuel, bounded⟩ := step
  cases bounded with
  | rule member matched _ _ =>
    change _ ∈ [rhoCommRewrite, rhoParCongRewrite] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · obtain ⟨elements, rest, -, -, -, -, -, -, -, -, -, same, -⟩ := rhoComm_match_shape matched
      exact ⟨elements, rest, same⟩
    · obtain ⟨elements, rest, -, -, -, same, -⟩ := rhoParCong_match_shape matched
      exact ⟨elements, rest, same⟩

/-- **An admitted element that steps is a process.** -/
theorem process_of_rhoStep {redex contractum : Pattern} (admitted : domain redex = true)
    (step : RhoStep redex contractum) : process redex = true := by
  obtain ⟨elements, rest, rfl⟩ := rhoStep_collection step
  exact (process_of_collection admitted).1

/-- **ρ's steps keep the processes.** -/
theorem process_of_step {redex contractum : Pattern} (admitted : process redex = true)
    (step : RhoStep redex contractum) : process contractum = true := by
  obtain ⟨typed, sealed⟩ := procWellSorted_of_process admitted
  obtain ⟨contractumTyped, contractumSealed⟩ := rhoStep_preserves_closed typed sealed step
  exact process_of_procWellSorted contractumTyped contractumSealed

/-! ## Canonical forms -/

/-- **Canonicalization gives canonical forms on ρ's elements**, in its reading. -/
theorem canonical (relEnv : RelationEnv) : Canonical relEnv rhoCalc canonicalize domain reading where
  object admitted := by
    rcases formed_of_domain admitted with formed | formed | formed <;> exact formed.object
  admitted_canon := admitted_canonicalize
  invariant := invariant
  stepsAdmitted admitted _ valid _ :=
    domain_of_process (process_of_step (process_of_rhoStep admitted valid.2) valid.2)
  equivalent := equivalent_canonicalize
  same _ equivalent := canonicalize_eq_of_objectEquivalent equivalent
  closed admitted := by
    rw [closed_of_admitted admitted, closed_of_admitted (admitted_canonicalize admitted)]

open Mettapedia.OSLF.MeTTaIL.ContextualStep (premisesUsing_mono_reduction BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep (RuleInterpretation rewriteAt applyRuleUsing)

/-- Every depth-one interpreted derivation remains present at any positive depth.
The only recursive calls it may have used at depth zero came from the empty relation. -/
theorem interpreted_root_subset (interpretation : RuleInterpretation) (base : BasePremiseEvaluator)
    (language : LanguageDef.Source) (extra : ℕ) (source : Pattern) :
    rewriteAt interpretation base language 1 source ⊆
      rewriteAt interpretation base language (extra + 1) source := by
  intro target member
  simp only [rewriteAt, List.mem_flatMap, applyRuleUsing, List.mem_map] at member ⊢
  obtain ⟨rule, available, initial, matched, final, premises, rfl⟩ := member
  refine ⟨rule, available, initial, matched, final, ?_, rfl⟩
  exact premisesUsing_mono_reduction (first := rewriteAt interpretation base language 0)
    (fun _ => by simp [rewriteAt]) _ _ premises

/-- **The forms are coherent for plain steps at all positive fuels**: a step from any process equivalent to a canonical
admitted one is matched, up to canonical form, by a communication at the top of the canonical bag. -/
theorem coherentPlainAt (relEnv : RelationEnv) (extra : ℕ) :
    CoherentPlain relEnv rhoCalc (extra + 1) canonicalize domain List.singleton reading := by
  intro state redex witness contractum _ stateAdmitted canonState _ before _ valid
  have redexAdmitted := process_of_rhoStep (invariant stateAdmitted before) valid.2
  have sameCanon : canonicalize redex = state :=
    (canonicalize_eq_of_objectEquivalent before).symm.trans canonState
  obtain ⟨typed, _⟩ := procWellSorted_of_process redexAdmitted
  obtain ⟨target, topStep, canonTarget⟩ :=
    Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalStepperCompleteness.canonicalStep_complete_of_rhoStep
      typed valid.2
  rw [sameCanon] at topStep
  refine ⟨(.base [], target), ?_, canonTarget⟩
  simp only [listedAt, List.singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, ruleSteps, reading]
  exact List.mem_map.mpr
    ⟨target, interpreted_root_subset _ _ _ extra _
      (Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep.mem_rewriteAt_iff_stepAt.mpr topStep), rfl⟩

theorem coherentPlain (relEnv : RelationEnv) :
    CoherentPlain relEnv rhoCalc 1 canonicalize domain List.singleton reading :=
  coherentPlainAt relEnv 0

/-! ## Executable canonical forms -/

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefTypingAgreement

open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (matchingPresentationForRule? presentationNamed?)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (canonicalEquivalent matchPatternForRuleUsing)
open Mettapedia.OSLF.MeTTaIL.Match (matchPattern matchPatternWith)

/-- Normalize names lexicographically as well. A quotation can itself
contain a large parallel composition. -/
def sameName (first second : Pattern) : Bool := decide (lexCanon first = lexCanon second)

theorem sameName_eq :
    sameName = canonicalEquivalent rhoReflectivePresentation.toReflectivePresentationDecl := by
  funext first second
  apply Bool.eq_iff_iff.mpr
  rw [sameName, decide_eq_true_eq, lexCanon_eq_iff]
  exact (Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalStepperCompleteness.rhoCanonicalEquivalent_iff
    first second).symm

def executableInterpretation : RuleInterpretation where
  matchRule _ rule term :=
    match matchingPresentationForRule? rhoReflectionProfile rule with
    | some _ => matchPatternWith sameName rule.left term
    | none => matchPattern rule.left term
  instantiateRule := rhoRuleInterpretation.instantiateRule

theorem executableInterpretation_eq : executableInterpretation = rhoRuleInterpretation := by
  suffices same : (fun (_ : LanguageDef.Source) rule term =>
      match matchingPresentationForRule? rhoReflectionProfile rule with
      | some _ => matchPatternWith sameName rule.left term
      | none => matchPattern rule.left term) = rhoRuleInterpretation.matchRule by
    unfold executableInterpretation
    rw [same]
  funext lang rule term
  rw [RuleInterpretation.reflection_matchRule, matchPatternForRuleUsing]
  split
  · rename_i declaration found
    have unique : declaration = rhoReflectivePresentation.toReflectivePresentationDecl := by
      unfold matchingPresentationForRule? at found
      split at found
      · simp only [presentationNamed?, rhoReflectionProfile, List.filter_cons, List.filter_nil] at found
        split_ifs at found
        cases found
        rfl
      · cases found
    rw [found, unique, sameName_eq]
  · rename_i missing
    rw [missing]

def executableReading : LanguageReading where
  equations := .typed .raw rhoReflectionProfile .elements none
  rules := .interpreted executableInterpretation rhoBasePremises

/-- Even the compiled matcher has exactly the original reading. -/
@[csimp] theorem reading_eq_executable : reading = executableReading := by
  rw [executableReading, executableInterpretation_eq]
  rfl

/-- Sorting by serialization preserves the types and scope of processes, names and
input continuations, including the open body of a continuation. -/
theorem admitted_resortLex {term : Pattern} (admitted : domain term = true) :
    domain (resortLex term) = true := by
  simp only [domain, Bool.or_eq_true] at admitted
  rcases admitted with (admitted | admitted) | admitted
  · obtain ⟨typed, safe⟩ := procWellSorted_of_process admitted
    exact domain_of_process (process_of_procWellSorted (resortLex_proc typed)
      (resortLex_binderSafe "NQuote" 0 _ safe))
  · obtain ⟨typed, object, sealed, metadata⟩ := name_iff.mp admitted
    have sorted := resortLex_name (languageDefHasSort_to_nameWellSorted
      (free := FreeSortContext.empty) (bound := []) typed object metadata)
    have properties := nameWellSorted_object_canonical sorted
    have isName := name_iff.mpr ⟨nameWellSorted_toLanguageDefHasSort sorted, properties.1,
      resortLex_binderSafe "NQuote" 0 _ sealed, properties.2⟩
    simp [domain, isName]
  · obtain ⟨body, rfl, good, metadata⟩ := continuation_cases admitted
    have sorted := resortLex_proc (languageDefHasSort_to_procWellSorted
      (free := FreeSortContext.empty) (bound := ["Name"]) good.typed good.object metadata)
    have properties := procWellSorted_object_canonical sorted
    have isContinuation := continuation_lambda_iff.mpr ⟨⟨properties.1, procWellSorted_toLanguageDefHasSort sorted,
      resortLex_binderSafe "NQuote" 1 _ good.formed⟩, properties.2⟩
    simp [domain, resortLex, isContinuation]

theorem admitted_lexCanon {term : Pattern} (admitted : domain term = true) :
    domain (lexCanon term) = true := by
  rw [lexCanon_eq]
  exact admitted_resortLex (admitted_canonicalize admitted)

theorem lexCanon_eq_of_objectEquivalent {anyReading : LanguageReading} {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv rhoCalc anyReading first second) :
    lexCanon first = lexCanon second :=
  (lexCanon_eq_iff first second).mpr (canonicalize_eq_of_objectEquivalent equivalent)

theorem objectEquivalent_iff_lex {first second : Pattern} (firstAdmitted : domain first = true)
    (secondAdmitted : domain second = true) :
    ObjectEquivalent relEnv rhoCalc reading first second ↔ lexCanon first = lexCanon second :=
  (objectEquivalent_iff firstAdmitted secondAdmitted).trans (lexCanon_eq_iff first second).symm

/-- The order on representatives can change without changing the judgment. -/
theorem lexCanonical (relEnv : RelationEnv) : Canonical relEnv rhoCalc lexCanon domain reading where
  object := (canonical relEnv).object
  admitted_canon := admitted_lexCanon
  invariant := invariant
  stepsAdmitted admitted _ valid _ :=
    domain_of_process (process_of_step (process_of_rhoStep admitted valid.2) valid.2)
  equivalent admitted :=
    (objectEquivalent_iff admitted (admitted_lexCanon admitted)).mpr (canonicalize_lexCanon _).symm
  same _ equivalent := lexCanon_eq_of_objectEquivalent equivalent
  closed admitted := by
    rw [closed_of_admitted admitted, closed_of_admitted (admitted_lexCanon admitted)]

/-- A communication modulo equations is represented by a top-level communication
on the lexicographic form, at any positive premise fuel. -/
theorem lexCoherentPlainAt (relEnv : RelationEnv) (extra : ℕ) :
    CoherentPlain relEnv rhoCalc (extra + 1) lexCanon domain List.singleton reading := by
  intro state redex witness contractum _ stateAdmitted canonState _ before _ valid
  have redexAdmitted := process_of_rhoStep (invariant stateAdmitted before) valid.2
  have sameCanon : lexCanon redex = state :=
    (lexCanon_eq_of_objectEquivalent before).symm.trans canonState
  obtain ⟨typed, _⟩ := procWellSorted_of_process redexAdmitted
  obtain ⟨target, topStep, canonTarget⟩ := lexStep_complete typed valid.2
  rw [sameCanon] at topStep
  refine ⟨(.base [], target), ?_, (lexCanon_eq_iff _ _).mpr canonTarget⟩
  simp only [listedAt, List.singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, ruleSteps, reading]
  exact List.mem_map.mpr
    ⟨target, interpreted_root_subset _ _ _ extra _
      (Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep.mem_rewriteAt_iff_stepAt.mpr topStep), rfl⟩

/-- **ρ's canonical forms** at the requested positive premise fuel. -/
def formsAt (relEnv : RelationEnv) (extra : ℕ) : CanonicalForms relEnv rhoCalc (extra + 1) :=
  .ofPlain (lexCanonical relEnv) (lexCoherentPlainAt relEnv extra)

/-- The least fuel at which every canonical communication is covered. -/
def forms (relEnv : RelationEnv) : CanonicalForms relEnv rhoCalc 1 :=
  formsAt relEnv 0

theorem forms_reading (relEnv : RelationEnv) : (forms relEnv).reading = reading :=
  rfl

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Rho
