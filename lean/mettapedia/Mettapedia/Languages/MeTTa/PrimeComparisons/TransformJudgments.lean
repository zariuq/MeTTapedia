module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.FamilySpecialization
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FormationSensitiveQuotientIdentityInputCoherence

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.TypingStates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgrammingOnTheStep.RegionalConversion
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentNativeBooleanPreservation
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareComputationalTrinityCalibration
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Contextual.SyntacticPolicyDependentDescent
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IdentityConversionBoundary
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Judgmental computation, occurrence and authority

A contextual computation can be scheduled with a take and a fresh make.
The converse recovers the reduction, not a proof-relevant choice of root.
The declaration telescope for J and the Boolean extension have different
rule packages; neither is identified with the other.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformJudgments

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Presentation FormationSensitiveContextual TypingStates
open _root_.CategoryTheory

variable {H : Type} {R : Rules H} {Γ : Context R}

def start (Γ : Context R) (term : Tm H Γ.arity) : LState R Bool :=
  ⟨Γ, [], {false}, fun _ => term⟩

/-- All contextual reductions can be scheduled in the singleton space.
Conversely no computation firing there can invent a reduction. -/
theorem one_iff (Γ : Context R) (x y : Tm H Γ.arity) :
    (∃ f : Compute (start Γ x), ∃ ok : computeStep.Admits f,
      let after := computeStep.result f ok
      after.present = {true} ∧ f.made = true ∧ f.target = y) ↔ Reduces R x y := by
  constructor
  · rintro ⟨f, _, _, _, eq⟩
    exact eq ▸ f.reduces
  · intro step
    let f : Compute (start Γ x) := ⟨false, true, y, step, []⟩
    have ok : computeStep.Admits f := by
      refine ⟨by simp [f, Compute.selection], ?_, ⟨Γ, 𝟙 Γ, ?_⟩, ?_⟩
      · constructor <;> simp [f, start, Compute.selection, Selection.commit]
      · intro _ h; cases h
      · intro _ _ _ _ h; cases h
    refine ⟨f, ok, ?_, rfl, rfl⟩
    change f.after.present = {true}
    simp [Compute.after, f, start, Compute.selection, Selection.commit,
      Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire]

abbrev Schedules (Γ : Context R) (x y : Tm H Γ.arity) :=
  ∃ f : Compute (start Γ x), ∃ ok : computeStep.Admits f,
    (computeStep.result f ok).present = {true} ∧ f.made = true ∧ f.target = y

theorem publishes {x y : Tm H Γ.arity} (h : Schedules Γ x y) :
    ∃ f : Compute (start Γ x), ∃ ok : computeStep.Admits f,
      (computeStep.result f ok).present = {true} ∧ (computeStep.result f ok).label true = y := by
  obtain ⟨f, ok, one, made, target⟩ := h
  refine ⟨f, ok, one, ?_⟩
  change f.after.label true = y
  simp [Compute.after, made, target]
  rfl

theorem pi_sigma (Γ : Context R) (body : Tm H (Γ.arity + 1)) (a b : Tm H Γ.arity) :
    Schedules Γ (.app (.lam body) a) (inst0 a body) ∧
    Schedules Γ (.fst (.pair a b)) a ∧ Schedules Γ (.snd (.pair a b)) b :=
  ⟨(one_iff Γ _ _).mpr (.betaPi body a), (one_iff Γ _ _).mpr (.betaSigmaFst a b),
    (one_iff Γ _ _).mpr (.betaSigmaSnd a b)⟩

/-- Even symmetric conversion generated solely by ordinary computation
does not give permission to fire a projection backwards. -/
theorem conversion_not_scheduling (empty : R.computation = RootComputation.empty)
    (i : Fin Γ.arity) :
    let x := Tm.var (Head := H) i
    Conv R.headEq x (.fst (.pair x x)) R.computation ∧
      ¬ Schedules Γ x (.fst (.pair x x)) := by
  refine ⟨.symm _ _ (.rel _ _ (.betaSigmaFst ..)), fun h => ?_⟩
  exact EmptyRootConversion.variable_has_no_step R empty i ((one_iff Γ _ _).mp h)

namespace Identity

open NativeIndexedFamilies NativeIndexedFamilies.Intrinsic
open FormationSensitiveNativeIdentity

abbrev telescope : Context IntrinsicRelator.rules := ⟨4, contextAXPD, contextAXPD_formed⟩

def motiveResult : TypeOver telescope :=
  ⟨identityIotaResultType, .sort motiveLevel, .sort motiveLevel,
    SyntacticPolicyDependentDescent.refinedIdentityResult_typing⟩

/-- The actual J redex can fire after any typed substitution into its
four-variable telescope. Both endpoints inhabit the same reindexed type. -/
theorem j_fires {Δ : Context IntrinsicRelator.rules} (σ : Δ ⟶ telescope) :
    let x := subst σ.substitution identityIotaLeft
    let y := subst σ.substitution identityIotaRight
    (∃ a b : Term Δ (motiveResult.reindex σ), a.code = x ∧ b.code = y) ∧
    (∃ f : Compute (start Δ x), ∃ ok : computeStep.Admits f,
      (computeStep.result f ok).present = {true} ∧ f.made = true ∧ f.target = y) := by
  have typed := identityIota_substitute Δ.formed σ.typed
  exact ⟨⟨⟨_, typed.1.typing⟩, ⟨_, typed.2.typing⟩, rfl, rfl⟩,
    (one_iff Δ _ _).mpr (.root (identityIota_substitutedRoot σ.substitution))⟩

open NativeEliminatorSpines NativeRelatorConversionCompletion
open QuotientIdentity QuotientIdentityInputCoherence

variable {signature : Declaration.Signature Tower.Head}
  {Γ Δ : Context (OpaqueRelatorExtension.rules signature)}

def submission (i : Based.Admitted Γ) : Submission Γ.arity :=
  ⟨i.type,i.left,i.motive,i.method⟩

/-- Both ways of submitting the motive are well-typed. Exact conversion
between the generic results is a separate, strictly stronger question. -/
theorem submitted_and_expanded (i : Based.Admitted Γ) :
    FormationSensitive.Judgment (OpaqueRelatorExtension.rules signature) i.basedContext.raw
      (submission i).exact (FormationSensitiveBasedIdentity.motiveBody i.motive) ∧
    FormationSensitive.Judgment (OpaqueRelatorExtension.rules signature) i.basedContext.raw
      (submission i).expand.exact (FormationSensitiveBasedIdentity.motiveBody (etaExpand i.motive)) ∧
    (AuthoredConv (submission i).exact (submission i).expand.exact ↔ Recoverable i.motive) :=
  ⟨FormationSensitiveBasedIdentity.generic_judgment i.parameters,
    FormationSensitiveBasedIdentity.generic_judgment (abstractedInput i).parameters,
    expansion_exact_iff _⟩

/-- Substituting an admitted environment preserves a safe specialization.
The converse need not hold: instantiation can make a motive known. -/
theorem reindex_exact (i : Based.Admitted Γ) (σ : Δ ⟶ Γ)
    (exact : AuthoredConv (submission i).exact (submission i).expand.exact) :
    AuthoredConv (submission (i.reindex σ)).exact (submission (i.reindex σ)).expand.exact :=
  (expansion_exact_iff _).mpr (((expansion_exact_iff _).mp exact).substitute σ.substitution)

/-- Once the path is fixed to reflexivity, the original and expanded
requests both fire to the very same method under the actual native rules. -/
theorem after_reflexivity (i : Based.Admitted Γ) :
    let ρ := FormationSensitiveBasedIdentity.reflexivitySub i.left
    Schedules Γ (subst ρ (submission i).exact) i.method ∧
    Schedules Γ (subst ρ (submission i).expand.exact) i.method := by
  simp only [Submission.exact, submission, Submission.expand,
    FormationSensitiveBasedIdentity.reflexivitySub_genericTerm]
  exact ⟨(one_iff Γ _ _).mpr (.root (FormationSensitiveBasedIdentity.authored_beta signature ..)),
    (one_iff Γ _ _).mpr (.root (FormationSensitiveBasedIdentity.authored_beta signature ..))⟩

open QuotientIdentityInputCoherence.Controls (parameterContext variableInput)

/-- The counterexample uses a typed endomorphism of the declaration
telescope, not an arbitrary untyped replacement. -/
def expandParameter : parameterContext ⟶ parameterContext where
  substitution := identitySchemaSubstitution etaSecond.type etaSecond.left etaSecond.motive etaSecond.method
  typed := (abstractedInput variableInput).typed

theorem specialization_gain :
    (¬ AuthoredConv (submission variableInput).exact (submission variableInput).expand.exact) ∧
    (let reindexed := submission (variableInput.reindex expandParameter)
     AuthoredConv reindexed.exact reindexed.expand.exact) := by
  refine ⟨expansion_changes_a_submission.2, ?_⟩
  apply (expansion_exact_iff _).mpr
  exact ⟨_, .refl _⟩

theorem no_substitution_closed_shortcut (scope : Based.Admitted
    (signature := PrimeCandidates.DeclarationBased.HOLNativeRelatorCompatibility.signature)
      parameterContext → Prop)
    (generic : scope variableInput)
    (stable : ∀ i, scope i → ∀ σ : parameterContext ⟶ parameterContext, scope (i.reindex σ)) :
    ¬ ∀ i j, scope i → scope j → FamilyAgree (submission i) (submission j) →
      AuthoredConv (submission i).exact (submission j).exact := by
  intro exact
  exact specialization_gain.1 (exact _ _ generic (stable _ generic expandParameter) eta_family_agree)

end Identity

section Preservation

open Interface.ScopedPremiseContinuation
open PrimeCandidates.SharedJudgmentNativeBooleanPreservation

variable {O : Type} [DecidableEq O] {F : Judgments} [DecidableEq F.Context]
    {K V A : Type}
    (scopes : LState rules O → OpenScopes F.Context)
    (read : LState rules O → K → V)
    (t : ∀ {s : LState rules O}, Compute s → Ticket F K V A)

/-- A run with retained, live premises preserves the typing of every
present occurrence. Each successor uses the supplied computation rule's
own subject reduction, not a reconstruction from the terminal label. -/
theorem live_run_preserves {s : LState rules O}
    (r : (OnStep.restrict (Witness := fun {_} _ => A) computeStep.toStep scopes read t).Run s)
    (typed : Typed s.frame s.present s.label) :
    Typed r.last.frame r.last.present r.last.label := by
  induction r with
  | nil => exact typed
  | cons f ok rest ih =>
    apply ih
    exact compute_preserves_of (fun j step => step_preserves j step) f
      ((OnStep.admits_pair _ _ _ _ f).mp ok).1 typed

end Preservation

section Observers

open Mettapedia.GSLT.Core.NonFactorization
open PrimeCandidates.DeclarationBased.DeclarationAwareComputationalTrinityCalibration

/-- This particular comparison is split on the logical carrier. Exactly
the observations independent of occurrence descend along it. -/
theorem descends_iff {V : Sort*} (observe : ProgramCarrier → V) :
    Factors forgetOccurrence observe ↔
      ∀ p : LogicCarrier, ∀ i j : Nat, observe ⟨p.1, i, p.2⟩ = observe ⟨p.1, j, p.2⟩ := by
  constructor
  · intro h p i j
    exact h.constantOnFibers _ _ rfl
  · intro blind
    refine ⟨fun p => observe ⟨p.1, 0, p.2⟩, ?_⟩
    rintro ⟨query, i, d⟩
    exact blind ⟨query, d⟩ 0 i

theorem spatial_forgets_occurrence :
    ¬ Factors (fun p => realizeLogical (forgetOccurrence p))
      (fun p : ProgramCarrier => p.2.1) :=
  NonTrivialFiber.not_factors ⟨simplePiRun 0, simplePiRun 1, rfl, Nat.zero_ne_one⟩

open ProgrammingOnTheStep.RegionalConversion
open Mettapedia.TypeTheory.BubbleConversion Mettapedia.TypeTheory.BubbleConversion.Arith

/-- Agreement on one conversion does not justify replacing the bubble
for other asks, even on expressions of the same family. -/
theorem single_conversion_does_not_determine_region :
    ¬ Factors (fun r : Bubble => Accepted r rightUnit)
      (fun r => Accepted r leftUnit) := by
  refine NonTrivialFiber.not_factors ⟨.arith, .arithPlus, ?_, ?_⟩
  · exact propext ⟨fun _ => (admits_iff_vector_typing .arithPlus rightUnit).mpr
      (vec_addZero_inside true), fun _ => rightUnit_arith⟩
  · intro h
    exact leftUnit_arith_refused (Eq.mpr h leftUnit_arithPlus)

end Observers

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformJudgments
