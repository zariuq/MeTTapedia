module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LateMotiveStrategy
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeConversionSubstitution

/-!
# Certifying a late strategy selection

The baseline is to keep the selected article and review it again.
The observer sees the support of pairs of verdicts and native classes.
Permit a replacement only after checking the relevant equation.
Existence of a passing certificate is complete; finding one is a
separate problem. Validator calls by this test are not free machine work.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation PolarizedNeedInferenceService
open ReviewImplementation (World authority)
open DependentMotiveDemand (Context Input first second Same)
open ScopedMotiveReview
open MotiveReviewObservers (reports evidence)
open LateMotiveStrategy (checkpoint move readAfter read_after)

abbrev Certificate (m : ℕ) := NativeRelatorConversionChecking.Code m

variable {Γ Δ : Context} (i : Input Γ) (c d : Reply)
    (ρ : Δ ⟶ i.basedContext) (old now : World)

def stable : Bool :=
  (valid old c == valid now c) && (valid old d == valid now d)

def hidden : Bool :=
  (valid old c == valid old d) || (valid now c == valid now d)

def verify (proposed : Policy) (cert : Option (Certificate Δ.arity)) : Bool :=
  match proposed with
  | .revisit => true
  | .cache => stable c d old now
  | .renew =>
    match cert with
    | none => false
    | some e => NativeRelatorConversionChecking.check e (first i ρ) (second i ρ) &&
        hidden c d old now

noncomputable def answer (p : Policy) := readAfter p i c d ρ old now (evidence i ρ)

theorem read (p : Policy) :
    answer i c d ρ old now p = some (reports i c d ρ old now p) :=
  read_after ..

theorem proof_iff :
    (∃ e : Certificate Δ.arity,
      NativeRelatorConversionChecking.check e (first i ρ) (second i ρ) = true) ↔
      Same (first i ρ) (second i ρ) :=
  NativeRelatorConversionChecking.conversion_iff_checked.symm.trans
    (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).symm

theorem exact_iff (p : Policy) :
    (∃ cert, verify i c d ρ old now p cert = true) ↔
      answer i c d ρ old now p = answer i c d ρ old now .revisit := by
  rw [read,read,Option.some.injEq]
  cases p with
  | revisit => exact iff_of_true ⟨none,rfl⟩ rfl
  | cache =>
    rw [MotiveReviewObservers.revalidation]
    simp [verify, stable]
  | renew =>
    rw [eq_comm,MotiveReviewObservers.reselection, ← proof_iff]
    constructor
    · rintro ⟨_|e,h⟩
      · cases h
      · simp [verify,hidden] at h
        exact ⟨⟨_,h.1⟩,h.2⟩
    · rintro ⟨⟨e,ok⟩,h⟩
      exact ⟨some e,by simp [verify,ok,hidden,h]⟩

def select (p : Policy) (cert : Option (Certificate Δ.arity)) :=
  if verify i c d ρ old now p cert then p else .revisit

theorem preserves (p : Policy) (cert : Option (Certificate Δ.arity)) :
    answer i c d ρ old now (select i c d ρ old now p cert) =
      answer i c d ρ old now .revisit := by
  unfold select
  split
  · exact (exact_iff ..).mp ⟨cert,by assumption⟩
  · rfl

open StructuralConversionCode
open NativeEliminatorSpines (etaExpand)
open FormationSensitiveBasedIdentity (genericTerm reflexivitySub reflexivitySub_genericTerm)

def contraction (motive : Tower.Tm Γ.arity) : Certificate Γ.arity :=
  .single (.root (.indexed (.identity i.type i.left motive i.method)))

def viaMethod : Certificate Γ.arity :=
  .trans (contraction i i.motive) (.symm (contraction i (etaExpand i.motive)))

theorem passes :
    NativeRelatorConversionChecking.check (viaMethod i) (first i i.reflSection)
      (second i i.reflSection) = true := by
  change NativeRelatorConversionChecking.check (viaMethod i)
    (subst (reflexivitySub i.left) (genericTerm i.type i.left i.motive i.method))
    (subst (reflexivitySub i.left) (genericTerm i.type i.left (etaExpand i.motive) i.method)) = _
  rw [reflexivitySub_genericTerm,reflexivitySub_genericTerm]
  simp [viaMethod, contraction, NativeRelatorConversionChecking.check, Code.check, Code.decode,
    StepCode.decode, NativeRelatorRootConversionCode.decode,
    NativeIndexedRootConversionCode.decode, reverseEndpoints, joinEndpoints]

theorem fails :
    NativeRelatorConversionChecking.check (.refl (first i ρ)) (first i ρ) (second i ρ) = false := by
  simp [NativeRelatorConversionChecking.check, Code.check, Code.decode,
    DependentMotiveDemand.quote_distinct i ρ]

def transport {Θ : Context} (τ : Θ ⟶ Δ) (e : Option (Certificate Δ.arity)) :=
  e.map (NativeRelatorConversionChecking.substitute τ.substitution)

theorem reindex {Θ : Context} (τ : Θ ⟶ Δ) (p : Policy) (e : Option (Certificate Δ.arity))
    (ok : verify i c d ρ old now p e = true) :
    verify i c d (τ ≫ ρ) old now p (transport τ e) = true := by
  cases p with
  | cache => exact ok
  | revisit => rfl
  | renew =>
    cases e with
    | none => cases ok
    | some e =>
      rw [verify,Bool.and_eq_true] at ok
      simp only [transport,Option.map_some,verify,Bool.and_eq_true]
      refine ⟨?_,ok.2⟩
      have move := NativeRelatorConversionChecking.check_substitute τ.substitution e ok.1
      unfold first second at move
      rw [subst_comp,subst_comp] at move
      exact move

theorem permissions :
    verify i good bad i.reflSection authority authority .cache none = true ∧
    verify i good bad i.reflSection authority revised .cache none = false ∧
    verify i good bad i.reflSection authority authority .renew (some (viaMethod i)) = false ∧
    verify i good bad i.reflSection authority revised .renew (some (viaMethod i)) = true ∧
    verify i good bad i.reflSection authority revised .renew
      (some (.refl (first i i.reflSection))) = false := by
  simp only [verify,stable,hidden,accepts,refuses,revoked,passes,fails]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def delayed : Certificate i.basedContext.arity :=
  NativeRelatorConversionChecking.substitute (fun j => .var (wk (wk j))) (viaMethod i)

def specialize : Certificate Δ.arity :=
  NativeRelatorConversionChecking.substitute ρ.substitution (delayed i)

theorem specialized :
    specialize i ρ = NativeRelatorConversionChecking.substitute
      (DependentMotiveDemand.parameters i ρ) (viaMethod i) := by
  rw [specialize,delayed,NativeRelatorConversionChecking.substitute_comp]
  rfl

theorem at_method : specialize i i.reflSection = viaMethod i := by
  rw [specialized]
  exact NativeRelatorConversionChecking.substitute_ids _

theorem at_variable :
    NativeRelatorConversionChecking.check (delayed i) (first i (𝟙 _)) (second i (𝟙 _)) =
      false := by
  simp only [first,second]
  change NativeRelatorConversionChecking.check (delayed i) (subst ids _) (subst ids _) = false
  rw [subst_ids,subst_ids]
  change NativeRelatorConversionChecking.check (delayed i)
    (genericTerm i.type i.left i.motive i.method)
    (genericTerm i.type i.left (etaExpand i.motive) i.method) = _
  simp [delayed,viaMethod,contraction,NativeRelatorConversionChecking.substitute,
    Code.substitute,StepCode.substitute,NativeRelatorRootConversionCode.substitute,
    NativeIndexedRootConversionCode.substitute,NativeRelatorConversionChecking.check,
    Code.check,Code.decode,StepCode.decode,NativeRelatorRootConversionCode.decode,
    NativeIndexedRootConversionCode.decode,reverseEndpoints,joinEndpoints,
    genericTerm,NativeIndexedFamilies.Intrinsic.identityEliminateApp]
  intro h
  cases (Tm.app.inj (Prod.mk.inj h).1).2

theorem repair :
    verify i good bad (𝟙 _) authority revised .renew (some (delayed i)) = false ∧
    verify i good bad i.reflSection authority revised .renew
      (transport i.reflSection (some (delayed i))) = true := by
  constructor
  · simp [verify,at_variable]
  · change verify i good bad i.reflSection authority revised .renew (some (specialize i i.reflSection)) = _
    rw [at_method]
    exact (permissions i).2.2.2.1

theorem invalidated :
    select i good bad i.reflSection authority revised .renew (some (viaMethod i)) = .renew ∧
    select i good bad i.reflSection authority authority .renew (some (viaMethod i)) = .revisit := by
  simp only [select,(permissions i).2.2.1,(permissions i).2.2.2.1]
  exact ⟨rfl,rfl⟩

theorem no_shortcut :
    let j := DependentMotiveDemand.openMotive
    ∀ e, select j good bad (𝟙 _) authority revised .renew e = .revisit := by
  intro j e
  have wrong : ¬ verify j good bad (𝟙 _) authority revised .renew e = true := by
    intro ok
    have eq := (exact_iff ..).mp ⟨_,ok⟩
    exact (MotiveReviewObservers.three_distinct).2.1 (Option.some.inj
      ((read j good bad (𝟙 _) authority revised .revisit).symm.trans
        (eq.symm.trans (read j good bad (𝟙 _) authority revised .renew))))
  exact ite_eq_right wrong

end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck
