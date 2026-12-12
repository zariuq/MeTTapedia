module

public import Mettapedia.GSLT.LanguageDef.AtomlessBooleanBootstrapGrounding
public import Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification

import all Mettapedia.GSLT.LanguageDef.AtomlessBooleanBootstrapGrounding
import all Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Model-qualified checkers and their refinements

No single lower authority needs to impersonate every kind of bootstrap
evidence.  This level-one base checker is the tagged sum of two already
qualified but logically different component checkers:

* atomless Boolean first-order decision supplies `modelSound`; and
* finite truth-table comparison supplies `nativeRefines`.

The statement and certificate languages are tagged.  A model certificate
cannot certify a refinement claim, a refinement certificate cannot certify a
model claim, and every unsupported contract kind fails closed.  The combined
layer is therefore plural without collapsing either semantic meaning or
evidence provenance.

Formerly `Mettapedia.GSLT.LanguageDef.NIKBaseChecker`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.GSLT.LanguageDef.NIKBaseChecker`; it is now `Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker`.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker

open Mettapedia.GSLT.LanguageDef.KernelAuthority
open Mettapedia.GSLT.LanguageDef.SemanticEvidence
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityDecision
open Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision
open Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority
open Mettapedia.GSLT.LanguageDef.AtomlessBooleanMSOSemanticBridge
open Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification

/-! ## Tagged statements and evidence -/

/-- Every level may discuss either an atomless first-order formula or a finite
native-refinement claim. -/
def Statement : Nat -> Type := fun _level =>
  Sum (Formula 0) RefinementMetaAuthority.Claim

/-- Evidence provenance is retained at the bootstrap boundary. -/
inductive Certificate where
  | semanticDecision
  | refinementEvidence (certificate : RefinementMetaAuthority.Certificate)
  deriving DecidableEq

/-- Only well-tagged model-soundness and native-refinement statements have
meaning in this selected base checker. -/
def Meaning (claim : LowerContract Statement 1) : Prop :=
  match claim.kind, claim.statement with
  | .modelSound, .inl formula => ColdMeaning formula
  | .nativeRefines, .inr refinement =>
      RefinementMetaAuthority.Refines refinement
  | _, _ => False

/-- The two qualified lower kernels are dispatched by both contract kind and
statement tag.  The evidence tag must agree as well. -/
def checker : Checker (LowerContract Statement 1) Certificate where
  check claim certificate :=
    match claim.kind, claim.statement, certificate with
    | .modelSound, .inl formula, .semanticDecision =>
        decisionKernel.decide formula
    | .nativeRefines, .inr refinement, .refinementEvidence evidence =>
        RefinementMetaAuthority.checker.check refinement evidence
    | _, _, _ => false

theorem checker_sound : checker.Sound Meaning := by
  intro claim certificate accepted
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases kind <;> cases statement <;> cases certificate <;>
    simp only [checker, Meaning] at accepted ⊢
  all_goals first
    | exact RefinementMetaAuthority.checker_sound _ _ accepted
    | exact
        (AtomlessBooleanFirstOrderAuthority.decisionKernel.correct _).mp
          accepted
    | simp at accepted

theorem checker_complete : checker.CertificateComplete Meaning := by
  intro claim meaningful
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases kind <;> cases statement <;>
    simp only [Meaning] at meaningful
  · obtain ⟨evidence, accepted⟩ :=
      RefinementMetaAuthority.checker_complete _ meaningful
    exact ⟨.refinementEvidence evidence, accepted⟩
  · refine ⟨.semanticDecision, ?_⟩
    exact (decisionKernel.correct _).mpr meaningful

theorem checker_authority : checker.Authority Meaning where
  sound := checker_sound
  complete := checker_complete

def layer : BootstrapLayer Statement 1 where
  Certificate := Certificate
  Scope := Meaning
  Meaning := Meaning
  scope_sound := fun _claim meaningful => meaningful
  checker := checker
  scopeAuthority := checker_authority

/-! ## Exact semantic qualification of the selected base checker -/

/-- This selected base checker is semantically complete by construction: its native
scope is exactly the disjoint union of the two independently justified
meaning predicates. -/
theorem layer_semantically_complete :
    SemanticallyComplete layer.toTheoryFamily := by
  intro _kind _claim meaningful
  exact meaningful

/-- Reattaching the selected meanings to the derivability shadow is
conservative for this base checker.  This uses semantic completeness; it is not a
generic consequence of checker soundness. -/
theorem layer_qualification_conservative :
    (qualification layer.toAuthorityContract).toTheoryTranslation.Conservative :=
  (qualification_conservative_iff layer.toAuthorityContract).mpr
    layer_semantically_complete

/-- Semantic qualification preserves the exact plural checker replay. -/
theorem layer_qualification_check_commutes
    (claim : LowerContract Statement 1) (certificate : Certificate) :
    layer.checker.check claim certificate =
      ((derivabilityContract layer.toAuthorityContract).checker ()).check
        claim certificate :=
  rfl

/-! ## Selected claims -/

def modelClaim (formula : Formula 0) : LowerContract Statement 1 where
  targetLevel := ⟨0, by decide⟩
  kind := .modelSound
  statement := .inl formula

def refinementClaim (refinement : RefinementMetaAuthority.Claim) :
    LowerContract Statement 1 where
  targetLevel := ⟨0, by decide⟩
  kind := .nativeRefines
  statement := .inr refinement

def sourceSoundClaim (formula : Formula 0) : LowerContract Statement 1 where
  targetLevel := ⟨0, by decide⟩
  kind := .sourceSound
  statement := .inl formula

/-! ## Positive and negative controls -/

theorem gunk_modelSound_accepted :
    checker.check (modelClaim gunkSentence) .semanticDecision = true := by
  exact
    Mettapedia.GSLT.LanguageDef.AtomlessBooleanBootstrapGrounding.gunk_modelSound_accepted

theorem identity_nativeRefines_accepted
    (implementation : RefinementMetaAuthority.BinaryChecker) :
    checker.check
      (refinementClaim (RefinementMetaAuthority.identityClaim implementation))
      (.refinementEvidence
        (RefinementMetaAuthority.computedCertificate
          (RefinementMetaAuthority.identityClaim implementation))) = true :=
  RefinementMetaAuthority.identity_certificate_accepted implementation

/-- A refinement receipt cannot be replayed as model evidence. -/
theorem model_claim_rejects_refinement_certificate
    (evidence : RefinementMetaAuthority.Certificate) :
    checker.check (modelClaim gunkSentence) (.refinementEvidence evidence) =
      false :=
  rfl

/-- The semantic-decision receipt cannot be replayed as refinement evidence. -/
theorem refinement_claim_rejects_semantic_certificate
    (refinement : RefinementMetaAuthority.Claim) :
    checker.check (refinementClaim refinement) .semanticDecision = false :=
  rfl

/-- Changing only the contract kind does not allow model evidence to claim
source-calculus soundness. -/
theorem gunk_sourceSound_rejected :
    checker.check (sourceSoundClaim gunkSentence) .semanticDecision = false :=
  rfl

/-- Any meaningful claim exposes which of the two selected contract kinds
licensed it. -/
theorem meaningful_kind_selected (claim : LowerContract Statement 1)
    (meaningful : Meaning claim) :
    claim.kind = .modelSound ∨ claim.kind = .nativeRefines := by
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases kind <;> cases statement <;> simp [Meaning] at meaningful ⊢

/-- The plural evidence carrier is not thin: provenance survives even when
the semantic boundary uses a unit receipt. -/
theorem certificates_not_subsingleton : ¬ Subsingleton Certificate := by
  intro thin
  have impossible :
      Certificate.semanticDecision =
        Certificate.refinementEvidence
          (RefinementMetaAuthority.computedCertificate
            RefinementMetaAuthority.badClaim) :=
    thin.elim _ _
  cases impossible

#print axioms checker_sound
#print axioms checker_complete
#print axioms checker_authority
#print axioms layer
#print axioms layer_semantically_complete
#print axioms layer_qualification_conservative
#print axioms layer_qualification_check_commutes
#print axioms gunk_modelSound_accepted
#print axioms identity_nativeRefines_accepted
#print axioms model_claim_rejects_refinement_certificate
#print axioms refinement_claim_rejects_semantic_certificate
#print axioms gunk_sourceSound_rejected
#print axioms meaningful_kind_selected
#print axioms certificates_not_subsingleton

end Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker

/-! ## Functorial `modelSound` lane extension

Extending any level-one `BootstrapLayer` by an independent single-kind external
`AuthorityContract` (entering exclusively at `.modelSound`, failing closed on
all other contract kinds) preserves checker soundness, completeness, and
conservativity of both the prior layer inclusion and the external inclusion.

### References
* Joseph A. Goguen and Rod M. Burstall, *Institutions: Abstract Model Theory
  for Specification and Programming*, JACM 39(1):95–146 (1992).
* Till Mossakowski, *Heterogeneous Specification and the Heterogeneous Tool
  Set*, Habilitation thesis, Universität Bremen (2005). -/

namespace Mettapedia.GSLT.LanguageDef.ModelSoundLaneExtension

open Mettapedia.GSLT.LanguageDef.KernelAuthority
open Mettapedia.GSLT.LanguageDef.SemanticEvidence
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory

section
variable {priorStatement : Nat → Type}
variable (priorLayer : BootstrapLayer priorStatement 1)
variable {extTheory : TheoryFamily Unit}
variable (extContract : AuthorityContract extTheory)

/-- Tagged disjoint union of prior lower statements and external claims. -/
def Statement (priorStatement : Nat → Type) (extTheory : TheoryFamily Unit) : Nat → Type :=
  fun level => Sum (priorStatement level) (extTheory.Claim ())

/-- Tagged disjoint union of prior certificates and external certificates. -/
abbrev Certificate (priorLayer : BootstrapLayer priorStatement 1)
    {extTheory : TheoryFamily Unit} (extContract : AuthorityContract extTheory) : Type :=
  Sum priorLayer.Certificate (extContract.Certificate ())

/-- Native scope inherits the prior scope on `.inl` and admits the external
scope strictly on `.modelSound` `.inr` claims. -/
def Scope (claim : LowerContract (Statement priorStatement extTheory) 1) : Prop :=
  match claim with
  | ⟨targetLevel, kind, .inl statement⟩ => priorLayer.Scope ⟨targetLevel, kind, statement⟩
  | ⟨_, .modelSound, .inr formula⟩ => extTheory.Scope () formula
  | ⟨_, _, .inr _⟩ => False

/-- External meaning inherits the prior meaning on `.inl` and admits the
external meaning strictly on `.modelSound` `.inr` claims. -/
def Meaning (claim : LowerContract (Statement priorStatement extTheory) 1) : Prop :=
  match claim with
  | ⟨targetLevel, kind, .inl statement⟩ => priorLayer.Meaning ⟨targetLevel, kind, statement⟩
  | ⟨_, .modelSound, .inr formula⟩ => extTheory.Meaning () formula
  | ⟨_, _, .inr _⟩ => False

/-- Tagged checker dispatching `.inl`/`.inl` to `priorLayer` and
`.modelSound`/`.inr`/`.inr` to `extContract`, failing closed on every cross-tag
or unsupported contract kind. -/
def checker :
    Checker (LowerContract (Statement priorStatement extTheory) 1)
      (Certificate priorLayer extContract) where
  check claim certificate :=
    match claim, certificate with
    | ⟨targetLevel, kind, .inl statement⟩, .inl priorCert =>
        priorLayer.checker.check ⟨targetLevel, kind, statement⟩ priorCert
    | ⟨_, .modelSound, .inr formula⟩, .inr extCert =>
        (extContract.checker ()).check formula extCert
    | _, _ => false

theorem checker_sound : (checker priorLayer extContract).Sound (Scope priorLayer) := by
  intro claim certificate accepted
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases statement <;> cases kind <;> cases certificate <;>
    simp only [checker, Scope] at accepted ⊢
  all_goals first
    | exact priorLayer.scopeAuthority.sound _ _ accepted
    | exact (extContract.scopeAuthority ()).sound _ _ accepted
    | simp at accepted

theorem checker_complete :
    (checker priorLayer extContract).CertificateComplete (Scope priorLayer) := by
  intro claim inScope
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases statement <;> cases kind <;> simp only [Scope] at inScope ⊢
  all_goals first
    | obtain ⟨cert, accepted⟩ := priorLayer.scopeAuthority.complete _ inScope
      exact ⟨.inl cert, accepted⟩
    | obtain ⟨cert, accepted⟩ := (extContract.scopeAuthority ()).complete _ inScope
      exact ⟨.inr cert, accepted⟩

theorem scope_sound :
    ∀ claim : LowerContract (Statement priorStatement extTheory) 1,
      Scope priorLayer claim → Meaning priorLayer claim := by
  intro claim inScope
  rcases claim with ⟨targetLevel, kind, statement⟩
  cases statement <;> cases kind <;> simp only [Scope, Meaning] at inScope ⊢
  all_goals first
    | exact priorLayer.scope_sound _ inScope
    | exact extTheory.scope_sound () _ inScope

theorem checker_authority :
    (checker priorLayer extContract).Authority (Scope priorLayer) where
  sound := checker_sound priorLayer extContract
  complete := checker_complete priorLayer extContract

/-- Extended level-one `BootstrapLayer` amalgamating `priorLayer` with
`extContract` at `.modelSound`. -/
def layer : BootstrapLayer (Statement priorStatement extTheory) 1 where
  Certificate := Certificate priorLayer extContract
  Scope := Scope priorLayer
  Meaning := Meaning priorLayer
  scope_sound := scope_sound priorLayer
  checker := checker priorLayer extContract
  scopeAuthority := checker_authority priorLayer extContract

def liftPriorClaim (claim : LowerContract priorStatement 1) :
    LowerContract (Statement priorStatement extTheory) 1 where
  targetLevel := claim.targetLevel
  kind := claim.kind
  statement := .inl claim.statement

/-- Conservative certified inclusion of `priorLayer` into the extended layer. -/
def priorInclusion :
    CertifiedTranslation priorLayer.toAuthorityContract
      (layer priorLayer extContract).toAuthorityContract where
  mapKind := id
  mapSignature := fun _ => (layer priorLayer extContract).toTheoryFamily.signatureOf ()
  signature_commutes := by intro kind; cases kind; rfl
  mapClaim := fun _ claim => liftPriorClaim (extTheory := extTheory) claim
  mapCertificate := fun _ cert => .inl cert
  check_commutes := by
    intro kind claim cert; cases kind; rcases claim with ⟨_, _, _⟩; rfl
  meaning_preserved := by
    intro kind claim meaningful; cases kind; rcases claim with ⟨_, _, _⟩; exact meaningful

theorem priorInclusion_conservative :
    (priorInclusion priorLayer extContract).toTheoryTranslation.Conservative where
  scope_reflecting := by
    intro kind claim inScope; cases kind; rcases claim with ⟨_, _, _⟩; exact inScope
  meaning_reflecting := by
    intro kind claim meaningful; cases kind; rcases claim with ⟨_, _, _⟩; exact meaningful

def extModelClaim (formula : extTheory.Claim ()) :
    LowerContract (Statement priorStatement extTheory) 1 where
  targetLevel := ⟨0, by decide⟩
  kind := .modelSound
  statement := .inr formula

def extSourceSoundClaim (formula : extTheory.Claim ()) :
    LowerContract (Statement priorStatement extTheory) 1 where
  targetLevel := ⟨0, by decide⟩
  kind := .sourceSound
  statement := .inr formula

/-- Conservative certified inclusion of `extContract` into `.modelSound` of the
extended layer. -/
def extInclusion :
    CertifiedTranslation extContract
      (layer priorLayer extContract).toAuthorityContract where
  mapKind := id
  mapSignature := fun _ => (layer priorLayer extContract).toTheoryFamily.signatureOf ()
  signature_commutes := by intro kind; cases kind; rfl
  mapClaim := fun _ formula => extModelClaim formula
  mapCertificate := fun _ cert => .inr cert
  check_commutes := by intro kind _ _; cases kind; rfl
  meaning_preserved := by intro kind _ meaningful; cases kind; exact meaningful

theorem extInclusion_conservative :
    (extInclusion priorLayer extContract).toTheoryTranslation.Conservative where
  scope_reflecting := by intro kind _ inScope; cases kind; exact inScope
  meaning_reflecting := by intro kind _ meaningful; cases kind; exact meaningful

theorem ext_claim_rejects_prior_certificate
    (formula : extTheory.Claim ()) (cert : priorLayer.Certificate) :
    (checker priorLayer extContract).check (extModelClaim formula) (.inl cert) = false :=
  rfl

theorem prior_claim_rejects_ext_certificate
    (claim : LowerContract priorStatement 1) (cert : extContract.Certificate ()) :
    (checker priorLayer extContract).check
      (liftPriorClaim (extTheory := extTheory) claim) (.inr cert) = false :=
  rfl

theorem ext_sourceSound_rejected
    (formula : extTheory.Claim ()) (cert : extContract.Certificate ()) :
    (checker priorLayer extContract).check (extSourceSoundClaim formula) (.inr cert) = false :=
  rfl

end

end Mettapedia.GSLT.LanguageDef.ModelSoundLaneExtension

end
