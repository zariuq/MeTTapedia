module

public import Mettapedia.OSLF.Formula
public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.PLN.WorldModel.BinaryWorldModel
public import Mettapedia.PLN.Evidence.IdentityEvidence

/-!
# Identity BinaryEvidence Transfer (Framework-Level)

Generic OSLF semantic transfer wrapper for guarded identity-evidence layers.

This module is intentionally independent of GF/Pi/Rho internals. It provides:
- an identity-aware atom semantics constructor over any `BinaryWorldModel`,
- conservative disabled-mode equivalence (`enabled = false`),
- checker-soundness reuse through the disabled-mode bridge.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.IdentityEvidenceTransfer

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.Evidence.IdentityEvidence
open Mettapedia.OSLF.Formula
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.TypeSynthesis

open scoped ENNReal

section Generic

variable {State : Type*} [EvidenceType State]
variable {Query Entity : Type*} [BinaryWorldModel State Query]

/-- Generic identity layer config for atom/query transport. -/
structure IdentityAtomLayerConfig (Entity Query : Type*) where
  entityOf : Pattern → Entity
  queryOfAtom : String → Pattern → Query
  idEvidence : IdEvidence Entity
  thresholds : TransportThresholds
  enabled : Bool

/-- Generic guarded identity transport for atom evidence. -/
noncomputable def transferAtomEvidence
    (cfg : IdentityAtomLayerConfig Entity Query)
    (W : State)
    (a : String)
    (src dst : Pattern) : BinaryEvidence :=
  transportAcrossIdentityIf cfg.enabled cfg.idEvidence cfg.thresholds
    (cfg.entityOf src) (cfg.entityOf dst)
    (BinaryWorldModel.evidence W (cfg.queryOfAtom a src))

/-- Base (non-identity) threshold atom semantics. -/
noncomputable def atomSemBase
    (cfg : IdentityAtomLayerConfig Entity Query)
    (W : State)
    (threshold : ℝ≥0∞) : AtomSem :=
  fun a p => threshold ≤ BinaryEvidence.toStrength (BinaryWorldModel.evidence W (cfg.queryOfAtom a p))

/-- Identity-aware threshold atom semantics. -/
noncomputable def atomSemWithIdentity
    (cfg : IdentityAtomLayerConfig Entity Query)
    (W : State)
    (threshold : ℝ≥0∞) : AtomSem :=
  fun a p => threshold ≤ BinaryEvidence.toStrength (transferAtomEvidence cfg W a p p)

/-- Identity-aware observations admitted to a language's canonical OSLF. -/
noncomputable def equationAtomSemWithIdentityUsing
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (cfg : IdentityAtomLayerConfig Entity Query)
    (W : State) (threshold : ℝ≥0∞) : EquationAtomSemUsing relEnv lang :=
  saturateAtomSemUsing relEnv lang (atomSemWithIdentity cfg W threshold)

/-- Pointwise-equivalent atom interpretations induce equivalent formula
semantics, at every frame and every scope environment.  The generator case is
where the environment has to be general: its body is read under one more
binding than the generator itself. -/
theorem semEnv_iff_of_atomSem_pointwise
    {R : Pattern → Pattern → Prop} {F : PredFrame}
    {I J : AtomSem}
    (hIJ : ∀ a p, I a p ↔ J a p)
    (φ : OSLFFormula) :
    ∀ (env : ScopeEnv) (p : Pattern),
      semEnv R F I env φ p ↔ semEnv R F J env φ p := by
  induction φ with
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | atom a => intro _ p; exact hIJ a p
  | and φ ψ ihφ ihψ => intro env p; exact and_congr (ihφ env p) (ihψ env p)
  | or φ ψ ihφ ihψ => intro env p; exact or_congr (ihφ env p) (ihψ env p)
  | imp φ ψ ihφ ihψ => intro env p; exact imp_congr (ihφ env p) (ihψ env p)
  | dia φ ih =>
      intro env p
      exact exists_congr fun q => and_congr_right fun _ => ih env q
  | box φ ih =>
      intro env p
      exact forall_congr' fun q => imp_congr_right fun _ => ih env q
  | var _ => intro _ _; exact Iff.rfl
  | emptyColl _ => intro _ _; exact Iff.rfl
  | headed label φ ih =>
      intro env p
      have body : (fun term : Pattern => ∃ inner : Pattern,
            term = .apply label [inner] ∧ semEnv R F I env φ inner)
          = (fun term : Pattern => ∃ inner : Pattern,
            term = .apply label [inner] ∧ semEnv R F J env φ inner) := by
        funext term
        exact propext (exists_congr fun inner => and_congr_right fun _ => ih env inner)
      simp only [semEnv, body]
  | cut kind φ ψ ihφ ihψ =>
      intro env p
      have body : (fun term : Pattern => ∃ leftParts rightParts : List Pattern,
            term = .collection kind (leftParts ++ rightParts) none ∧
              semEnv R F I env φ (.collection kind leftParts none) ∧
              semEnv R F I env ψ (.collection kind rightParts none))
          = (fun term : Pattern => ∃ leftParts rightParts : List Pattern,
            term = .collection kind (leftParts ++ rightParts) none ∧
              semEnv R F J env φ (.collection kind leftParts none) ∧
              semEnv R F J env ψ (.collection kind rightParts none)) := by
        funext term
        exact propext (exists_congr fun leftParts => exists_congr fun rightParts =>
          and_congr_right fun _ => and_congr (ihφ env _) (ihψ env _))
      simp only [semEnv, body]
  | mu φ ih =>
      intro env p
      have body : ∀ candidate : Pattern → Prop,
          semEnv R F I (ScopeEnv.push candidate env) φ
            = semEnv R F J (ScopeEnv.push candidate env) φ := by
        intro candidate
        funext t
        exact propext (ih (ScopeEnv.push candidate env) t)
      simp only [semEnv]
      constructor
      · intro holds candidate memc pre
        refine holds candidate memc ?_
        intro u hu
        rw [body candidate] at hu
        exact pre u hu
      · intro holds candidate memc pre
        refine holds candidate memc ?_
        intro u hu
        rw [← body candidate] at hu
        exact pre u hu

/-- Pointwise-equivalent atom interpretations induce equivalent formula
semantics. -/
theorem sem_iff_of_atomSem_pointwise
    {R : Pattern → Pattern → Prop}
    {I J : AtomSem}
    (hIJ : ∀ a p, I a p ↔ J a p)
    (φ : OSLFFormula)
    (p : Pattern) :
    sem R I φ p ↔ sem R J φ p :=
  semEnv_iff_of_atomSem_pointwise hIJ φ ScopeEnv.empty p

theorem transferAtomEvidence_disabled
    (cfg : IdentityAtomLayerConfig Entity Query)
    (hdis : cfg.enabled = false)
    (W : State)
    (a : String)
    (src dst : Pattern) :
    transferAtomEvidence cfg W a src dst =
      BinaryWorldModel.evidence W (cfg.queryOfAtom a src) := by
  simp [transferAtomEvidence, hdis, transportAcrossIdentityIf]

theorem atomSemWithIdentity_disabled
    (cfg : IdentityAtomLayerConfig Entity Query)
    (hdis : cfg.enabled = false)
    (W : State)
    (threshold : ℝ≥0∞)
    (a : String)
    (p : Pattern) :
    atomSemWithIdentity cfg W threshold a p =
      atomSemBase cfg W threshold a p := by
  simp [atomSemWithIdentity, atomSemBase, transferAtomEvidence_disabled, hdis]

/-- Generic conservative extension theorem:
`enabled = false` recovers base OSLF semantics for all formulas. -/
theorem sem_withIdentity_disabled_iff
    (cfg : IdentityAtomLayerConfig Entity Query)
    (hdis : cfg.enabled = false)
    (W : State)
    (threshold : ℝ≥0∞)
    (R : Pattern → Pattern → Prop)
    (φ : OSLFFormula)
    (p : Pattern) :
    sem R (atomSemWithIdentity cfg W threshold) φ p ↔
      sem R (atomSemBase cfg W threshold) φ p := by
  refine sem_iff_of_atomSem_pointwise
    (R := R)
    (I := atomSemWithIdentity cfg W threshold)
    (J := atomSemBase cfg W threshold)
    (hIJ := ?_) φ p
  intro a p'
  exact Iff.intro
    (fun h =>
      by
        simpa [atomSemWithIdentity_disabled (cfg := cfg) hdis (W := W)
          (threshold := threshold) (a := a) (p := p')] using h)
    (fun h =>
      by
        simpa [atomSemWithIdentity_disabled (cfg := cfg) hdis (W := W)
          (threshold := threshold) (a := a) (p := p')] using h)

/-- Framework-level checker bridge for identity-aware observations.

The executable atom checker may establish an authored representative; the
canonical OSLF observation is its least equation-invariant admission. -/
theorem checkLangUsing_sat_sound_withIdentity
    {relEnv : RelationEnv}
    (cfg : IdentityAtomLayerConfig Entity Query)
    (W : State)
    (threshold : ℝ≥0∞)
    {lang : LanguageDef.Source}
    {I_check : AtomCheck}
    (h_atoms :
      ∀ a p, I_check a p = true →
        atomSemWithIdentity cfg W threshold a p)
    {fuel : Nat} {p : Pattern} {φ : OSLFFormula}
    (hSat : checkLangUsing relEnv lang I_check fuel p φ = .sat) :
    scopedLangFormulaSemUsing relEnv lang
      (equationAtomSemWithIdentityUsing relEnv lang cfg W threshold) φ p := by
  exact checkLangUsing_scoped_sound (relEnv := relEnv) (lang := lang)
    (I_check := I_check)
    (I_sem := equationAtomSemWithIdentityUsing relEnv lang cfg W threshold)
    (h_atoms := fun atom term checked =>
      holds_saturateAtomSemUsing relEnv lang
        (atomSemWithIdentity cfg W threshold) atom term
        (h_atoms atom term checked))
    hSat

/-- Canonical framework endpoint packaging disabled-mode semantic transfer. -/
theorem identity_semantic_transfer_endpoint
    (cfg : IdentityAtomLayerConfig Entity Query)
    (hdis : cfg.enabled = false)
    (W : State)
    (threshold : ℝ≥0∞)
    (R : Pattern → Pattern → Prop)
    (φ : OSLFFormula)
    (p : Pattern) :
    (sem R (atomSemWithIdentity cfg W threshold) φ p ↔
      sem R (atomSemBase cfg W threshold) φ p) := by
  exact sem_withIdentity_disabled_iff
    (cfg := cfg) hdis (W := W) (threshold := threshold) (R := R) (φ := φ) (p := p)

end Generic

end Mettapedia.OSLF.Framework.IdentityEvidenceTransfer
