module

public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
public import Mettapedia.PLN.Core.PLNCanonicalAPI

/-!
# Chapter 12 Intensional-Inheritance Canaries

Executable fixture theorems for Chapter-12 mixed-channel behavior:

1. Positive: extensional-projection mixed policy returns extensional evidence.
2. Positive: ASSOC-projection mixed policy returns ASSOC evidence.
3. Negative: these two projections are not equivalent on a split-evidence fixture.
-/


@[expose] public section

namespace Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalCanary

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Bridges.Languages
open Mettapedia.PLN.ConceptGeometry.AssocPat
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped ENNReal

/-- Toy untyped query family for Chapter-12 inheritance channels. -/
inductive ToyInheritanceQuery where
  | ext : Bool → Bool → ToyInheritanceQuery
  | assoc : Bool → Bool → ToyInheritanceQuery
  | pat : Bool → Bool → ToyInheritanceQuery
  deriving DecidableEq, Repr

/-- Triple-state fixture: extensional / ASSOC / PAT evidence channels. -/
abbrev ToyState := Mettapedia.PLN.Evidence.BinaryEvidence × Mettapedia.PLN.Evidence.BinaryEvidence × Mettapedia.PLN.Evidence.BinaryEvidence

noncomputable instance : EvidenceType ToyState where
  toAddCommMonoid := inferInstance

instance : BinaryWorldModel ToyState ToyInheritanceQuery where
  evidence W q :=
    match q with
    | .ext _ _ => W.1
    | .assoc _ _ => W.2.1
    | .pat _ _ => W.2.2
  evidence_add W₁ W₂ q := by
    cases q <;> simp [Prod.fst_add, Prod.snd_add]
  evidence_zero q := by
    cases q <;> rfl

def toyExt (a b : Bool) : ToyInheritanceQuery := .ext a b
def toyAssoc (a b : Bool) : ToyInheritanceQuery := .assoc a b
def toyPat (a b : Bool) : ToyInheritanceQuery := .pat a b

/-- Mixed-query policy that projects to the extensional channel. -/
def encMixedExtensional :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder Bool ToyInheritanceQuery :=
  Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedAsExtensional toyExt toyAssoc toyPat

/-- Mixed-query policy that projects to the ASSOC channel. -/
def encMixedAssoc :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder Bool ToyInheritanceQuery :=
  Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedAsAssoc toyExt toyAssoc toyPat

/-- Split fixture: extensional and ASSOC channels intentionally disagree. -/
def Wsplit : ToyState := (⟨3, 1⟩, ⟨1, 4⟩, ⟨0, 2⟩)

/-- Positive canary: extensional-projection mixed policy equals extensional evidence. -/
theorem canary_mixed_extensional_projection :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedExtensional true false
      =
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.extensionalEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedExtensional true false := by
  rfl

/-- Positive canary: ASSOC-projection mixed policy equals ASSOC evidence. -/
theorem canary_mixed_assoc_projection :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedAssoc true false
      =
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.intensionalAssocEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedAssoc true false := by
  rfl

/-- Negative canary (non-equivalence):
on `Wsplit`, extensional-projection and ASSOC-projection mixed policies diverge. -/
theorem canary_mixed_projection_non_equivalent :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedExtensional true false
      ≠
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedEvidence
        (State := ToyState) (Atom := Bool) (Query := ToyInheritanceQuery)
        Wsplit encMixedAssoc true false := by
  intro hEq
  have hpos : (3 : ℝ≥0∞) = 1 := by
    exact congrArg Mettapedia.PLN.Evidence.BinaryEvidence.pos (by simpa [Wsplit, encMixedExtensional, encMixedAssoc,
      Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedEvidence, Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedQ,
      Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedAsExtensional, Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedAsAssoc,
      toyExt, toyAssoc] using hEq)
  norm_num at hpos

/-- Pattern-indexed query family for a concrete Ch.12 WM→OSLF threshold fixture. -/
inductive ToyPatternInheritanceQuery where
  | ext : Pattern → Pattern → ToyPatternInheritanceQuery
  | assoc : Pattern → Pattern → ToyPatternInheritanceQuery
  | pat : Pattern → Pattern → ToyPatternInheritanceQuery
  deriving DecidableEq, Repr

instance : BinaryWorldModel ToyState ToyPatternInheritanceQuery where
  evidence W q :=
    match q with
    | .ext _ _ => W.1
    | .assoc _ _ => W.2.1
    | .pat _ _ => W.2.2
  evidence_add W₁ W₂ q := by
    cases q <;> simp [Prod.fst_add, Prod.snd_add]
  evidence_zero q := by
    cases q <;> rfl

def toyPatternExt (a b : Pattern) : ToyPatternInheritanceQuery := .ext a b
def toyPatternAssoc (a b : Pattern) : ToyPatternInheritanceQuery := .assoc a b
def toyPatternPat (a b : Pattern) : ToyPatternInheritanceQuery := .pat a b

def encPatternMixedExtensional :
    Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder Pattern ToyPatternInheritanceQuery :=
  Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedAsExtensional toyPatternExt toyPatternAssoc toyPatternPat

def WsplitPattern : ToyState := Wsplit

/-- Concrete finite Ch.12 endpoint:
Bayes-normal selector + lower-threshold gate over the extensional-projection
mixed policy, composed through WM rewrite and OSLF truth transport. -/
theorem canary_end_to_end_bayesNormal_lower_threshold :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ToyState) (Srt := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceSort)
        (Query := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryFamily ToyPatternInheritanceQuery)
        (Ctx := Mettapedia.PLN.WorldModel.WorldModelITVHypercube.CtxOfInterval .bayesNormal)
        (Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .bayesNormal)
        Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform WsplitPattern
        0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed
          encPatternMixedExtensional))
      (.atom "a0") (Pattern.fvar "p") := by
  refine Mettapedia.PLN.Core.PLNCanonicalAPI.intensional_mixed_assoc_threshold_atom_of_interval
    (State := ToyState) (Query := ToyPatternInheritanceQuery)
    .bayesNormal (R := fun _ _ => True) Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform
    encPatternMixedExtensional (fun e _ => e) True ?_ WsplitPattern
    "a0" (Pattern.fvar "p") (fun itv => itv.lower) 0 trivial ?_
  · intro _
    exact Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedPolicyAssoc_mixedAsExtensional
      (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
      toyPatternExt toyPatternAssoc toyPatternPat
  · simpa [encPatternMixedExtensional, WsplitPattern,
      Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed] using
      (((Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .bayesNormal).eval
        Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform
        ((Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.extensionalEvidence
          (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
          WsplitPattern encPatternMixedExtensional (Pattern.fvar "a0") (Pattern.fvar "p")))).lower_in_unit.1)

/-- Concrete finite Ch.12 endpoint:
Bayes-exact selector + lower-threshold gate over the extensional-projection
mixed policy, composed through WM rewrite and OSLF truth transport. -/
theorem canary_end_to_end_bayesExact_lower_threshold :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ToyState) (Srt := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceSort)
        (Query := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryFamily ToyPatternInheritanceQuery)
        (Ctx := Mettapedia.PLN.WorldModel.WorldModelITVHypercube.CtxOfInterval .bayesExact)
        (Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .bayesExact)
        Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform WsplitPattern
        0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed
          encPatternMixedExtensional))
      (.atom "a0") (Pattern.fvar "p") := by
  refine Mettapedia.PLN.Core.PLNCanonicalAPI.intensional_mixed_assoc_threshold_atom_of_interval
    (State := ToyState) (Query := ToyPatternInheritanceQuery)
    .bayesExact (R := fun _ _ => True) Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform
    encPatternMixedExtensional (fun e _ => e) True ?_ WsplitPattern
    "a0" (Pattern.fvar "p") (fun itv => itv.lower) 0 trivial ?_
  · intro _
    exact Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedPolicyAssoc_mixedAsExtensional
      (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
      toyPatternExt toyPatternAssoc toyPatternPat
  · simpa [encPatternMixedExtensional, WsplitPattern,
      Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed] using
      (((Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .bayesExact).eval
        Mettapedia.PLN.Evidence.EvidenceClass.BinaryContext.uniform
        ((Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.extensionalEvidence
          (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
          WsplitPattern encPatternMixedExtensional (Pattern.fvar "a0") (Pattern.fvar "p")))).lower_in_unit.1)

/-- Concrete finite Ch.12 endpoint:
Walley selector + lower-threshold gate over the extensional-projection
mixed policy, composed through WM rewrite and OSLF truth transport. -/
theorem canary_end_to_end_walley_lower_threshold :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ToyState) (Srt := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceSort)
        (Query := Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryFamily ToyPatternInheritanceQuery)
        (Ctx := Mettapedia.PLN.WorldModel.WorldModelITVHypercube.CtxOfInterval .walleyIDM)
        (Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .walleyIDM)
        Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet.IDMPredictiveContext.default WsplitPattern
        0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed
          encPatternMixedExtensional))
      (.atom "a0") (Pattern.fvar "p") := by
  refine Mettapedia.PLN.Core.PLNCanonicalAPI.intensional_mixed_assoc_threshold_atom_of_interval
    (State := ToyState) (Query := ToyPatternInheritanceQuery)
    .walleyIDM (R := fun _ _ => True) Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet.IDMPredictiveContext.default
    encPatternMixedExtensional (fun e _ => e) True ?_ WsplitPattern
    "a0" (Pattern.fvar "p") (fun itv => itv.lower) 0 trivial ?_
  · intro _
    exact Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.mixedPolicyAssoc_mixedAsExtensional
      (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
      toyPatternExt toyPatternAssoc toyPatternPat
  · simpa [encPatternMixedExtensional, WsplitPattern,
      Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed] using
      (((Mettapedia.PLN.WorldModel.WorldModelITVHypercube.semanticsOfInterval .walleyIDM).eval
        Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet.IDMPredictiveContext.default
        ((Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel.InheritanceQueryBuilder.extensionalEvidence
          (State := ToyState) (Atom := Pattern) (Query := ToyPatternInheritanceQuery)
          WsplitPattern encPatternMixedExtensional (Pattern.fvar "a0") (Pattern.fvar "p")))).lower_in_unit.1)

end Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalCanary
