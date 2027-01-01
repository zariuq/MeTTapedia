module

public import Mettapedia.OSLF.Framework.MeTTaFullInstance
public import Mettapedia.OSLF.MeTTaIL.Engine
public import Mettapedia.OSLF.Framework.EvidenceSemantics
public import Mettapedia.PLN.WorldModel.BinaryWorldModel
public import Mettapedia.PLN.Bridges.CategoryTheory.EvidenceFibration
public import Mettapedia.CategoryTheory.PLNInstance

/-!
# MeTTaFullLegacy OSLF -> NTT Bridge

This module provides the direct evidence-to-NTT bridge for the MeTTaFullLegacy OSLF
instance, parallel to the GF `OSLFToNTT` composition layer.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.MeTTaToNTT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.MeTTaFullInstance
open Mettapedia.OSLF.Formula
open Mettapedia.PLN.Evidence
open Mettapedia.OSLF.Framework.EvidenceSemantics
open Mettapedia.PLN.WorldModel
open Mettapedia.CategoryTheory.PLNInstance
open Mettapedia.PLN.Bridges.CategoryTheory.EvidenceFibration

abbrev mettaFullLegacy : LanguageDef.Source := Mettapedia.OSLF.Framework.MeTTaFullInstance.mettaFullLegacy
/-- Compatibility alias retained for downstream imports during migration. -/
abbrev mettaFull : LanguageDef.Source := mettaFullLegacy

/-! ## 1. BinaryEvidence -> StagedReflectivePresentation -/

/-- Build a native type from a PLN object and evidence value. -/
def mettaEvidenceToNT (X : PLNObj) (e : BinaryEvidence) : EvidenceObject :=
  Sigma.mk X e

@[simp] theorem mettaEvidenceToNT_fst (X : PLNObj) (e : BinaryEvidence) :
    (mettaEvidenceToNT X e).1 = X := rfl

@[simp] theorem mettaEvidenceToNT_snd (X : PLNObj) (e : BinaryEvidence) :
    (mettaEvidenceToNT X e).2 = e := rfl

/-- BinaryEvidence order induces an NTT morphism. -/
def mettaEvidenceToNT_hom (X : PLNObj) (e₁ e₂ : BinaryEvidence) (h : e₁ ≤ e₂) :
    Hom (mettaEvidenceToNT X e₁) (mettaEvidenceToNT X e₂) :=
  PLift.up h

/-! ## 2. MeTTa OSLF evidence semantics -/

section WMBridge

variable {State : Type*}
variable [Mettapedia.PLN.Evidence.EvidenceClass.EvidenceType State]
variable [Mettapedia.PLN.WorldModel.BinaryWorldModel State Pattern]

/-- BinaryEvidence semantics for MeTTaFullLegacy formulas from a world-model state. -/
noncomputable def mettaSemE
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (φ : OSLFFormula) (p : Pattern) : BinaryEvidence :=
  semE (langSemanticReducesUsing relEnv mettaFull)
    (wmEvidenceAtomSem W queryOfAtom) φ p

@[simp] theorem mettaSemE_atom
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (a : String) (p : Pattern) :
    mettaSemE relEnv W queryOfAtom (.atom a) p =
      BinaryWorldModel.evidence W (queryOfAtom a p) := by
  simp [mettaSemE, wmEvidenceAtomSem]

/-- Revision of world states commutes with atom evidence in MeTTa semantics. -/
theorem mettaSemE_atom_revision
    (relEnv : RelationEnv)
    (W₁ W₂ : State)
    (queryOfAtom : String → Pattern → Pattern)
    (a : String) (p : Pattern) :
    mettaSemE relEnv (W₁ + W₂) queryOfAtom (.atom a) p =
      mettaSemE relEnv W₁ queryOfAtom (.atom a) p +
      mettaSemE relEnv W₂ queryOfAtom (.atom a) p := by
  simpa [mettaSemE] using
    semE_wm_atom_revision
      (W₁ := W₁) (W₂ := W₂) (queryOfAtom := queryOfAtom)
      (R := langSemanticReducesUsing relEnv mettaFull) (a := a) (p := p)

/-! ## 3. Formula -> StagedReflectivePresentation -/

/-- Lift MeTTa formula evidence evaluation into StagedReflectivePresentation. -/
noncomputable def mettaFormulaToNT
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (φ : OSLFFormula) (p : Pattern) (X : PLNObj) : EvidenceObject :=
  mettaEvidenceToNT X (mettaSemE relEnv W queryOfAtom φ p)

@[simp] theorem mettaFormulaToNT_snd
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (φ : OSLFFormula) (p : Pattern) (X : PLNObj) :
    (mettaFormulaToNT relEnv W queryOfAtom φ p X).2 =
      mettaSemE relEnv W queryOfAtom φ p := rfl

@[simp] theorem mettaFormulaToNT_atom
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (a : String) (p : Pattern) (X : PLNObj) :
    mettaFormulaToNT relEnv W queryOfAtom (.atom a) p X =
      mettaEvidenceToNT X (BinaryWorldModel.evidence W (queryOfAtom a p)) := by
  simp [mettaFormulaToNT]

/-- BinaryEvidence monotonicity between formulas yields an NTT morphism. -/
noncomputable def mettaFormulaToNT_hom
    (relEnv : RelationEnv)
    (W : State)
    (queryOfAtom : String → Pattern → Pattern)
    (p : Pattern) (X : PLNObj) (φ ψ : OSLFFormula)
    (hle : mettaSemE relEnv W queryOfAtom φ p ≤ mettaSemE relEnv W queryOfAtom ψ p) :
    Hom (mettaFormulaToNT relEnv W queryOfAtom φ p X)
        (mettaFormulaToNT relEnv W queryOfAtom ψ p X) :=
  PLift.up hle

end WMBridge

end Mettapedia.OSLF.Framework.MeTTaToNTT
