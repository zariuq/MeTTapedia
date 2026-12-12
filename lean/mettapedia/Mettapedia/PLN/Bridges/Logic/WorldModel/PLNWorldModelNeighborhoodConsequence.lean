module

public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhoodCompleteness
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeConsequence
public import Mettapedia.Logic.GovernanceReasoning.Core
public import Foundation.Modal.Neighborhood.Logic.EMT
public import Foundation.Modal.Neighborhood.Logic.ED
public import Foundation.Modal.Neighborhood.Logic.EK
public import Foundation.Modal.Neighborhood.Logic.EC
public import Foundation.Modal.Neighborhood.Logic.EMK
public import Foundation.Modal.Neighborhood.Logic.EMC
public import Foundation.Modal.Entailment.Basic

/-!
# Neighborhood WM Consequence Rules (Modal/Deontic-Style Layer)

This module extends neighborhood WM closure beyond implication-only endpoints:

1. Refines proof-theoretic implication (`𝓢 ⊢ φ ➝ ψ`) into a `WMConsequenceRule`.
2. Adds modal rule families (`□→□`, `◇→◇`) on top of that refinement.
3. Provides governance-style neighborhood lifts parallel to Kripke endpoints:
   - reflexive-style: `□φ ⪯ φ` (T-like)
   - obligation/permission-style: `□φ ⪯ ◇φ` (D-like)
-/

@[expose] public section

namespace Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhoodConsequence

open LO
open LO.Modal
open LO.Modal.Entailment
open Formula.Neighborhood
open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.GovernanceReasoning.Core
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhood
open Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhoodCompleteness
open Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeConsequence
open scoped ENNReal

abbrev NeighborhoodState := Multiset PointedNeighborhood

/-- State-indexed frame-class side condition for neighborhood WM states. -/
def inFrameClass (C : Neighborhood.FrameClass) (W : NeighborhoodState) : Prop :=
  ∀ pn ∈ W, pn.model.toFrame ∈ C

theorem inFrameClass.to_mem
    {C : Neighborhood.FrameClass}
    {W : NeighborhoodState}
    (hW : inFrameClass C W) :
    ∀ pn ∈ W, pn.model.toFrame ∈ C := by
  exact hW

/-- Rule-level refinement: provable implication yields a WM consequence rule. -/
def wmConsequenceRule_of_provable_imp
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (φ ψ : (LO.Modal.Formula ℕ))
    (hprov : 𝓢 ⊢ (φ ➝ ψ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) where
  side := inFrameClass C
  premise := φ
  conclusion := ψ
  sound := by
    intro W hW
    exact
      multiset_strength_le_of_provable_imp
        (S := S) (𝓢 := 𝓢) (C := C)
        (W := W) (φ := φ) (ψ := ψ)
        (inFrameClass.to_mem hW) hprov

/-- Modal family wrapper: from `⊢ □φ ➝ □ψ` to a WM consequence rule. -/
def wmBoxConsequenceRule_of_provable_imp
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (φ ψ : (LO.Modal.Formula ℕ))
    (hprov : 𝓢 ⊢ (□φ ➝ □ψ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := S) (𝓢 := 𝓢) (C := C) (φ := □φ) (ψ := □ψ) hprov

/-- Modal family wrapper: from `⊢ ◇φ ➝ ◇ψ` to a WM consequence rule. -/
def wmDiaConsequenceRule_of_provable_imp
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (φ ψ : (LO.Modal.Formula ℕ))
    (hprov : 𝓢 ⊢ (◇φ ➝ ◇ψ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := S) (𝓢 := 𝓢) (C := C) (φ := ◇φ) (ψ := ◇ψ) hprov

/-- Governance-style neighborhood lift parallel to Kripke `rexist_reflexive_bridge`:
`□φ ⪯ φ` under EMT frame-class side assumptions. -/
theorem wm_rexist_reflexive_strength_le_EMT
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : ∀ pn ∈ W, pn.model.toFrame ∈ Neighborhood.FrameClass.EMT) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φ := by
  have hprov : Modal.EMT ⊢ (□φ ➝ φ) := by
    exact (axiomT! (𝓢 := Modal.EMT) (φ := φ))
  exact
    multiset_strength_le_of_provable_imp
      (S := Logic ℕ) (𝓢 := Modal.EMT) (C := Neighborhood.FrameClass.EMT)
      (W := W) (φ := □φ) (ψ := φ) hW hprov

/-- Governance-style neighborhood lift parallel to Kripke `dts_ob_pe_modal`:
`□φ ⪯ ◇φ` under ED frame-class side assumptions. -/
theorem wm_ob_pe_strength_le_ED
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : ∀ pn ∈ W, pn.model.toFrame ∈ Neighborhood.FrameClass.ED) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (◇φ) := by
  have hprov : Modal.ED ⊢ (□φ ➝ ◇φ) := by
    exact (axiomD! (𝓢 := Modal.ED) (φ := φ))
  exact
    multiset_strength_le_of_provable_imp
      (S := Logic ℕ) (𝓢 := Modal.ED) (C := Neighborhood.FrameClass.ED)
      (W := W) (φ := □φ) (ψ := ◇φ) hW hprov

/-- Rule packaging for the reflexive-style neighborhood bridge `□φ ⪯ φ`. -/
def wmRexistReflexiveConsequenceRuleNeighborhood (φ : (LO.Modal.Formula ℕ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := Logic ℕ) (𝓢 := Modal.EMT) (C := Neighborhood.FrameClass.EMT)
    (φ := □φ) (ψ := φ) (by exact (axiomT! (𝓢 := Modal.EMT) (φ := φ)))

/-- Rule packaging for the obligation/permission-style neighborhood bridge `□φ ⪯ ◇φ`. -/
def wmDtsObPeConsequenceRuleNeighborhood (φ : (LO.Modal.Formula ℕ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := Logic ℕ) (𝓢 := Modal.ED) (C := Neighborhood.FrameClass.ED)
    (φ := □φ) (ψ := ◇φ) (by exact (axiomD! (𝓢 := Modal.ED) (φ := φ)))

/-! ## Extended modal-family WM endpoints (K/C/Mk/McK) -/

/-- K-family WM endpoint (curried form): from a provable K-implication in a sound
frame class, obtain the corresponding multiset strength inequality. -/
theorem wm_k_curried_strength_le_of_provable
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W)
    (hprov : 𝓢 ⊢ (□(φ ➝ ψ) ➝ (□φ ➝ □ψ))) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ➝ ψ)) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ➝ □ψ) := by
  exact
    multiset_strength_le_of_provable_imp
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := □(φ ➝ ψ)) (ψ := (□φ ➝ □ψ))
      (inFrameClass.to_mem hW) hprov

/-- C-family WM endpoint: `(□φ ⋏ □ψ) ⪯ □(φ ⋏ ψ)` from provable C-implication. -/
theorem wm_c_strength_le_of_provable
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W)
    (hprov : 𝓢 ⊢ ((□φ ⋏ □ψ) ➝ □(φ ⋏ ψ))) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ⋏ □ψ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ⋏ ψ)) := by
  exact
    multiset_strength_le_of_provable_imp
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := (□φ ⋏ □ψ)) (ψ := □(φ ⋏ ψ))
      (inFrameClass.to_mem hW) hprov

/-- McK-family WM endpoint: `□◇φ ⪯ ◇□φ` from provable McKinsey implication. -/
theorem wm_mck_strength_le_of_provable
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W)
    (hprov : 𝓢 ⊢ (□◇φ ➝ ◇□φ)) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□◇φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (◇□φ) := by
  exact
    multiset_strength_le_of_provable_imp
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := □◇φ) (ψ := ◇□φ)
      (inFrameClass.to_mem hW) hprov

/-- Mk-family WM endpoint: `(□φ ⋏ ψ) ⪯ ◇(□□φ ⋏ ◇ψ)` from provable Mk implication. -/
theorem wm_mk_strength_le_of_provable
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W)
    (hprov : 𝓢 ⊢ (□φ ⋏ ψ ➝ ◇(□□φ ⋏ ◇ψ))) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ⋏ ψ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (◇(□□φ ⋏ ◇ψ)) := by
  exact
    multiset_strength_le_of_provable_imp
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := (□φ ⋏ ψ)) (ψ := ◇(□□φ ⋏ ◇ψ))
      (inFrameClass.to_mem hW) hprov

/-- McK-family WM endpoint from an explicit McKinsey axiom assumption. -/
theorem wm_mck_strength_le_of_axiomMcK
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    [HasAxiomMcK 𝓢]
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□◇φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (◇□φ) := by
  exact
    wm_mck_strength_le_of_provable
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := φ) hW
      (by exact (axiomMcK! (𝓢 := 𝓢) (φ := φ)))

/-- Mk-family WM endpoint from an explicit Makinson axiom assumption. -/
theorem wm_mk_strength_le_of_axiomMk
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    [HasAxiomMk 𝓢]
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass C W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ⋏ ψ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (◇(□□φ ⋏ ◇ψ)) := by
  exact
    wm_mk_strength_le_of_provable
      (S := S) (𝓢 := 𝓢) (C := C)
      (W := W) (φ := φ) (ψ := ψ) hW
      (by exact (axiomMk! (𝓢 := 𝓢) (φ := φ) (ψ := ψ)))

/-- McK-family consequence rule from an explicit McKinsey axiom assumption. -/
def wmMcKConsequenceRule_of_axiom
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    [HasAxiomMcK 𝓢]
    (φ : (LO.Modal.Formula ℕ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := S) (𝓢 := 𝓢) (C := C)
    (φ := □◇φ) (ψ := ◇□φ)
    (by exact (axiomMcK! (𝓢 := 𝓢) (φ := φ)))

/-- Mk-family consequence rule from an explicit Makinson axiom assumption. -/
def wmMkConsequenceRule_of_axiom
    {S : Type*} [Entailment S (LO.Modal.Formula ℕ)]
    {𝓢 : S}
    {C : Neighborhood.FrameClass}
    [Sound 𝓢 C]
    [HasAxiomMk 𝓢]
    (φ ψ : (LO.Modal.Formula ℕ)) :
    WMConsequenceRuleOn NeighborhoodState (LO.Modal.Formula ℕ) :=
  wmConsequenceRule_of_provable_imp
    (S := S) (𝓢 := 𝓢) (C := C)
    (φ := (□φ ⋏ ψ)) (ψ := ◇(□□φ ⋏ ◇ψ))
    (by exact (axiomMk! (𝓢 := 𝓢) (φ := φ) (ψ := ψ)))

/-! ### Concrete neighborhood instantiations for K/C families -/

theorem wm_k_curried_strength_le_EK
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.EK W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ➝ ψ)) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ➝ □ψ) := by
  exact
    wm_k_curried_strength_le_of_provable
      (S := Logic ℕ) (𝓢 := Modal.EK) (C := Neighborhood.FrameClass.EK)
      (W := W) (φ := φ) (ψ := ψ) hW
      (by exact (axiomK! (𝓢 := Modal.EK) (φ := φ) (ψ := ψ)))

theorem wm_k_curried_strength_le_EMK
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.EMK W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ➝ ψ)) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ➝ □ψ) := by
  exact
    wm_k_curried_strength_le_of_provable
      (S := Logic ℕ) (𝓢 := Modal.EMK) (C := Neighborhood.FrameClass.EMK)
      (W := W) (φ := φ) (ψ := ψ) hW
      (by exact (axiomK! (𝓢 := Modal.EMK) (φ := φ) (ψ := ψ)))

theorem wm_c_strength_le_EC
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.EC W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ⋏ □ψ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ⋏ ψ)) := by
  exact
    wm_c_strength_le_of_provable
      (S := Logic ℕ) (𝓢 := Modal.EC) (C := Neighborhood.FrameClass.EC)
      (W := W) (φ := φ) (ψ := ψ) hW
      (by exact (axiomC! (𝓢 := Modal.EC) (φ := φ) (ψ := ψ)))

theorem wm_c_strength_le_EMC
    (W : NeighborhoodState) (φ ψ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.EMC W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□φ ⋏ □ψ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W (□(φ ⋏ ψ)) := by
  exact
    wm_c_strength_le_of_provable
      (S := Logic ℕ) (𝓢 := Modal.EMC) (C := Neighborhood.FrameClass.EMC)
      (W := W) (φ := φ) (ψ := ψ) hW
      (by exact (axiomC! (𝓢 := Modal.EMC) (φ := φ) (ψ := ψ)))

/-! ## Governance-operator translation to neighborhood queries -/

/-- Translation of governance modalities into neighborhood modal formulas. -/
def governanceModalityToNeighborhood (m : DeonticModality) (φ : (LO.Modal.Formula ℕ)) : (LO.Modal.Formula ℕ) :=
  match m with
  | .rexist => □φ
  | .obligatory => □φ
  | .permitted => ◇φ
  | .forbidden => □(∼φ)
  | .optional => (◇φ ⋏ ◇(∼φ))

@[simp] theorem governanceModalityToNeighborhood_rexist (φ : (LO.Modal.Formula ℕ)) :
    governanceModalityToNeighborhood .rexist φ = □φ := rfl

@[simp] theorem governanceModalityToNeighborhood_obligatory (φ : (LO.Modal.Formula ℕ)) :
    governanceModalityToNeighborhood .obligatory φ = □φ := rfl

@[simp] theorem governanceModalityToNeighborhood_permitted (φ : (LO.Modal.Formula ℕ)) :
    governanceModalityToNeighborhood .permitted φ = ◇φ := rfl

/-- Collapse governance action labels on box operators to neighborhood box. -/
def governanceBoxActionToNeighborhood (a : DeonticAct) (φ : (LO.Modal.Formula ℕ)) : (LO.Modal.Formula ℕ) :=
  match a with
  | .rexist | .obligatory | .permitted | .forbidden | .optional => □φ

@[simp] theorem governanceBoxActionToNeighborhood_rexist (φ : (LO.Modal.Formula ℕ)) :
    governanceBoxActionToNeighborhood .rexist φ = □φ := rfl

@[simp] theorem governanceBoxActionToNeighborhood_obligatory (φ : (LO.Modal.Formula ℕ)) :
    governanceBoxActionToNeighborhood .obligatory φ = □φ := rfl

@[simp] theorem governanceBoxActionToNeighborhood_forbidden (φ : (LO.Modal.Formula ℕ)) :
    governanceBoxActionToNeighborhood .forbidden φ = □φ := rfl

/-- Collapse governance action labels on diamond operators to neighborhood diamond. -/
def governanceDiamondActionToNeighborhood (a : DeonticAct) (φ : (LO.Modal.Formula ℕ)) : (LO.Modal.Formula ℕ) :=
  match a with
  | .rexist | .obligatory | .permitted | .forbidden | .optional => ◇φ

@[simp] theorem governanceDiamondActionToNeighborhood_permitted (φ : (LO.Modal.Formula ℕ)) :
    governanceDiamondActionToNeighborhood .permitted φ = ◇φ := rfl

@[simp] theorem governanceDiamondActionToNeighborhood_optional (φ : (LO.Modal.Formula ℕ)) :
    governanceDiamondActionToNeighborhood .optional φ = ◇φ := rfl

/-- Recursive translation from governance modal formulas to neighborhood formulas.
Mu/nu formulas are outside the current Chapter-8 bridge and map to `none`. -/
def translateGovernanceFormulaToNeighborhood :
    Formula DeonticAct 0 → Option (LO.Modal.Formula ℕ)
  | .tt => some ⊤
  | .ff => some ⊥
  | .neg φ =>
      Option.map (fun ψ => ∼ψ) (translateGovernanceFormulaToNeighborhood φ)
  | .conj φ ψ => do
      let φ' ← translateGovernanceFormulaToNeighborhood φ
      let ψ' ← translateGovernanceFormulaToNeighborhood ψ
      pure (φ' ⋏ ψ')
  | .disj φ ψ => do
      let φ' ← translateGovernanceFormulaToNeighborhood φ
      let ψ' ← translateGovernanceFormulaToNeighborhood ψ
      pure (φ' ⋎ ψ')
  | .diamond a φ =>
      Option.map (governanceDiamondActionToNeighborhood a)
        (translateGovernanceFormulaToNeighborhood φ)
  | .box a φ =>
      Option.map (governanceBoxActionToNeighborhood a)
        (translateGovernanceFormulaToNeighborhood φ)
  | .mu _ => none
  | .nu _ => none
  | .var i => nomatch i

@[simp] theorem translateGovernanceFormulaToNeighborhood_neg
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (.neg φ) =
      Option.map (fun ψ => ∼ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  simp [translateGovernanceFormulaToNeighborhood]

@[simp] theorem translateGovernanceFormulaToNeighborhood_conj
    (φ ψ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (.conj φ ψ) =
      (do
        let φ' ← translateGovernanceFormulaToNeighborhood φ
        let ψ' ← translateGovernanceFormulaToNeighborhood ψ
        pure (φ' ⋏ ψ')) := by
  simp [translateGovernanceFormulaToNeighborhood]

@[simp] theorem translateGovernanceFormulaToNeighborhood_disj
    (φ ψ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (.disj φ ψ) =
      (do
        let φ' ← translateGovernanceFormulaToNeighborhood φ
        let ψ' ← translateGovernanceFormulaToNeighborhood ψ
        pure (φ' ⋎ ψ')) := by
  simp [translateGovernanceFormulaToNeighborhood]

@[simp] theorem translateGovernanceFormulaToNeighborhood_rexistFormula
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (rexistFormula φ) =
      Option.map (fun ψ => □ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  cases htr : translateGovernanceFormulaToNeighborhood φ <;>
    simp [translateGovernanceFormulaToNeighborhood, rexistFormula, htr]

@[simp] theorem translateGovernanceFormulaToNeighborhood_obFormula
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (obFormula φ) =
      Option.map (fun ψ => □ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  cases htr : translateGovernanceFormulaToNeighborhood φ <;>
    simp [translateGovernanceFormulaToNeighborhood, obFormula, htr]

@[simp] theorem translateGovernanceFormulaToNeighborhood_peFormula
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (peFormula φ) =
      Option.map (fun ψ => ◇ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  cases htr : translateGovernanceFormulaToNeighborhood φ <;>
    simp [translateGovernanceFormulaToNeighborhood, peFormula, htr]

@[simp] theorem translateGovernanceFormulaToNeighborhood_forbiddenBox
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (.box .forbidden φ) =
      Option.map (fun ψ => □ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  cases htr : translateGovernanceFormulaToNeighborhood φ <;>
    simp [translateGovernanceFormulaToNeighborhood, htr]

@[simp] theorem translateGovernanceFormulaToNeighborhood_optionalDiamond
    (φ : Formula DeonticAct 0) :
    translateGovernanceFormulaToNeighborhood (.diamond .optional φ) =
      Option.map (fun ψ => ◇ψ) (translateGovernanceFormulaToNeighborhood φ) := by
  cases htr : translateGovernanceFormulaToNeighborhood φ <;>
    simp [translateGovernanceFormulaToNeighborhood, htr]

theorem wm_governance_rexist_strength_le
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.EMT W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .rexist φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φ := by
  simpa [governanceModalityToNeighborhood] using
    (wm_rexist_reflexive_strength_le_EMT (W := W) (φ := φ) hW)

theorem wm_governance_ob_pe_strength_le
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hW : inFrameClass Neighborhood.FrameClass.ED W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .permitted φ) := by
  simpa [governanceModalityToNeighborhood] using
    (wm_ob_pe_strength_le_ED (W := W) (φ := φ) hW)

theorem wm_governance_rexist_strength_le_of_translation
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (_htr : translateGovernanceFormulaToNeighborhood φ = some φn)
    (hW : inFrameClass Neighborhood.FrameClass.EMT W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .rexist φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φn := by
  exact wm_governance_rexist_strength_le (W := W) (φ := φn) hW

theorem wm_governance_ob_pe_strength_le_of_translation
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (_htr : translateGovernanceFormulaToNeighborhood φ = some φn)
    (hW : inFrameClass Neighborhood.FrameClass.ED W) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .permitted φn) := by
  exact wm_governance_ob_pe_strength_le (W := W) (φ := φn) hW

theorem wm_governance_forbidden_shape_of_translation
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (_htr : translateGovernanceFormulaToNeighborhood φ = some φn) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .forbidden φn) =
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory (∼φn)) := by
  simp [governanceModalityToNeighborhood]

theorem wm_governance_optional_shape_of_translation
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (_htr : translateGovernanceFormulaToNeighborhood φ = some φn) :
    BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .optional φn) =
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W ((governanceModalityToNeighborhood .permitted φn) ⋏
          (governanceModalityToNeighborhood .permitted (∼φn))) := by
  simp [governanceModalityToNeighborhood]

/-- Single theorem block exposing translated governance endpoints over neighborhood WM states. -/
theorem governance_translation_endpoint_block
    (W : NeighborhoodState) (φ : (LO.Modal.Formula ℕ))
    (hEMT : inFrameClass Neighborhood.FrameClass.EMT W)
    (hED : inFrameClass Neighborhood.FrameClass.ED W) :
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .rexist φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φ) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory φ) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .permitted φ)) := by
  constructor
  · exact wm_governance_rexist_strength_le (W := W) (φ := φ) hEMT
  · exact wm_governance_ob_pe_strength_le (W := W) (φ := φ) hED

/-- Formula-level governance endpoint block via recursive translation output. -/
theorem governance_translation_endpoint_block_of_formula
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (_htr : translateGovernanceFormulaToNeighborhood φ = some φn)
    (hEMT : inFrameClass Neighborhood.FrameClass.EMT W)
    (hED : inFrameClass Neighborhood.FrameClass.ED W) :
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .rexist φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φn) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .permitted φn)) := by
  exact governance_translation_endpoint_block (W := W) (φ := φn) hEMT hED

/-- Formula-level governance endpoint block extended with forbidden/optional shape preservation. -/
theorem governance_translation_endpoint_block_of_formula_extended
    (W : NeighborhoodState) (φ : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (htr : translateGovernanceFormulaToNeighborhood φ = some φn)
    (hEMT : inFrameClass Neighborhood.FrameClass.EMT W)
    (hED : inFrameClass Neighborhood.FrameClass.ED W) :
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .rexist φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) W φn) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .permitted φn)) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .forbidden φn) =
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .obligatory (∼φn))) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W (governanceModalityToNeighborhood .optional φn) =
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ))
        W ((governanceModalityToNeighborhood .permitted φn) ⋏
          (governanceModalityToNeighborhood .permitted (∼φn)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wm_governance_rexist_strength_le_of_translation
      (W := W) (φ := φ) (φn := φn) htr hEMT
  · exact wm_governance_ob_pe_strength_le_of_translation
      (W := W) (φ := φ) (φn := φn) htr hED
  · exact wm_governance_forbidden_shape_of_translation
      (W := W) (φ := φ) (φn := φn) htr
  · exact wm_governance_optional_shape_of_translation
      (W := W) (φ := φ) (φn := φn) htr

section Parallel

variable {S : Type*}

/-- Kripke and neighborhood reflexive-style lifts in one parallel endpoint theorem. -/
theorem kripke_neighborhood_rexist_parallel
    (Wk : Multiset (PointedDeonticKripke S))
    (Wn : NeighborhoodState)
    (φk : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (hrefl : ∀ pk : PointedDeonticKripke S, ∀ s, pk.lts.trans s .rexist s)
    (hWn : ∀ pn ∈ Wn, pn.model.toFrame ∈ Neighborhood.FrameClass.EMT) :
    (BinaryWorldModel.queryStrength
        (State := Multiset (PointedDeonticKripke S)) (Query := Formula DeonticAct 0)
        Wk (rexistFormula φk) ≤
      BinaryWorldModel.queryStrength
        (State := Multiset (PointedDeonticKripke S)) (Query := Formula DeonticAct 0)
        Wk φk) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) Wn (□φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) Wn φn) := by
  constructor
  · exact wm_rexist_reflexive_strength_le (W := Wk) (φ := φk) hrefl
  · exact wm_rexist_reflexive_strength_le_EMT (W := Wn) (φ := φn) hWn

/-- Kripke and neighborhood obligation/permission-style lifts in one parallel endpoint theorem. -/
theorem kripke_neighborhood_ob_pe_parallel
    (Wk : Multiset (PointedDeonticKripke S))
    (Wn : NeighborhoodState)
    (φk : Formula DeonticAct 0) (φn : (LO.Modal.Formula ℕ))
    (hser : ∀ pk : PointedDeonticKripke S, DeonticSeriality pk.lts)
    (htotal : ∀ pk : PointedDeonticKripke S, ∀ s, ∃ s', pk.lts.trans s .obligatory s')
    (hWn : ∀ pn ∈ Wn, pn.model.toFrame ∈ Neighborhood.FrameClass.ED) :
    (BinaryWorldModel.queryStrength
        (State := Multiset (PointedDeonticKripke S)) (Query := Formula DeonticAct 0)
        Wk (obFormula φk) ≤
      BinaryWorldModel.queryStrength
        (State := Multiset (PointedDeonticKripke S)) (Query := Formula DeonticAct 0)
        Wk (peFormula φk)) ∧
    (BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) Wn (□φn) ≤
      BinaryWorldModel.queryStrength (State := NeighborhoodState) (Query := (LO.Modal.Formula ℕ)) Wn (◇φn)) := by
  constructor
  · exact wm_dts_ob_pe_strength_le (W := Wk) (φ := φk) hser htotal
  · exact wm_ob_pe_strength_le_ED (W := Wn) (φ := φn) hWn

end Parallel

end Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhoodConsequence
