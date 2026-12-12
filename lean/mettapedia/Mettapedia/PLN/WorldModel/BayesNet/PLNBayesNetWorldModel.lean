module

public import Mettapedia.PLN.WorldModel.BinaryWorldModel
public import Mettapedia.PLN.Evidence.PLNJointEvidence
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DirectedGraph

/-!
# Bayesian-Network-Style World Models for PLN (Boolean CPT BinaryEvidence)

This module adds a first tractable sublayer under the `BinaryWorldModel` interface:

* A Bayesian-network-style posterior state is represented by **CPT evidence**:
  for each node `v` and each configuration of its parents, we store binary `BinaryEvidence`
  (counts supporting `v=true` vs `v=false` under that parent configuration).

This is still *evidence-first*: revision is additive (monoid `+`), and queries extract
`BinaryEvidence`.  The key bridge to the complete joint layer is an additive projection:

* from `JointEvidence n` (Dirichlet pseudo-counts over all `2^n` worlds),
  we can extract CPT evidence for any fixed BN graph by summing over compatible worlds.

This projection is a genuine monoid homomorphism at the evidence level, but it is not
information-preserving: it forgets correlations not captured by the BN factorization.
-/

@[expose] public section

namespace Mettapedia.PLN.WorldModel.BayesNet.PLNBayesNetWorldModel

open scoped Classical ENNReal

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Core.CompletePLN
open Mettapedia.PLN.Evidence.PLNJointEvidence
open Mettapedia.PLN.Evidence.PLNJointEvidence.JointEvidence
open Mettapedia.ProbabilityTheory.BayesianNetworks

/-! ## Boolean Bayesian-network graph (over propositional atoms `Fin n`) -/

/-- A Boolean BN structure over `n` propositional atoms: just a DAG on `Fin n`. -/
structure BoolBayesNet (n : ℕ) where
  graph : DirectedGraph (Fin n)
  acyclic : graph.IsAcyclic

namespace BoolBayesNet

variable {n : ℕ} (bn : BoolBayesNet n)

/-! ## Parent configurations -/

variable [DecidableRel bn.graph.edges]

/-- A parent configuration for a node `v`: an assignment of Booleans to its parents. -/
abbrev ParentConfig (v : Fin n) : Type :=
  ({ u : Fin n // u ∈ bn.graph.parents v } → Bool)

/-- A query for a single Boolean CPT entry: a node `v` plus a parent configuration. -/
abbrev CPTQuery : Type :=
  Σ v : Fin n, ParentConfig (bn := bn) v

/-! ## CPT evidence states -/

/-- A Bayesian-network-style posterior state: evidence for each CPT entry. -/
abbrev CPTState : Type :=
  CPTQuery (bn := bn) → BinaryEvidence

noncomputable instance : EvidenceType (CPTState (bn := bn)) where

/-! ## World-model instance (lookup) -/

noncomputable instance : BinaryWorldModel (CPTState (bn := bn)) (CPTQuery (bn := bn)) where
  evidence W q := W q
  evidence_add := by
    intro W₁ W₂ q
    rfl
  evidence_zero q := rfl

/-! ## Extracting CPT evidence from complete joint evidence -/

/-- Do the parents of `v` in world `w` match the supplied parent configuration `pa`? -/
def parentsMatch (v : Fin n) (pa : ParentConfig (bn := bn) v) (w : Fin (2 ^ n)) : Bool :=
  decide (∀ u : { u : Fin n // u ∈ bn.graph.parents v }, worldToAssignment n w u.val = pa u)

/-- CPT evidence for a node `v` under a parent configuration `pa`, extracted from joint evidence. -/
noncomputable def cptEvidenceOfJoint (E : JointEvidence n) (v : Fin n)
    (pa : ParentConfig (bn := bn) v) : BinaryEvidence :=
  ⟨countWorld (n := n) (E := E) (fun w => parentsMatch (bn := bn) v pa w && worldToAssignment n w v),
   countWorld (n := n) (E := E)
      (fun w => parentsMatch (bn := bn) v pa w && !(worldToAssignment n w v))⟩

theorem cptEvidenceOfJoint_add (E₁ E₂ : JointEvidence n) (v : Fin n)
    (pa : ParentConfig (bn := bn) v) :
    cptEvidenceOfJoint (bn := bn) (n := n) (E := E₁ + E₂) v pa =
      cptEvidenceOfJoint (bn := bn) (n := n) (E := E₁) v pa +
        cptEvidenceOfJoint (bn := bn) (n := n) (E := E₂) v pa := by
  ext <;> simp [cptEvidenceOfJoint, countWorld_add, BinaryEvidence.hplus_def]

/-- Project a complete joint-evidence state to BN CPT evidence by marginalization. -/
noncomputable def toCPTState (E : JointEvidence n) : CPTState (bn := bn) :=
  fun q => cptEvidenceOfJoint (bn := bn) (n := n) (E := E) q.1 q.2

theorem toCPTState_add (E₁ E₂ : JointEvidence n) :
    toCPTState (bn := bn) (n := n) (E := E₁ + E₂) =
      toCPTState (bn := bn) (n := n) (E := E₁) + toCPTState (bn := bn) (n := n) (E := E₂) := by
  funext q
  simpa [toCPTState, Pi.add_apply] using cptEvidenceOfJoint_add (bn := bn) (n := n) (E₁ := E₁)
    (E₂ := E₂) q.1 q.2

/-! ## Joint evidence as a world model for CPT queries -/

noncomputable instance : BinaryWorldModel (JointEvidence n) (CPTQuery (bn := bn)) where
  evidence E q := cptEvidenceOfJoint (bn := bn) (n := n) (E := E) q.1 q.2
  evidence_add E₁ E₂ q := by
    simpa using cptEvidenceOfJoint_add (bn := bn) (n := n) (E₁ := E₁) (E₂ := E₂) q.1 q.2
  evidence_zero q := by
    simp only [cptEvidenceOfJoint, countWorld, Pi.zero_apply, ite_self,
      Finset.sum_const_zero]; rfl

end BoolBayesNet

end Mettapedia.PLN.WorldModel.BayesNet.PLNBayesNetWorldModel
