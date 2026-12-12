module

public import Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNBNCompilation
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNXiDerivedBNRules

/-!
# Fork-BN Local-Markov Package

Semantic packaging for the fork BN (`A ← B → C`) local-Markov assumption family.
-/


@[expose] public section

namespace Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNForkBNLocalMarkovPackage

open Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNBNCompilation.BNWorldModel
open Mettapedia.ProbabilityTheory.BayesianNetworks
open Mettapedia.ProbabilityTheory.BayesianNetworks.BayesianNetwork
open Mettapedia.ProbabilityTheory.BayesianNetworks.Examples

/-- Package assumption: every fork-BN discrete CPT satisfies local Markov. -/
class ForkBNLocalMarkovPackage
    [∀ v : Three, Fintype (forkBN.stateSpace v)]
    [∀ v : Three, DecidableEq (forkBN.stateSpace v)]
    [∀ v : Three, Inhabited (forkBN.stateSpace v)]
    [∀ v : Three, StandardBorelSpace (forkBN.stateSpace v)]
    [StandardBorelSpace forkBN.JointSpace] : Prop where
  allLocalMarkov :
    ∀ cpt : forkBN.DiscreteCPT, HasLocalMarkovProperty forkBN cpt.jointMeasure

/-- Build the package from an explicit family of local-Markov witnesses. -/
theorem forkBNLocalMarkovPackage_of
    [∀ v : Three, Fintype (forkBN.stateSpace v)]
    [∀ v : Three, DecidableEq (forkBN.stateSpace v)]
    [∀ v : Three, Inhabited (forkBN.stateSpace v)]
    [∀ v : Three, StandardBorelSpace (forkBN.stateSpace v)]
    [StandardBorelSpace forkBN.JointSpace]
    (hLM : ∀ cpt : forkBN.DiscreteCPT, HasLocalMarkovProperty forkBN cpt.jointMeasure) :
    ForkBNLocalMarkovPackage := ⟨hLM⟩

/-- Canonical bridge: fork-BN package implies generic BN compilation class. -/
instance
    [∀ v : Three, Fintype (forkBN.stateSpace v)]
    [∀ v : Three, DecidableEq (forkBN.stateSpace v)]
    [∀ v : Three, Inhabited (forkBN.stateSpace v)]
    [∀ v : Three, StandardBorelSpace (forkBN.stateSpace v)]
    [StandardBorelSpace forkBN.JointSpace]
    [ForkBNLocalMarkovPackage] :
    AllDiscreteCPTLocalMarkov (bn := forkBN) where
  localMarkov := ForkBNLocalMarkovPackage.allLocalMarkov

/-- Compatibility bridge from the Xi-derived alias family. -/
theorem forkBNLocalMarkovPackage_of_xiAlias
    [∀ v : Three, Fintype (forkBN.stateSpace v)]
    [∀ v : Three, DecidableEq (forkBN.stateSpace v)]
    [∀ v : Three, Inhabited (forkBN.stateSpace v)]
    [∀ v : Three, StandardBorelSpace (forkBN.stateSpace v)]
    [StandardBorelSpace forkBN.JointSpace]
    (hLM : Mettapedia.PLN.RuleFamilies.FirstOrder.PLNXiDerivedBNRules.ForkBNLocalMarkovAll) :
    ForkBNLocalMarkovPackage := by
  exact forkBNLocalMarkovPackage_of (hLM := hLM)

/-- Compatibility bridge back to the Xi-derived alias family. -/
theorem xiAlias_of_forkBNLocalMarkovPackage
    [∀ v : Three, Fintype (forkBN.stateSpace v)]
    [∀ v : Three, DecidableEq (forkBN.stateSpace v)]
    [∀ v : Three, Inhabited (forkBN.stateSpace v)]
    [∀ v : Three, StandardBorelSpace (forkBN.stateSpace v)]
    [StandardBorelSpace forkBN.JointSpace]
    [ForkBNLocalMarkovPackage] :
    Mettapedia.PLN.RuleFamilies.FirstOrder.PLNXiDerivedBNRules.ForkBNLocalMarkovAll :=
  ForkBNLocalMarkovPackage.allLocalMarkov

end Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNForkBNLocalMarkovPackage
