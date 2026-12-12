module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.Languages.HOLLight.ProofSystem

/-!
# HOL Light on its own terms: an LCF kernel whose recorded proofs a checker rechecks

HOL Light is judged here against its own logic and its own artifacts.

* **Its logic.** HOL Light derives a theorem by one of its ten primitive inference rules
  (`REFL`, `TRANS`, `MK_COMB`, `ABS`, `BETA`, `ASSUME`, `EQ_MP`, `DEDUCT_ANTISYM_RULE`,
  `INST_TYPE`, `INST`), each with its declarative meaning, or as an axiom admitted by the
  theory's axiom policy: the rule predicate `Rule policy`. Its judgment signature presents it
  (`signature`, `provable_iff`).
* **LCF.** The kernel's theorem values are built only by its inference operations. The tree's
  LCF theorem type (`DerivationGraph.CheckedJudgment`, whose constructor is private) is minted
  from a proof graph exactly at the judgments the rules derive (`lcf_iff_provable`).
* **De Bruijn.** A recorded proof is a graph of rule instances citing earlier nodes, with the
  position of the claimed theorem. HOL Light's checker replays it, and has exact authority for
  the provability of its own signature (`checker_authority`). For the kernel without axioms the
  checker is also sound in every extensional Henkin model (`ProofSystem.checker_models`), a
  semantics that does not mention the rules.
* **The Poincaré axis.** HOL Light is tier 0. Each node is one explicit step
  (`ProofSystem.node_replay_iff`); terms are stored in canonical nameless form, so alpha
  equivalence is equality; `BETA` contracts only the trivial redex; the checker never searches
  for a conversion.

OpenTheory, HOL Light's proof recording, is checked in the tree only on the tier-0 kernel: article
steps compile to instances of the kernel's HOL rule table, with whole-walk soundness into the nine
primitive rules of OpenTheory (`Adequacy.HOL.owner_walk_sound`). That is hosting, a checker derived
along a translation. A checker of articles against HOL Light's rules by themselves, with
completeness, is not in the tree; the nine rules are, and every HOL Light derivation is one over
them (`Rules.derives_shared`).

Controls: the one-node graph proving `p = p` by `REFL` is accepted, so `p = p` is provable; the
same graph is refused at a root it does not have, and a graph citing a missing premise is refused
(`Controls.reflexivity_provable`, `Controls.wrongRoot_refused`, `Controls.missingPremise_refused`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.HOLLight

open Mettapedia.TypeTheory
open Mettapedia.Languages.HOLLight Mettapedia.Languages.OpenTheory
open Mettapedia.Logic (Derives)

variable (policy : AxiomPolicy) [DecidablePred policy]

/-- **HOL Light's logic**, presented by its ten rules and its axioms. -/
abbrev signature : JudgmentDerivation.Signature := (ofRules (Rule policy)).signature

omit [DecidablePred policy] in
/-- **Presentation adequacy**: provability in the signature is derivability by HOL Light's
rules. -/
theorem provable_iff (claim : Theorem) :
    (signature policy).Provable claim ↔ Derives (Rule policy) claim :=
  (derives_iff (Rule policy) claim).symm

/-- **HOL Light meets the de Bruijn criterion**: its proof-graph checker has exact authority for
the provability of the signature of its own rules. -/
theorem checker_authority : (ProofSystem.checker policy).Authority (signature policy).Provable where
  sound claim certificate accepted :=
    (provable_iff policy claim).mpr
      ((ProofSystem.checker_authority policy).sound claim certificate accepted)
  complete claim provable :=
    (ProofSystem.checker_authority policy).complete claim ((provable_iff policy claim).mp provable)

/-- **HOL Light meets the LCF criterion**: a theorem is the judgment of a value of the LCF theorem
type minted from some proof graph exactly when the signature proves it. -/
theorem lcf_iff_provable (origin : ProofExecution.Origin) (claim : Theorem) :
    (∃ (nodes : List (DerivationGraph.Node Theorem (ruleWitness policy).W ProofExecution.Origin))
        (root : Nat),
        (DerivationGraph.CheckedJudgment.mint (ruleWitness policy) nodes root).map
          DerivationGraph.CheckedJudgment.judgment = some claim) ↔
      (signature policy).Provable claim :=
  (DerivationGraph.CheckedJudgment.exists_mint_iff (ruleWitness policy) origin claim).trans
    (provable_iff policy claim).symm

namespace Controls

open ProofSystem.Controls ProofExecution.Controls

/-- An accepted proof graph: `REFL` proves `p = p`, so the signature proves it. -/
theorem reflexivity_provable : (signature emptyAxiomPolicy).Provable reflexivityTheorem :=
  (checker_authority emptyAxiomPolicy).sound _ _ reflexivity_accepted

/-- The same graph claimed at a position it does not have is refused. -/
theorem wrongRoot_refused :
    (ProofSystem.checker emptyAxiomPolicy).check reflexivityTheorem
      ([reflexivity ("authored", 0)], 1) = false :=
  reflexivity_wrong_root

/-- A graph citing a premise that does not exist is refused, whatever it claims. -/
theorem missingPremise_refused (claim : Theorem) :
    (ProofSystem.checker emptyAxiomPolicy).check claim
      ([⟨reflexivityTheorem, .inference (.refl proposition), [0], ("authored", 0)⟩], 0) = false :=
  forward_reference_rejected claim

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.HOLLight
