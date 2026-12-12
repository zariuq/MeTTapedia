module

public import Mettapedia.CategoryTheory.CoalgebraMonadBialgebra
public import Mettapedia.OSLF.Syntax.DeterministicGSOSDistributive
public import Mettapedia.OSLF.Syntax.DeterministicGSOSFinalSemantics

/-!
# The actual final compatible GSOS algebra

The deterministic GSOS lifting acts on the independently constructed
final action-tree coalgebra. Its unique final coalgebra map supplies the
free-term algebra action. The unit and multiplication laws, terminality
among compatible algebras and algebraic final observation are earned
from the shared categorical construction. Complete action and observation
readouts identify these maps with actual operational path unfolding.

Closed terms with their operational behaviour form the initial compatible
algebra. The semantics is the unique compatible map from it to the final
algebra; it unfolds each closed term, and two closed terms have the same
semantics exactly when they are bisimilar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.DeterministicGSOS.FinalBialgebra

open _root_.CategoryTheory Mettapedia.CategoryTheory

universe u

variable {S : Signature.{u}} {Actions : S.Srt → Type u} (law : Law S Actions)

/-- The compatible-algebra category retains the actual GSOS behavior on free terms. -/
abbrev CompatibleAlgebra :=
  CoalgebraMonadBialgebra.CompatibleAlgebra (Distributive.lifting law)

/-- The actual final behavior tree carries its earned free-term algebra structure. -/
noncomputable def finalAlgebra : CompatibleAlgebra law :=
  CoalgebraMonadBialgebra.finalAlgebra (Distributive.lifting law)
    (FinalSemantics.isFinal S Actions)

/-- Finality holds in the genuine category of compatible algebras. -/
noncomputable def isFinal : Limits.IsTerminal (finalAlgebra law) :=
  CoalgebraMonadBialgebra.isFinalAlgebra (Distributive.lifting law)
    (FinalSemantics.isFinal S Actions)

/-- The action is the actual final map of the operational lifted coalgebra. -/
theorem action_readout :
    (finalAlgebra law).a = FinalSemantics.observe S Actions
      (Operational.liftObject law (FinalSemantics.finalObject S Actions)) :=
  FinalSemantics.observe_unique S Actions _ _

/-- Every supplied free constructor tree is unfolded with its exact operational successors. -/
theorem action_coiteration (base : PUnit.{u + 1}) (sort : S.Srt)
    (term : S.polynomial.Free (FinalSemantics.finalObject S Actions).V base sort) :
    (finalAlgebra law).a.f base sort term =
      PartialActionTree.coiterate
        ((Operational.liftObject law (FinalSemantics.finalObject S Actions)).str base sort)
        (fun _ => PUnit.unit) term := by
  rw [action_readout]
  rfl

/-- The original free-monad unit is preserved by the complete behavior action. -/
theorem action_unit :
    S.termMonad.η.app (FinalSemantics.finalObject S Actions).V ≫ (finalAlgebra law).a.f =
      𝟙 (FinalSemantics.finalObject S Actions).V :=
  congrArg Endofunctor.Coalgebra.Hom.f (finalAlgebra law).unit

/-- Actual flattening and algebraic composition have equal complete final behavior. -/
theorem action_multiplication :
    S.termMonad.μ.app (FinalSemantics.finalObject S Actions).V ≫ (finalAlgebra law).a.f =
      S.termMonad.map (finalAlgebra law).a.f ≫ (finalAlgebra law).a.f :=
  congrArg Endofunctor.Coalgebra.Hom.f (finalAlgebra law).assoc

/-- The observation retains both its coalgebra and free-algebra compatibility. -/
noncomputable def observation (algebra : CompatibleAlgebra law) : algebra ⟶ finalAlgebra law :=
  CoalgebraMonadBialgebra.observation (Distributive.lifting law)
    (FinalSemantics.isFinal S Actions) algebra

theorem observation_readout (algebra : CompatibleAlgebra law) :
    (observation law algebra).f = FinalSemantics.observe S Actions algebra.A :=
  FinalSemantics.observe_unique S Actions _ _

/-- Every independent compatible action commutes with complete final observation. -/
theorem observation_preserves_action (algebra : CompatibleAlgebra law) :
    S.termMonad.map (FinalSemantics.observe S Actions algebra.A).f ≫
        (finalAlgebra law).a.f =
      algebra.a.f ≫ (FinalSemantics.observe S Actions algebra.A).f := by
  have compatible := congrArg Endofunctor.Coalgebra.Hom.f (observation law algebra).h
  change S.termMonad.map (observation law algebra).f.f ≫ (finalAlgebra law).a.f =
    algebra.a.f ≫ (observation law algebra).f.f at compatible
  rw [observation_readout] at compatible
  exact compatible

/-- Observing the inputs and then acting agrees with observing the complete operational term. -/
theorem operational_observation (object : Endofunctor.Coalgebra (behaviourFunctor S Actions)) :
    S.termMonad.map (FinalSemantics.observe S Actions object).f ≫ (finalAlgebra law).a.f =
      (FinalSemantics.observe S Actions (Operational.liftObject law object)).f := by
  exact congrArg Endofunctor.Coalgebra.Hom.f
    (FinalSemantics.observe_unique S Actions (Operational.liftObject law object)
      ((Distributive.lifting law).map (FinalSemantics.observe S Actions object) ≫
        (finalAlgebra law).a))

/-! ## Closed terms: the initial compatible algebra -/

/-- The operational coalgebra of closed terms. -/
noncomputable abbrev closedOperational : Endofunctor.Coalgebra (behaviourFunctor S Actions) :=
  Operational.liftObject law
    (CoalgebraMonadBialgebra.initialCoalgebra (B := behaviourFunctor S Actions) S.noVariablesInitial)

/-- Closed terms with their operational behaviour. -/
noncomputable def initialAlgebra : CompatibleAlgebra law :=
  CoalgebraMonadBialgebra.initialAlgebra (Distributive.lifting law) S.noVariablesInitial

/-- Closed terms are initial among compatible algebras. -/
noncomputable def isInitial : Limits.IsInitial (initialAlgebra law) :=
  CoalgebraMonadBialgebra.isInitialAlgebra (Distributive.lifting law) S.noVariablesInitial

/-- The unique compatible map from closed syntax to final behaviour. -/
noncomputable def semantics : initialAlgebra law ⟶ finalAlgebra law :=
  CoalgebraMonadBialgebra.semantics (Distributive.lifting law)
    (FinalSemantics.isFinal S Actions) S.noVariablesInitial

/-- The semantics of a closed term is the final unfolding of its operational behaviour. -/
theorem semantics_readout :
    (semantics law).f = FinalSemantics.observe S Actions (closedOperational law) :=
  FinalSemantics.observe_unique S Actions _ _

/-- Two closed terms have the same semantics exactly when they are bisimilar. -/
theorem semantics_eq_iff_bisimilar (sort : S.Srt) (first second : S.ClosedTerm sort) :
    (semantics law).f.f PUnit.unit sort first = (semantics law).f.f PUnit.unit sort second ↔
      Bisimulation.Related (closedOperational law) PUnit.unit sort first second := by
  rw [semantics_readout]
  exact FinalSemantics.kernel_iff_bisimilar S Actions (closedOperational law) PUnit.unit sort first second

end Mettapedia.OSLF.DeterministicGSOS.FinalBialgebra
