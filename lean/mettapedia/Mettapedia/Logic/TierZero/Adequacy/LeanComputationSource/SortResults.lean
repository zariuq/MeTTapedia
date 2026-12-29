module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortProjection

/-!
# Sort uniqueness for the admitted equality and natural histories

Every introduced context is allowed, including local definitions.
The claims range over arbitrary self-typings of the term and do
not require a path between the proposed universes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
open Revision (Theory)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m i d : TShape} {x y z A B A' B' : Expr}
open TypeGeneration (SortsUnique Path Splits SortsApart)
open ReadbackTerms (Entered)
open EliminationInversion (toSpecPath)
variable {P : Name → Prop} {l k : VLevel}

open EqualityModel

theorem equality_unique (U : Nat) (P : Name → Prop) :
    SortsUnique base U .safe P ∧ SortsApart base U :=
  ⟨equality_base.unique (equality_base.regular Order.base_history).generation,
    equality_base.disjoint⟩

theorem joint_unique (U : Nat) (P : Name → Prop) :
    (SortsUnique Order.forward U .safe P ∧ SortsApart Order.forward U) ∧
    (SortsUnique Order.reverse U .safe P ∧ SortsApart Order.reverse U) :=
  ⟨⟨joint.1.unique (joint.1.regular Order.forward_history).generation,joint.1.disjoint⟩,
   ⟨joint.2.unique (joint.2.regular Order.reverse_history).generation,joint.2.disjoint⟩⟩

theorem joint_products (p : Path Order.forward U .safe Γ (.forallE A B) (.forallE A' B')) :
    Agreement (EqualityShapes.WithRec EqualityShapes.naturals) Order.forward U P Γ A A' ∧
    Agreement (EqualityShapes.WithRec EqualityShapes.naturals) Order.forward U P (.cdecl A :: Γ) B B' :=
  joint.1.split (joint.1.regular Order.forward_history).generation p

theorem no_second_level (ctx : Entered .introduced U P Order.reverse .safe Γ)
    (first : Revision.Derives Order.reverse U .safe Γ x x (.sort EqualityShapes.Controls.U)) :
    ¬ Revision.Derives Order.reverse U .safe Γ x x (.sort EqualityShapes.Controls.V) :=
  fun second => positive_levels ((joint_unique U P).2.1 ctx first second)

theorem Sound.remaining (model : Sound C t) (run : Revision.History .standard t) :
    TypeGeneration.ShapeLaws t U .safe P ↔
      ∀ ⦃Γ⦄, Entered .introduced U P t .safe Γ → Splits t U .safe Γ := by
  have ok := (model.regular run).generation
  constructor
  · intro laws Γ ctx
    exact laws.split ctx
  · intro products
    refine ⟨⟨?_,fun _ _ _ _ _ ctx path => (products ctx path).2⟩,
      (fun _ _ _ _ _ ctx path => (products ctx path).1),model.unique ok⟩
    intro Γ l k ctx path
    exact model.sorts (safe (UniverseObservation.entered ok ctx)) (toSpecPath path)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
