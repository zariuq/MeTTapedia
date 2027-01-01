module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityIndexPath
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityModel

/-!
# A refusal for the submitted reflexivity proof

The kernel cannot assign an arbitrary type to the head of the proof.
Its declaration fixes a principal telescope. Applying it twice requires
the diagonal equality type. An observation that rules out every path
from that type to the stated one therefore rules out this witness,
without requiring a disproof of the statement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open InstanceObservation (Profile Admissible File universeOne)
open EqualityModel (Fragment)
open ShapeLogRelCore (SafeCtx)
open EqualityRecursion (relation)
open TypeGeneration (Path Required Generation Regular)
open Revision (Theory)
open WitnessVerdicts (Finding)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

variable {p : Profile} {t : Theory} {A B x y z : Expr} {policy : AxiomPolicy}
  {U : Nat} {Γ : List LocalDecl} {P : Name → Prop}

theorem diagonal (fragment : Fragment t) (A x : Expr) :
    Required t U .safe Γ (EqualityRecursion.reflexive one A x) (relation one A x x) := by
  have fn : Required t U .safe Γ (.const eqReflName [one])
      (.forallE universeOne (.forallE (.bvar 0) (relation one (.bvar 1) (.bvar 0) (.bvar 0)))) :=
    .constant (fragment.extendsEq.visible.lookup EqualityRecursion.refl_present)
  have first := Required.apply (x := A) fn
  change Required _ _ _ _ _
    (.forallE (A.liftN 0) (relation one (A.liftN 1) (.bvar 0) (.bvar 0))) at first
  rw [Expr.liftN_zero] at first
  have second := Required.apply (x := x) first
  change Required _ _ _ _ _
    (relation one ((A.liftN 1).inst x) (x.liftN 0) (x.liftN 0)) at second
  rw [Expr.inst_lift_self,Expr.liftN_zero] at second
  exact second

/-- The permission policy may allow ordinary postulates. The earlier
types and equations still have to come from a valid history. -/
theorem generation (file : File policy t) (safe : policy.allowUnsafe = false) :
    SortObservation.Sparse false t ∧ Generation t .safe := by
  have sparse : SortObservation.Sparse false t :=
    ⟨file.fragment, by nofun, fun _ h => .inl (file.law h)⟩
  exact ⟨sparse,(Regular.of_history file.history sparse.sound.inactive
    (TypeFormation.Protected.of_history safe file.history)).generation⟩

theorem mismatch (file : File policy t) (safe : policy.allowUnsafe = false)
    (ctx : SafeCtx t U Γ) (entered : Entered .introduced U P t .safe Γ)
    (ok : Admissible t p) (empty : ∀ us, p eqName us = none)
    (domain : sees p TShape.nat (stripExpr Γ A)) (index : sees p TShape.zero (stripExpr Γ x))
    (free : Independent (stripExpr Γ z)) (miss : ¬ sees p TShape.zero (stripExpr Γ z)) :
    ∃ finding : Finding t U .safe Γ (EqualityRecursion.reflexive one A x) (relation one B y z),
      finding.comparison = true := by
  obtain ⟨sparse,generated⟩ := generation file safe
  have inv := (ProductObservation.sparse sparse generated U P).inversion
  have different : ¬ Path t U .safe Γ (relation one A x x) (relation one B y z) :=
    fun path => miss ((recover file.fragment file.law ok empty ctx domain index path).2 free)
  exact ⟨WitnessVerdicts.compare generated inv entered (diagonal file.fragment A x) different,rfl⟩

theorem no_reflexivity (file : File policy t) (safe : policy.allowUnsafe = false)
    (ctx : SafeCtx t U Γ) (entered : Entered .introduced U P t .safe Γ)
    (ok : Admissible t p) (empty : ∀ us, p eqName us = none)
    (domain : sees p TShape.nat (stripExpr Γ A)) (index : sees p TShape.zero (stripExpr Γ x))
    (free : Independent (stripExpr Γ z)) (miss : ¬ sees p TShape.zero (stripExpr Γ z)) :
    ¬ Revision.Derives t U .safe Γ (EqualityRecursion.reflexive one A x) (EqualityRecursion.reflexive one A x) (relation one B y z) := by
  obtain ⟨finding,why⟩ := mismatch (B := B) (y := y) file safe ctx entered ok empty domain index free miss
  exact finding.incompatible why

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
