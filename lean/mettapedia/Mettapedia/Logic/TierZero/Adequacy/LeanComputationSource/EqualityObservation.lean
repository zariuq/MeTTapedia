module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityArguments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPaths
public import Mettapedia.Languages.Lean.Spec.InstanceHistory

/-!
# An observable equality type

The proposition itself can be observed even though its proofs cannot
be distinguished. A typed point of the equality telescope tests the
carrier and both arguments. Its result has proposition sort and is
strictly above the least observation.

The model uses the installed equality recursor and its computation law.
The added observation is at the equality type former, never at the
constructor of a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open InstanceObservation (Profile Admissible observes select view)
open EqualityModel (Fragment)
open Revision (Theory)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev one : VLevel := .succ .zero
abbrev proposition : WShape 1 := WShape.forallE WShape.nat WShapeFun.bot
abbrev mark := proposition.T

theorem marked : mark.HasType (TShape.sort false) := by
  have prop : proposition.HasType (WShape.sort false) := by
    refine Shape.HasType.forallE_sort_iff.mpr ?_
    refine WShape.HasTypePi.of_forall (n := 0) (a := WShape.nat) (f := WShapeFun.bot) (r := false)
      (WShape.HasDom.bot Shape.HasType.nat_type) ?_
    intro x _
    rw [WShapeFun.bot_app]
    exact Shape.HasType.bot_sort
  rw [TShape.HasType.def (Nat.le_refl 1) (Nat.zero_le 1)]
  dsimp only [mark,TShape.sort,WShape.T]
  rw [WShape.lift_self,WShape.lift_sort]
  exact prop

theorem nonzero : ¬ mark ≤ TShape.bot := by
  intro low
  have impossible := congrArg Subtype.val (TShape.le_bot.mp low)
  cases impossible

abbrev tests := [TShape.nat,TShape.zero,TShape.zero]
abbrev signature (u : VLevel) : Expr :=
  .forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

theorem point (C : Constant) : ProjectionShapes.Point C Valuation.nil (signature one) tests mark := by
  refine .arg (a := TShape.type) (.sort ?_) TShape.HasType.nat_type
    (.arg (.bvar (TShape.le_refl _)) TShape.HasType.zero_nat
      (.arg (.bvar (TShape.le_refl _)) TShape.HasType.zero_nat
        (.answer (.sort ?_) marked)))
  · rw [vlevelNonZero_succ]; exact TShape.le_refl _
  · rw [vlevelNonZero_zero]; exact TShape.le_refl _

variable {p : Profile} {t : Theory} {f : TShape}

theorem apart : eqName ≠ recName eqName :=
  fun eq => Bool.false_ne_true (show false = true from
    (show nameEqB eqName (recName eqName) = false from rfl).symm.trans (nameEqB_iff.mpr eq))

theorem respects (ok : Admissible t p) : Respects (observes p) := by
  rintro m n us vs same ⟨top,hit,le⟩
  exact ⟨top,(ok.levels n same).symm.trans hit,le⟩

/-- A detector for these three arguments has a type at every equivalent
spelling of the universe. -/
theorem insert (fragment : Fragment t) (ok : Admissible t p) (empty : ∀ us, p eqName us = none)
    {d : TShape} (tested : LE_InterpWith (observes p) Valuation.nil d (signature one))
    (typed : f.HasType d) : InstanceObservation.Point t p eqName [one] f where
  free := empty
  refl := fun eq => Bool.false_ne_true
    ((show nameEqB eqName eqReflName = false from rfl).symm.trans (nameEqB_iff.mpr eq))
  recursor := apart
  typed := by
    intro ci us present _ same σ
    cases Option.some.inj (present.symm.trans (fragment.extendsEq.visible.lookup
      EqualityRecursion.former_present))
    cases same with
    | cons h tail =>
      cases tail
      have agrees := (respects ok).action
        (.forallE (.sort h) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort rfl)))) tested
      exact ⟨d,agrees.mono_l (fun i => TShape.bot_le (σ i)),typed⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
