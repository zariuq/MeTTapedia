module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

/-!
# Seeing a changed index rules out a conversion path between equality types

The equality former tests the two copies of the original term. Any
conversion of its result must preserve the observation on each argument.
For terms that mention neither the equality former nor its recursor we
can remove the test again. The distinction is thus witnessed in the
original interpretation of the arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open InstanceObservation (Profile Admissible observes select view visible restricts select_hit)
open EqualityModel (Fragment)
open ShapeLogRelCore (SafeCtx)
open EqualityRecursion (relation)
open TypeGeneration (Path)
open Revision (Theory)
open Lean4Lean (recName)

variable {p : Profile} {t : Theory} {f : TShape} {A B x y z : Expr}
  {U : Nat} {Γ : List LocalDecl} {m : TShape}

abbrev sees (p : Profile) (m : TShape) (x : Expr) :=
  LE_InterpWith (observes p) Valuation.nil m x

theorem travel {C : Constant} (valid : Model C t) (ctx : SafeCtx t U Γ)
    (path : Path t U .safe Γ A B)
    (start : LE_InterpWith C Valuation.nil m (stripExpr Γ A)) :
    LE_InterpWith C Valuation.nil m (stripExpr Γ B) := by
  induction path with
  | same => exact start
  | next _ step ih => exact ((valid.sound_ctx ctx step (valid.fits ctx)).1).mp ih

noncomputable abbrev watching (p : Profile) (f : TShape) :=
  select p eqName [one] f

theorem lift_observation (ok : Admissible t p) (test : InstanceObservation.Point t p eqName [one] f)
    (given : sees p m x) :
    LE_InterpWith (view (watching p f)) Valuation.nil m x := by
  refine given.mono_Const ?_
  intro shape n us hit
  apply WithRec.old _ (test.keeps hit)
  rintro rfl
  obtain ⟨_,bad,_⟩ := hit
  rw [ok.recursor] at bad
  contradiction

def Independent (x : Expr) :=
  x.mentions [eqName] = false ∧ x.mentions [recName eqName] = false

theorem remove_test (free : Independent x)
    (seen : LE_InterpWith (view (watching p f)) Valuation.nil m x) :
    sees p m x := by
  have raw : sees (watching p f) m x := by
    refine ProjectionShapes.restrict ?_ free.2 seen
    intro shape n us ne hit
    cases hit with
    | old _ old => exact old
    | recursor => contradiction
  refine ProjectionShapes.restrict ?_ free.1 raw
  intro shape n us ne hit
  simpa only [observes,watching,select,ite_eq_right ne] using hit

/-- The selected arguments can be recovered independently of the
other values supplied to the equality former. -/
theorem recover (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
    (ok : Admissible t p) (empty : ∀ us, p eqName us = none)
    (ctx : SafeCtx t U Γ)
    (domain : sees p TShape.nat (stripExpr Γ A))
    (index : sees p TShape.zero (stripExpr Γ x))
    (path : Path t U .safe Γ (relation one A x x) (relation one B y z)) :
    (Independent (stripExpr Γ y) → sees p TShape.zero (stripExpr Γ y)) ∧
    (Independent (stripExpr Γ z) → sees p TShape.zero (stripExpr Γ z)) := by
  obtain ⟨head,d,kind,typed,intro,test⟩ :=
    (point (observes p)).realize (InstanceObservation.lower p)
  have grant := insert fragment ok empty kind typed
  let q := watching p head
  have valid : Model (view q) t := InstanceObservation.model fragment laws (ok.add grant)
  have former : LE_InterpWith (view q) Valuation.nil head (.const eqName [one]) :=
    visible apart (select_hit ..)
  have args : List.Forall₂ (LE_InterpWith (view q) Valuation.nil)
      tests [stripExpr Γ A,stripExpr Γ x,stripExpr Γ x] :=
    .cons (lift_observation ok grant domain)
      (.cons (lift_observation ok grant index) (.cons (lift_observation ok grant index) .nil))
  have start : LE_InterpWith (view q) Valuation.nil mark (stripExpr Γ (relation one A x x)) :=
    spine valid.lower former args intro
  have finish := travel valid ctx path start
  change LE_InterpWith (view q) Valuation.nil mark
    ((Expr.const eqName [one]).appN [stripExpr Γ B,stripExpr Γ y,stripExpr Γ z]) at finish
  obtain ⟨g,ys,reached,inputs,bound⟩ := spine_inv finish
  have under : g ≤ head := restricts apart (select_hit ..) reached
  have observed := TShape.le_trans bound (feed_mono under ys)
  rcases test ys inputs.length_eq with low|⟨compared,_⟩
  · exact False.elim (nonzero (TShape.le_trans observed low))
  · have length : ys.length = 3 := inputs.length_eq
    constructor
    · intro free
      apply remove_test (f := head) free
      exact (inputs.get (i := 1) (by omega) (by simp)).mono valid.lower
        (compared.get (i := 1) (by decide) (by omega))
    · intro free
      apply remove_test (f := head) free
      exact (inputs.get (i := 2) (by omega) (by simp)).mono valid.lower
        (compared.get (i := 2) (by decide) (by omega))

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
