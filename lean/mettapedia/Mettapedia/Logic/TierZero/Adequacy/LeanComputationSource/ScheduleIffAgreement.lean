module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleIffReduction

/-!
# Source and reference questions for actual equivalence schedules

The single equivalence publication has both projections, eta and
its recursor equation. With the small natural policy the second
publication contributes arithmetic and no additional equation.
Both libraries admit a complete reading of raw source questions.
The extension to a component with computations states separately
which type inversion facts are needed of the retained theory.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open InertShapeInversion (PropStructTheory)
open IndependentSignatures (headers)
open EliminationInversion (smallNat_inert)
open SelectedSpine (Host)
open Execution (Checks)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open PropStructInversion (iffTheory)
open IndependentSignatures (keeping)
open TypeGeneration (ShapeLaws)

variable {xs ys zs : List Command} {large : Bool} {U : Nat}

variable {P : Name → Prop}

theorem equivalence_laws (large : Bool) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory large equivalence) U .safe P :=
  .pullback ((equivalence_reduction large).retraction U) (generation large rfl)
    (.records (equivalence_headers large) (header_records large rfl) U P)

theorem equivalence_conditions (large : Bool) (U : Nat) : SpineConditions large equivalence U :=
  .of_shape_laws rfl (equivalence_laws large U (exportedNames equivalence))

theorem with_iff (other : ordered [] ys = true) (whole : ordered [] zs = true)
    (order : (published zs).Perm (published equivalence ++ published ys))
    (laws : ShapeLaws (keeping (finalTheory large ys) (finalTheory large zs)) U .safe P) :
    ShapeLaws (finalTheory large zs) U .safe P :=
  .pullback (iff_retraction other whole order large U) (generation large whole) laws

theorem with_quiet_part (other : ordered [] ys = true) (whole : ordered [] zs = true)
    (order : (published zs).Perm (published equivalence ++ published ys))
    (quiet : ∀ df, ¬ (finalTheory large ys).equations df)
    (ranked : PropStructTheory (headers (finalTheory large ys))) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory large zs) U .safe P := by
  refine with_iff other whole order ?_
  rw [IndependentSignatures.no_registrations _ (library large other).2.1.valid quiet]
  have parts := (signature_join (xs := equivalence) rfl other whole order large).headers
  exact .records (parts.ranked (equivalence_headers large) ranked) (header_records large whole) U P

theorem small_laws (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory false xs) U .safe P := by
  refine with_quiet_part (ys := natural) rfl good pair ?_ natural_headers U P
  rw [natural_theory]
  exact smallNat_inert.no_equations

variable {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}
    (M : Places N) (x y A : Expr) (F : Host N)

theorem equivalence_question (assigned : Labels D f equivalence) (large : Bool) (U : Nat) :
    Question M D f large equivalence U x y A F ↔ Revision.Derives iffTheory U .safe [] x y A := by
  rw [← equivalence_theory large]
  exact question M D assigned large rfl (equivalence_conditions large U) x y A F

theorem retained_submitted (assigned : Labels D f zs) (other : ordered [] ys = true)
    (order : (published zs).Perm (published equivalence ++ published ys))
    (laws : ordered [] zs = true →
      ShapeLaws (keeping (finalTheory large ys) (finalTheory large zs)) U .safe P) :
    Checks F .open [] (article f large zs) ∧ Question M D f large zs U x y A F ↔
      Accepted .empty large zs ∧ Revision.Derives (finalTheory large zs) U .safe [] x y A :=
  submitted M D assigned large (fun good => .of_shape_laws good (with_iff other good order (laws good))) x y A F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
