module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalCaseValues
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSelectors
import all Lean.Level

/-!
# Literal separation in extensions of the large natural theory

The zero branch returns a product over Prop. The successor branch
returns a product over Type. Both products have the same universe.
Confusing the two branches forces a path between distinct sorts by
domain inversion. A second case analysis recovers predecessors.
No assumption about the consistency of the extension is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open NatWeakHead (natTheory nat_const_typed natZero_typed)
open NatLitArith (litE natE zeroE)
open Lean4Lean (VLevel)

namespace NaturalCases

open TypeGeneration (Path ShapeLaws Generation Identifies)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

abbrev one : VLevel := .succ .zero
abbrev two : VLevel := .succ one

def product (u : VLevel) := Expr.forallE (.sort u) (.sort one)

theorem discriminator (U : Nat) : Cases U (.succ two) (.sort two) (product .zero) (product one) where
  level := trivial
  closed := trivial
  kind _ := .sortDF trivial trivial rfl
  zero _ := by
    refine .defeqDF (u := .succ (.imax one two)) ?_ (.forallEDF
      (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
      (.sortDF (l := one) (l' := one) trivial trivial rfl))
    exact .sortDF ⟨trivial,trivial⟩ trivial (VLevel.equiv_def.mpr fun _ => rfl)
  succ _ := by
    refine .defeqDF (u := .succ (.imax two two)) ?_ (.forallEDF
      (.sortDF (l := one) (l' := one) trivial trivial rfl)
      (.sortDF (l := one) (l' := one) trivial trivial rfl))
    exact .sortDF ⟨trivial,trivial⟩ trivial (VLevel.equiv_def.mpr fun _ => rfl)

theorem predecessor (U : Nat) : Cases U one natE zeroE (.bvar 0) where
  level := trivial
  closed := trivial
  kind _ := nat_const_typed
  zero _ := natZero_typed
  succ _ := .bvar .zeroC

variable {t : Theory} {U i j : Nat} {Γ : List LocalDecl} {A : Expr} {P : Name → Prop}
    (more : Grows natTheory t)
include more

theorem cancel (typed : Revision.Derives t U .safe Γ (litE (i+1)) (litE (j+1)) natE) :
    Revision.Derives t U .safe Γ (litE i) (litE j) natE := by
  have result := (predecessor U).congruent more typed
  simpa only [answer,Expr.inst_bvar_self,Expr.liftN_zero] using result

variable (domain : ∀ ⦃A B C D⦄, Path t U .safe Γ (.forallE A B) (.forallE C D) →
      Path t U .safe Γ A C)
    (apart : ¬ Path t U .safe Γ (.sort .zero) (.sort one))
include domain apart

theorem zero_succ : ¬ Revision.Derives t U .safe Γ (litE 0) (litE (i+1)) natE := by
  intro typed
  have result : Revision.Derives t U .safe Γ (product .zero) (product one) (.sort two) :=
    (discriminator U).congruent more typed
  exact apart (domain (.one result))

theorem injective (typed : Revision.Derives t U .safe Γ (litE i) (litE j) natE) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ => exact (zero_succ more domain apart typed).elim
  | succ i ih =>
    cases j with
    | zero => exact (zero_succ more domain apart typed.symm).elim
    | succ j => exact congrArg Nat.succ (ih (cancel more typed))

omit domain apart in
theorem reflected (laws : ShapeLaws t U .safe P) (ctx : Entered .introduced U P t .safe Γ)
    (typed : Revision.Derives t U .safe Γ (litE i) (litE j) natE) : i = j :=
  injective more (fun ⦃_ _ _ _⦄ => laws.domain ctx)
    (fun p => TypeGeneration.successor_positive .zero (laws.inversion.sorts ctx p.symm)) typed

omit domain apart in
theorem any_type (ok : Generation t .safe) (laws : ShapeLaws t U .safe P)
    (ctx : Entered .introduced U P t .safe Γ)
    (typed : Revision.Derives t U .safe Γ (litE i) (litE j) A) : i = j := by
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape
  exact reflected more laws ctx (path.symm.cast typed)

omit domain apart in
theorem distinct (laws : ShapeLaws t U .safe P) (ctx : Entered .introduced U P t .safe Γ) :
    ¬ Identifies t U .safe Γ natE := by
  intro equal
  exact Nat.zero_ne_one (reflected more laws ctx (equal ((numbers.numeral 0).weakenTheory more)
    ((numbers.numeral 1).weakenTheory more)))

end NaturalCases
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
