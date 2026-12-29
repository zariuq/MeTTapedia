module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalRecursion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Addition from the selected equations of the natural numbers

The bound recursor supplies the two equations. The application of each equation checks the motive, both minor arguments and any extra field in the current telescope.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace NaturalAddition

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open NaturalPublication (line header family oneLevel mode)
open ThreeFamilies (Symbol M Base Host)
open Spec.NatLitArith (litE natE zeroE succE succC)
open Spec.CheckControls (motive succMinor tNat tZ tS)
open NaturalEquations (page release scope library theory zeroSlot succSlot)
open IndependentWitnesses (Piece)
open NaturalMembers (Proof aligned closed)
open OpenContributions (Extension)
open Elimination (inside)
open Lean4Lean (VLevel)

open Spec.NatLitArith (binTy)
open Spec.CheckControls (addVal)
open Spec.Revision.LiteralFunctions (apply₂ call)
open NaturalRecursion

noncomputable section

variable {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω} {env : Scope Base Ω}
    {Γ : List LocalDecl} {z x y v : Expr}

/-- The extra type conversion required by the step is a beta redex
even when the index is itself an open application. -/
theorem motive_at (path : Extension scope env hs Γ) (arg : Has env hs Γ x natE) :
    Pair env hs Γ (.app motive x) natE carrier :=
  OpenContributions.reduce (x := natE) (B := carrier) path arg (fun _ _ next => nat next)

theorem constant_family (path : Extension scope env hs Γ) :
    Has env hs Γ motive familyType :=
  OpenContributions.abstraction path (nat path) (fun _ _ next => nat next)

theorem begin_at (path : Extension scope env hs Γ) (base : Has env hs Γ z natE) :
    Has env hs Γ z (.app motive zeroE) :=
  .change (.reverse (motive_at path (zero path))) base

theorem step (path : Extension scope env hs Γ) :
    Has env hs Γ succMinor (method motive) := by
  refine OpenContributions.abstraction path (nat path) ?_
  intro a w inner
  have n : Has env.push (inside hs a) (.cdecl natE :: Γ) (.bvar 0) natE := .slot .zeroC
  refine OpenContributions.abstraction inner (apply_type (constant_family inner) n) ?_
  intro b wb deeper
  have nn := NaturalRecursion.lift inner n wb
  have ih : Has env.push.push (inside (inside hs a) b)
      (.cdecl (.app motive (.bvar 0)) :: .cdecl natE :: Γ) (.bvar 0) (.app motive (.bvar 1)) :=
    .slot .zeroC
  exact .change (.reverse (motive_at deeper (succ deeper nn)))
    (succ deeper (.change (motive_at deeper nn) ih))

def afterIndex (x : Expr) := Expr.lam (.app motive x) (succE (.bvar 0))
def remaining (x : Expr) := Expr.forallE (.app motive x) natE

theorem after_index (path : Extension scope env hs Γ) (arg : Has env hs Γ x natE) :
    Has env hs Γ (afterIndex x) (remaining x) := by
  refine OpenContributions.abstraction path (apply_type (constant_family path) arg) ?_
  intro a w next
  exact succ next (.change (motive_at next (NaturalRecursion.lift path arg w)) (.slot .zeroC))

theorem unfold_step (path : Extension scope env hs Γ) (arg : Has env hs Γ x natE)
    (ih : Has env hs Γ y (.app motive x)) :
    Pair env hs Γ (.app (.app succMinor x) y) (succE y) natE := by
  have left := OpenContributions.reduce (x := afterIndex (.bvar 0)) (B := remaining (.bvar 0))
    path arg (fun _ _ next => after_index next (.slot .zeroC))
  change Pair _ _ _ _ (afterIndex (x.liftN 0)) (remaining (x.liftN 0)) at left
  rw [Expr.liftN_zero] at left
  have right := OpenContributions.reduce (x := succE (.bvar 0)) (B := natE) path ih
    (fun _ w next => succ next
      (.change (motive_at next (NaturalRecursion.lift path arg w)) (.slot .zeroC)))
  change Pair _ _ _ _ (succE (y.liftN 0)) natE at right
  rw [Expr.liftN_zero] at right
  exact .chain (.apply left ih) right

abbrev runAt (z x : Expr) := minor x motive z succMinor

theorem at_argument (F : Host) (path : Extension scope env hs Γ)
    (base : Has env hs Γ z natE) (arg : Has env hs Γ x natE) :
    Has env hs Γ (runAt z x) natE :=
  .change (motive_at path arg)
    (running F path (constant_family path) (begin_at path base) (step path) arg)

theorem at_start (F : Host) (path : Extension scope env hs Γ)
    (base : Has env hs Γ z natE) : Pair env hs Γ (runAt z zeroE) z natE :=
  .change (motive_at path (zero path))
    (at_zero F path (constant_family path) (begin_at path base) (step path))

theorem at_successor (F : Host) (path : Extension scope env hs Γ)
    (base : Has env hs Γ z natE) (arg : Has env hs Γ x natE) :
    Pair env hs Γ (runAt z (succE x)) (succE (runAt z x)) natE := by
  have pm := constant_family path
  have pz := begin_at path base
  have ps := step path
  have first := at_next F path pm pz ps arg
  have last := unfold_step path arg (running F path pm pz ps arg)
  exact .chain (.change (motive_at path (succ path arg)) first) last

def withSeed (z : Expr) := Expr.lam natE (runAt z.lift (.bvar 0))

theorem second (F : Host) (path : Extension scope env hs Γ) (base : Has env hs Γ z natE) :
    Has env hs Γ (withSeed z) (.forallE natE natE) :=
  OpenContributions.abstraction path (nat path)
    (fun _ w next => at_argument F next (NaturalRecursion.lift path base w) (.slot .zeroC))

theorem signature (F : Host) (path : Extension scope env hs Γ) :
    Has env hs Γ addVal (binTy natE) :=
  OpenContributions.abstraction path (nat path) (fun _ _ next => second F next (.slot .zeroC))

/-- The seed may mention variables under the outer binder. It is
moved below the second binder, then moved back when it is applied. -/
theorem application (F : Host) (path : Extension scope env hs Γ)
    (base : Has env hs Γ z natE) (arg : Has env hs Γ x natE) :
    Pair env hs Γ (apply₂ addVal z x) (runAt z x) natE := by
  have a := OpenContributions.reduce (x := withSeed (.bvar 0)) (B := .forallE natE natE)
    path base (fun _ _ next => second F next (.slot .zeroC))
  change Pair _ _ _ (.app addVal z) (withSeed z) (.forallE natE natE) at a
  have b := OpenContributions.reduce (x := runAt z.lift (.bvar 0)) (B := natE)
    path arg (fun _ w next => at_argument F next (NaturalRecursion.lift path base w) (.slot .zeroC))
  change Pair _ _ _ (.app (withSeed z) x) (runAt (z.lift.inst x) (x.liftN 0)) natE at b
  rw [Expr.inst_lift_self,Expr.liftN_zero] at b
  exact .chain (.apply a arg) b

theorem left_argument (F : Host) (path : Extension scope env hs Γ) (base : Has env hs Γ z natE) :
    Pair env hs Γ (apply₂ addVal z zeroE) z natE :=
  .chain (application F path base (zero path)) (at_start F path base)

theorem right_argument (F : Host) (path : Extension scope env hs Γ)
    (base : Has env hs Γ z natE) (arg : Has env hs Γ x natE) :
    Pair env hs Γ (apply₂ addVal z (succE x)) (succE (apply₂ addVal z x)) natE :=
  .chain (application F path base (succ path arg))
    (.chain (at_successor F path base arg)
      (.apply (OpenContributions.reuse path closed NaturalMembers.successor)
        (.reverse (application F path base arg))))

/-- Both comparisons beneath the new binders are derived from
the recursor at the very same universe as the function body. -/
theorem plan (F : Host) (path : Extension scope env hs Γ) :
    AdditionImport.Plan M library theory 0 .safe env hs Γ addVal := by
  have one := path.next (A := natE) (a := NumericImport.natural env) rfl
  have two := one.next (A := natE) (a := under (NumericImport.natural env)) rfl
  have seed : Has env.push (inside hs (NumericImport.natural env))
      (.cdecl natE :: Γ) (.bvar 0) natE := .slot .zeroC
  exact ⟨signature F path,left_argument F one seed,
    right_argument F two (NaturalRecursion.lift one seed
      (B := natE) (d := under (NumericImport.natural env)) rfl) (.slot .zeroC)⟩

theorem initial_scope : Extension scope scope [] [] := .start (fun _ => rfl)

theorem numerals : NumericImport.Family library scope [] (NumeralHeader.named 0) := by
  obtain ⟨a,b,c⟩ := NaturalMembers.layout
  exact NumeralHeader.from_library M ⟨a,b,c,fun _ => rfl⟩ NaturalMembers.ordered NaturalMembers.present

open Arithmetic (numeral Statement)
open MixedAnswers (Observation)

abbrev proposed (m n r : Nat) := Observation (Ω := []) library []
  (Statement.gives .add (numeral m) (numeral n) (numeral r)).judgment

theorem digits (m n r : Nat) : proposed m n r ↔ r = m+n :=
  NumericConversion.observable M aligned.locals NaturalMembers.ordered

/-- A contribution to digit evaluation is checked independently
of the receiving interpretation and of the choice of its inputs.
The permission to use the result follows from the open equations. -/
theorem compute (F : Host) {m n r : Nat} (answer : proposed m n r) :
    r = m+n ∧ Compared library scope [] (call addVal m n) (litE r) natE ∧
    Revision.Derives theory 0 .safe [] (call addVal m n) (litE r) natE := by
  have eq := (digits m n r).mp answer
  subst r
  obtain ⟨fn,written,selected,law⟩ := AdditionImport.formation (plan F initial_scope) aligned numerals
  obtain ⟨_,both,typed⟩ := NumericImport.combined M aligned.locals numerals
    NumericOwner.large_installed written .plus law selected answer
  exact ⟨rfl,both,typed⟩

theorem checked (F : Host) (m n : Nat) :
    Execution.Checks F .sealed [] [.publish 0 (line .large)] ∧
    Spelled scope (call addVal m n) (litE (m+n)) natE
      (fun a b T => ContextualAnswer.Selected F (Issued library) ⟨[],[],convert a b T⟩) ∧
    TypedDefEq true theory.guard theory.visible theory.equations 0 .safe []
      (call addVal m n) (litE (m+n)) natE := by
  obtain ⟨_,both,typed⟩ := compute F ((digits m n (m+n)).mpr rfl)
  exact ⟨NaturalPublication.publishes .large F 0,both.receive M F,typed.forget (fun _ => closed)⟩

theorem wrong_result (m n : Nat) : ¬ proposed m n (m+n+1) :=
  fun answer => Nat.succ_ne_self _ ((digits _ _ _).mp answer)

end

end NaturalAddition
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
