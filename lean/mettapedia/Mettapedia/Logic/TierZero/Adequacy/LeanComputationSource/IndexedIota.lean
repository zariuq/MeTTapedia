module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedOpen
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Eliminating a constructed member at its computed index

Specialize the two abstractions in the registered equation at the
same motive, minor method and field. Each side is typed under the
original binder before substitution. The motive can depend on both
the natural index and the constructed member.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy natDecl natInductInfo natName natZeroName natSuccName)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Spec.CheckControls (addVal)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open OriginalArticle (Steps)
open Execution (Checks)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (scope library theory)
open IndependentWitnesses (Piece)
open MixedFamily (Questions)
open MixedHistory (Plan Decision)
open Lean4Lean (VLevel)

open Spec (Expr LocalDecl InductDecl InductiveType Features Env)
open Spec.Revision.Layout (Request)
open NaturalHistory (one carrier seed addition)
open NaturalMembers (typeOf)
open PublishedAddition (file resultOf)
open AppliedFamily (field appAt)
open OpenContributions (Extension)
open UnseenValues (const headSays sameHead defined)
open ConstructorLookup (first)
open Elimination (inside under)
open HeadLevels (spine)

open IndexedDouble (before source current indexType stage rawAdd argument row body proposal request)
open FormationSpine (enter)
open EquationPermission (large)
open UnseenValues (sameLevel)
open SelectedSpine (reuse)

open IndexedDouble (doubled doubledVar plus box signature resultType kind firstRecord decl constructor)
open IndexedPublication (issued events statements publication)
open PublishedAddition (destination usual)
open NumeralHeader (named)
open QuotientMembers (member constructorOf)
open ConstructorLookup (ctor done stop)
open Spec.NatLitArith (litE)
open MixedAnswers (Compared Spelled)
open RecursorScope (Outside)

open IndexedApplication (lib final introBox owner builder)
open Spec Spec.Revision
open Spec.ConstructorOrder (Slot)
open MotiveSpecialization (arguments)
open Spec.Revision.CanonicalRecursion (display)

open IndexedRecursor (env Proof atIndex made motive answer branch recursor run recType)
open IndexedApplication (ordered)
open IndexedDouble (sortOne)
open NaturalRecursion (push_inst push_lift)

open IndexedOpen (Has Pair closed nat ask twice make shift eliminate method_applied
  branch_put branch_push result_put)
open NaturalRecursion (Side)

namespace IndexedIota

noncomputable section

def action (u : VLevel) (side : Side) (m f n : Expr) : Expr :=
  match side with
  | .before => IndexedRecursor.run u m f (doubled n) (made n)
  | .after => .app f n

def abstractField (u : VLevel) (side : Side) (m f : Expr) :=
  Expr.lam natE (action u side m.lift f.lift (.bvar 0))

def abstractMethod (u : VLevel) (side : Side) (m : Expr) :=
  Expr.lam (branch m) (abstractField u side m.lift (.bvar 0))

def remaining (m : Expr) := Expr.forallE (branch m) (branch m.lift)

theorem put_action (u : VLevel) (side : Side) (m f n x : Expr) (k : Nat) :
    (action u side m f n).inst x k = action u side (m.inst x k) (f.inst x k) (n.inst x k) := by
  cases side <;> rfl

theorem put_field (u : VLevel) (side : Side) (m f x : Expr) (k : Nat) :
    (abstractField u side m f).inst x k =
      abstractField u side (m.inst x k) (f.inst x k) := by
  rw [abstractField,Expr.inst,put_action,push_inst,push_inst,Expr.inst_bvar_lt (Nat.zero_lt_succ _)]
  rfl

theorem put_method (u : VLevel) (side : Side) (m x : Expr) (k : Nat) :
    (abstractMethod u side m).inst x k = abstractMethod u side (m.inst x k) := by
  rw [abstractMethod,Expr.inst,branch_put,put_field,push_inst,Expr.inst_bvar_lt (Nat.zero_lt_succ _)]
  rfl

theorem put_remaining (m x : Expr) (k : Nat) :
    (remaining m).inst x k = remaining (m.inst x k) := by
  rw [remaining,Expr.inst,branch_put,branch_put,push_inst]
  rfl

variable {Ω : List (Ty H Empty)} {dst : Scope Base Ω} {hs : Facts Judged Base Ω}
    {Γ : List LocalDecl} {u : VLevel} {m f x B : Expr} {d : T Base Ω expr}
    (path : Extension env dst hs Γ)

include path

theorem lift_method (method : Has dst hs Γ f (branch m)) (word : dst.write B = some d) :
    Has dst.push (inside hs d) (.cdecl B :: Γ) f.lift (branch m.lift) := by
  have raised := shift path method word
  rw [Expr.lift,Expr.lift,branch_push] at raised
  exact raised

theorem method_type (pm : Has dst hs Γ m (motive u)) :
    Has dst hs Γ (branch m) (.sort (.imax one u)) := by
  refine OpenContributions.product path (ConversionLibrary.product path (M := M) rfl one u) (nat path) ?_
  intro d word next
  have arg : Has dst.push (inside hs d) (.cdecl natE :: Γ) (.bvar 0) natE := .slot (.zeroC (ty := natE))
  exact ask (u := u) (shift path pm word) (twice next arg) (make next arg)

variable (level : u.WF 0)
include level

theorem typed (side : Side) (pm : Has dst hs Γ m (motive u)) (method : Has dst hs Γ f (branch m))
    (arg : Has dst hs Γ x natE) :
    Has dst hs Γ (action u side m f x) (answer m (doubled x) (made x)) := by
  cases side with
  | before => exact eliminate path level pm method (twice path arg) (make path arg)
  | after => exact method_applied arg method

theorem at_field (side : Side) (pm : Has dst hs Γ m (motive u))
    (method : Has dst hs Γ f (branch m)) :
    Has dst hs Γ (abstractField u side m f) (branch m) := by
  refine OpenContributions.abstraction path (nat path) ?_
  intro _ word next
  exact typed next level side (shift path pm word) (lift_method path method word) (.slot (.zeroC (ty := natE)))

theorem at_method (side : Side) (pm : Has dst hs Γ m (motive u)) :
    Has dst hs Γ (abstractMethod u side m) (remaining m) := by
  refine OpenContributions.abstraction path (method_type path pm) ?_
  intro d word next
  have minor : Has dst.push (inside hs d) (.cdecl (branch m) :: Γ) (.bvar 0) (branch m).lift := .slot .zeroC
  rw [Expr.lift,branch_push] at minor
  exact at_field next level side (shift path pm word) minor

theorem supply_motive (pm : Has dst hs Γ m (motive u)) :
    Pair dst hs Γ (abstractMethod u .before m) (abstractMethod u .after m) (remaining m) := by
  have eq := OpenContributions.reuse path closed (IndexedRecursor.equation_at level)
  have both := OpenContributions.specialize (x := abstractMethod u .before (.bvar 0))
    (y := abstractMethod u .after (.bvar 0)) (A := motive u) (B := remaining (.bvar 0)) path eq pm
    (fun _ _ next => at_method next level .before (.slot .zeroC))
    (fun _ _ next => at_method next level .after (.slot .zeroC))
  rw [put_method,put_method,put_remaining,Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact both

theorem supply_method (pm : Has dst hs Γ m (motive u)) (method : Has dst hs Γ f (branch m)) :
    Pair dst hs Γ (abstractField u .before m f) (abstractField u .after m f) (branch m) := by
  have each (side : Side) (a : T Base Ω expr) (word : dst.write (branch m) = some a)
      (next : Extension env dst.push (inside hs a) (.cdecl (branch m) :: Γ)) :
      Has dst.push (inside hs a) (.cdecl (branch m) :: Γ)
        (abstractField u side m.lift (.bvar 0)) (branch m.lift) := by
    have minor : Has dst.push (inside hs a) (.cdecl (branch m) :: Γ) (.bvar 0) (branch m).lift := .slot .zeroC
    rw [Expr.lift,branch_push] at minor
    exact at_field next level side (shift path pm word) minor
  have both := OpenContributions.specialize (x := abstractField u .before m.lift (.bvar 0))
    (y := abstractField u .after m.lift (.bvar 0)) (A := branch m) (B := branch m.lift)
    path (supply_motive path level pm) method (each .before) (each .after)
  rw [put_field,put_field,branch_put,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact both

theorem compute (pm : Has dst hs Γ m (motive u)) (method : Has dst hs Γ f (branch m))
    (arg : Has dst hs Γ x natE) :
    Pair dst hs Γ (IndexedRecursor.run u m f (doubled x) (made x)) (.app f x)
      (answer m (doubled x) (made x)) := by
  have each (side : Side) (a : T Base Ω expr) (word : dst.write natE = some a)
      (next : Extension env dst.push (inside hs a) (.cdecl natE :: Γ)) :
      Has dst.push (inside hs a) (.cdecl natE :: Γ)
        (action u side m.lift f.lift (.bvar 0)) (answer m.lift doubledVar (made (.bvar 0))) :=
    typed next level side (shift path pm word) (lift_method path method word) (.slot (.zeroC (ty := natE)))
  have both := OpenContributions.specialize (x := action u .before m.lift f.lift (.bvar 0))
    (y := action u .after m.lift f.lift (.bvar 0)) (A := natE)
    (B := answer m.lift doubledVar (made (.bvar 0)))
    path (supply_method path level pm method) arg (each .before) (each .after)
  rw [put_action,put_action,Expr.inst_lift_self,Expr.inst_lift_self,
    Expr.inst_bvar_self,Expr.liftN_zero,result_put] at both
  exact both

end
end IndexedIota
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
