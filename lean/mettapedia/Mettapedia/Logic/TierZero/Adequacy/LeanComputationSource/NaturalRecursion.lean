module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalMembers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenContributions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Applying the recursor in an open proof

The type, the two full equations and the universe argument come from the selected declaration. The motive and both minor premises can mention the surrounding variables.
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

namespace NaturalRecursion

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

noncomputable section

abbrev Has {Ω : List (Ty H Empty)} (env : Scope Base Ω) (hs : Facts Judged Base Ω)
    (Γ : List LocalDecl) (x A : Expr) := Piece M library theory 0 .safe env hs Γ x x A
abbrev Pair {Ω : List (Ty H Empty)} (env : Scope Base Ω) (hs : Facts Judged Base Ω)
    (Γ : List LocalDecl) (x y A : Expr) := Piece M library theory 0 .safe env hs Γ x y A

variable {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω} {env : Scope Base Ω}
    {Γ : List LocalDecl} {m z s x y v A B T : Expr} {d : SelectedSpine.TermAt Symbol Ω}

abbrev one : VLevel := .succ .zero
abbrev carrier := Expr.sort one
abbrev familyType := Expr.forallE natE carrier
abbrev recursorName := Expr.const (Lean4Lean.recName natName) [one]

def method (m : Expr) :=
  Expr.forallE natE (.forallE (.app m.lift (.bvar 0)) (.app m.lift.lift (succE (.bvar 1))))

def minor (n : Expr) (m z s : Expr) := Expr.app (.app (.app (.app recursorName m) z) s) n
def callType (m : Expr) := Expr.forallE natE (.app m.lift (.bvar 0))
def methodType (m : Expr) := Expr.forallE (method m) (callType m.lift)
def initialType (m : Expr) := Expr.forallE (.app m zeroE) (methodType m.lift)
def recType := Expr.forallE familyType (initialType (.bvar 0))

/-- The selected constructor determines the number of fields and
the application left after its three common arguments. -/
inductive Branch
  | zero | next

inductive Side
  | before | after

def action : Branch → Side → Expr → Expr → Expr → Expr
  | .zero,.before,m,z,s => minor zeroE m z s
  | .zero,.after,_,z,_ => z
  | .next,.before,m,z,s =>
    .lam natE (minor (succE (.bvar 0)) m.lift z.lift s.lift)
  | .next,.after,m,z,s =>
    .lam natE (.app (.app s.lift (.bvar 0)) (minor (.bvar 0) m.lift z.lift s.lift))

def target : Branch → Expr → Expr
  | .zero,m => .app m zeroE
  | .next,m => .forallE natE (.app m.lift (succE (.bvar 0)))

def abstractMethod (b : Branch) (w : Side) (m z : Expr) :=
  Expr.lam (method m) (action b w m.lift z.lift (.bvar 0))
def methodResult (b : Branch) (m : Expr) := Expr.forallE (method m) (target b m.lift)
def abstractSeed (b : Branch) (w : Side) (m : Expr) :=
  Expr.lam (.app m zeroE) (abstractMethod b w m.lift (.bvar 0))
def seedResult (b : Branch) (m : Expr) := Expr.forallE (.app m zeroE) (methodResult b m.lift)
def schema (b : Branch) (w : Side) := Expr.lam familyType (abstractSeed b w (.bvar 0))
def result (b : Branch) := Expr.forallE familyType (seedResult b (.bvar 0))

theorem head_type (F : Host) : Proof recursorName recursorName recType :=
  NaturalMembers.recursor F (u := one) trivial

theorem equations (F : Host) (b : Branch) : Proof (schema b .before) (schema b .after) (result b) := by
  obtain ⟨zero,step⟩ := NaturalMembers.equations F (u := one) trivial
  cases b
  · exact zero
  · exact step

variable (path : Extension scope env hs Γ)

include path in
theorem lift (p : Has env hs Γ x A) (w : env.write B = some d) :
    Has env.push (inside hs d) (.cdecl B :: Γ) x.lift A.lift :=
  .shift closed (OpenContributions.aligned path) w p

include path in
theorem nat : Has env hs Γ natE carrier :=
  OpenContributions.reuse path closed NaturalMembers.natural

include path in
theorem zero : Has env hs Γ zeroE natE :=
  OpenContributions.reuse path closed NaturalMembers.zero

include path in
theorem succ (h : Has env hs Γ x natE) : Has env hs Γ (succE x) natE :=
  .apply (OpenContributions.reuse path closed NaturalMembers.successor) h

include path in
theorem levels (u v : VLevel) :
    env.universeAt (.imax u v) =
      ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v) := by
  induction path with
  | start => rfl
  | next _ _ ih | letE _ _ _ ih => simp only [Scope.push,ih]; rfl

/-- The extra binder introduced by a method has to be skipped
when supplying either its argument or the ambient variable. -/
theorem push_inst (u v : Expr) (k : Nat) :
    u.lift.inst v (k+1) = (u.inst v k).lift :=
  (Expr.liftN_inst_lo u v 1 0 k (Nat.zero_le _)).symm

theorem push_lift (u : Expr) (k : Nat) :
    u.lift.liftN 1 (k+1) = (u.liftN 1 k).lift :=
  Expr.liftN_liftN_comm u 1 1 0 k (Nat.zero_le _)

theorem method_put (m a : Expr) (k : Nat) :
    (method m).inst a k = method (m.inst a k) := by
  change Expr.forallE natE (.forallE (.app (m.lift.inst a (k+1)) (.bvar 0))
    (.app (m.lift.lift.inst a (k+1+1)) (succE (.bvar 1)))) = _
  rw [push_inst m,push_inst m.lift,push_inst m]
  rfl

theorem method_push (m : Expr) (k : Nat) :
    (method m).liftN 1 k = method (m.liftN 1 k) := by
  change Expr.forallE natE (.forallE (.app (m.lift.liftN 1 (k+1)) (.bvar 0))
    (.app (m.lift.lift.liftN 1 (k+1+1)) (succE (.bvar 1)))) = _
  rw [push_lift m,push_lift m.lift,push_lift m]
  rfl

theorem call_put (m a : Expr) (k : Nat) :
    (callType m).inst a k = callType (m.inst a k) := by
  change Expr.forallE natE (.app (m.lift.inst a (k+1)) (.bvar 0)) = _
  rw [push_inst]
  rfl

theorem method_type_put (m a : Expr) (k : Nat) :
    (methodType m).inst a k = methodType (m.inst a k) := by
  rw [methodType,Expr.inst,method_put,call_put,push_inst]
  rfl

theorem first_argument (m : Expr) :
    (initialType (.bvar 0)).inst m = initialType m := by
  change Expr.forallE (.app (m.liftN 0) zeroE) ((methodType (.bvar 1)).inst m 1) = _
  rw [method_type_put,Expr.inst_bvar_self,Expr.liftN_zero]
  rfl

theorem apply_type (pm : Has env hs Γ m familyType) (arg : Has env hs Γ x natE) :
    Has env hs Γ (.app m x) carrier :=
  .apply pm arg

theorem initial (F : Host) (path : Extension scope env hs Γ)
    (pm : Has env hs Γ m familyType) :
    Has env hs Γ (.app recursorName m) (initialType m) := by
  have head := OpenContributions.reuse path closed (head_type F)
  rw [← first_argument]
  exact .apply head pm

theorem running (F : Host) (path : Extension scope env hs Γ)
    (pm : Has env hs Γ m familyType) (base : Has env hs Γ z (.app m zeroE))
    (step : Has env hs Γ s (method m)) (arg : Has env hs Γ x natE) :
    Has env hs Γ (minor x m z s) (.app m x) := by
  have a := (initial F path pm).apply base
  change Has _ _ _ _ ((methodType m.lift).inst z) at a
  rw [method_type_put,Expr.inst_lift_self] at a
  have b := a.apply step
  change Has _ _ _ _ ((callType m.lift).inst s) at b
  rw [call_put,Expr.inst_lift_self] at b
  have c := b.apply arg
  change Has _ _ _ _ ((Expr.app m.lift (.bvar 0)).inst x) at c
  rw [Expr.inst,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at c
  exact c

theorem induction_step (step : Has env hs Γ s (method m)) (arg : Has env hs Γ x natE)
    (earlier : Has env hs Γ y (.app m x)) :
    Has env hs Γ (.app (.app s x) y) (.app m (succE x)) := by
  have a := step.apply arg
  change Has _ _ _ _ ((Expr.forallE (.app m.lift (.bvar 0))
    (.app m.lift.lift (succE (.bvar 1)))).inst x) at a
  rw [Expr.inst,Expr.inst,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at a
  have b := a.apply earlier
  change Has _ _ _ _ (((Expr.app m.lift.lift (succE (.bvar 1))).inst x 1).inst y) at b
  change Has _ _ _ _ (.app ((m.lift.lift.inst x 1).inst y) (succE (x.lift.inst y))) at b
  rw [push_inst,Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self] at b
  exact b


include path in
theorem method_formed (pm : Has env hs Γ m familyType) :
    Has env hs Γ (method m) (.sort (.imax one (.imax one one))) := by
  refine OpenContributions.product path (levels path one (.imax one one)) (nat path) ?_
  intro a w inner
  have family := lift path pm w
  have x : Has env.push (inside hs a) (.cdecl natE :: Γ) (.bvar 0) natE := .slot .zeroC
  refine OpenContributions.product inner (levels inner one one) (apply_type family x) ?_
  intro b v deeper
  exact apply_type (lift inner family v) (succ deeper (lift inner x v))

theorem acts (F : Host) (path : Extension scope env hs Γ) (b : Branch) (w : Side)
    (pm : Has env hs Γ m familyType) (base : Has env hs Γ z (.app m zeroE))
    (step : Has env hs Γ s (method m)) :
    Has env hs Γ (action b w m z s) (target b m) := by
  cases b with
  | zero =>
    cases w
    · exact running F path pm base step (zero path)
    · exact base
  | next =>
    cases w
    · refine OpenContributions.abstraction path (nat path) ?_
      intro a wr next
      have st := lift path step wr
      change Has _ _ _ _ ((method m).liftN 1 0) at st
      rw [method_push] at st
      exact running F next (lift path pm wr) (lift path base wr) st (succ next (.slot .zeroC))
    · refine OpenContributions.abstraction path (nat path) ?_
      intro a wr next
      have st := lift path step wr
      change Has _ _ _ _ ((method m).liftN 1 0) at st
      rw [method_push] at st
      have tail := running F next (lift path pm wr) (lift path base wr) st (.slot .zeroC)
      exact induction_step st (.slot .zeroC) tail

theorem at_method (F : Host) (path : Extension scope env hs Γ) (b : Branch) (w : Side)
    (pm : Has env hs Γ m familyType) (base : Has env hs Γ z (.app m zeroE)) :
    Has env hs Γ (abstractMethod b w m z) (methodResult b m) := by
  refine OpenContributions.abstraction path (method_formed path pm) ?_
  intro a wr next
  have step : Has env.push (inside hs a) (.cdecl (method m) :: Γ) (.bvar 0) (method m.lift) := by
    rw [Expr.lift,← method_push]
    exact .slot .zeroC
  exact acts F next b w (lift path pm wr) (lift path base wr) step

theorem at_seed (F : Host) (path : Extension scope env hs Γ) (b : Branch) (w : Side)
    (pm : Has env hs Γ m familyType) : Has env hs Γ (abstractSeed b w m) (seedResult b m) := by
  refine OpenContributions.abstraction path (apply_type pm (zero path)) ?_
  intro a wr next
  exact at_method F next b w (lift path pm wr) (.slot .zeroC)

theorem action_put (b : Branch) (w : Side) (m z s a : Expr) (k : Nat) :
    (action b w m z s).inst a k =
      action b w (m.inst a k) (z.inst a k) (s.inst a k) := by
  cases b <;> cases w
  · rfl
  · rfl
  · change Expr.lam natE (minor (succE (.bvar 0)) (m.lift.inst a (k+1))
      (z.lift.inst a (k+1)) (s.lift.inst a (k+1))) = _
    rw [push_inst,push_inst,push_inst]
    rfl
  · change Expr.lam natE (.app (.app (s.lift.inst a (k+1)) (.bvar 0))
      (minor (.bvar 0) (m.lift.inst a (k+1)) (z.lift.inst a (k+1)) (s.lift.inst a (k+1)))) = _
    rw [push_inst,push_inst,push_inst]
    rfl

theorem target_put (b : Branch) (m a : Expr) (k : Nat) :
    (target b m).inst a k = target b (m.inst a k) := by
  cases b
  · rfl
  · change Expr.forallE natE (.app (m.lift.inst a (k+1)) (succE (.bvar 0))) = _
    rw [push_inst]
    rfl

theorem abstract_method_put (b : Branch) (w : Side) (m z a : Expr) (k : Nat) :
    (abstractMethod b w m z).inst a k = abstractMethod b w (m.inst a k) (z.inst a k) := by
  rw [abstractMethod,Expr.inst,method_put,action_put,push_inst,push_inst,
    Expr.inst_bvar_lt (Nat.zero_lt_succ _)]
  rfl

theorem abstract_seed_put (b : Branch) (w : Side) (m a : Expr) (k : Nat) :
    (abstractSeed b w m).inst a k = abstractSeed b w (m.inst a k) := by
  rw [abstractSeed,Expr.inst,Expr.inst,abstract_method_put,push_inst,
    Expr.inst_bvar_lt (Nat.zero_lt_succ _)]
  rfl

theorem method_result_put (b : Branch) (m a : Expr) (k : Nat) :
    (methodResult b m).inst a k = methodResult b (m.inst a k) := by
  rw [methodResult,Expr.inst,method_put,target_put,push_inst]
  rfl

theorem seed_result_put (b : Branch) (m : Expr) :
    (seedResult b (.bvar 0)).inst m = seedResult b m := by
  change Expr.forallE (.app (m.liftN 0) zeroE) ((methodResult b (.bvar 1)).inst m 1) = _
  rw [method_result_put,Expr.inst_bvar_self,Expr.liftN_zero]
  rfl

theorem seed_comparison (F : Host) (path : Extension scope env hs Γ) (b : Branch)
    (pm : Has env hs Γ m familyType) :
    Pair env hs Γ (abstractSeed b .before m) (abstractSeed b .after m) (seedResult b m) := by
  have eq := OpenContributions.reuse path closed (equations F b)
  have both := OpenContributions.specialize (x := abstractSeed b .before (.bvar 0))
    (y := abstractSeed b .after (.bvar 0)) (A := familyType) (B := seedResult b (.bvar 0)) path eq pm
    (fun _ _ inner => at_seed F inner b .before (.slot .zeroC))
    (fun _ _ inner => at_seed F inner b .after (.slot .zeroC))
  rw [abstract_seed_put,abstract_seed_put,seed_result_put,Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact both

theorem method_comparison (F : Host) (path : Extension scope env hs Γ) (b : Branch)
    (pm : Has env hs Γ m familyType) (pz : Has env hs Γ z (.app m zeroE)) :
    Pair env hs Γ (abstractMethod b .before m z) (abstractMethod b .after m z) (methodResult b m) := by
  have both := OpenContributions.specialize (x := abstractMethod b .before m.lift (.bvar 0))
    (y := abstractMethod b .after m.lift (.bvar 0)) (B := methodResult b m.lift)
    path (seed_comparison F path b pm) pz
    (fun _ w next => at_method F next b .before (lift path pm w) (.slot .zeroC))
    (fun _ w next => at_method F next b .after (lift path pm w) (.slot .zeroC))
  rw [abstract_method_put,abstract_method_put,method_result_put,Expr.inst_lift_self,
    Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact both

theorem action_comparison (F : Host) (path : Extension scope env hs Γ) (b : Branch)
    (pm : Has env hs Γ m familyType) (pz : Has env hs Γ z (.app m zeroE)) (ps : Has env hs Γ s (method m)) :
    Pair env hs Γ (action b .before m z s) (action b .after m z s) (target b m) := by
  have ready : ∀ a, env.write (method m) = some a → Has env.push (inside hs a)
      (.cdecl (method m) :: Γ) (.bvar 0) (method m.lift) := by
    intro a _
    rw [Expr.lift,← method_push]
    exact .slot .zeroC
  have both := OpenContributions.specialize (x := action b .before m.lift z.lift (.bvar 0))
    (y := action b .after m.lift z.lift (.bvar 0)) (B := target b m.lift)
    path (method_comparison F path b pm pz) ps
    (fun _ w next => acts F next b .before (lift path pm w) (lift path pz w) (ready _ w))
    (fun _ w next => acts F next b .after (lift path pm w) (lift path pz w) (ready _ w))
  rw [action_put,action_put,target_put,Expr.inst_lift_self,Expr.inst_lift_self,
    Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact both

theorem at_zero (F : Host) (path : Extension scope env hs Γ)
    (pm : Has env hs Γ m familyType) (pz : Has env hs Γ z (.app m zeroE)) (ps : Has env hs Γ s (method m)) :
    Pair env hs Γ (minor zeroE m z s) z (.app m zeroE) :=
  action_comparison F path .zero pm pz ps

theorem at_next (F : Host) (path : Extension scope env hs Γ)
    (pm : Has env hs Γ m familyType) (pz : Has env hs Γ z (.app m zeroE)) (ps : Has env hs Γ s (method m))
    (arg : Has env hs Γ x natE) :
    Pair env hs Γ (minor (succE x) m z s) (.app (.app s x) (minor x m z s)) (.app m (succE x)) := by
  have act := action_comparison F path .next pm pz ps
  have pair := OpenContributions.specialize (x := minor (succE (.bvar 0)) m.lift z.lift s.lift)
    (y := Expr.app (.app s.lift (.bvar 0)) (minor (.bvar 0) m.lift z.lift s.lift))
    (B := .app m.lift (succE (.bvar 0))) path act arg
    (by
      intro a wr next
      have st := lift path ps wr
      change Has _ _ _ _ ((method m).liftN 1 0) at st
      rw [method_push] at st
      exact running F next (lift path pm wr) (lift path pz wr) st (succ next (.slot .zeroC)))
    (by
      intro a wr next
      have st := lift path ps wr
      change Has _ _ _ _ ((method m).liftN 1 0) at st
      rw [method_push] at st
      have tail := running F next (lift path pm wr) (lift path pz wr) st (.slot .zeroC)
      exact induction_step st (.slot .zeroC) tail)
  change Pair _ _ _ (minor (succE (x.liftN 0)) (m.lift.inst x) (z.lift.inst x) (s.lift.inst x))
    (.app (.app (s.lift.inst x) (x.liftN 0))
      (minor (x.liftN 0) (m.lift.inst x) (z.lift.inst x) (s.lift.inst x)))
    (.app (m.lift.inst x) (succE (x.liftN 0))) at pair
  rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self,Expr.liftN_zero] at pair
  exact pair

end

end NaturalRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
