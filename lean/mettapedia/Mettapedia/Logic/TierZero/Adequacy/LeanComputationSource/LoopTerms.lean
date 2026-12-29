module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OperandScopes
public import Mettapedia.GSLT.Compilation.Correctness.FamilyArguments
import all Init.Data.Repr
import all Lean.Level

/-!
# Substitution for dependent loop arguments

A schematic operand receives its arguments in source order. The
corresponding telescope has the newest argument at index zero.
The two orders are related by a permutation before substitution.
This keeps extra caller variables distinct from the explicit arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open Articles (Terms)
open UnseenValues (expr)
open GuardedPremises (liftCaller unit)
open CodedDerivations (Places)
open Files (Names)
open ParametricSource (ParameterTerms)
open SelectedSpine (TermAt)
open FieldIndices (Scope)
open Spec (Expr)
open Elimination (under)
open ContainerInstance (substitute)
open QuotientMembers (pushN)
open ValueWords (Word)
open _root_.Lean (Name)

namespace LoopTerms

noncomputable section

abbrev scopeAt {V : Type} (n : Nat) (Γ : List (Ty H V)) := List.replicate n expr ++ Γ

section
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

def useOne (n : Nat) (P : T B (expr :: Γ) expr) (x : T B (scopeAt n Γ) expr) : T B (scopeAt n Γ) expr :=
  Mettapedia.OSLF.Binding.bind (joinSub (S := ParameterTerms Terms B) (dependencies := [expr])
    (argsToSub (S := ParameterTerms Terms B) (bs := [expr]) (.cons (bs := []) x .nil))
    (liftCaller (List.replicate n expr) (unit (Δ := Γ) B))) P

def useTwo (n : Nat) (Q : T B (expr :: expr :: Γ) expr) (x y : T B (scopeAt n Γ) expr) :
    T B (scopeAt n Γ) expr :=
  Mettapedia.OSLF.Binding.bind (joinSub (S := ParameterTerms Terms B) (dependencies := [expr,expr])
    (argsToSub (S := ParameterTerms Terms B) (bs := [expr,expr])
      (.cons (bs := []) x (.cons (bs := []) y .nil)))
    (liftCaller (List.replicate n expr) (unit (Δ := Γ) B))) Q

def useThree (n : Nat) (Q : T B (expr :: expr :: expr :: Γ) expr) (x y z : T B (scopeAt n Γ) expr) :
    T B (scopeAt n Γ) expr :=
  Mettapedia.OSLF.Binding.bind (joinSub (S := ParameterTerms Terms B) (dependencies := [expr,expr,expr])
    (argsToSub (S := ParameterTerms Terms B) (bs := [expr,expr,expr])
      (.cons (bs := []) x (.cons (bs := []) y (.cons (bs := []) z .nil))))
    (liftCaller (List.replicate n expr) (unit (Δ := Γ) B))) Q

def reverseSlots {S : Signature} {a : S.Srt} {Δ : Ctx S} :
    Ren S (a :: a :: a :: Δ) (a :: a :: a :: Δ)
  | _, .zero => .succ (.succ .zero)
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ .zero) => .zero
  | _, .succ (.succ (.succ v)) => .succ (.succ (.succ v))

def reverseThree (Q : T B (expr :: expr :: expr :: Γ) expr) : T B (expr :: expr :: expr :: Γ) expr :=
  rename reverseSlots Q

def pad (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) (n : Nat) :
    Ren (ParameterTerms Terms B) Γ (scopeAt n Γ) :=
  fun _ v => weakenVar (S := ParameterTerms Terms B) (List.replicate n expr) v

theorem single (n : Nat) (P : T B (expr :: Γ) expr) (x : T B (scopeAt n Γ) expr) :
    useOne n P x = substitute (rename (liftRen (pad B Γ n) [expr]) P) x := by
  unfold useOne substitute inst
  rw [bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ P) ?_
  funext s v
  cases v <;> rfl

theorem pair (n : Nat) (Q : T B (expr :: expr :: Γ) expr) (x y : T B (scopeAt n Γ) expr) :
    useTwo n Q x y = substitute (substitute
      (rename (liftRen (pad B Γ n) [expr,expr]) (swapFirst Q)) (under y)) x := by
  unfold useTwo substitute inst swapFirst
  rw [rename_comp,bind_comp,bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ Q) ?_
  funext s v
  match v with
  | .zero => rfl
  | .succ .zero => exact (inst_weaken (S := ParameterTerms Terms B) y x).symm
  | .succ (.succ _) => rfl

theorem triple (n : Nat) (Q : T B (expr :: expr :: expr :: Γ) expr)
    (x y z : T B (scopeAt n Γ) expr) :
    useThree n Q x y z = substitute (substitute (substitute
      (rename (liftRen (pad B Γ n) [expr,expr,expr]) (reverseThree Q))
      (under (under z))) (under y)) x := by
  unfold useThree substitute inst reverseThree
  rw [rename_comp,bind_comp,bind_comp,bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ Q) ?_
  funext s v
  match v with
  | .zero => rfl
  | .succ .zero => exact (inst_weaken (S := ParameterTerms Terms B) y x).symm
  | .succ (.succ .zero) =>
    rw [← bind_comp]
    change z = substitute (substitute (under (under z)) (under y)) x
    unfold substitute under
    rw [inst_weaken,inst_weaken]
  | .succ (.succ (.succ _)) => rfl

theorem first (n : Nat) (x : T B (scopeAt n Γ) expr) :
    useOne n (.var .zero) x = x := rfl

theorem constant (n : Nat) (x : T B (scopeAt n Γ) expr) (t : T B Γ expr) :
    useOne n (under t) x = QuotientMembers.underN n t := by
  rw [useOne,under,weaken,bind_rename,QuotientMembers.underN_eq_rename]
  exact bind_var_eq_rename _ _

end

def openOne (k : Nat) (P x : Expr) := (P.liftN k 1).inst x
def openTwo (k : Nat) (Q x y : Expr) := ((Q.liftN k 2).inst y.lift).inst x
def openThree (k : Nat) (Q x y z : Expr) := (((Q.liftN k 3).inst z.lift.lift).inst y.lift).inst x

variable {N : Type} {Γ : List (Ty H Empty)} {M : Places N} {U other : Nat}
    {P : Name → Prop} {env : Scope (Names N) Γ} {n : Nat}
    {x y z : TermAt N (scopeAt n Γ)} {A X Y Z : Expr}

theorem one_word {p : TermAt N (expr :: Γ)} (body : Word M other U P env.push p A)
    (arg : Word M other U P (pushN n env) x X) :
    Word M other U P (pushN n env) (useOne n p x) (openOne n A X) := by
  rw [single]
  exact (body.insert n 1).plug arg

theorem two_words {p : TermAt N (expr :: expr :: Γ)} (body : Word M other U P env.push.push (swapFirst p) A)
    (left : Word M other U P (pushN n env) x X) (right : Word M other U P (pushN n env) y Y) :
    Word M other U P (pushN n env) (useTwo n p x y) (openTwo n A X Y) := by
  rw [pair]
  exact ((body.insert n 2).plug right.lift).plug left

theorem three_words {p : TermAt N (expr :: expr :: expr :: Γ)}
    (body : Word M other U P env.push.push.push (reverseThree p) A)
    (first : Word M other U P (pushN n env) x X) (second : Word M other U P (pushN n env) y Y)
    (third : Word M other U P (pushN n env) z Z) :
    Word M other U P (pushN n env) (useThree n p x y z) (openThree n A X Y Z) := by
  rw [triple]
  exact (((body.insert n 3).plug third.lift.lift).plug second.lift).plug first

end
end LoopTerms
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
