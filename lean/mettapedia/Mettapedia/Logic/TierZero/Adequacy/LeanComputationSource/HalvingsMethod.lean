module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HalvingsReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueIterations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the guarded equations of the logarithm

The test sees the operand, and the bound decreases when the
quotient by two becomes the new operand. The worker's signature
comes from its own comparison at the displayed product.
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
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open UnseenValues (expr head)
open FieldIndices (Scope)
open Elimination (inside under)
open GuardedPremises (Facts)
open Mettapedia.Languages.Lean
open Spec (Expr LocalDecl Revision)
open Spec.Revision.LiteralFunctions (apply₂ unary twice)
open Spec.NatLitArith (natE zeroE succE)
open Files (Names)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Pair Display)
open AppliedFamily (appAt)
open HalvingsReading (withAnswer branch)

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}
    {d g e s z t w b : TermAt N Ω} {D G E W A x n : Expr}

variable (ok : Family R i) (stable : Stable R)
include ok stable

theorem halving_branch (big : Bool) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (worker : Word R.places other U R.names env g G) (divide : Word R.places other U R.names env d D)
    (order : Word R.places other U R.names env e E) (ty : Word R.places other U R.names env b A)
    (answer : Word R.places other U R.names env w W)
    (given : R.Strong (reading R other) ⟨expr::expr::Ω,withAnswer hs t e s z w b,branch big g d s z t⟩)
    (left : Revision.Derives R.theory U R.safety Γ x x natE)
    (right : Revision.Derives R.theory U R.safety Γ n n natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E (twice zeroE) x) W A) :
    Revision.Derives R.theory U R.safety Γ (apply₂ G (succE n) x)
      (if big then succE (apply₂ G n (apply₂ D x (twice zeroE))) else zeroE) natE := by
  have above := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  have suc := display.succ.lift.lift
  have zero := display.zero.lift.lift
  have two := Word.app suc (Word.app suc zero)
  have opened := arguments ok ctx display.natural left right
  have transported := (test.weak ok.installed.closed (.ldecl natE x)).weak ok.installed.closed (.ldecl natE n.lift)
  have typed : Revision.Derives R.theory U R.safety (supplied Γ x n) (twice zeroE) (twice zeroE) natE :=
    unary ok.installed.basis.succ (unary ok.installed.basis.succ ok.installed.basis.zero)
  have decided := stable.binary ok opened E.lift.lift A.lift.lift typed (outer ok.installed.basis x n) transported
  have guard : Pair R other env.push.push (supplied Γ x n)
      (appAt noSorts (appAt noSorts (under (under e))
        (appAt noSorts (under (under s)) (appAt noSorts (under (under s)) (under (under z)))))
        (.var (.succ .zero))) (under (under w)) (under (under b)) :=
    ⟨_,_,_,Word.app (Word.app order.lift.lift two) above,answer.lift.lift,ty.lift.lift,decided⟩
  have context := assuming ok opened guard
  have place : Route R.places other U R.names R.root env.push.push
      (withAnswer hs t e s z w b) (supplied Γ x n) :=
    .guarded (.assign path display.natural) display.natural.lift
  have actual := R.use given place context
  have lhs := Word.app (Word.app worker.lift.lift (Word.app suc newest)) above
  have half := Word.app (Word.app divide.lift.lift above) two
  have rhs := Word.app suc (Word.app (Word.app worker.lift.lift newest) half)
  cases big
  · have step := ReadbackTerms.interpret context.toState actual lhs zero display.natural.lift.lift
    have result := discharge ok.installed.basis left right step
    rw [ite_eq_right Bool.false_ne_true]
    simpa only [apply₂,succE,Spec.NatLitArith.succC,zeroE,lower_app,lower_lift,lower_outer,lower_inner,
      lower_const] using result
  · have step := ReadbackTerms.interpret context.toState actual lhs rhs display.natural.lift.lift
    have result := discharge ok.installed.basis left right step
    rw [ite_eq_left rfl]
    simpa only [apply₂,twice,succE,Spec.NatLitArith.succC,zeroE,lower_app,lower_lift,lower_outer,lower_inner,
      lower_const] using result

theorem halvings (C : GuardedPremises.Interpretation (Names N)) :
    Steps R other i C HalvingsReading.sites := by
  have holds := LocalBinding.included HalvingsReading.read (by kernel_reflexivity) R.closed C
    HalvingsReading.clause List.mem_cons_self
  unfold Steps
  rw [Introductions.selected HalvingsReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (HalvingsReading.use hs σ θ).mpr fun ⟨family,test,helper,typed,enter,base,small,more⟩ => issued ?_ ?_
  · exact (HalvingsReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨family.1.1,test.1.1,helper.1.1,typed.1.1,enter.1.1,base.1.1,small.1.1,more.1.1⟩
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals family.1.1
  obtain ⟨key,E,order,check⟩ := resolve path ctx test
  obtain ⟨A,yes,no,ty,positive,negative,cases⟩ := check.decision rfl
  obtain ⟨D,divide,law⟩ := methodAt path ctx .div helper
  obtain ⟨G,worker,_⟩ := at_binary ctx display.natural (R.use typed.1 path ctx)
  have one := extend_nat ok ctx display.natural
  have atEntry := R.use enter.1 (path.next display.natural) one
  have atZero := R.use base.1 (path.next display.natural) one
  obtain ⟨_,underFn⟩ := receiver atEntry
  obtain ⟨F,fn⟩ := before underFn
  have word := fresh R.places other U R.names env
  have start := ReadbackTerms.interpret one.toState atEntry (Word.app fn.lift word)
    (Word.app (Word.app worker.lift word) word) display.natural.lift
  have first := ReadbackTerms.interpret one.toState atZero
    (Word.app (Word.app worker.lift display.zero.lift) word) display.zero.lift display.natural.lift
  refine ⟨key,F,fn,.log ⟨G,E,D,A,yes,no,stable.unary ok ctx F natE,cases,law.function ok.installed,
    ?_,?_,?_,?_⟩⟩
  · intro x arg
    have used := start.inst_cdecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (.app (F.lift.inst x) (x.liftN 0))
      (apply₂ (G.lift.inst x) (x.liftN 0) (x.liftN 0)) natE at used
    rwa [Expr.inst_lift_self,Expr.inst_lift_self,Expr.liftN_zero] at used
  · intro x arg
    have used := first.inst_cdecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (apply₂ (G.lift.inst x) zeroE (x.liftN 0)) zeroE natE at used
    rwa [Expr.inst_lift_self,Expr.liftN_zero] at used
  · intro x n left right guard
    exact halving_branch ok stable false path ctx display worker divide order ty negative small.1 left right guard
  · intro x n left right guard
    exact halving_branch ok stable true path ctx display worker divide order ty positive more.1 left right guard

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
