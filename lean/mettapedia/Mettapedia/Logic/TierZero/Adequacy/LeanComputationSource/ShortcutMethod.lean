module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ShortcutReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueIterations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading both branches of a fast remainder

At the supplied arguments the order comparison licenses one branch.
Its proof in the extended context is obtained from the comparison
at the original arguments. Discharging the two local definitions
recovers the conditional equation of the reference function.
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
open Spec.Revision.LiteralFunctions (apply₂ unary)
open Spec.NatLitArith (natE zeroE succE)
open Files (Names)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Pair Display)
open AppliedFamily (appAt)
open ShortcutReading (withAnswer branch)

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}
    {f g e s z t w b : TermAt N Ω} {F G E W A y x : Expr}

variable (ok : Family R i) (stable : Stable R)
include ok stable

theorem conditional (big : Bool) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (fn : Word R.places other U R.names env f F) (general : Word R.places other U R.names env g G)
    (order : Word R.places other U R.names env e E) (ty : Word R.places other U R.names env b A)
    (answer : Word R.places other U R.names env w W)
    (given : R.Strong (reading R other) ⟨expr::expr::Ω,withAnswer hs t e s w b,branch big f g s t⟩)
    (left : Revision.Derives R.theory U R.safety Γ y y natE)
    (right : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E y (succE x)) W A) :
    Revision.Derives R.theory U R.safety Γ (apply₂ F (succE x) y)
      (if big then apply₂ G (succE x) y else succE x) natE := by
  have above := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  have sx := Word.app display.succ.lift.lift newest
  have opened := arguments ok ctx display.natural left right
  have transported := (test.weak ok.installed.closed (.ldecl natE y)).weak ok.installed.closed (.ldecl natE x.lift)
  have decided := stable.binary ok opened E.lift.lift A.lift.lift
    (outer ok.installed.basis y x) (unary ok.installed.basis.succ (inner y x)) transported
  have guard : Pair R other env.push.push (supplied Γ y x)
      (appAt noSorts (appAt noSorts (under (under e)) (.var (.succ .zero)))
        (appAt noSorts (under (under s)) (.var .zero))) (under (under w)) (under (under b)) :=
    ⟨_,_,_,Word.app (Word.app order.lift.lift above) sx,answer.lift.lift,ty.lift.lift,decided⟩
  have context := assuming ok opened guard
  have place : Route R.places other U R.names R.root env.push.push
      (withAnswer hs t e s w b) (supplied Γ y x) :=
    .guarded (.assign path display.natural) display.natural.lift
  have actual := R.use given place context
  have lhs := Word.app (Word.app fn.lift.lift sx) above
  have rhs := Word.app (Word.app general.lift.lift sx) above
  cases big
  · have step := ReadbackTerms.interpret context.toState actual lhs sx display.natural.lift.lift
    have result := discharge ok.installed.basis left right step
    simpa only [apply₂,succE,Spec.NatLitArith.succC,lower_app,lower_lift,lower_outer,lower_inner,
      lower_const,ite_eq_right Bool.false_ne_true] using result
  · have step := ReadbackTerms.interpret context.toState actual lhs rhs display.natural.lift.lift
    have result := discharge ok.installed.basis left right step
    rw [ite_eq_left rfl]
    simpa only [apply₂,succE,Spec.NatLitArith.succC,lower_app,lower_lift,lower_outer,lower_inner,
      lower_const] using result

theorem shortcut (C : GuardedPremises.Interpretation (Names N)) :
    Steps R other i C ShortcutReading.sites := by
  have holds := LocalBinding.included ShortcutReading.read (by kernel_reflexivity) R.closed C
    ShortcutReading.clause List.mem_cons_self
  unfold Steps
  rw [Introductions.selected ShortcutReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (ShortcutReading.use hs σ θ).mpr fun ⟨family,test,helper,base,small,more⟩ => issued ?_ ?_
  · exact (ShortcutReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨family.1.1,test.1.1,helper.1.1,base.1.1,small.1.1,more.1.1⟩
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals family.1.1
  obtain ⟨key,E,order,check⟩ := resolve path ctx test
  obtain ⟨A,yes,no,ty,positive,negative,cases⟩ := check.decision rfl
  obtain ⟨G,helper,law⟩ := methodAt path ctx .mod helper
  have one := extend_nat ok ctx display.natural
  have atZero := R.use base.1 (path.next display.natural) one
  obtain ⟨_,underFn⟩ := binary_receiver atZero
  obtain ⟨F,fn⟩ := before underFn
  have word := fresh R.places other U R.names env
  have start := ReadbackTerms.interpret one.toState atZero
    (Word.app (Word.app fn.lift display.zero.lift) word) display.zero.lift display.natural.lift
  refine ⟨key,F,fn,.binary (.shortcut ⟨stable.binary ok ctx F natE,cases,law.function ok.installed,
    ?_,?_,?_⟩)⟩
  · intro y arg
    have used := start.inst_cdecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (apply₂ (F.lift.inst y) zeroE (y.liftN 0)) zeroE natE at used
    rwa [Expr.inst_lift_self,Expr.liftN_zero] at used
  · intro y x left right guard
    exact conditional ok stable false path ctx display fn helper order ty negative small.1 left right guard
  · intro y x left right guard
    exact conditional ok stable true path ctx display fn helper order ty positive more.1 left right guard

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
