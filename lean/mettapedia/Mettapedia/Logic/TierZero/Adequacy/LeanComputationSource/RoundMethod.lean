module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundEvidence
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopValues
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the bounded worker from the source equations

The definition of the initial bound is read at a supplied operand.
The proof of its guard comes from the earlier equality method. The
worker's type exposes the same two-variable proof family used by
the wrapper to start the loop.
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
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open UnseenValues (expr head convert)
open GuardedPremises (Query Facts)
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Display Pair)
open Spec (Expr LocalDecl Revision)
open LoopJudgments (rounds)
open LoopTerms (scopeAt)
open NumeralHeader (named)
open CodedDerivations
open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {h : T (Names N) Ω head}
    {f g : TermAt N Ω} {Q : TermAt N (scopeAt 2 Ω)} {Γ : List LocalDecl} {env : Scope (Names N) Ω}

open LoopInputs (x₀ x₁)
open LoopTerms (useTwo openTwo)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.LiteralFunctions (apply₂ unary one)
open Spec.Revision.CountingProofs (loopType guard)
open Elimination (inside under)
open QuotientMembers (underN)
open AppliedFamily (appAt)
open RoundsReading (branch wrapperAt callAt)

variable {e t z s w b : TermAt N Ω} {r : TermAt N (expr :: Ω)} {a : TermAt N (scopeAt 2 Ω)}
    {E A Y W F G T' x y : Expr}

theorem round_worker (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (given : Pair R other env Γ g g (RoundsReading.signature t Q)) :
    ∃ G T, Word R.places other U R.names env g G ∧
      Word R.places other U R.names env.push.push (swapFirst Q) T ∧
      Revision.Derives R.theory U R.safety Γ G G (loopType T) := by
  obtain ⟨G,_,name,ty,fn⟩ := ReadbackTerms.diagonal ctx.toState given
  obtain ⟨_,_,_,_,one⟩ := (reading R other).atProduct ctx.distinct.left ty
  obtain ⟨_,_,_,_,two⟩ := (reading R other).atProduct ctx.distinct.bind.left one
  obtain ⟨_,_,_,_,three⟩ := (reading R other).atProduct ctx.distinct.bind.bind.left two
  obtain ⟨_,_,_,proof,_⟩ := (reading R other).atProduct ctx.distinct.bind.bind.bind.left three
  obtain ⟨T,raw⟩ := before proof
  have seen : Word R.places other U R.names env (RoundsReading.signature t Q) (loopType T) :=
    .product display.natural (.product display.natural.lift (.product display.natural.lift.lift
      (.product raw.lift display.natural.lift.lift.lift.lift)))
  refine ⟨G,T,name,raw,?_⟩
  rwa [Word.unique seen ty ctx.distinct]

theorem bound_value (W x y : Expr) : lower W.lift x y = W.inst x := by
  rw [lower,Expr.inst_lift_self]

theorem proof_type (Q W x y : Expr) :
    lower (openTwo 2 Q W.lift (.bvar 1)) x y = guard Q (W.inst x) x := by
  have eq := LoopValues.open_two [x,y] Q W.lift (.bvar 1)
  rw [LoopTerms.two_closed,← LoopValues.lower x y W.lift,bound_value] at eq
  rw [LoopValues.lower]
  exact eq

variable (ok : Family R i) (stable : Stable R) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (compare : Word R.places other U R.names env e E) (ty : Word R.places other U R.names env b A)
    (yes : Word R.places other U R.names env w Y)

include ok stable path ctx display compare ty yes in
theorem round_guard (given : R.Strong (reading R other)
      ⟨expr::Ω,branch hs t e s w b,convert r (appAt noSorts (under s) x₀) (under t)⟩)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E (succE x) (succE x)) Y A) :
    Pair R other env.push (.ldecl natE x :: Γ) r (appAt noSorts (under s) x₀) (under t) := by
  have opened := assign ctx display.natural arg
  have val : Revision.Derives R.theory U R.safety (.ldecl natE x :: Γ) (.bvar 0) x.lift natE :=
    .bvarZeta .zero
  have step := unary ok.installed.basis.succ val
  have testAt := stable.binary ok opened E.lift A.lift step step (test.weak ok.installed.closed _)
  have succ := Word.app display.succ.lift (fresh R.places other U R.names env)
  have held : Pair R other env.push (.ldecl natE x :: Γ)
      (appAt noSorts (appAt noSorts (under e) (appAt noSorts (under s) x₀))
        (appAt noSorts (under s) x₀)) (under w) (under b) :=
    ⟨_,_,_,Word.app (Word.app compare.lift succ) succ,yes.lift,ty.lift,testAt⟩
  exact R.use given (Route.guarded path display.natural) (assuming ok opened held)

include ok path ctx display in
theorem round_call (fn : Word R.places other U R.names env f F)
    (worker : Word R.places other U R.names env g G)
    (index : Word R.places other U R.names env.push.push (swapFirst Q) T')
    (measure : Word R.places other U R.names env.push r W)
    (witness : R.Strong (reading R other)
      ⟨scopeAt 2 Ω,inside (inside hs t) (under t),convert a a (useTwo 2 Q (under r) x₁)⟩)
    (entry : R.Strong (reading R other) ⟨scopeAt 2 Ω,inside (inside hs t) (under t),
      convert (wrapperAt noSorts (underN 2 f)) (callAt noSorts (underN 2 g) (under r) x₁ x₀ a) (underN 2 t)⟩)
    (first : Revision.Derives R.theory U R.safety Γ x x natE)
    (second : Revision.Derives R.theory U R.safety Γ y y natE) :
    ∃ q, Revision.Derives R.theory U R.safety Γ q q (guard T' (W.inst x) x) ∧
      Revision.Derives R.theory U R.safety Γ (apply₂ F x y) (ConditionalRounds.call G (W.inst x) x y q) natE := by
  have context := arguments ok ctx display.natural first second
  have place : Route R.places other U R.names R.root env.push.push
      (inside (inside hs t) (under t)) (supplied Γ x y) :=
    .assign (.assign path display.natural) display.natural.lift
  have older := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  obtain ⟨q,_,word,sort,valid⟩ := ReadbackTerms.diagonal context.toState (R.use witness place context)
  obtain rfl := Word.unique sort (LoopTerms.two_words (n := 2) index measure.lift older) context.distinct
  have lhs := Word.app (Word.app fn.lift.lift older) newest
  have rhs := Word.app (Word.app (Word.app (Word.app worker.lift.lift measure.lift) older) newest) word
  have read := ReadbackTerms.interpret context.toState (R.use entry place context) lhs rhs display.natural.lift.lift
  refine ⟨lower q x y,?_,?_⟩
  · rw [← proof_type T' W x y]
    exact discharge ok.installed.basis first second valid
  · have result := discharge ok.installed.basis first second read
    simpa only [ConditionalRounds.call,Revision.CountingProofs.run,apply₂,lower_app,lower_lift,
      lower_outer,lower_inner,bound_value W] using result

include ok in
theorem rounds_rule (coherent : Coherent R) (C : GuardedPremises.Interpretation (Names N)) :
    ∀ r ∈ part (found logicText) RoundsReading.sites, r.Holds (Names N) C (Running R other i) := by
  have holds := LocalBinding.included RoundsReading.read (by kernel_reflexivity) R.closed C
    RoundsReading.clause List.mem_cons_self
  rw [Introductions.selected RoundsReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (RoundsReading.use hs σ θ).mpr fun ⟨header,test,typed,bound,witness,entry⟩ => running ?_ ?_
  · exact (RoundsReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨header.1.1.1,test.1.1.1,typed.1.1.1,bound.1.1.1,witness.1.1.1,entry.1.1.1⟩
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1.1
  obtain ⟨key,E,compare,check⟩ := resolve path ctx test.1
  obtain ⟨A,Y,N',ty,yes,_,law⟩ := check.decision rfl
  obtain ⟨G,T,worker,index,fn⟩ := round_worker ctx display (R.use typed.1.1 path ctx)
  have atZero := round_guard ok coherent.stable path ctx display compare ty yes bound.1.1 ok.installed.basis.zero
    (ConditionalNumbers.diagonal ok.installed.basis law (one ok.installed.basis))
  obtain ⟨W,_,_,measure,_⟩ := atZero
  have first := extend_nat ok ctx display.natural
  have next := extend_nat ok first display.natural.lift
  have actual := R.use entry.1.1 ((path.next display.natural).next display.natural.lift) next
  obtain ⟨_,both⟩ := binary_receiver actual
  obtain ⟨_,prior⟩ := before both
  obtain ⟨F,word⟩ := before prior
  refine ⟨key,F,G,T,word,worker,index,E,A,Y,N',fun v => W.inst v,
    coherent.stable.binary ok ctx F natE,law,
      ConditionalRounds.guard_family ok.installed.basis coherent.types
        (TypeFormation.entered coherent.closed coherent.types (coherent.entered ctx)) fn,fn,?_,?_⟩
  · intro x arg guard
    have result := round_guard ok coherent.stable path ctx display compare ty yes bound.1.1 arg guard
    have eq := ReadbackTerms.interpret (assign ctx display.natural arg).toState result measure
      (Word.app display.succ.lift (fresh R.places other U R.names env)) display.natural.lift
    have step := eq.inst_ldecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (W.inst x) (succE (x.liftN 0)) natE at step
    rwa [Expr.liftN_zero] at step
  · exact fun a b => round_call ok path ctx display word worker index measure witness.1.1 entry.1.1 a b

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
