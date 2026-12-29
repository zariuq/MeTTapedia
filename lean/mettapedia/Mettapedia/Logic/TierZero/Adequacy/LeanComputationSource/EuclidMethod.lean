module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundContexts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering Euclid's method

The old worker call and the recursive one have different
indices. The additional proof premise supplies both the new
proof and its typing at the remainder expression. No computation
at the new index is assumed.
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
open GuardedPremises (Facts)
open Files (Names)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Display)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.LiteralFunctions (apply₂)
open Spec.Revision.CountingProofs (loopType guard)
open LoopTerms (scopeAt openTwo useTwo)
open LoopInputs (x₃ x₂ x₁ x₀)
open QuotientMembers (underN pushN)
open EuclidReading (second third initialAt diffAt currentAt nextAt)
open ConditionalRounds (call)
open RoundArguments (third_lift fourth_lift)
open LoopValues (close)
open CodedDerivations

namespace ValueOperations

noncomputable section

abbrev fourUp (e : Expr) := e.lift.lift.lift.lift

theorem next_index (y n x q Q r : Expr) :
    close [y,n,x,q] (openTwo 4 Q (.bvar 2) (apply₂ (fourUp r) (.bvar 3) (succE (.bvar 1)))) =
      guard Q n (apply₂ r y (succE x)) := by
  have eq := LoopValues.open_two [y,n,x,q] Q (.bvar 2) (apply₂ (fourUp r) (.bvar 3) (succE (.bvar 1)))
  rw [LoopTerms.two_closed] at eq
  change _ = guard Q n (apply₂ (close [y,n,x,q] (fourUp r)) y (succE x)) at eq
  rw [fourUp,fourth_lift] at eq
  exact eq

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {t z s g r : TermAt N Ω} {h : T (Names N) Ω head}
    {q : TermAt N (scopeAt 2 Ω)} {c : TermAt N (scopeAt 4 Ω)}
    {G Q D x y n p : Expr}
    (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (worker : Word R.places other U R.names env g G)
    (index : Word R.places other U R.names env.push.push (swapFirst q) Q)
    (fn : Revision.Derives R.theory U R.safety Γ G G (loopType Q))

include ok path ctx display worker index fn

theorem euclid_zero (base : R.Strong (reading R other) ⟨scopeAt 3 Ω,second hs false t s z q,
      convert (initialAt noSorts (underN 3 g) (underN 3 s) (underN 3 z)) x₂ (underN 3 t)⟩)
    (right : Revision.Derives R.theory U R.safety Γ y y natE)
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (proof : Revision.Derives R.theory U R.safety Γ p p (guard Q (succE n) zeroE)) :
    Revision.Derives R.theory U R.safety Γ (call G (succE n) zeroE y p) y natE := by
  obtain ⟨place,here⟩ := RoundArguments.pair_scope ok path ctx display index fn false
  have yAt : Word R.places other U R.names (pushN 3 env) x₂ (.bvar 2) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 3 env) x₁ (.bvar 1) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 3 env) x₀ (.bvar 0) := .slot rfl
  have step := Word.app display.succ.lift.lift.lift nAt
  have lhs := Word.app (Word.app (Word.app (Word.app worker.lift.lift.lift step)
    display.zero.lift.lift.lift) yAt) qAt
  have read := ReadbackTerms.interpret here.toState (R.use base place here) lhs yAt display.natural.lift.lift.lift
  have args := RoundArguments.two_then_proof (Q := Q) (q := p) zeroE right count proof
  have result := RoundArguments.supply ok.installed.closed args read
  change Revision.Derives _ _ _ _ (call (close [y,n,p] G.lift.lift.lift) (succE n) zeroE y p) y natE at result
  rwa [third_lift] at result

theorem euclid_step (remainder : Word R.places other U R.names env r D)
    (bound : R.Strong (reading R other) ⟨scopeAt 4 Ω,third hs t s q,
      convert c c (useTwo 4 q x₂ (diffAt noSorts (underN 4 r) (underN 4 s)))⟩)
    (step : R.Strong (reading R other) ⟨scopeAt 4 Ω,third hs t s q,
      convert (currentAt noSorts (underN 4 g) (underN 4 s))
        (nextAt noSorts (underN 4 g) (underN 4 r) (underN 4 s) c) (underN 4 t)⟩)
    (right : Revision.Derives R.theory U R.safety Γ y y natE)
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (left : Revision.Derives R.theory U R.safety Γ x x natE)
    (proof : Revision.Derives R.theory U R.safety Γ p p (guard Q (succE n) (succE x))) :
    ∃ c', Revision.Derives R.theory U R.safety Γ c' c' (guard Q n (apply₂ D y (succE x))) ∧
      Revision.Derives R.theory U R.safety Γ (call G (succE n) (succE x) y p)
        (call G n (apply₂ D y (succE x)) (succE x) c') natE := by
  obtain ⟨place,here⟩ := RoundArguments.triple_scope ok path ctx display index fn
  have yAt : Word R.places other U R.names (pushN 4 env) x₃ (.bvar 3) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 4 env) x₂ (.bvar 2) := .slot rfl
  have xAt : Word R.places other U R.names (pushN 4 env) x₁ (.bvar 1) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 4 env) x₀ (.bvar 0) := .slot rfl
  have succ := display.succ.lift.lift.lift.lift
  have next := Word.app succ xAt
  have δ := Word.app (Word.app remainder.lift.lift.lift.lift yAt) next
  obtain ⟨C,_,wc,tc,dc⟩ := ReadbackTerms.diagonal here.toState (R.use bound place here)
  obtain rfl := Word.unique tc (LoopTerms.two_words (n := 4) index nAt δ) here.distinct
  have fnAt := worker.lift.lift.lift.lift
  have lhs := Word.app (Word.app (Word.app (Word.app fnAt (Word.app succ nAt)) next) yAt) qAt
  have rhs := Word.app (Word.app (Word.app (Word.app fnAt nAt) δ) next) wc
  have read := ReadbackTerms.interpret here.toState (R.use step place here) lhs rhs display.natural.lift.lift.lift.lift
  have args := RoundArguments.three_then_proof right count left proof
  have result := RoundArguments.supply ok.installed.closed args read
  refine ⟨close [y,n,x,p] C,?_,?_⟩
  · rw [← next_index y n x p Q D]
    exact RoundArguments.supply ok.installed.closed args dc
  · change Revision.Derives _ _ _ _ (call (close [y,n,x,p] (fourUp G)) (succE n) (succE x) y p)
      (call (close [y,n,x,p] (fourUp G)) n (apply₂ (close [y,n,x,p] (fourUp D)) y (succE x))
        (succE x) (close [y,n,x,p] C)) natE at result
    rwa [fourUp,fourUp,fourth_lift,fourth_lift] at result

omit path ctx display worker index fn in
theorem euclid (C : GuardedPremises.Interpretation (Names N)) :
    ∀ r ∈ part (found logicText) EuclidReading.sites, r.Holds (Names N) C (Running R other i) := by
  have holds := LocalBinding.included EuclidReading.read (by kernel_reflexivity) R.closed C
    EuclidReading.clause List.mem_cons_self
  rw [Introductions.selected EuclidReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (EuclidReading.use hs σ θ).mpr fun ⟨header,helper,call,base,proof,step⟩ =>
    ⟨issued ?_ ?_,rounds_elsewhere _ (by nofun)⟩
  · exact (EuclidReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨header.1.1.1,helper.1.1.1,call.1.1.1,base.1.1.1,proof.1.1.1,step.1.1.1⟩
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1.1
  obtain ⟨key,F,G,Q,word,worker,index,_,_,_,_,_,entry⟩ := call.2 _ _ _ _ rfl path ctx
  obtain ⟨D,remainder,alg⟩ := methodAt path ctx .mod helper.1
  refine ⟨key,F,word,.binary (.euclid entry ⟨alg.function ok.installed,?_,?_⟩)⟩
  · exact fun a b c => euclid_zero ok path ctx display worker index entry.worker base.1.1 a b c
  · exact fun a b c d => euclid_step ok path ctx display worker index entry.worker remainder
      proof.1.1 step.1.1 a b c d

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
