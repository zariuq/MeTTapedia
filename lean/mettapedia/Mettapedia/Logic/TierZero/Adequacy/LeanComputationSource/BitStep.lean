module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BitBoundary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The simultaneous successor case of the bitwise worker

The two high halves are supplied at different arguments. The
new proof is checked with the first half as its index. The earlier
result is then shared by the two copies of the addition operand.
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
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Display Pair)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.LiteralFunctions (apply₂)
open Spec.Revision.BinaryDigits (encode choose)
open LoopTerms (scopeAt)
open LoopInputs (x₃ x₂ x₁ x₀)
open QuotientMembers (underN pushN)
open AppliedFamily (appAt)
open EuclidReading (pair)
open HalvesReading (binaryAt selectAt)
open Arithmetic (bit bitTerm)
open LoopJudgments (chosen)
open ValueOperations (Coherent binary_receiver previous fresh)
open CodedDerivations

namespace BitTable

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {t z s op c yes no b w : TermAt N Ω} {h : T (Names N) Ω head}
    {j k l : T (Names N) Ω bit} {p q r : TermAt N Ω} {Y F B C W x y : Expr}

open Spec.Revision.CountingProofs (guard loopType)
open ConditionalRounds (call)
open EuclidReading (initialAt second)
open HalvesReading (rightAt)
open LoopValues (close)
open RoundArguments (third_lift)

variable {g : TermAt N Ω} {Qraw : TermAt N (scopeAt 2 Ω)} {G Q O n v : Expr}
    (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (worker : Word R.places other U R.names env g G)
    (index : Word R.places other U R.names env.push.push (swapFirst Qraw) Q)
    (fn : Revision.Derives R.theory U R.safety Γ G G (loopType Q))
    (operator : Word R.places other U R.names env op O)
    (selector : Word R.places other U R.names env c C)
    (positive : Word R.places other U R.names env yes Y) (negative : Word R.places other U R.names env no F)
open LoopTerms (useOne useTwo openOne openTwo)
open Spec.Revision.BinaryDigits (doubled)
open RoundsReading (callAt)
open HalvesReading (bothAt resultAt last)
open RoundArguments (fourth_lift)

theorem low_first (x n v y E : Expr) :
    close [x,n,v,y] (openOne 4 E (.bvar 3)) = E.inst x := by
  have eq := LoopValues.open_one [x,n,v,y] E (.bvar 3)
  rw [LoopTerms.one_closed] at eq
  exact eq

theorem low_second (x n v y E : Expr) :
    close [x,n,v,y] (openOne 4 E (.bvar 0)) = E.inst y := by
  have eq := LoopValues.open_one [x,n,v,y] E (.bvar 0)
  rw [LoopTerms.one_closed] at eq
  exact eq

theorem high_index (x n v y Q H : Expr) :
    close [x,n,v,y] (openTwo 4 Q (.bvar 2) (openOne 4 H (.bvar 3))) =
      guard Q n (H.inst x) := by
  have eq := LoopValues.open_two [x,n,v,y] Q (.bvar 2) (openOne 4 H (.bvar 3))
  rw [LoopTerms.two_closed,low_first] at eq
  exact eq

abbrev four (e : Expr) := e.lift.lift.lift.lift

theorem next_call (x n v y G H P : Expr) :
    close [x,n,v,y] (call (four G) (.bvar 2) (openOne 4 H (.bvar 3)) (openOne 4 H (.bvar 0)) P) =
      call G n (H.inst x) (H.inst y) (close [x,n,v,y] P) := by
  change call (close [x,n,v,y] (four G)) n (close [x,n,v,y] (openOne 4 H (.bvar 3)))
    (close [x,n,v,y] (openOne 4 H (.bvar 0))) (close [x,n,v,y] P) = _
  rw [four,fourth_lift,low_first,low_second]

def combined (C O u E r : Expr) :=
  choose C (apply₂ O (openOne 4 E (.bvar 3)) (openOne 4 E (.bvar 0)))
    (succE (doubled u r)) (doubled u r)

theorem selected (x n v y C O u E r : Expr) :
    close [x,n,v,y] (combined (four C) (four O) (four u) E r) =
      choose C (apply₂ O (E.inst x) (E.inst y))
        (succE (doubled u (close [x,n,v,y] r))) (doubled u (close [x,n,v,y] r)) := by
  simp only [combined,four,choose,doubled,apply₂,succE,Spec.NatLitArith.succC,
    LoopValues.application,LoopValues.constant,fourth_lift,low_first,low_second]

variable {u : TermAt N Ω} {low high : TermAt N (expr :: Ω)}
    {proof result : TermAt N (scopeAt 4 Ω)} {A L H : Expr}

include ok path ctx display worker index fn operator selector

set_option maxHeartbeats 1500000 in
theorem both (add : Word R.places other U R.names env u A)
    (lastBit : Word R.places other U R.names env.push low L)
    (half : Word R.places other U R.names env.push high H)
    (ready : R.Strong (reading R other) ⟨scopeAt 4 Ω,last hs t s z Qraw,
      convert proof proof (useTwo 4 Qraw x₂ (useOne 4 high x₃))⟩)
    (callResult : R.Strong (reading R other) ⟨scopeAt 4 Ω,last hs t s z Qraw,convert result
      (callAt noSorts (underN 4 g) x₂ (useOne 4 high x₃) (useOne 4 high x₀) proof) (underN 4 t)⟩)
    (step : R.Strong (reading R other) ⟨scopeAt 4 Ω,last hs t s z Qraw,
      convert (bothAt noSorts (underN 4 g) (underN 4 s))
        (resultAt noSorts (underN 4 c) (underN 4 op) (underN 4 s) (underN 4 u)
          (useOne 4 low x₃) (useOne 4 low x₀) result) (underN 4 t)⟩)
    (left : Revision.Derives R.theory U R.safety Γ x x natE)
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (bound : Revision.Derives R.theory U R.safety Γ v v (guard Q (succE n) (succE x)))
    (right : Revision.Derives R.theory U R.safety Γ y y natE) :
    ∃ a b, Revision.Derives R.theory U R.safety Γ a a (guard Q n (H.inst x)) ∧
      Revision.Derives R.theory U R.safety Γ b (call G n (H.inst x) (H.inst y) a) natE ∧
      Revision.Derives R.theory U R.safety Γ (call G (succE n) (succE x) (succE y) v)
        (choose C (apply₂ O (L.inst x) (L.inst y)) (succE (doubled A b)) (doubled A b)) natE := by
  obtain ⟨before,prior⟩ := RoundArguments.pair_scope ok path ctx display index fn true
  have place := before.next display.natural.lift.lift.lift
  have here := ValueOperations.extend_nat ok prior display.natural.lift.lift.lift
  have xAt : Word R.places other U R.names (pushN 4 env) x₃ (.bvar 3) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 4 env) x₂ (.bvar 2) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 4 env) x₁ (.bvar 1) := .slot rfl
  have yAt : Word R.places other U R.names (pushN 4 env) x₀ (.bvar 0) := .slot rfl
  have hx := LoopTerms.one_word (n := 4) half xAt
  have hy := LoopTerms.one_word (n := 4) half yAt
  have lx := LoopTerms.one_word (n := 4) lastBit xAt
  have ly := LoopTerms.one_word (n := 4) lastBit yAt
  obtain ⟨P,_,wp,tp,dp⟩ := ReadbackTerms.diagonal here.toState (R.use ready place here)
  obtain rfl := Word.unique tp (LoopTerms.two_words (n := 4) index nAt hx) here.distinct
  have recursive := R.use callResult place here
  obtain ⟨B,_,_,wb,_⟩ := id recursive
  have method := worker.lift.lift.lift.lift
  have suc := display.succ.lift.lift.lift.lift
  have ty := display.natural.lift.lift.lift.lift
  have next := Word.app (Word.app (Word.app (Word.app method nAt) hx) hy) wp
  have dr := ReadbackTerms.interpret here.toState recursive wb next ty
  have current := Word.app (Word.app (Word.app (Word.app method
    (Word.app suc nAt)) (Word.app suc xAt)) (Word.app suc yAt)) qAt
  have bothBits := Word.app (Word.app operator.lift.lift.lift.lift lx) ly
  have double := Word.app (Word.app add.lift.lift.lift.lift wb) wb
  have chooseAt := Word.app (Word.app (Word.app selector.lift.lift.lift.lift bothBits)
    (Word.app suc double)) double
  have ds := ReadbackTerms.interpret here.toState (R.use step place here) current chooseAt ty
  have args := RoundArguments.before_last left count bound right
  refine ⟨close [x,n,v,y] P,close [x,n,v,y] B,?_,?_,?_⟩
  · rw [← high_index x n v y Q H]
    exact RoundArguments.supply ok.installed.closed args dp
  · rw [← next_call x n v y G H P]
    exact RoundArguments.supply ok.installed.closed args dr
  · have final := RoundArguments.supply ok.installed.closed args ds
    change Revision.Derives _ _ _ _ (call (close [x,n,v,y] (four G)) (succE n) (succE x) (succE y) v)
      (close [x,n,v,y] (combined (four C) (four O) (four A) L B)) natE at final
    rw [selected,four,fourth_lift] at final
    exact final

end
end BitTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
