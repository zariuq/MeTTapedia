module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionSupply
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueIterations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the worker and the two return operations

The quotient observes a count and the remainder observes the
last dividend. In each case the newly supplied arguments are
independent of the choice of observation. The proof family is
extracted from the worker type below the skipped proof variable.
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
open UnseenValues (expr head)
open GuardedPremises (Facts)
open Files (Names)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open AppliedFamily (appAt)
open Elimination (under)
open QuotientMembers (underN pushN)
open LoopTerms (scopeAt useOne useThree reverseThree)
open LoopInputs (x₃ x₁ x₀)
open ValueWords (Word reading)
open ValueNumbers (Pair Display)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE zeroE succC)
open Spec.Revision.RepeatedSubtraction (View)

namespace DivisionWorker

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {h : T (Names N) Ω head} {t z s g : TermAt N Ω}
    {W K p : TermAt N (expr :: Ω)} {q : TermAt N (scopeAt 3 Ω)}
    {A X : Expr} {v : View} {k : Nat} {a : TermAt N (scopeAt k Ω)}

inductive Observe (R : Book N U) (other : Nat) (env : Scope (Names N) Ω) :
    View → TermAt N (expr :: Ω) → TermAt N (expr :: Ω) → Prop
  | count {z s : TermAt N Ω} : Word R.places other U R.names env z zeroE → Word R.places other U R.names env s succC →
      Observe R other env .count (under z) (appAt noSorts (under s) (.var .zero))
  | rest : Observe R other env .rest (.var .zero) (.var .zero)

theorem shiftWord {a : TermAt N Ω} (k : Nat) (word : Word R.places other U R.names env a A) :
    Word R.places other U R.names (pushN k env) (underN k a) (A.liftN k) := by
  rw [QuotientMembers.underN_eq_rename]
  exact word.raise _ (ValueWords.first_gap env k)

theorem Observe.stop (choice : Observe R other env v W K) (word : Word R.places other U R.names (pushN k env) a X) :
    Word R.places other U R.names (pushN k env) (useOne k W a) (v.stop X) := by
  cases choice with
  | count zero _ =>
    rw [LoopTerms.constant]
    exact shiftWord (R := R) k zero
  | rest => exact word

theorem Observe.next (choice : Observe R other env v W K) (word : Word R.places other U R.names (pushN k env) a X) :
    Word R.places other U R.names (pushN k env) (useOne k K a) (v.next X) := by
  cases choice with
  | count _ successor =>
    rw [LoopTerms.successor]
    exact .app (shiftWord (R := R) k successor) word
  | rest => exact word

structure Worker (R : Book N U) (other : Nat) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (g : TermAt N Ω) (p : TermAt N (expr :: Ω)) (q : TermAt N (scopeAt 3 Ω)) (G P Q : Expr) : Prop where
  name : Word R.places other U R.names env g G
  positive : Word R.places other U R.names env.push p P
  indexed : Word R.places other U R.names env.push.push.push (reverseThree q) Q
  typed : Revision.Derives R.theory U R.safety Γ G G (typeOf P Q)

theorem worker (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (term : Pair R other env Γ g g (RepetitionReading.signature t p q)) :
    ∃ G P Q, Worker R other env Γ g p q G P Q := by
  obtain ⟨G,_,name,ty,fn⟩ := ReadbackTerms.diagonal ctx.toState term
  obtain ⟨_,_,_,_,one⟩ := (reading R other).atProduct ctx.distinct.left ty
  obtain ⟨P,_,_,hp,two⟩ := (reading R other).atProduct ctx.distinct.bind.left one
  obtain ⟨_,_,_,_,three⟩ := (reading R other).atProduct ctx.distinct.bind.bind.left two
  obtain ⟨_,_,_,_,four⟩ := (reading R other).atProduct ctx.distinct.bind.bind.bind.left three
  obtain ⟨T,_,_,hq,_⟩ := (reading R other).atProduct ctx.distinct.bind.bind.bind.bind.left four
  change Word R.places other U R.names env.push.push.push.push (useThree 4 q x₃ x₁ x₀) T at hq
  rw [LoopTerms.under_triple] at hq
  obtain ⟨Q,raw⟩ := Word.remove (src := env.push) (b := reverseThree q) 2 hq
  refine ⟨G,P,Q,name,hp,raw,?_⟩
  have seen : Word R.places other U R.names env (RepetitionReading.signature t p q) (typeOf P Q) := by
    refine .product display.natural (.product hp (.product display.natural.lift.lift
      (.product display.natural.lift.lift.lift (.product ?_ display.natural.lift.lift.lift.lift.lift))))
    rw [LoopTerms.under_triple]
    exact Word.insert (src := env.push) 1 2 raw
  rwa [Word.unique seen ty ctx.distinct]

end
end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
