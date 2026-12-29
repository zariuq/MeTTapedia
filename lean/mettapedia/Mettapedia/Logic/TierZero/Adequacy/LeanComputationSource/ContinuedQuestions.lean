module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedArticle

/-!
# Open term comparisons in the resulting theory

The receiving context can contain ordinary variables and local
definitions. Reading a raw selected comparison recovers a reference
judgment and permits another selection at the canonical spelling.
A closed comparison after the article includes the article's own
acceptance criterion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (Host TermAt)
open ReadbackScope (Reads)
open FieldIndices (Scope)
open Files (Names Issued)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {i : N}

open MixedArticleAgreement (Action)
open Execution (Checks)
open OriginalArticle (Steps)

variable {ss tail : Steps N .open} {ys : List Action} {F : Host N}

open OpenContributions (Extension)
open ReadbackTerms (Entered)
open ValueWords (Word)
open ContextualAnswer (Selected)
open UnseenValues (convert)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop} {l r w : TermAt N Ω}

def Comparison (F : Host N) (old : Library N) (t : Theory) (U : Nat)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (x y T : Expr) :=
  ∃ a b c, Reads U (Active t) env a x ∧ Reads U (Active t) env b y ∧
    Reads U (Active t) env c T ∧ Selected F (Issued old) ⟨Ω,hs,convert a b c⟩

namespace Published

variable (run : Published M D f large xs old t)
    (coherent : SpineConditions large xs U t)
    (path : Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (entered : Entered .introduced U P t .safe Γ)
include run coherent path entered

theorem comparison (F : Host N) :
    Comparison F old t U env hs x y T ↔ Revision.Derives t U .safe Γ x y T :=
  (run.correspondence coherent 0).named path (NameCoverage.retarget entered)
    run.state.history.valid.hidden (NameCoverage.safe run.state.history rfl) F

theorem normalization (other : Nat)
    (seen : Selected F (Issued old) ⟨Ω,hs,convert l r w⟩) :
    ∃ x y A, Word M other U (Active t) env l x ∧ Word M other U (Active t) env r y ∧
      Word M other U (Active t) env w A ∧ Revision.Derives t U .safe Γ x y A ∧
      ∀ G : Host N, Comparison G old t U env hs x y A := by
  obtain ⟨layers,ctx⟩ := run.state.telescope path entered other
  have raw := (ContextualAssumptions.comparison M _ _ _
    (Files.declaresOnce M run.state.unique) ctx.locals F).mp seen
  obtain ⟨x,y,A,i,j,k,d⟩ := (run.correspondence coherent other).access.sound layers ctx raw
  exact ⟨x,y,A,i,j,k,d,fun G => (run.comparison coherent path entered G).mpr d⟩

end Published

variable {attempts : List Trial}

variable (first : Trials M D f large xs ss attempts)
    (last : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) tail ys)
    (labels : Labels D f xs)
    (trials : ∀ a ∈ attempts, Trial.ready large a)
    (covered : ordered [] xs = true → Coverage large xs (finalTheory large xs) ys)
include first last labels trials covered

theorem Trials.final_query (U : Nat) (x y T : Expr) (F : Host N) :
    Checks F .open [] (ss ++ tail) ∧
      Comparison F (after [] (ss ++ tail)) (endTheory large xs ys) U
        ((directory f large xs D).book.scope M U) (context N U) x y T ↔
      Verified .empty (actions large xs ++ ys) ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Revision.Derives (endTheory large xs ys) U .safe [] x y T := by
  rw [first.continued last labels trials covered,and_assoc]
  refine and_congr_right fun accepted => and_congr_right fun _ => ?_
  have run := first.accepted_output last labels accepted
  have good := run.state.order
  have ready := (covered good).finish (Verified.append.mp accepted).2.1 U
  exact run.comparison ready (.start (fun _ => rfl)) (P := Active (endTheory large xs ys)) .initial F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
