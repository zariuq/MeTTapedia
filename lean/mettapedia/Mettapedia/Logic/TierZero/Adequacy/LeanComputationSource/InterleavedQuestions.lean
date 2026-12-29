module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedAgreement

/-!
# Conversion after an arbitrary interleaving

An entered context can contain variables, assumptions and local
definitions. A selected comparison recovers a reference instance
even when a hidden coordinate or noncanonical literal prevented
literal agreement with the printer. Reprinting that instance gives
a comparison selected by every host.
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
open FieldIndices (Scope)
open Files (Names Issued)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory} {i : N}
    {ss : Steps N .open} {acts : List Action} {F : Host N}

open OpenContributions (Extension)
open ReadbackTerms (Entered)
open ValueWords (Word)
open ContextualAnswer (Selected)
open UnseenValues (convert)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop} {l r w : TermAt N Ω}

theorem State.normalization (site : State M D f large all xs old t)
    (ready : SpineConditions large xs U t)
    (path : Extension (D.book.scope M U) env hs Γ) (ctx : Entered .introduced U P t .safe Γ)
    (other : Nat) (seen : Selected F (Issued old) ⟨Ω,hs,convert l r w⟩) :
    ∃ x y A, Word M other U (Active t) env l x ∧ Word M other U (Active t) env r y ∧
      Word M other U (Active t) env w A ∧ Revision.Derives t U .safe Γ x y A ∧
      ∀ G : Host N, Comparison G old t U env hs x y A := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [issued swap] at seen
  obtain ⟨x,y,A,i,j,k,d,_⟩ := run.normalization ready
    (by rw [site.prepared.fixed _ site.cut]; exact path) ctx other seen
  exact ⟨x,y,A,i,j,k,d,fun G => (site.comparison ready path ctx G).mpr d⟩

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
    (planned : Prepared D f large all) (cut : List.IsPrefix xs all)
include input planned cut
variable (coverage : Coverage large all)
include coverage

theorem contextual (path : Extension (D.book.scope M U) env hs Γ)
    (ctx : Verified .empty acts → Entered .introduced U P (current acts) .safe Γ)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open ss ∧ Comparison F (after [] ss) (current acts) U env hs x y T ↔
      Satisfies acts tests ∧ Revision.Derives (current acts) U .safe Γ x y T := by
  rw [input.source planned cut coverage]
  refine and_congr_right fun accepted => ?_
  have site := input.state planned cut accepted.1
  exact site.comparison (site.ready coverage U) path (ctx accepted.1) F

theorem comparison (U : Nat) (x y T : Expr) (C : GuardedPremises.Interpretation (Names N))
    (F : Host N) :
    Presented C .open ss ∧
      Comparison F (after [] ss) (current acts) U (D.book.scope M U) (context N U) x y T ↔
      Satisfies acts tests ∧ Revision.Derives (current acts) U .safe [] x y T :=
  input.contextual planned cut coverage (.start (fun _ => rfl))
    (P := Active (current acts)) (fun _ => .initial) C F

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
