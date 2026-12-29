module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedSubmission

/-!
# Reference terms in a fully mixed library

The reference-to-source direction requires no shape inversion.
The typed proof supplies all conversions and the earlier checked
bodies supply their field information. Every scheduled topic and
every graph is allowed, even with arbitrary ordinary declarations
before, between and after them.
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

open MixedArticleAgreement (Action)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory} {ss : Steps N .open}
    {acts : List Action} {F : Host N}

open OpenContributions (Extension)
open ReadbackTerms (Entered)
open ContextualAnswer (Selected)
open UnseenValues (convert)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop} {w : TermAt N Ω}

theorem State.words (site : State M D f large all xs old t)
    (path : Extension (D.book.scope M U) env hs Γ) (ctx : Entered .introduced U P t .safe Γ)
    (typed : Revision.Derives t U .safe Γ x y T) :
    ∃ a b w, Reads U (Active t) env a x ∧ Reads U (Active t) env b y ∧
      Reads U (Active t) env w T ∧ ∀ F : Host N, Selected F (Issued old) ⟨Ω,hs,convert a b w⟩ := by
  obtain ⟨_,perm,stored⟩ := site.sorted
  have data := stored.library_data U
  rw [site.prepared.fixed _ site.cut] at data
  obtain ⟨a,b,t',wa,wb,wt,allHosts⟩ := ProofFields.selected data path ctx typed
  have history := stored.state.history
  have closed := history.valid.hidden
  have scope := ReadbackContexts.levels (fun _ => closed) ctx
  obtain ⟨lx,ly,la⟩ := (typed.forget (fun _ => closed)).levelScope scope
  obtain ⟨nx,ny,na⟩ := NameCoverage.names history (.of_history rfl history) ctx typed
  rw [issued perm]
  exact ⟨a,b,t',⟨lx,nx,wa⟩,⟨ly,ny,wb⟩,⟨la,na,wt⟩,allHosts⟩

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
    (planned : Prepared D f large all) (cut : List.IsPrefix xs all)
include input planned cut

theorem terms (run : Verified .empty acts)
    (path : Extension (D.book.scope M U) env hs Γ)
    (ctx : Entered .introduced U P (current acts) .safe Γ)
    (typed : Revision.Derives (current acts) U .safe Γ x y T) :
    ∀ F : Host N, Comparison F (after [] ss) (current acts) U env hs x y T := by
  obtain ⟨a,b,w,wa,wb,wt,allHosts⟩ := (input.state planned cut run).words path ctx typed
  exact fun F => ⟨a,b,w,wa,wb,wt,allHosts F⟩

theorem closed (run : Verified .empty acts) (typed : Revision.Derives (current acts) U .safe [] x y T) :
    ∀ F : Host N, Comparison F (after [] ss) (current acts) U
      (D.book.scope M U) (context N U) x y T :=
  input.terms planned cut run (.start (fun _ => rfl)) (P := Active (current acts)) .initial typed

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
