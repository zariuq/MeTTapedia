module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleReadback

/-!
# Two directions for term questions after scheduled publications

A named question is checked with its universe and public-name bounds.
A raw question can also use spellings that the printer never produces.
Its reference interpretation has a canonical spelling shared by all
hosts. Both the actual bindings and local definitions are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names Issued)
open FieldIndices (Scope)
open NameCoverage (Active)
open ValueWords (reading)
open CanonicalSchedule (Item)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {i : Item} {U other : Nat} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}

open OpenContributions (Extension)
open ReadbackTerms (Entered)
open ReadbackScope (Reads)
open ValueWords (Word)
open SelectedSpine (TermAt Host)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open JudgmentsWithProofs (exists_interpretation)
open CodedDerivations

variable {P : Name → Prop} {x y A : Expr} {l r w : TermAt N Ω} {F : Host N}

variable [DecidableEq N]

variable (M : Places N) (D : Index N) (labels : Labels D f xs)
    (good : ordered [] xs = true) (large : Bool)
    (path : Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (entered : Entered .introduced U P (finalTheory large xs) .safe Γ)
include labels good path entered

theorem canonical_words (proof : Revision.Derives (finalTheory large xs) U .safe Γ x y A) :
    let names := Active (finalTheory large xs)
    ∃ a b w, Reads U names env a x ∧ Reads U names env b y ∧ Reads U names env w A ∧
      ∀ F : Host N, Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert a b w⟩ := by
  obtain ⟨a,b,t,wa,wb,wt,all⟩ := every large good M D labels.distinct path entered proof
  have history := (library large good).2.1
  have closed := history.valid.hidden
  have scope := ReadbackContexts.levels (fun _ => closed) entered
  obtain ⟨lx,ly,la⟩ := (proof.forget (fun _ => closed)).levelScope scope
  obtain ⟨nx,ny,na⟩ := NameCoverage.names history (.of_history rfl history) entered proof
  exact ⟨a,b,t,⟨lx,nx,wa⟩,⟨ly,ny,wb⟩,⟨la,na,wt⟩,all⟩

variable (coherent : SpineConditions large xs U)
include coherent

theorem normalization (other : Nat)
    (seen : Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert l r w⟩) :
    let names := Active (finalTheory large xs)
    ∃ x y A, Word M other U names env l x ∧ Word M other U names env r y ∧
      Word M other U names env w A ∧ Revision.Derives (finalTheory large xs) U .safe Γ x y A ∧
      ∃ a b t, Reads U names env a x ∧ Reads U names env b y ∧ Reads U names env t A ∧
        ∀ G : Host N, Selected G (Issued (after [] (article f large xs))) ⟨Ω,hs,convert a b t⟩ := by
  obtain ⟨x,y,A,i,j,k,d⟩ := decode M D labels good large path entered coherent other seen
  exact ⟨x,y,A,i,j,k,d,canonical_words M D labels good large path entered d⟩

theorem selected (F : Host N)
    (left : Reads U (Active (finalTheory large xs)) env l x)
    (right : Reads U (Active (finalTheory large xs)) env r y)
    (ty : Reads U (Active (finalTheory large xs)) env w A) :
    Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert l r w⟩ ↔
      Revision.Derives (finalTheory large xs) U .safe Γ x y A := by
  constructor
  · intro seen
    obtain ⟨route,ctx⟩ := telescope M D labels good large path entered 0
    let L := reading (account M D f large xs U) 0
    exact ReadbackTerms.interpret ctx.toState (decode M D labels good large path entered coherent 0 seen)
      (L.accepts route ctx.distinct.left left) (L.accepts route ctx.distinct.left right)
      (L.accepts route ctx.distinct.left ty)
  · intro proof
    obtain ⟨a,b,t,wa,wb,wt,all⟩ := every large good M D labels.distinct path entered proof
    obtain rfl := Option.some.inj (wa.symm.trans left.word)
    obtain rfl := Option.some.inj (wb.symm.trans right.word)
    obtain rfl := Option.some.inj (wt.symm.trans ty.word)
    exact all F

theorem named_query (F : Host N) :
    (∃ a b t, Reads U (Active (finalTheory large xs)) env a x ∧
      Reads U (Active (finalTheory large xs)) env b y ∧ Reads U (Active (finalTheory large xs)) env t A ∧
      Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert a b t⟩) ↔
      Revision.Derives (finalTheory large xs) U .safe Γ x y A := by
  constructor
  · rintro ⟨_,_,_,left,right,ty,seen⟩
    exact (selected M D labels good large path entered coherent F left right ty).mp seen
  · intro proof
    obtain ⟨a,b,t,left,right,ty,all⟩ := canonical_words M D labels good large path entered proof
    exact ⟨a,b,t,left,right,ty,all F⟩

theorem sublibrary (left : Reads U (Active (finalTheory large xs)) env l x)
    (right : Reads U (Active (finalTheory large xs)) env r y)
    (ty : Reads U (Active (finalTheory large xs)) env w A) :
    SelectedSpine.Answer (after [] (article f large xs)) hs l r w ↔
      Revision.Derives (finalTheory large xs) U .safe Γ x y A := by
  obtain ⟨F⟩ := exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have distinct := ordered_lines large labels.distinct good
  have locals := (OpenContributions.aligned path).locals
  exact (SelectedSpine.Answer.iff_derived M locals distinct).trans
    ((ContextualAssumptions.comparison M _ _ _ (Files.declaresOnce M distinct) locals F).symm.trans
      (selected M D labels good large path entered coherent F left right ty))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
