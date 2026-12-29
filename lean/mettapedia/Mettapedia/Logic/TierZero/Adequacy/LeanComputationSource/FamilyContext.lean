module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FormerFacts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedReadback

/-!
# Conversion inside an unfinished family

A parameter, type former or field extends the local typing context
of the original library. The source also marks the formers. Removing
only the markers recovers a telescope for the general conversion
theorem. The unknown universe of a submitted type can be read from
its answer in this telescope.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open CoreReadback (Book)
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (From context)
open GuardedPremises (Facts)
open OpenContributions (Extension)
open ReadbackScope (Reads)
open UnseenValues (expr level convert sortAt)
open SelectedSpine (TermAt)
open MixedReadback (Correspondence)
open Lean4Lean (VLevel)

namespace FamilyReading

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List Expr} {x y A : Expr} {a b w : TermAt N Ω} {u : VLevel}
    {l : T (Names N) Ω level}

structure Context (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List Expr) : Prop where
  levels : ∀ d ∈ Γ.map LocalDecl.cdecl, LocalDecl.LevelWF U d
  names : ContextNamesIn R.names (Γ.map LocalDecl.cdecl)
  entered : ReadbackTerms.Entered R.rule U R.names R.theory R.safety (Γ.map LocalDecl.cdecl)
  locals : ContextualAssumptions.Locals hs
  ordinary : ∃ plain, FormerFacts.Keeps hs plain ∧ Extension R.root env plain (Γ.map LocalDecl.cdecl)

theorem Context.initial (book : MixedReadback.Forward R) : Context R R.root (context N U) [] :=
  ⟨by simp,by trivial,.initial,ContextualAssumptions.initial _ _,_,.refl _,.start book.root⟩

theorem Context.start (book : Correspondence R D) : Context R R.root (context N U) [] :=
  .initial book.forward

variable (ctx : Context R env hs Γ)
include ctx

theorem Context.bind (read : Reads U R.names env a A)
    (typed : Revision.familyJ R.theory R.safety U Γ A A (.sort u)) :
    Context R env.push (Elimination.inside hs a) (A :: Γ) := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  exact ⟨List.forall_mem_cons.mpr ⟨read.levels,ctx.levels⟩,⟨ctx.names,read.names⟩,
    .formed ctx.entered typed,ctx.locals.inside a,_,keep.inside a,.next path read.word⟩

theorem Context.former (read : Reads U R.names env a A)
    (typed : Revision.familyJ R.theory R.safety U Γ A A (.sort u)) :
    Context R env.push (BlockFormation.withFormer hs a) (A :: Γ) := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  exact ⟨List.forall_mem_cons.mpr ⟨read.levels,ctx.levels⟩,⟨ctx.names,read.names⟩,
    .formed ctx.entered typed,ctx.locals.former a,_,keep.former a,.next path read.word⟩

theorem Context.issue (book : MixedReadback.Forward R)
    (left : Reads U R.names env a x) (right : Reads U R.names env b y) (ty : Reads U R.names env w A)
    (typed : Revision.familyJ R.theory R.safety U Γ x y A) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  exact (keep.comparison _ _ _).mpr (ReadbackAgreement.at_words (book.compared path ctx.entered typed)
    left.word right.word ty.word)

theorem Context.issue_level (book : MixedReadback.Forward R)
    (read : Reads U R.names env a A) (wf : u.WF U)
    (typed : Revision.familyJ R.theory R.safety U Γ A A (.sort u)) :
    From (Issued R.old) ⟨Ω,hs,convert a a (sortAt noSorts (env.universeAt u))⟩ :=
  ctx.issue book (A := .sort u) read read ⟨wf,by trivial,rfl⟩ typed

theorem Context.issue_domain (book : MixedReadback.Forward R)
    (closed : EnvClosed R.theory.visible R.theory.equations) (read : Reads U R.names env a A)
    (formed : (Revision.familyJ R.theory R.safety).IsType U Γ A) :
    ∃ l, From (Issued R.old) ⟨Ω,hs,convert a a (sortAt noSorts l)⟩ := by
  obtain ⟨u,typed⟩ := formed
  have wf := ((Revision.Derives.forget (fun _ => closed) typed).levelScope ctx.levels).2.2
  exact ⟨_,ctx.issue_level book read wf typed⟩

variable (book : Correspondence R D)
include book

theorem Context.comparison (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔ Revision.familyJ R.theory R.safety U Γ x y A := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  exact (keep.comparison _ _ _).trans (book.entries_at path ctx.levels ctx.names ctx.entered left right ty)

theorem Context.at_level (read : Reads U R.names env a A) (wf : u.WF U) :
    From (Issued R.old) ⟨Ω,hs,convert a a (sortAt noSorts (env.universeAt u))⟩ ↔
      Revision.familyJ R.theory R.safety U Γ A A (.sort u) :=
  ctx.comparison book read read ⟨wf,by trivial,rfl⟩

theorem Context.domain (read : Reads U R.names env a A)
    (answer : From (Issued R.old) ⟨Ω,hs,convert a a (sortAt noSorts l)⟩) :
    ∃ u : VLevel, u.WF U ∧ env.universeAt u = l ∧
      Revision.familyJ R.theory R.safety U Γ A A (.sort u) := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  obtain ⟨route,state⟩ := book.telescope path ctx.levels ctx.names
  have pair := book.recover path ctx.levels ctx.names ctx.entered ((keep.comparison _ _ _).mp answer)
  obtain ⟨_,_,u,left,right,wf,word,proof⟩ := ReadbackTerms.domain state pair
  have known := D.accepts route state.distinct.left read
  obtain rfl := D.unique left known state.distinct
  obtain rfl := D.unique right left state.distinct
  exact ⟨u,wf,word,proof⟩

theorem Context.formation (closed : EnvClosed R.theory.visible R.theory.equations)
    (read : Reads U R.names env a A) :
    (∃ l, From (Issued R.old) ⟨Ω,hs,convert a a (sortAt noSorts l)⟩) ↔
      (Revision.familyJ R.theory R.safety).IsType U Γ A := by
  constructor
  · rintro ⟨_,answer⟩
    obtain ⟨_,_,_,typed⟩ := ctx.domain book read answer
    exact ⟨_,typed⟩
  · exact ctx.issue_domain book.forward closed read

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
