module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofContexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFormation

/-!
# Conversion with active proof-valued fields

The induction returns the source comparison and both endpoint
origins. Projection typing obtains the result from the actual row.
Projection beta uses the independently typed field and projection
at the very type requested, even if it is a converted type.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr convert zeroAt)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open LogicRange (Judged)
open DeclarationOrder (Library)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Spelled)
open ContextualAssumptions (letFacts)
open SelectedSpine (TermAt Host)
open _root_.Lean (Name)

namespace ProofFields

noncomputable section

open Revision (Theory)
open ReadbackTerms (Entered)
open ProjectionLibrary (Tested)
open RecordEta (typeOf)
open ConversionLibrary (Entries)

variable {N : Type} {Ω : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {next : Facts Judged (Names N) (expr :: Ω)} {Γ : List LocalDecl}
    {x y z A B C v : Expr} {d : LocalDecl} {u : VLevel}
variable {M : Places N} {U : Nat} {t : Theory} {root : Scope (Names N) (params U)}
    {P : Name → Prop} {owner ctor : Name} {ls : List VLevel}
    {ps is : List Expr} {i : Nat}

variable (book : LibraryData M old t U root)
include book

set_option maxHeartbeats 800000 in
theorem conversion (proof : Revision.Derives t U .safe Γ x y A) (ctx : Context root old t P env hs Γ) :
    ComparedAt old env hs Γ x y A := by
  induction proof generalizing Ω with
  | bvar seen =>
    exact ⟨(aligned ctx.path).variableAt seen,.variableAt seen,.variableAt seen⟩
  | symm _ ih => exact (ih ctx).reverse
  | trans _ _ left right => exact (left ctx).chain (right ctx)
  | sortDF wf wf' same =>
    exact .other (ConversionLibrary.sort book.entries ctx.path wf wf' same)
      ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | constDF seen safe levels left right count same =>
    exact .other (ConversionLibrary.constant book.entries ctx.path ⟨seen,safe,levels,left,right,count,same⟩)
      ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | appDF _ _ fn arg =>
    exact .other ((fn ctx).answer.app (arg ctx).answer) ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | lamDF domain _ dom body =>
    have first := (dom ctx).answer
    obtain ⟨_,_,_,read,_⟩ := (dom ctx).answer
    have next := ctx.bind read (.formed ctx.typed (domain.trans domain.symm))
    exact .other (first.abstracted ⟨_,read,(body next).answer⟩) ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | forallEDF domain _ dom body =>
    have first := (dom ctx).answer
    obtain ⟨_,_,_,read,_⟩ := (dom ctx).answer
    have next := ctx.bind read (.formed ctx.typed (domain.trans domain.symm))
    exact .other (first.product ⟨_,read,(body next).answer⟩
      (ConversionLibrary.product ctx.path book.entries.levels _ _)) ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | defeqDF _ _ types terms => exact (types ctx).change (terms ctx)
  | beta _ typed body arg =>
    have given := arg ctx
    obtain ⟨_,_,_,_,_,read,_⟩ := given.answer
    have applied := body (ctx.bind read (.inhabited ctx.typed typed))
    exact ⟨IndependentWitnesses.contraction ⟨_,read,applied.answer⟩ given.answer,
      .other ⟨by nofun,by nofun⟩,applied.right.fill (.argument read given.answer) given.left⟩
  | eta _ fn =>
    exact ⟨(fn ctx).answer.eta,.other ⟨by nofun,by nofun⟩,(fn ctx).right⟩
  | proofIrrel _ _ _ p h k =>
    exact ⟨Compared.proofIrrel (ConversionLibrary.zero ctx.path book.entries.levels)
      (p ctx).answer (h ctx).answer (k ctx).answer,(h ctx).left,(k ctx).right⟩
  | delta seen safe value types val levels count =>
    exact ⟨ConversionLibrary.unfold_at book.entries ctx.path
      ⟨seen,safe,types,levels,levels,count,ReferenceConversion.reflexive _⟩ value val,
      .other ⟨by nofun,by nofun⟩,
      (book.definitions seen safe value levels count).reuse (List.Subset.refl _) ctx.path⟩
  | extra law safe left right ty levels count =>
    exact .other (ConversionLibrary.equation book.entries ctx.path law safe left right ty levels count)
      ((book.laws law).1.levels _) ((book.laws law).2.levels _)
  | bvarZeta seen =>
    exact ⟨(aligned ctx.path).atLet seen,.variableAt (TypeFormation.declared seen),ctx.values _ _ _ seen⟩
  | letDF _ value _ dom arg body =>
    have given := arg ctx
    obtain ⟨_,_,_,val,_,ty,_⟩ := given.answer
    have next := ctx.letE ty val (value.trans value.symm) given.left
    exact .other (Compared.bind ty val (dom ctx).answer given.answer (body next).answer)
      ⟨by nofun,by nofun⟩ ⟨by nofun,by nofun⟩
  | zeta value _ arg body =>
    have given := arg ctx
    obtain ⟨_,_,_,val,_,ty,_⟩ := given.answer
    have applied := body (ctx.letE ty val value given.left)
    exact ⟨Compared.zeta ty val given.answer applied.answer,.other ⟨by nofun,by nofun⟩,
      applied.right.fill (.definition ty val given.answer) given.left⟩
  | natLitDF found _ _ =>
    exact .other (ConversionLibrary.number book.entries ctx.path found _) ⟨by nofun,by nofun⟩ (numeral _)
  | strLitDF rev _ _ _ => cases book.revision.symm.trans rev
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls ps is e _ _ _
      _ ΔC v w BC tys doms bodies last
      grant name ctor arity _ _ _ np ni size _ _ _ _ _
      _ _ _ start steps next _ final wf valid _ sortEq subject depends field =>
    have formed := (field ctx).answer
    obtain ⟨row,small⟩ := (book.records ctx.path).row grant name ctor arity size np ni (sortEq ctx).answer valid
    have prop := proposition book ctx.path ctx.typed wf formed small
    have pair := (subject ctx).answer
    obtain ⟨_,_,_,read,_⟩ := (subject ctx).answer
    have route := ProjectionLibrary.reads (t := t) (u := v.inst ls) (ds := doms) (bs := bodies)
      np start steps next (fun j prior guard used => (depends j prior guard used ctx).answer) final formed
    exact ⟨RecordProjection.project M (aligned ctx.path).locals (row.display read route) pair,
      .projection prop,.projection prop⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ project value =>
    exact computed book ctx.path (project ctx) (value ctx)
  | structEta grant name ctor _ size np _ _ obj expanded =>
    have subject := obj ctx
    have visible := (book.records ctx.path).eta grant name ctor size np subject.answer
    exact ⟨RecordEta.source M (aligned ctx.path).locals visible subject.answer,
      subject.left,(expanded ctx).right⟩
  | unique _ typed _ _ left right generic =>
    have first := left ctx
    have second := right ctx
    obtain ⟨_,_,_,_,_,ty,_⟩ := first.answer
    exact ⟨MixedTransport.specialize ty first.answer second.answer (generic (ctx.generic ty typed)).answer,
      first.left,second.right⟩

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
