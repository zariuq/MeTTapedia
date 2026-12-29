module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionLibrary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From a reference conversion to the authored Lean logic

Induction on the full revision judgment. The nonlogical inputs concern
the directory, the visible signatures, enabled computation rows and
the way constructors are displayed. The comparison itself is derived,
also for the two-variable uniqueness rule and dependent fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert)
open FieldIndices (Scope)
open Elimination (inside under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo Features)
open Spec.Revision (Theory)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Imported Observation Spelled Aligned)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension aligned)
open IndependentWitnesses (Entry Piece)
open ConversionLibrary (Entries)
open ProjectionLibrary (Covers)
open _root_.Lean (DefinitionSafety Name)

namespace ReferenceConversion

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)}
    {t : Theory} {s : DefinitionSafety} {u v : VLevel}
    {x y A : Expr} {n : Name} {ls ms : List VLevel} {ci : ConstInfo}

theorem reflexive (ls : List VLevel) : List.Forall₂ (· ≈ ·) ls ls := by
  induction ls with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

variable (book : Entries M old t U s root) (records : Covers M old t U s root)
include book records

theorem compared (d : Revision.Derives t U s Γ x y A) (path : Extension root env hs Γ) :
    Compared old env hs x y A := by
  induction d generalizing Ω with
  | bvar seen => exact (aligned path).variableAt seen
  | symm _ ih => exact MixedTransport.symmetric (ih path)
  | trans _ _ left right => exact MixedTransport.transitive (left path) (right path)
  | sortDF wf wf' same => exact ConversionLibrary.sort book path wf wf' same
  | constDF seen safe levels left right count same =>
    exact ConversionLibrary.constant book path ⟨seen,safe,levels,left,right,count,same⟩
  | appDF _ _ fn arg => exact (fn path).app (arg path)
  | lamDF _ _ dom body =>
    obtain ⟨_,_,_,read,_⟩ := dom path
    exact (dom path).abstracted ⟨_,read,body (path.next read)⟩
  | forallEDF _ _ dom body =>
    obtain ⟨_,_,_,read,_⟩ := dom path
    exact (dom path).product ⟨_,read,body (path.next read)⟩
      (ConversionLibrary.product path book.levels _ _)
  | defeqDF _ _ types terms => exact (types path).change (terms path)
  | beta _ _ body arg =>
    obtain ⟨_,_,_,_,_,read,_⟩ := arg path
    exact IndependentWitnesses.contraction ⟨_,read,body (path.next read)⟩ (arg path)
  | eta _ fn => exact (fn path).eta
  | proofIrrel _ _ _ p h k =>
    exact MixedAnswers.Compared.proofIrrel (ConversionLibrary.zero path book.levels)
      (p path) (h path) (k path)
  | delta seen safe value types val levels count =>
    exact ConversionLibrary.unfold_at book path
      ⟨seen,safe,types,levels,levels,count,reflexive _⟩ value val
  | extra law safe left right ty levels count =>
    exact ConversionLibrary.equation book path law safe left right ty levels count
  | bvarZeta seen => exact (aligned path).atLet seen
  | letDF _ _ _ dom arg body =>
    obtain ⟨_,_,_,val,_,ty,_⟩ := arg path
    exact MixedAnswers.Compared.bind ty val (dom path) (arg path) (body (path.letE ty val))
  | zeta _ _ arg body =>
    obtain ⟨_,_,_,val,_,ty,_⟩ := arg path
    exact MixedAnswers.Compared.zeta ty val (arg path) (body (path.letE ty val))
  | natLitDF found _ _ => exact ConversionLibrary.number book path found _
  | strLitDF rev found _ _ => exact ConversionLibrary.text book path rev found _
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls ps is e _ _ _
      _ ΔC v w BC tys doms bodies last
      grant name ctor _ _ len small np ni _ _ bounds _ _ _
      _ _ _ start steps next _ final _ valid _ sortEq subject depends field =>
    refine ProjectionLibrary.project (records path) (aligned path) grant
      (.entries name ctor len) small bounds np ni (sortEq path) valid (subject path) ?_
    exact ProjectionLibrary.reads (ds := doms) (bs := bodies) np start steps next
      (fun j prior guard used => depends j prior guard used path) final (field path)
  | @projBeta Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ _ ls args _ _ _ _ tys doms bodies
      grant name ctor len _ small size val _ _ _ start steps next _ _ _
      typed project _ =>
    exact ProjectionLibrary.compute (ds := doms) (bs := bodies) (records path) (aligned path)
      grant (.entries name ctor len) size small val (project path) start steps next (fun j => typed j path)
  | structEta grant name ctor len _ size _ _ obj _ =>
    exact ProjectionLibrary.eta (records path) (aligned path) grant (.entries name ctor len) size (obj path)
  | unique _ _ _ _ left right generic =>
    obtain ⟨_,_,_,_,_,ty,_⟩ := left path
    exact MixedTransport.specialize ty (left path) (right path)
      (generic ((path.next ty).next (ArithmeticContext.lift ty)))

/-- The selected interpreter can be chosen after the mathematical
derivation and its spellings have been obtained. -/
theorem selected (d : Revision.Derives t U s Γ x y A) (path : Extension root env hs Γ) :
    Spelled env x y A (fun l r a => ∀ F : Host N,
      ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,convert l r a⟩) := by
  obtain ⟨_,_,_,l,r,w,p⟩ := compared book records d path
  exact ⟨_,_,_,l,r,w,fun F => ContextualAnswer.run M F p⟩

/-- Failing to spell any of the three positions excludes a derivation
in a library with this directory. -/
theorem missing (path : Extension root env hs Γ)
    (bad : env.write x = none ∨ env.write y = none ∨ env.write A = none) :
    ¬ Revision.Derives t U s Γ x y A := by
  intro d
  obtain ⟨_,_,_,l,r,w,_⟩ := compared book records d path
  rw [l,r,w] at bad
  simp at bad

end
end ReferenceConversion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
