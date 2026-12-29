module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffOpening

/-!
# The structure observation for the equivalence record

The original line is opened under its two arguments. The constructor
and the two field domains are obtained from the marked row. The same
owner supplies the projection address under any local extension.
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
open UnseenValues (expr level head sortAt convert prop const)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open AppliedFamily (field appAt)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first flag)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open BranchSchedule (Listed Index Found Key)
open NumeralHeader (named)
open ContextualAssumptions (Locals)
open JudgmentsWithProofs (constant)
open ProjectionInputs (record)
open Elimination (expandAt)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat}
    {old : Library N} {hs : Facts Judged (Names N) Γ} {env : Scope (Names N) Γ}
    {f : Key → N} {D : Index N} {large : Bool} {a : N} {L : List LocalDecl}

open Spec.Revision
open ContainerInstance (underHead substitute)
open UnseenValues (headSays zeroAt)
open InductiveAdmission (declaration)
open ConstructorLookup (ctor marker stop done)
open CodedDerivations

structure Located (a : N) (env : Scope (Names N) Γ) : Prop where
  typeOf : env.constantAt iffName [] = member (named a) first
  make : env.constantAt iffIntroName [] = constructorOf (member (named a) first) first
  field : env.recordAt iffName = (constant a,first)

theorem location (seen : Found D a large (.standard .equivalence)) (M : Places N) (U : Nat) :
    Located a (D.book.scope M U) := by
  let g := BranchSchedule.Subject.standard .iff
  have found := seen.found (g := g) rfl
  have intro : BlockNames.find iffIntroName (PublishedNames.entries g.request.d) = some (.ctor 0 0) :=
    (PublishedNames.constructor_iff g.distinct).mpr ⟨by decide,_,List.mem_cons_self,rfl⟩
  refine ⟨seen.equivalence M U,found.call intro M U [] .zero,?_⟩
  have selected : (D.owners a).select iffName = some (.part (.member 0)) := by
    change (D.cards a).kind.select iffName = _
    rw [seen.publication]
    exact Option.map_eq_some_iff.mpr ⟨_,(PublishedNames.member_iff g.distinct).mpr ⟨by decide,rfl⟩,rfl⟩
  have label : D.book.names.fields iffName = (a,0) := by
    change IssuedDirectory.places D.owners D.route iffName = _
    rw [IssuedDirectory.places,seen.position iffName List.mem_cons_self,selected]
  change (constant (D.book.names.fields iffName).1,Scope.position (D.book.names.fields iffName).2) = _
  rw [label]
  rfl

theorem Located.push (given : Located a env) : Located a env.push where
  typeOf := congrArg under given.typeOf
  make := congrArg under given.make
  field := by simp only [Scope.push,given.field]; rfl

theorem locate {M : Places N} (seen : Found D a large (.standard .equivalence))
    (path : Extension (D.book.scope M U) env hs L) : Located a env := by
  induction path with
  | start => exact location seen M U
  | next _ _ ih | letE _ _ _ ih => exact ih.push

theorem at_parameters (seen : Listed f D old large (.standard .equivalence))
    (locals : Locals hs) (p q : T (Names N) Γ expr) :
    let h := named (Δ := Γ) (f (.inl .equivalence))
    From (Issued old) ⟨Γ,hs,ContainerInstance.ask (pair (member h first) p q)
      h first (underHead [p,q]) (remaining p q)⟩ := by
  intro h
  have header : From (Issued old) ⟨Γ,hs,headSays h
      (declaration (zeroAt noSorts) (EquationPermission.policy .v438 Controls.dataRecord)
        (DeclaredFeatures.simpleAt noSorts) (PropextAdmission.iffBlock (flag true)))⟩ :=
    (HeadIntroductions.seen (facts := hs) seen.present).2
  exact (ContainerInstance.spine_iff (by rintro _ ⟨_,_,rfl⟩; nofun)
    (by intro j mem; cases locals j mem <;> nofun) h h first first [p,q] _ _).mpr
      ⟨rfl,rfl,rfl,_,_,_,_,header,supplied p q⟩

theorem observation (M : Places N) (seen : Listed f D old large (.standard .equivalence))
    (locals : Locals hs) (p q : T (Names N) Γ expr) :
    let a := f (.inl .equivalence)
    let h := named (Δ := Γ) a
    let s := pair (member h first) p q
    From (Issued old) ⟨Γ,hs,record s (constant a) first (expandAt noSorts)
      (pair (constructorOf (member h first) first) p q) (constructor p q s)⟩ := by
  intro a h s
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have name : From (Issued old) ⟨Γ,hs,RecordSources.named h (constant a)⟩ :=
    RecordSteps.root_steps.generate closed (.start _)
  have ready := at_parameters seen locals p q
  have shape := (opened h p q).read (A := Issued old) (hs := hs)
  have found := (ConstructorLookup.available noParameters M closed hs).here (row p q s)
  change From (Issued old) ⟨Γ,hs,record s (constant a) first (flag true)
    (ContainerInstance.applyArgs (const (constructorOf (member h first) first)) [p,q]) _⟩
  rw [← ContainerInstance.specializes]
  exact RecordSteps.view_steps.generate closed (.explicit _ _ _ _ _ _ _ _ _ _ ready name shape found)

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
