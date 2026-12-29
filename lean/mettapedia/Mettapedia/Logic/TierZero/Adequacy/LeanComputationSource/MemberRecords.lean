module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberRequests
public import Mettapedia.Languages.Lean.Spec.PublicFormation
public import Mettapedia.Languages.Lean.Spec.ConstructorFormation

/-!
# Relating displayed signatures to declaration records

For a direct presentation the parameters of a constructor agree with
those of its family, and the original field domains agree with the
canonical recursive forms. Both equations are used to identify the
published type of a constructor.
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
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.ConstructorTelescopes (displayed)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open RecursorSubstitution (Map apply)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open UnseenValues (expr head level)
open ScopedConstructors (Owners Width)
open MotiveTable (member Positions ArgsIn)
open RecursorNames (parameters)
open Elimination (under block)
open GuardedPremises (unit)
open CodedDerivations (Places)

namespace MemberReferences

noncomputable section

open Spec.Revision.BlockNames (Role)
open BlockEnvironment (denote)
open DeclarationOrder (Library)
open GuardedPremises (Facts)
open ContextualAssumptions (Locals)
open LogicRange (Judged)
open UnseenValues (zeroAt)
open ConstructorFormation (Pattern)
open PublicFormation (Stated)
open PublicPage (Page)
open PublicDirectory (Book)
open CallerLevels (Registered owner)
open UnseenValues (headSays saying primitive sameHead)
open Spec.Revision.CanonicalRecursion (display)

structure Direct (d : InductDecl) : Prop where
  plain : d.norig = d.ntypes
  types : Stated d
  fields : ∀ p ∈ d.ctors, Pattern d p.2

variable {d : InductDecl} {u : Bool} {ci : ConstInfo} {c : Spec.Constructor} {j : Nat}

theorem Direct.canonical (plain : Direct d) : DisplayedRecursor.Canonical d :=
  fun _ _ h => (plain.fields _ h).direct.1

theorem constructor_type (pat : Pattern d c) (inside : j < d.norig) :
    d.ctorType j c = Expr.forallTel d.params (displayed d j c) := by
  rw [InductDecl.ctorType,pat.parameters,pat.direct.2,Expr.forallTel_append,displayed,
    InductDecl.typeApp,d.containerOf_of_lt_norig inside]

theorem public_position (direct : Direct d) (distinct : (PublishedNames.names d).Nodup)
    (used : ci ∈ Layout.data d u) :
    ∃ role A, Position d role A ∧ BlockNames.find ci.name (PublishedNames.entries d) = some role ∧
      ci.type = Expr.forallTel d.params A ∧ ci.uvars = d.uvars := by
  rcases List.mem_append.mp used with former | ctor
  · obtain ⟨ty,mem,rfl⟩ := List.mem_map.mp former
    obtain ⟨i,atType⟩ := List.mem_iff_getElem?.mp mem
    have inside : i < d.norig :=
      (List.getElem?_eq_some_iff.mp atType).1.trans_le (List.length_take_le _ _)
    rw [List.getElem?_take,ite_eq_left inside] at atType
    refine ⟨_,_,.former atType,(PublishedNames.member_iff distinct).mpr ⟨inside,?_⟩,?_,rfl⟩
    · rw [InductDecl.typeName,atType]
      rfl
    · rw [show (Block.typeInfo d u ty).type = ty.type from rfl,direct.types ty mem,Expr.forallTel_append]
      rfl
  · obtain ⟨⟨j,c⟩,mem,rfl⟩ := List.mem_map.mp ctor
    obtain ⟨atCtor,inside⟩ := List.mem_filter.mp mem
    have lt : j < d.norig := of_decide_eq_true inside
    obtain ⟨ty,atType,selected⟩ := InductDecl.mem_ctors.mp atCtor
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp selected
    exact ⟨_,_,.constructorAt atType atIndex,(PublishedNames.constructor_iff distinct).mpr
      ⟨lt,c,ConstructorOrder.member.mpr ⟨ty,atType,atIndex⟩,rfl⟩,
      constructor_type (direct.fields _ atCtor) lt,rfl⟩

variable {N : Type} {M : Places N} {v : Revision} {r : Request} {t : Revision.Theory}
    {U : Nat} {us vs : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r} {role : Role} {A : Expr} {ci : ConstInfo}

theorem published (page : Page M t v r) (direct : Direct r.d) (used : ci ∈ r.base) :
    ∃ role A, Position r.d role A ∧
      BlockNames.find ci.name (PublishedNames.entries r.d) = some role ∧
      ci.type = Expr.forallTel r.d.params A ∧ ci.uvars = r.d.uvars := by
  rw [page.input.shape.1] at used
  exact public_position direct (RecursorScope.distinct page) used

theorem names (known : Registered D a r.d page.policy) (U : Nat) (us : List VLevel) :
    RecordAssignment.Named r.d (D.scope M U) (owner M U a us) us := by
  intro i inside bare
  have found := PublishedNames.type_at (RecursorScope.distinct page)
    (PublishedNames.partition page.input.header) inside bare
  exact known.call found M U us .zero

theorem Position.assigned {c : _root_.Lean.Name}
    (slot : Position r.d role A) (known : Registered D a r.d page.policy)
    (found : BlockNames.find c (PublishedNames.entries r.d) = some role) (U : Nat) (us : List VLevel) :
    (D.scope M U).constantAt c us = denote (owner M U a us) (zeroAt noSorts) role := by
  cases slot <;> exact known.call found M U us .zero

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
