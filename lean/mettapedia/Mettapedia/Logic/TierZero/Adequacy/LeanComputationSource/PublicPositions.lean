module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedDirectory

/-!
# From a selected position back to its public record

In a direct family, the source rows and the public recursor methods
have the same order. Their two indices determine a constructor in the
flattened list of methods. The type former, constructor and recursor
names are recovered from their positions in the declared group.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open Files (Names)
open QuotientMembers (member recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open FieldIndices.Scope (position)
open RecursorRanges (Block)
open CodedDerivations (Places)
open PublicPage (Page)

namespace PublicSlots

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {d : InductDecl} {j : Nat} {t : Theory}
    {r : Request} {M : Places N}

open ConstructorOrder (Slot)
open Revision.BlockNames (Role)
open IssuedDirectory (arguments)
open PublicDirectory (Book)
open CallerLevels (Registered vector)
open FixedTarget (render)
open HeadLevels (spine)
open BlockEnvironment (denote)
open Revision.MotiveSpecialization (target)

variable {j i m : Nat} {a : N} {c : Spec.Constructor} {ty : InductiveType} {us : List VLevel}
    {u : VLevel} {role : Role} {D : Book N} {p : Recursors.Policy} {name : Name}
    {env : Scope (Names N) Γ} {page : Page M t .v438 r}

theorem slot (atRow : (widths d)[j]? = some m) (inside : i < m) :
    ∃ (k : Nat) (c : Spec.Constructor), (ConstructorOrder.table d)[k]? = some (⟨j,i,c⟩ : Slot) := by
  rw [widths,List.getElem?_map] at atRow
  obtain ⟨ty,atType,rfl⟩ := Option.map_eq_some_iff.mp atRow
  have found := ConstructorOrder.member.mpr ⟨ty,atType,List.getElem?_eq_getElem inside⟩
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp found
  exact ⟨k,_,read⟩

theorem former (page : Page M t .v438 r) (plain : r.d.norig = r.d.ntypes) (inside : j < r.d.ntypes) :
    ∃ ci ∈ r.records, ci.uvars = r.d.uvars ∧
      BlockNames.find ci.name (PublishedNames.entries r.d) = some (.member j) := by
  have valid : j < r.d.types.length := inside
  have found := List.getElem?_eq_getElem valid
  refine ⟨Block.typeInfo r.d r.isUnsafe r.d.types[j],List.mem_append_left _ ?_,rfl,?_⟩
  · rw [page.input.shape.1]
    refine List.mem_append_left _ (List.mem_map_of_mem ?_)
    rw [plain,InductDecl.ntypes,List.take_length]
    exact List.getElem_mem valid
  · refine (PublishedNames.member_iff (RecursorScope.distinct page)).mpr ⟨inside.trans_eq plain.symm,?_⟩
    rw [InductDecl.typeName,found]
    rfl

theorem constructorAt (page : Page M t .v438 r) (plain : r.d.norig = r.d.ntypes)
    (position : (⟨j,i,c⟩ : Slot) ∈ ConstructorOrder.table r.d) :
    ∃ ci ∈ r.records, ci.uvars = r.d.uvars ∧
      BlockNames.find ci.name (PublishedNames.entries r.d) = some (.ctor j i) := by
  obtain ⟨ty,atType,atCtor⟩ := ConstructorOrder.member.mp position
  have inside : j < r.d.norig := (List.getElem?_eq_some_iff.mp atType).1.trans_eq plain.symm
  refine ⟨Block.ctorInfo r.d r.isUnsafe j c,List.mem_append_left _ ?_,rfl,
    (PublishedNames.constructor_iff (RecursorScope.distinct page)).mpr ⟨inside,c,position,rfl⟩⟩
  rw [page.input.shape.1]
  refine List.mem_append_right _ (List.mem_map.mpr ⟨(j,c),?_,rfl⟩)
  exact List.mem_filter.mpr ⟨InductDecl.mem_ctors.mpr
    ⟨ty,atType,List.mem_iff_getElem?.mpr ⟨i,atCtor⟩⟩,decide_eq_true inside⟩

theorem recursor (page : Page M t .v438 r) (inside : j < r.d.ntypes) :
    page.policy.record r.d r.isUnsafe j ∈ r.records := by
  refine List.mem_append_right _ ?_
  rw [RecursorImport.exact_records page]
  exact List.mem_map_of_mem (List.mem_range.mpr inside)

theorem assigned (layout : FixedTarget.Layout D env) (known : Registered D a d p)
    (chosen : BlockNames.find name (PublishedNames.entries d) = some role)
    (us : List VLevel) (u : VLevel) :
    env.constantAt name (vector p us u role) =
      denote (spine env.universeAt a us) (env.universeAt (target p u)) role := by
  rw [layout,render,known.located _ _ chosen]
  cases role with
  | member | ctor => rfl
  | recursor j =>
    simp only [vector,HeadDirectory.order,known.placement,arguments,target]
    cases p.large <;> rfl

end
end PublicSlots
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
