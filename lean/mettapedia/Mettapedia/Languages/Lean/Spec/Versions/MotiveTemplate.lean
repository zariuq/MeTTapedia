module

public import Mettapedia.Languages.Lean.Spec.Versions.BlockNames
public import Mettapedia.Languages.Lean.Spec.Versions.CanonicalRecursion

/-!
# The motive universe as an independent argument

A recursor uses the parameters, the index telescopes and the constructors
of a declaration. The terminal universes of the type formers serve a
different purpose. The historical recursor construction consults them to
decide whether to abstract the motive universe.

We factor out this dependency. The template below supplies that abstract
argument even on a family for which inference would omit it. It is an
index for building expressions. Only the original header can be admitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace MotiveTemplate

open Lean4Lean (VLevel)
open InductDecl

def terminal (u : VLevel) (t : InductiveType) := { t with level := u }
def withSort (d : InductDecl) (u : VLevel) : InductDecl :=
  { d with types := d.types.map (terminal u) }

def template (d : InductDecl) := withSort d (.succ .zero)

variable (d : InductDecl) (u : VLevel)

theorem ntypes : (withSort d u).ntypes = d.ntypes := by
  simp [InductDecl.ntypes,withSort]

theorem norig : (withSort d u).norig = d.norig := by
  simp only [InductDecl.norig,withSort,List.takeWhile_map,List.length_map]
  rfl

theorem typeName : (withSort d u).typeName = d.typeName := by
  funext j
  simp only [InductDecl.typeName,withSort,List.getElem?_map,Option.map_map]
  rfl

theorem container : (withSort d u).containerOf = d.containerOf := by
  funext j
  simp only [containerOf,withSort,List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem indices : (withSort d u).indicesOf = d.indicesOf := by
  funext j
  simp only [indicesOf,withSort,List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem applied : (withSort d u).typeApp = d.typeApp := by
  funext j depth is
  rw [typeApp,container,typeName,typeApp]
  rfl

theorem constructorApp : (withSort d u).ctorApp = d.ctorApp := by
  funext j c depth xs
  rw [ctorApp,container,ctorApp]
  rfl

theorem recursor : (withSort d u).recNameOf = d.recNameOf := by
  funext j
  rw [recNameOf,norig,typeName,recNameOf]

theorem public_type : (withSort d u).ctorType = d.ctorType := by
  funext i c
  rw [ctorType,typeName,ctorType]
  rfl

theorem table : ConstructorOrder.table (withSort d u) = ConstructorOrder.table d := by
  simp only [ConstructorOrder.table,withSort,List.zipIdx_map,List.flatMap_map]
  rfl

theorem constructors : (withSort d u).ctors = d.ctors := by
  rw [← ConstructorOrder.erase,table,ConstructorOrder.erase]

theorem minors : (withSort d u).nminors = d.nminors := by
  rw [nminors,constructors,nminors]

theorem names : (withSort d u).typeNames = d.typeNames := by
  rw [typeNames,norig,typeNames]
  simp only [withSort,← List.map_take,List.map_map]
  rfl

theorem directory : BlockNames.entries (withSort d u) = BlockNames.entries d := by
  rw [BlockNames.entries,table,ntypes,recursor,BlockNames.entries]
  simp only [withSort,List.zipIdx_map,List.map_map]
  rfl

theorem recursion : Block.isRecB (withSort d u) = Block.isRecB d := by
  simp only [Block.isRecB,InductDecl.isRec,constructors,names]

theorem telescope (k : Nat) (fs : List Field) :
    (withSort d u).FieldsScoped k fs ↔ d.FieldsScoped k fs := by
  induction fs generalizing k with
  | nil => exact Iff.rfl
  | cons f fs ih => rw [FieldsScoped,FieldsScoped,ih,FieldScoped,FieldScoped,ntypes]

theorem scope (valid : d.Scoped) : (withSort d u).Scoped where
  params := valid.params
  indices := by
    intro t h
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact valid.indices prior mem
  type := by
    intro t h
    rw [norig,withSort,← List.map_take] at h
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact valid.type prior mem
  container := by
    intro t h c here
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact valid.container _ mem c here
  ctorType := by
    rw [constructors,container,public_type]
    exact valid.ctorType
  fields := by
    rw [constructors]
    intro p mem
    exact (telescope _ _ _ _).mpr (valid.fields _ mem)
  ret := by
    rw [constructors]
    exact valid.ret

theorem abstracted (used : d.types ≠ []) : (template d).largeElim = true := by
  have one : (template d).resultLevel = .succ .zero := by
    cases t : d.types with
    | nil => contradiction
    | cons h ts => simp [template,withSort,terminal,resultLevel,t]
  rw [largeElim,one]
  simp
  exact Or.inl (by decide +kernel)


open Recursors

variable (q : Policy)

theorem heads : q.head (withSort d u) = q.head d := by
  funext j k
  rw [Policy.head,recursor,minors,ntypes,Policy.head]
  rfl

theorem motive : q.motive (withSort d u) = q.motive d := by
  funext j
  simp only [Policy.motive,indices,applied]
  rfl

theorem motives : q.motives (withSort d u) = q.motives d := by
  simp only [Policy.motives,ntypes,motive]

theorem recursiveField : q.recursiveField (withSort d u) = q.recursiveField d := by
  funext call n pos
  rcases pos with ⟨p,xs,j,is⟩
  simp only [Policy.recursiveField,minors,ntypes,heads]
  rfl

theorem minor : q.minor (withSort d u) = q.minor d := by
  funext j c
  simp only [Policy.minor,ntypes,constructorApp,recursiveField]
  rfl

theorem prefixTel : q.prefixTel (withSort d u) = q.prefixTel d := by
  simp only [Policy.prefixTel,motives,constructors,minor]
  rfl

theorem signature : q.signature (withSort d u) = q.signature d := by
  funext j
  simp only [Policy.signature,prefixTel,indices,applied,minors,ntypes]
  rfl

theorem rhs : q.rhs (withSort d u) = q.rhs d := by
  funext m c
  simp only [Policy.rhs,ntypes,minors,prefixTel,recursiveField]
  rfl

theorem equation : q.equation (withSort d u) = q.equation d := by
  funext m j c
  simp only [Policy.equation,ntypes,minors,prefixTel,constructorApp,heads,rhs]
  rfl

theorem signature_at (used : d.types ≠ []) (large : q.large = true) :
    (template d).recType = q.signature d := by
  funext j
  rw [← signature_eq,template,signature]
  unfold inferred
  rw [show (withSort d (.succ .zero)).largeElim = true from abstracted d used]
  cases q with
  | mk b k mode =>
    change b = true at large
    subst b
    rfl

theorem equation_at (used : d.types ≠ []) (large : q.large = true) :
    (template d).iotaRule = q.equation d := by
  funext m j c
  rw [← legacy_equation,template,equation]
  unfold inferred
  rw [show (withSort d (.succ .zero)).largeElim = true from abstracted d used]
  cases q with
  | mk b k mode =>
    change b = true at large
    subst b
    rfl

end MotiveTemplate
end Mettapedia.Languages.Lean.Spec.Revision
