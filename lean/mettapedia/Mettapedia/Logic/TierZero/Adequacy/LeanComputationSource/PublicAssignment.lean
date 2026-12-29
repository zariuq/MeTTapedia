module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicTypes

/-!
# Replacing local type formers before constructors enter

The types become visible simultaneously and do not yet add any
computation rules. Instantiating them at their own universes and
opening the common parameters fills precisely the family variables
of the source telescope. The substitution acts under the preceding
fields of each constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ Grows)
open FamilyAssignment (headers)
open ProductFormation (meaning signature region)
open Lean4Lean (VLevel)

namespace FamilyReading

variable {t : Theory} {d : InductDecl} {v : VLevel} {x : Expr} {before : List Expr}

namespace Heading

variable (s : Heading t d)
include s

theorem growth : Grows t (headers t d) :=
  Theory.grows_append s.fresh s.distinct

theorem valid_headers : (headers t d).Valid := by
  apply s.valid.append s.fresh s.distinct
  intro ci mem
  obtain ⟨obj,atRow,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,proof⟩ := s.member_type (s.public_part ▸ atRow : obj ∈ d.types)
  exact ⟨(s.valid.stored proof).1,fun v impossible => nomatch impossible⟩

theorem products_at : RevisionProducts.Signature (headers t d) .safe := by
  constructor
  · intro name ci body hit safe value V ls scope count
    rw [FamilyAssignment.view] at hit
    rcases Env.lookup_foldl_extend hit with ⟨mem,_⟩ | prior
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases value
    exact (s.products.definition prior safe value scope count).grow s.growth
  · rintro df ⟨o,seen,_⟩ safe V ls scope count
    have old : t.equations df := ⟨o,seen,s.valid.active seen⟩
    obtain ⟨l,r⟩ := s.products.equation old safe scope count
    exact ⟨l.grow s.growth,r.grow s.growth⟩

theorem symbol {ty : InductiveType} (atType : ty ∈ d.types) :
    (familyJ (headers t d) .safe).HasType d.uvars d.params.reverse (meaning d ty) (signature ty) := by
  have publicPos := (s.public_part.symm ▸ atType : ty ∈ PublicFormation.publicTypes d)
  let ci := Block.typeInfo d false ty
  have mem : ci ∈ Block.typeInfos d false := List.mem_map_of_mem publicPos
  have visible : (headers t d).visible.lookup ty.name = some ci := by
    rw [FamilyAssignment.view]
    exact Env.lookup_foldl_extend_of_mem s.distinct mem
  obtain ⟨_,typed⟩ := s.member_type atType
  have wf : ty.type.LevelWF d.uvars := ((Revision.Derives.forget
    (fun _ => s.valid.hidden) typed).levelScope (by simp)).1
  have good : ∀ l ∈ VLevel.params d.uvars, l.WF d.uvars := fun _ h => VLevel.params_wf h
  have read : Revision.Derives (headers t d) d.uvars .safe []
      (.const ty.name (VLevel.params d.uvars)) (.const ty.name (VLevel.params d.uvars))
      (ty.type.instL (VLevel.params d.uvars)) :=
    .constDF visible ⟨by nofun,by nofun⟩ wf good good VLevel.params_length (forall₂_equiv_refl _)
  rw [wf.instL_params,s.literal ty publicPos,Expr.forallTel_append] at read
  have supplied := read.openTel s.valid_headers.hidden
  rw [meaning,d.container_of_take publicPos]
  simpa only [familyJ,Block.Judgment.HasType,signature,List.append_nil,InductDecl.nparams,Expr.liftN] using supplied

theorem assignment :
    List.Forall₂ (fun A a => (familyJ (headers t d) .safe).HasType d.uvars d.params.reverse a A)
      (ProductFormation.parameters d) (ProductFormation.values d) := by
  generalize eq : d.types.reverse = ts
  unfold ProductFormation.parameters ProductFormation.values
  rw [eq]
  have present : ∀ ty ∈ ts, ty ∈ d.types := by rw [← eq]; exact fun _ h => List.mem_reverse.mp h
  clear eq
  induction ts with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (s.symbol (present _ List.mem_cons_self)) (ih fun _ m => present _ (.tail _ m))

theorem replace {y A : Expr}
    (proof : familyJ t .safe d.uvars (before ++ (binders d).reverse) x y A) :
    familyJ (headers t d) .safe d.uvars (region d before)
      (x.substAll (ProductFormation.values d) 0 before.length)
      (y.substAll (ProductFormation.values d) 0 before.length)
      (A.substAll (ProductFormation.values d) 0 before.length) := by
  rw [binders,FamilyAssignment.order,← List.append_assoc] at proof
  exact FamilyAssignment.substitute (before := before) s.valid_headers.hidden s.assignment
    (Revision.Derives.weakenTheory s.growth proof)

end Heading

theorem preceding {f : Field} (d : InductDecl) (external : ConstructorEvidence.External d f)
    (before : List Expr) :
    region d (localField d before.length f :: before) =
      Revision.ConstructorTelescopes.canonical d before.length f :: region d before := by
  rw [region,ProductFormation.under,localField.restore external,List.cons_append]
  rfl

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
