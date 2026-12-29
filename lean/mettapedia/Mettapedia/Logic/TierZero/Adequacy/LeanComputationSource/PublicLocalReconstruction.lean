module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLocalSeeds

/-!
# Reconstructing declarations with local type witnesses

The staged telescope of a public block gives formation of every
index list in the original theory. The product and sort inversion
laws recover saturation of all index arguments. Every successful
choice of field universes yields a checked reference declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace FamilyReading

open Revision.Layout (Request)
open PublicationOrder (Vacant)
open TypeGeneration (Generation ShapeLaws SortsApart)
open LeanDeclarations.Revised (Admits)
open FieldUniverses (Assignment)
open FamilyRecords (annotateRequest)
open _root_.Lean (Name)

variable {N : Type} {r : Request} {R : CoreReadback.Book N r.d.uvars} {a : Features}
    {flags : List Features} {S : Files.Says N} {P : Name → Prop} {pick : Assignment}

theorem local_heading (safe : R.safety = .safe) (fmt : Format r a flags)
    (plain : r.d.norig = r.d.ntypes) (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
    (seeds : LocalSeeds r.d.uvars r.d.params.reverse r.d.types)
    (q : Questions R r.d (RowPermissions.marker r) a) : Heading R.theory r.d := by
  have info := fmt.in_theory vacant
  have ordered := q.telescope
  rw [safe,binders,FamilyDomains.split,List.append_nil] at ordered
  exact ⟨prior.valid,prior.products,fmt.positive plain,plain,fmt.stated,ordered.1,q.levels,
    seeds.separate prior.valid prior.products ordered.2,info.public_fresh,info.public_distinct⟩

theorem admission_by_indices (safe : R.safety = .safe) (fmt : Format r a flags)
    (written : Printed r R a S) (width : ScopedConstructors.Width R.root 0)
    (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
    (seeds : LocalSeeds r.d.uvars r.d.params.reverse r.d.types)
    (index : Questions R r.d (RowPermissions.marker r) a → Free r.d → Indexing R.theory r.d)
    (held : Assigned R.theory r.d a pick) (α : AxiomPolicy) :
    Admits α R.theory (.family (annotateRequest pick r)) := by
  obtain ⟨_,_,_,display,_⟩ := written
  have q := (assigned_iff safe fmt).mpr ⟨pick,held⟩
  have header := local_heading safe fmt display.plain prior vacant seeds q
  have clear := display.free width header prior.names safe q
  have args := q.indices safe rfl header prior.spines clear fmt.direct (index q clear)
  obtain ⟨_,_,shape⟩ := fmt.first
  exact (FamilyAdmission.admissible prior.valid).mpr (at_assignment fmt vacant args header pick
    (fun p m => (held.constructors p m).reference m header shape.prop clear) α)

theorem local_admission (safe : R.safety = .safe) (fmt : Format r a flags)
    (written : Printed r R a S) (width : ScopedConstructors.Width R.root 0)
    (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
    (seeds : LocalSeeds r.d.uvars r.d.params.reverse r.d.types)
    (ok : Generation R.theory .safe) (laws : ShapeLaws R.theory r.d.uvars .safe P)
    (apart : SortsApart R.theory r.d.uvars)
    (held : Assigned R.theory r.d a pick) (α : AxiomPolicy) :
    Admits α R.theory (.family (annotateRequest pick r)) :=
  admission_by_indices safe fmt written width prior vacant seeds
    (fun q clear => q.indexing safe rfl ok (.of_laws laws) apart clear) held α

theorem unindexed_admission (safe : R.safety = .safe) (fmt : Format r a flags)
    (written : Printed r R a S) (width : ScopedConstructors.Width R.root 0)
    (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
    (plain : ConstructorFormation.Unindexed r.d)
    (held : Assigned R.theory r.d a pick) (α : AxiomPolicy) :
    Admits α R.theory (.family (annotateRequest pick r)) :=
  admission_by_indices safe fmt written width prior vacant (.unindexed plain.families)
    (fun _ _ => .simple plain) held α

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
