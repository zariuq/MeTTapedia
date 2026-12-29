module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicVisibility

/-!
# When the public header and constructor table can be printed

With the universe and external name checks in hand, the whole
declaration has a spelling exactly when the block has the right
de Bruijn scope. Its source line is unique even though the context
of the constructor table is determined by the header.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open Revision.Layout (Request)
open CoreReadback (Book)
open Files (Names)
open Ordinary (params)
open FormationSpine (Header)
open InductiveFiles (Family)
open RowPermissions (marker)
open ScopedConstructors (Width)

namespace FamilyReading

noncomputable section

def Printed {N : Type} (r : Request) (R : Book N r.d.uvars) (a : Features) (S : Files.Says N) :=
  ∃ (Δ : List (Ty H Empty)) (h : Header (Names N) (params r.d.uvars) Δ) (ms : List (Family (Names N) Δ)),
    Display R r.d (marker r) h ms ∧ S = line r R a h ms

variable {N : Type} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {S T : Files.Says N}

theorem Printed.unique (left : Printed r R a S) (right : Printed r R a T) : S = T := by
  obtain ⟨_,_,_,x,rfl⟩ := left
  obtain ⟨_,_,_,y,rfl⟩ := right
  cases Option.some.inj (x.header.symm.trans y.header)
  cases Option.some.inj (x.members.symm.trans y.members)
  rfl

theorem printable (openRoot : Width R.root 0) (fmt : Format r a flags)
    (plain : r.d.norig = r.d.ntypes)
    (parameters : ∀ x ∈ r.d.params, Scoped r.d.uvars R.names x)
    (formers : ∀ ty ∈ r.d.types, Scoped r.d.uvars R.names (ProductFormation.signature ty))
    (constructors : Inputs r.d.uvars R.names r.d) (level : r.d.resultLevel.WF r.d.uvars) :
    (∃ S, Printed r R a S) ↔ r.d.Scoped := by
  constructor
  · rintro ⟨_,_,_,_,display,_⟩
    exact display.scoped fmt openRoot
  · intro valid
    have read : (PublicHeader.render R.root r.d).isSome := by
      apply (PublicHeader.write_iff_scoped openRoot _ _).mpr
      rw [Nat.zero_add]
      exact ⟨valid.params,fun ty mem => valid.indices ty (List.mem_of_mem_take mem)⟩
    obtain ⟨⟨Δ,h⟩,first⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨arity,bound⟩ := PublicHeader.size first
    have width := HeaderScope.width h openRoot
    rw [Nat.zero_add,arity] at width
    obtain ⟨ms,rows⟩ := MemberRendering.total valid width (bound.trans plain) (marker r)
    exact ⟨_,Δ,h,ms,⟨plain,parameters,formers,constructors,level,first,rows⟩,rfl⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
