module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicScopes

/-!
# Recovering the scope of a whole public group from its spelling

The header accounts for all parameters and type signatures.
Rendering a row bounds the fields and every result argument. Since
the two descriptions of each field agree, this also bounds the
constructor types used in opening the group for recursion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Revision.Layout (Request)
open Revision.BlockNames (names entries types ctors)
open Files (Names)
open Ordinary (params)
open CoreReadback (Book)
open FormationSpine (Header)
open InductiveFiles (Family)
open ScopedConstructors (Width)

namespace FamilyReading

variable {N : Type} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {mark : Nat → Option Bool}

theorem record_names (plain : r.d.norig = r.d.ntypes)
    (base : r.base = Revision.Layout.data r.d false)
    (declared : r.recs = (List.range r.d.ntypes).map ((Recursors.declared a).record r.d false)) :
    Revision.BlockNames.names r.d = r.records.map ConstInfo.name := by
  have listed : r.d.ctors.filter (·.1 < r.d.norig) = r.d.ctors := by
    refine List.filter_eq_self.mpr ?_
    rintro ⟨j,c⟩ mem
    obtain ⟨_,atType,_⟩ := InductDecl.mem_ctors.mp mem
    rw [plain]
    exact decide_eq_true (List.getElem?_eq_some_iff.mp atType).1
  have recs : r.recs.map ConstInfo.name = (List.range r.d.ntypes).map r.d.recNameOf := by
    rw [declared,List.map_map]; rfl
  rw [Request.records,List.map_append,recs,base,Revision.Layout.data,listed,
    Block.typeInfos,plain,InductDecl.ntypes,List.take_length]
  simp only [Revision.BlockNames.names,entries,List.map_append,List.map_map,Function.comp_def,types,ctors]
  rfl

theorem Format.names (fmt : Format r a flags) (plain : r.d.norig = r.d.ntypes) :
    Revision.BlockNames.names r.d = r.records.map ConstInfo.name :=
  record_names plain fmt.records.base fmt.records.recs

theorem Format.scoped (fmt : Format r a flags) (plain : r.d.norig = r.d.ntypes)
    (parameters : TelClosed 0 r.d.params)
    (indices : ∀ ty ∈ r.d.types, TelClosed r.d.nparams ty.indices)
    (scope : ∀ p ∈ r.d.ctors, r.d.FieldsScoped r.d.nparams p.2.fields ∧
      ∀ e ∈ p.2.ret, e.ClosedN (r.d.nparams + p.2.fields.length)) : r.d.Scoped := by
  refine ⟨parameters,indices,?_,?_,?_,fun _ m => (scope _ m).1,
    fun _ m => (scope _ m).2⟩
  · intro ty mem
    rw [fmt.stated ty mem]
    refine (parameters.append ?_).forallTel (by trivial)
    rw [Nat.zero_add]
    exact indices ty (List.mem_of_mem_take mem)
  · intro ty mem C atType
    have original : ty ∈ r.d.types.take r.d.norig := by
      rwa [plain,InductDecl.ntypes,List.take_length]
    rw [InductDecl.container_of_take original] at atType
    cases atType
  · intro p mem _
    have pattern := fmt.direct p mem
    obtain ⟨fields,last⟩ := scope _ mem
    have domains : TelClosed r.d.nparams (p.2.fields.map Spec.Field.type) :=
      InductDecl.FieldsScoped.types (g := id) (fun h => h) fields
    rw [InductDecl.ctorType,pattern.parameters,pattern.direct.2,← pattern.direct.1]
    refine (parameters.append ?_).forallTel ?_
    · rwa [Nat.zero_add]
    rw [Nat.zero_add,List.length_append,List.length_map]
    exact closedN_appN trivial (List.forall_mem_append.mpr
      ⟨closedN_bvarsFrom (Nat.add_comm _ _).le,last⟩)

theorem Display.scoped (display : Display R r.d mark h ms) (fmt : Format r a flags)
    (start : Width R.root 0) : r.d.Scoped := by
  have header := display.header
  rw [PublicHeader.render,display.plain,InductDecl.ntypes,List.take_length] at header
  have bounded := (PublicHeader.write_iff_scoped start r.d.params r.d.types).mp
    (Option.isSome_iff_exists.mpr ⟨_,header⟩)
  rw [Nat.zero_add] at bounded
  exact fmt.scoped display.plain bounded.1 bounded.2 (fun _ m => display.scope start m)

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
