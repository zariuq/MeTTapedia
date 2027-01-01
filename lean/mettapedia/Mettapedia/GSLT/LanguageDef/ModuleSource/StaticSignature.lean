module

public import Mettapedia.GSLT.LanguageDef.CarrierExtension

/-! # Identity inclusions of static module signatures

An argument may realize a static signature through the very same sort and
constructor declarations. Compare complete declarations on the projected
grammar, including the argument types, binding structure and literal carriers.
The certificate transports formation judgments in every free and bound
context. A source interface with behavioral laws has additional obligations.
-/

@[expose] public section
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface

open Mettapedia.OSLF.MeTTaIL.Syntax

structure Inclusion (required supplied : LanguageDef.Source) : Prop where
  static : required.rewrites = []
  equationFree : required.isEquationFree = true
  types : required.types ⊆ supplied.types
  constructors : required.terms ⊆ supplied.terms

def check (required supplied : LanguageDef.Source) : Bool :=
  required.rewrites.isEmpty && required.isEquationFree &&
    required.types.all (supplied.types.contains ·) && required.terms.all (supplied.terms.contains ·)

theorem check_iff (required supplied : LanguageDef.Source) : check required supplied = true ↔ Inclusion required supplied := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨static,free⟩,types⟩,terms⟩
    exact ⟨static,free,fun {_} h => types _ h,fun {_} h => terms _ h⟩
  · rintro ⟨static,free,types,terms⟩
    exact ⟨⟨⟨static,free⟩,fun _ h => types h⟩,fun _ h => terms h⟩

/-- Literal inclusion preserves the types of contextual and open terms. -/
theorem Inclusion.preserves {required supplied : LanguageDef.Source} (h : Inclusion required supplied)
    {free : WellSorted.FreeTypeContext} {bound : List TypeExpr} {term : Pattern} {type : TypeExpr}
    (typed : WellSorted.HasType required free bound term type) :
    WellSorted.HasType supplied free bound term type :=
  WellSorted.HasType.of_terms_subset h.constructors typed

theorem Inclusion.preserves_carriers {required supplied : LanguageDef.Source} (h : Inclusion required supplied)
    {free : WellSorted.FreeTypeContext} {bound : List TypeExpr} {term : Pattern} {type : TypeExpr}
    (typed : CarrierWellSorted.HasType required free bound term type) :
    CarrierWellSorted.HasType supplied free bound term type :=
  CarrierWellSorted.HasType.of_signature_inclusion h.types h.constructors typed

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface
