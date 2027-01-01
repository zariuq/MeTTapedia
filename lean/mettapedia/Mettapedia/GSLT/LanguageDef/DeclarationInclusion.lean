module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-! # Literal inclusions of language declarations -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax

structure DeclarationInclusion (source target : LanguageDef.Source) : Prop where
  types : source.types ⊆ target.types
  terms : source.terms ⊆ target.terms
  equations : source.equations ⊆ target.equations
  rewrites : source.rewrites ⊆ target.rewrites

namespace DeclarationInclusion

def check (source target : LanguageDef.Source) : Bool :=
  source.types.all (target.types.contains ·) && source.terms.all (target.terms.contains ·) &&
    source.equations.all (target.equations.contains ·) && source.rewrites.all (target.rewrites.contains ·)

theorem check_iff (source target : LanguageDef.Source) : check source target = true ↔ DeclarationInclusion source target := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨types,terms⟩,equations⟩,rewrites⟩
    exact ⟨fun {_} h => types _ h,fun {_} h => terms _ h,
      fun {_} h => equations _ h,fun {_} h => rewrites _ h⟩
  · rintro ⟨types,terms,equations,rewrites⟩
    exact ⟨⟨⟨fun _ h => types h,fun _ h => terms h⟩,fun _ h => equations h⟩,fun _ h => rewrites h⟩

end DeclarationInclusion
end Mettapedia.GSLT.LanguageDef
