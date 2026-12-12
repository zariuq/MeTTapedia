module

public import Mettapedia.GSLT.Compilation.EvaluationContractionRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping

/-! # The complete evaluator row inventory of a qualified ordinary guest -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Machine deriveModule)
open LanguageDef.ModuleSource (ApplicationPolicy)
open private same_guest from Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping

theorem row_witnesses {m : Machine} {guest : ModuleProgram.Entry} {supply : List String}
    (admission : SortedExecution.guestChecks m guest supply = true) (canonical : guest.language.eraseBinderMetadata = m.language)
    (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) {c : Code} (em : emit m = .ok c) :
    ∀ r ∈ rows m.language m.spec false, RowWitness (rowPresentation m.language m.spec) (.base (layout m.language).state) r := by
  intro r source
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at source
  rcases source with (control | halt) | wrap
  · obtain ⟨g,inside,row⟩ := List.mem_flatMap.mp control; exact control_witness ordinary em inside row
  · obtain ⟨ty,inside,rfl⟩ := List.mem_map.mp halt; exact halt_witness inside
  · obtain ⟨⟨old,i⟩,at_,inner⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,member,rfl⟩ := List.mem_map.mp inner
    obtain ⟨type,inside,sort⟩ := List.mem_filterMap.mp member
    cases type with
    | base t =>
      obtain rfl := Option.some.inj sort
      exact contraction_witness admission canonical ordinary fo (List.fst_mem_of_mem_zipIdx at_) i _ inside
    | _ => cases sort

/-- All generated typings and all reader and uniform compiler checks follow
from guest admission and structural validation of the written schema table.
This applies to arbitrarily many ordinary sorts and constructor fields. -/
theorem prepares_of_structural_validation {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text root : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib source text policy = .ok m) (guestRead : ModuleProgram.read lib source policy = .ok guest)
    (admission : SortedExecution.guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : root ∈ m.language.typeNames)
    (valid : (rowPresentation m.language m.spec).validate = []) :
    Nonempty (SortedExecution.Prepared lib source text root supply policy) := by
  obtain ⟨c,em,_⟩ := emits_checked ordinary root decl
  exact prepares_of_source_typings supply derived guestRead admission ordinary fo decl valid
    (row_witnesses admission (same_guest derived guestRead fo ordinary) ordinary fo em)

#print axioms prepares_of_structural_validation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
