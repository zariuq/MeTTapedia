module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.OccurrencePresentation
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Portable
public import Mettapedia.GSLT.LanguageDef.EquationSemantics

/-!
# The theory presented by a named export at a snapshot

The declarations first recover an envelope. Selecting an export and admitting
its schema are separate judgments. An admitted layer is elaborated over its
own core. The operational reading uses that core's equations and rewrites;
it does not choose a search order or an evaluator for the space.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.OccurrencePresentation

open Mettapedia.GSLT.LanguageDef.Extension
open Mettapedia.GSLT.LanguageDef.ExtensionComposition
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep

universe u
variable {layerSpec : CompositionalLayer.{0,u} LanguageDef} {Fact : Type*}

def theoryExport (schema : String) (codec : Portable.LayerCodec layerSpec)
    (owner name : String) (space : Multiset (Entry Fact)) : Option (ExtendedLanguageDef layerSpec) :=
  match fromSpace owner space with
  | none => none
  | some m => match m.exports.filter (fun e => e.name == name) with
    | [e] => do
      let ext ← Portable.admitSpecification? schema codec e.spec
      let payload ← layerSpec.elaborate ext.toLanguageDef ext.authoredSource
      return ⟨ext.toLanguageDef, payload⟩
    | _ => none

theorem selected_theory_exact (schema : String) (codec : Portable.LayerCodec layerSpec)
    (owner name : String) (deps : List Dependency) (other : List Export)
    (apart : ∀ e ∈ other, e.name ≠ name) (theory : ExtendedLanguageDef layerSpec) :
    theoryExport (Fact := Fact) schema codec owner name
      (populate ⟨owner, deps, ⟨name, Portable.specification schema codec theory⟩ :: other⟩) = some theory := by
  have skip : (other.filter fun e => e.name == name) = [] :=
    List.filter_eq_nil_iff.mpr (fun e h => by simpa using apart e h)
  unfold theoryExport
  rw [from_populate (Fact := Fact) (⟨owner, deps, ⟨name, Portable.specification schema codec theory⟩ :: other⟩ : RawModule)]
  simp [skip, Portable.specification_roundtrip, ExtendedLanguageDef.elaborate_authoredSource]

/-- In the equation-respecting operational reading, the source of steps is
the selected export's own five-field language. -/
theorem presented_gslt (schema : String) (codec : Portable.LayerCodec layerSpec)
    (owner name : String) (deps : List Dependency) (other : List Export)
    (apart : ∀ e ∈ other, e.name ≠ name) (theory : ExtendedLanguageDef layerSpec) (base : BasePremiseEvaluator) :
    (theoryExport (Fact := Fact) schema codec owner name
      (populate ⟨owner, deps, ⟨name, Portable.specification schema codec theory⟩ :: other⟩)).map
        (fun e => gsltModuloEquations base e.toLanguageDef) =
      some (gsltModuloEquations base theory.toLanguageDef) := by
  rw [selected_theory_exact schema codec owner name deps other apart theory]
  rfl

theorem missing_export_does_not_present_a_theory (schema : String) (codec : Portable.LayerCodec layerSpec)
    (owner name : String) (deps : List Dependency) :
    theoryExport (Fact := Fact) schema codec owner name (populate ⟨owner, deps, []⟩) = none := by
  unfold theoryExport
  rw [from_populate (Fact := Fact) (⟨owner, deps, []⟩ : RawModule)]
  rfl

#print axioms selected_theory_exact
#print axioms presented_gslt
#print axioms missing_export_does_not_present_a_theory

end Mettapedia.GSLT.LanguageDef.ModuleFormat.OccurrencePresentation
