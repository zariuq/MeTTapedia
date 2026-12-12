module

public import Mettapedia.Languages.MeTTa.HE.RawTypeQueries
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutRenaming
public import Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation

/-!
# Coherent renaming of an HE type read

The query variable and its whole offered word use one permutation. The
projection of an unchanged result variable does not depend on its private
spelling. Distinct supported names are still distinct.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawTypeQueries

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)
open OrderedSpaceReads (Offer)

private theorem renamed_beq (names : Equiv.Perm String) (first second : Atom) :
    (renameTypeVars names first == renameTypeVars names second) = (first == second) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, (renameTypeVars_perm_injective names).eq_iff]

theorem keeps_renamed (names : Equiv.Perm String) (kind : Kind) (output : String) (type_ : Atom) :
    kind.keeps (names output) (renameTypeVars names type_) = kind.keeps output type_ := by
  cases kind with
  | supertype => rfl
  | assignment =>
    have outputTest : (renameTypeVars names type_ == .var (names output)) = (type_ == .var output) := by
      simpa only [renameTypeVars] using renamed_beq names type_ (.var output)
    have undefinedTest : (renameTypeVars names type_ == Atom.undefinedType) = (type_ == Atom.undefinedType) := by
      simpa only [renameTypeVars,Atom.undefinedType] using renamed_beq names type_ Atom.undefinedType
    simp only [Kind.keeps,bne,outputTest,undefinedTest]

theorem publish_renamed (names : Equiv.Perm String) (kind : Kind) (output : String) (values : List Value) :
    publish kind (names output) (values.map (Value.rename names)) =
      (publish kind output values).map (renameTypeVars names) := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
    simp only [publish,List.map_cons,List.filter_cons,Value.rename_erase,keeps_renamed] at ih ⊢
    cases retained : kind.keeps output first.erase <;> simp_all

/-- Preserve occurrences, but compare their lookup graphs by their read
judgments and not by the layout of a binding record. -/
def RenamedOffer (names : Equiv.Perm String) (first second : Offer) : Prop :=
  first.position = second.position ∧ RawBindingReadout.RenamesLookups names
    (RawBindingScopeExit.graph first.frame) (RawBindingScopeExit.graph second.frame)

theorem result_renamed (names : Equiv.Perm String) (output : String) {first second : Offer}
    (same : RenamedOffer names first second) :
    result (names output) second = (result output first).rename names := by
  simpa only [result,Value.rename_var] using
    RawBindingReadout.materialize_renames_value names same.2 (.var output)

theorem word_renamed (names : Equiv.Perm String) (kind : Kind) (output : String) {first second : List Offer}
    (same : List.Forall₂ (RenamedOffer names) first second) :
    word kind (names output) second = (word kind output first).map (renameTypeVars names) := by
  have materialized : second.map (result (names output)) = (first.map (result output)).map (Value.rename names) := by
    induction same with
    | nil => rfl
    | cons related _ ih => simp only [List.map_cons,result_renamed names output related,ih]
  simp only [word,materialized,publish_renamed]

#print axioms keeps_renamed
#print axioms result_renamed
#print axioms word_renamed

end Mettapedia.Languages.MeTTa.HE.RawTypeQueries
