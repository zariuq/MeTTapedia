module

public import Mettapedia.Languages.Lean.Spec.EliminationExclusion
public import Mettapedia.Languages.Lean.Spec.Versions.FeatureControls

/-!
# Separating examples for elimination requests

A parameter is not a constructor field. A field in a proposition
need not carry data. A field occurring inside an index need not
be an index. All three distinctions affect the generated recursor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EliminationExclusion.Controls

open Lean4Lean Revision.Controls CheckControls

theorem equality :
    ¬ Excluded eqDecl .k ∧ ¬ Excluded eqDecl .large := by
  rw [excludes_k, excludes_large]
  decide +kernel

/-- Two proof fields suffice to exclude K, even when both permit
elimination into data. -/
theorem conjunction :
    Excluded andDecl .k ∧ ¬ Excluded andDecl .large := by
  rw [excludes_k, excludes_large]
  decide +kernel

theorem equality_may_decline :
    ¬ Excluded eqDecl .k ∧
    Features.select .v438 eqDecl (some [propOnly]) = some [propOnly] := by
  refine ⟨equality.1, Features.select_iff.mpr (.inr ⟨rfl,rfl,?_⟩)⟩
  exact Features.decideBlock_iff.mp (by decide +kernel)

/-- A denial of inferred large elimination must not be used to
deny an explicit permission in the newer language. -/
theorem higher_record :
    Excluded wrapDecl .large ∧
    Features.select .v438 wrapDecl (some [dataRecord]) = some [dataRecord] ∧
    dataRecord.large = true := by
  exact ⟨(excludes_large _).mpr wrap_permissions.1,
    Features.select_iff.mpr (.inr ⟨rfl,rfl,Features.decideBlock_iff.mp wrap_permissions.2.1⟩),rfl⟩

theorem returned_or_buried (f : Expr) (x y : Field)
    (data : canBeData x.level = true) (proof : y.level ≈ .zero) :
    ¬ Unforced [.bvar 1] [x,y] ∧ Unforced [.app f (.bvar 1)] [x,y] := by
  constructor
  · intro h
    obtain ⟨i,z,hit,positive,gone⟩ := (position _ _).mp h
    match i with
    | 0 => exact gone (by simp)
    | 1 =>
      have same : y = z := Option.some.inj hit
      subst z
      exact Bool.noConfusion (positive.symm.trans ((data_zero _).mpr proof))
    | i+2 => simp at hit
  · exact .here data (by simp)

/-- The possibility of a proposition and the possibility of data are
different questions. They can both have witnesses. -/
theorem variable_sort :
    canBeData (.param 0) = true ∧ levelNeverZero (.param 0) = false ∧
    canBeData (.imax (.succ .zero) .zero) = false := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.EliminationExclusion.Controls
