module

public import Mettapedia.Languages.Lean.Spec.Versions.DirectImports
public import Mettapedia.Languages.Lean.Spec.Versions.StringLibraryControls

/-!
# One byte-backed prelude, two different permissions for strings

The example uses the declarations of an accepted source library with
a dependent proof field and no character encoder. The earlier judgment
types an ordinary constructor expression at any string. It cannot issue
the later literal observation. Losing the proposition of the predicate,
even with its declaration and its body still present, loses the witness.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open Lean4Lean Bytes
open Bytes.Import (select)

theorem realize_source (s : String) :
    realize source.env constructors s = some (word s) := by
  apply realize_iff.mpr
  refine ⟨Shape.canonical,?_,?_,check_iff.mp ?_,some proof,?_,rfl⟩
  · rfl
  · decide +kernel
  · decide +kernel
  · rfl

theorem typed_without_encoder {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {Γ : List LocalDecl} (s : String) :
    TypedHasType true pg source.env eqs 0 .safe Γ (word s) typeOf ∧
    ¬ PreludeLiterals source.env .safe := by
  refine ⟨Import.legacy_typed (realize_source s),?_⟩
  intro full
  obtain ⟨_,hit,_⟩ := full.stringOfList
  rw [show stringOfListName = `String.ofList from rfl, no_encoder.1] at hit
  contradiction

theorem views_differ (pg : ProjGuardPolicy) (eqs : Equation → Prop) (s : String) :
    let earlier := Theory.legacy pg source.env eqs
    readField earlier constructors stringName 0 (.lit (.strVal s)) ≠
      readField source constructors stringName 0 (.lit (.strVal s)) := by
  dsimp only
  rw [Import.legacy_no_view,actual]
  exact nofun

def withoutTruth := select source.env (fun n => !nameEqB n `True)

theorem predicate_remains :
    (Condition.applied `ByteArray.IsValidUTF8).target withoutTruth = some `True ∧
    (Condition.applied `ByteArray.IsValidUTF8).witness withoutTruth = none := by
  exact ⟨rfl,rfl⟩

theorem witness_lost (s : String) :
    realize withoutTruth constructors s = none := by
  have parse : Shape.parse withoutTruth = some Shape.canonical := by rfl
  have gone : Shape.canonical.proposal withoutTruth = none := by
    simp [Shape.proposal,Shape.canonical,predicate_remains.2]
  simp [realize,parse,gone]

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
