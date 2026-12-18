module

public import Mettapedia.GSLT.LanguageDef.InferenceLanguageWireFormat

/-!
# Constructor arities through binder substitution

A nullary atom may be opaque in an inference language. A compound
constructor must use a declared arity. The runtime condition checks
both; unlike membership of a name in an alphabet it depends on the
size of the spine. It is preserved by opening a binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.InferenceLanguageWire.RuntimeInferenceLanguage

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution

variable (d : RuntimeInferenceLanguage)

theorem fields_valid (xs : List Pattern) :
    d.fixedConstructorListsValid xs = true ↔ ∀ x ∈ xs, d.fixedConstructorsValid x = true := by
  induction xs <;> simp_all [fixedConstructorListsValid]

theorem fixed_lift {t : Pattern} (valid : d.fixedConstructorsValid t = true)
    (cut amount : Nat) : d.fixedConstructorsValid (liftBVars cut amount t) = true := by
  induction t using Pattern.inductionOn generalizing cut with
  | hbvar i =>
    simp only [liftBVars]
    split <;> rw [fixedConstructorsValid]
  | hfvar => rw [liftBVars, fixedConstructorsValid]
  | happly head xs ih =>
    rw [fixedConstructorsValid, Bool.and_eq_true, fields_valid] at valid
    rw [liftBVars, liftBVarsList_eq_map, fixedConstructorsValid, Bool.and_eq_true,
      fields_valid, List.length_map]
    refine ⟨valid.1, ?_⟩
    intro x h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ih v hv (valid.2 v hv) cut
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [fixedConstructorsValid] at valid
    rw [liftBVars, fixedConstructorsValid]
    exact ih valid _
  | hsubst _ _ left right =>
    rw [fixedConstructorsValid, Bool.and_eq_true] at valid
    rw [liftBVars, fixedConstructorsValid, Bool.and_eq_true]
    exact ⟨left valid.1 _, right valid.2 _⟩
  | hcollection _ xs _ ih =>
    rw [fixedConstructorsValid, fields_valid] at valid
    rw [liftBVars, liftBVarsList_eq_map, fixedConstructorsValid, fields_valid]
    intro x h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ih v hv (valid v hv) cut

theorem fixed_instantiate {t a : Pattern} (valid : d.fixedConstructorsValid t = true)
    (supplied : d.fixedConstructorsValid a = true) (cut : Nat) :
    d.fixedConstructorsValid (instantiateBVarAt cut a t) = true := by
  induction t using Pattern.inductionOn generalizing cut with
  | hbvar i =>
    simp only [instantiateBVarAt]
    split
    · rw [fixedConstructorsValid]
    split
    · exact fixed_lift d supplied _ _
    rw [fixedConstructorsValid]
  | hfvar => rw [instantiateBVarAt, fixedConstructorsValid]
  | happly head xs ih =>
    rw [fixedConstructorsValid, Bool.and_eq_true, fields_valid] at valid
    rw [instantiateBVarAt, fixedConstructorsValid, Bool.and_eq_true,
      fields_valid, List.length_map]
    refine ⟨valid.1, ?_⟩
    intro x h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ih v hv (valid.2 v hv) cut
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [fixedConstructorsValid] at valid
    rw [instantiateBVarAt, fixedConstructorsValid]
    exact ih valid _
  | hsubst _ _ left right =>
    rw [fixedConstructorsValid, Bool.and_eq_true] at valid
    rw [instantiateBVarAt, fixedConstructorsValid, Bool.and_eq_true]
    exact ⟨left valid.1 _, right valid.2 _⟩
  | hcollection _ xs _ ih =>
    rw [fixedConstructorsValid, fields_valid] at valid
    rw [instantiateBVarAt, fixedConstructorsValid, fields_valid]
    intro x h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ih v hv (valid v hv) cut

end Mettapedia.GSLT.LanguageDef.InferenceLanguageWire.RuntimeInferenceLanguage
