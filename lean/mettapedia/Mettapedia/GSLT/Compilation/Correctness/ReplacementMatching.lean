module

public import Mettapedia.GSLT.Compilation.Correctness.ParameterBindings
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementGuardsAt

/-!
# Changing the order of a match at a declared operation

Matching a named head recovers the actual parameter and value pairs.
The transported input may present the pairs in a different order.
They still give the same keyed assignment after the change of
vocabulary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term args)
open ParameterBindings (collect paired keys mapped)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

include named

theorem assignment (op : String) (names : List String) (xs : List Pattern)
    (distinct : names.Nodup) (len : xs.length = names.length) :
    let order := indices old new op names.length
    Assignment r.action (collect names xs)
      (collect (reorder order names) (reorder order (xs.map (term r.action)))) := by
  intro order
  constructor
  · exact (keys names xs len).symm.nodup distinct
  · rw [← mapped]
    have sizes : names.length = (xs.map (term r.action)).length := by simp [len]
    have same := reorder.zip order _ _ sizes
    have acts : order.Perm (List.range (names.zip (xs.map (term r.action))).length) := by
      rw [List.length_zip,← sizes,min_self]
      exact positions named _ _
    apply (paired _ _).trans
    rw [← same]
    exact (reorder.perm acts).trans (paired _ _).symm

theorem parameters_at (op : String) (names : List String) :
    term r.action (.apply op (names.map .fvar)) =
      .apply (destination old new op names.length)
        ((reorder (indices old new op names.length) names).map .fvar) := by
  rw [r.acts named,List.length_map,List.map_map]
  have same : term r.action ∘ Pattern.fvar = Pattern.fvar := by funext x;rfl
  rw [same,reorder.map]

theorem scope (p : Pattern) (d : Nat) (ok : p.isWellScopedAt d) :
    (term r.action p).isWellScopedAt d := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar | hfvar => exact ok
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih _ ok
  | hsubst _ _ left right =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left _ l,right _ h⟩
  | happly op xs ih =>
    rw [r.acts named,Pattern.isWellScopedAt,ScopedPattern.isWellScopedListAt_eq_true_iff]
    intro t ht
    have perm := reorder.perm (xs := xs.map (term r.action)) (indices := indices old new op xs.length)
      (by rw [List.length_map];exact positions named _ _)
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ht)
    exact ih x mem _ ((ScopedPattern.isWellScopedListAt_eq_true_iff ..).mp ok x mem)
  | hcollection k xs rest ih =>
    rw [term,args,Pattern.isWellScopedAt,ScopedPattern.isWellScopedListAt_eq_true_iff]
    intro t ht
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
    exact ih x mem _ ((ScopedPattern.isWellScopedListAt_eq_true_iff ..).mp ok x mem)

theorem noRest (p : Pattern) (ok : p.restFree) : (term r.action p).restFree := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => exact ok
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih ok
  | hsubst _ _ left right =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left l,right h⟩
  | happly op xs ih =>
    rw [r.acts named,Pattern.restFree,Pattern.restFreeList_iff]
    intro t ht
    have perm := reorder.perm (xs := xs.map (term r.action)) (indices := indices old new op xs.length)
      (by rw [List.length_map];exact positions named _ _)
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ht)
    exact ih x mem (Pattern.restFreeList_iff.mp ok x mem)
  | hcollection k xs rest ih =>
    obtain ⟨no,all⟩ := Bool.and_eq_true_iff.mp ok
    rw [term,args,Pattern.restFree,Bool.and_eq_true]
    refine ⟨no,Pattern.restFreeList_iff.mpr ?_⟩
    intro t ht
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
    exact ih x mem (Pattern.restFreeList_iff.mp all x mem)

#print axioms assignment
#print axioms parameters_at
#print axioms scope
#print axioms noRest

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image
