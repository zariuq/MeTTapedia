module

public import Mettapedia.Languages.MeTTa.HE.RawReducedTypes
public import Mettapedia.Languages.MeTTa.HE.RawBindingTransitionRenaming

/-!
# Coherent coordinates through reduced type inference

The internal undefined object is not renamed. A variable can still
capture it before the grounded hook runs. The covered match word and
its range readback use the same variable action.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawReducedTypes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingScopeExit (Frame renameFrame graph_reads_renamed)
open RawBindingReconciliation

mutual

theorem prepare_renamed (object : UndefinedObject) (p : Equiv.Perm String) : ∀ type_,
    prepare object (renameTypeVars p type_) = (prepare object type_).rename p
  | .symbol name => by
    simp only [renameTypeVars,prepare]
    split <;> simp only [Value.rename_symbol,Value.rename_grounded]
  | .var name => by simp only [renameTypeVars,prepare,Value.rename_var]
  | .grounded token => by simp only [renameTypeVars,prepare,Value.rename_grounded]
  | .expression children => by
    simp only [renameTypeVars,prepare,Value.rename_expression,prepareList_renamed object p]

theorem prepareList_renamed (object : UndefinedObject) (p : Equiv.Perm String) : ∀ types,
    prepareList object (types.map (renameTypeVars p)) = (prepareList object types).map (Value.rename p)
  | [] => rfl
  | type_ :: rest => by
    simp only [List.map_cons,prepareList,prepare_renamed object p,prepareList_renamed object p]

end

theorem matching_renamed (object : UndefinedObject) {p : Equiv.Perm String}
    {first second : Profile} (profiles : ProfileRenaming p first second) :
    ProfileRenaming p (matching object first) (matching object second) := by
  refine ⟨profiles.visits,profiles.equality,?_⟩
  intro token value
  by_cases internal : token = object.token
  · simp [matching,internal,renameReply,renameWord]
  · simpa only [matching,ite_eq_right internal] using profiles.hooked token value

theorem query_transports (object : UndefinedObject) {p : Equiv.Perm String}
    {first second : Profile} (profiles : ProfileRenaming p first second)
    (depth : Nat) (caller : Frame) (actual formal : Atom) :
    Transports p (evaluate (matching object first) depth) (evaluate (matching object second) depth)
      (renameReply p) (query object caller actual formal)
      (query object (renameFrame p caller) (renameTypeVars p actual) (renameTypeVars p formal)) := by
  simp only [query,prepare_renamed object p]
  exact matchAndMerge_transports (evaluate_renamed (matching_renamed object profiles) depth)
    caller (prepare object actual) (prepare object formal) id id (fun _ => rfl)

theorem compare_renamed (object : UndefinedObject) {p : Equiv.Perm String}
    {first second : Profile} (profiles : ProfileRenaming p first second)
    (depth : Nat) (caller : Frame) (actual formal : Atom) :
    compare object second depth (renameFrame p caller) (renameTypeVars p actual) (renameTypeVars p formal) =
      renameReply p (compare object first depth caller actual formal) :=
  guarded_run_renamed (matching_renamed object profiles) depth (query_transports object profiles depth caller actual formal)

theorem readRange_renamed (p : Equiv.Perm String) (frame : Frame) (range : Atom) :
    readRange (renameFrame p frame) (renameTypeVars p range) = renameTypeVars p (readRange frame range) := by
  unfold readRange
  rw [← Value.rename_ofAtom,RawBindingReadout.materialize_renames_value p (graph_reads_renamed p frame)]
  exact Value.rename_erase p _

#print axioms prepare_renamed
#print axioms matching_renamed
#print axioms query_transports
#print axioms compare_renamed
#print axioms readRange_renamed

end Mettapedia.Languages.MeTTa.HE.RawReducedTypes
