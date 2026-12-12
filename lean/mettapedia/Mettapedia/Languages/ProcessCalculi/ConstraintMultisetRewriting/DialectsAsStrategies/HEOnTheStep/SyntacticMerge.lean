module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.Merge

/-!
# The record of a row hit: the two records written one after the other

HE merges a row's match into the call's record by HE's merge (`Steps.HEMergeRel`): a record with the
meaning and the names of both, holding no bare variable as a value. The two records written one
after the other (`merge`) are such a record when both are in HE's form and have a common model
(`Steps.HEMergeRel.append_of_common_model`).

* `merge`: the match's assignments and equalities, followed by the incoming ones: the record against
  which the logical merge is defined. `merge_keeps_pair`: it keeps a record of the shape
  `rest + {u = w}`, with `u` and `w` outside `rest`, in that shape.

## Controls

* `Controls.native_merge_syntactic` (positive), `Controls.native_merge_not_cycle` (negative): on the
  row match and the call's record of `DeclaredBranchGap`, HE's executable merge (`mergeBindings`) has
  exactly the two records written one after the other as its output, in either argument order, and
  the circular record is not among its outputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
namespace SyntacticMerge

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Bindings)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (LogicalMergeRel)
open Mettapedia.Languages.MeTTa.HE (BindingSourceAgreement)

/-! ## The two records written one after the other -/

/-- **The syntactic merge** of a match into the incoming record: the match's assignments and
equalities, followed by the incoming ones. It is the record against which the logical merge is
defined (`LogicalMergeRel`), and an output of HE's merge when both records are in HE's form and have
a common model. -/
def merge (matched incoming : Bindings) : Bindings :=
  ⟨matched.assignments ++ incoming.assignments, matched.equalities ++ incoming.equalities⟩

/-- The syntactic merge is a logical merge when it is satisfiable. -/
theorem merge_logical {matched incoming : Bindings}
    (satisfiable : ∃ v : String → Atom, TypeBindingSatisfied v (merge matched incoming)) :
    LogicalMergeRel matched incoming (merge matched incoming) :=
  ⟨BindingSourceAgreement.refl _, satisfiable⟩

/-- **A logical merge exists exactly when the syntactic merge is satisfiable.** -/
theorem logical_iff {matched incoming : Bindings} :
    (∃ output, LogicalMergeRel matched incoming output) ↔
      ∃ v : String → Atom, TypeBindingSatisfied v (merge matched incoming) := by
  constructor
  · rintro ⟨output, agreement, v, model⟩
    exact ⟨v, (agreement.solutions v).mp model⟩
  · intro satisfiable
    exact ⟨_, merge_logical satisfiable⟩

/-- The names of the syntactic merge are the names of both records. -/
theorem mem_merge_names (matched incoming : Bindings) (name : String) :
    name ∈ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars
        (merge matched incoming) ↔
      name ∈ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars matched ∨
        name ∈ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars incoming :=
  Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.mem_specBindingVars_append matched
    incoming name

/-- **The syntactic merge keeps a pair of names apart from everything else**: if the incoming
record is `rest + {u = w}` with `u`, `w` outside `rest`, and the match mentions neither, the merged
record is `rest' + {u = w}` with `u`, `w` outside `rest'`. Every row hit keeps this shape, up to how
HE's merge writes the record, whatever row it is a hit of. -/
theorem merge_keeps_pair {matched rest : Bindings} {u w : String}
    (matchedU : u ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars
      matched)
    (matchedW : w ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars
      matched)
    (restU : u ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars rest)
    (restW : w ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars rest) :
    merge matched (rest.addEquality u w) = (merge matched rest).addEquality u w ∧
      u ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars
        (merge matched rest) ∧
      w ∉ Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars
        (merge matched rest) := by
  refine ⟨by simp [merge, Bindings.addEquality, List.append_assoc], fun member => ?_,
    fun member => ?_⟩
  · exact ((mem_merge_names _ _ _).mp member).elim matchedU restU
  · exact ((mem_merge_names _ _ _).mp member).elim matchedW restW

/-! ## Controls -/

namespace Controls

/-- **Positive control, HE's executable merge**: for the row match and the call's record of
`DeclaredBranchGap`, HE's executable merge (`mergeBindings`) has one output, in either argument
order: the two records written one after the other. -/
theorem native_merge_syntactic :
    Mettapedia.Languages.MeTTa.HE.mergeBindings Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.rowMatch
        Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.callFrame 10 =
      [merge Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.rowMatch Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.callFrame] ∧
    Mettapedia.Languages.MeTTa.HE.mergeBindings Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.callFrame
        Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.rowMatch 10 =
      [merge Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.rowMatch Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.callFrame] := by
  constructor <;> decide +kernel

/-- **Negative control, HE's executable merge**: the circular record, a logical merge of the same
records (`DeclaredBranchGap.cycle_admitted`), is not an output of the executable merge. -/
theorem native_merge_not_cycle :
    Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.cycleFrame ∉ Mettapedia.Languages.MeTTa.HE.mergeBindings
      Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.rowMatch Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.callFrame 10 := by
  decide +kernel

end Controls

#print axioms logical_iff
#print axioms merge_keeps_pair
#print axioms Controls.native_merge_syntactic
#print axioms Controls.native_merge_not_cycle

end SyntacticMerge

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep