module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceOpeningRenaming
public import Mettapedia.Languages.MeTTa.HE.RawTypeQueries
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryConsumerRenaming

/-!
# Extending the scope when an HE query chooses its output name

An equation, type, or subtype query introduces its own result variable.
The two actual constructors can pick different spellings. Their next
index openings start with one map extending the already exposed names;
the argument and its annotation marks are not changed by the extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember remember_old)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates (extend_fresh_name)
open EquationFreshening (atomOccurs_iff_mem_atomVariables)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Eval.Entry (Value)
open OrderedSpaceReads (QueryTarget)
open IndexedSpaceQuery (RelatedOpening beginQuery begin_related)
open HERawEquationEntry (Call)
open Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit (substitute_congr_at_occurrences)

def RelatedTargets (p : Equiv.Perm String) (live : List String) (first second : QueryTarget) : Prop :=
  ∃ next : Equiv.Perm String,
    (∀ name ∈ live, next name = p name) ∧ second.term = first.term.rename next ∧
      second.output = next first.output ∧ RelatedOpening next (first.output :: live)
        (beginQuery first.supply first.term) (beginQuery second.supply second.term)

private theorem rename_agrees (p next : Equiv.Perm String) (live : List String) (value : Value)
    (stable : ∀ name ∈ live, next name = p name) (support : atomVariables value.erase ⊆ live) :
    value.rename next = value.rename p := by
  unfold Value.rename
  apply substitute_congr_at_occurrences
  intro name occurs
  exact congrArg Value.var (stable name (support (atomOccurs_iff_mem_atomVariables.mp occurs)))

protected theorem chosen_output_related (p : Equiv.Perm String) (live : List String) (first second : QueryTarget)
    (head : String) (subject : Value) (support : atomVariables subject.erase ⊆ live)
    (leftShape : first.term = .expression .active [.symbol head,subject,.var first.output])
    (rightShape : second.term = .expression .active [.symbol head,subject.rename p,.var second.output])
    (freshLeft : first.output ∉ live) (freshRight : second.output ∉ live.map p)
    (keepLeft : first.output :: live ⊆ first.supply.used)
    (keepRight : second.output :: live.map p ⊆ second.supply.used) :
    RelatedTargets p live first second := by
  obtain ⟨next,stable,paired⟩ := extend_fresh_name p live first.output second.output freshLeft freshRight
  refine ⟨next,stable,?_,paired.symm,?_⟩
  · rw [leftShape,rightShape]
    simp only [Value.rename_expression,List.map_cons,List.map_nil,Value.rename_symbol,Value.rename_var,paired,
      rename_agrees p next live subject stable support]
  · apply begin_related keepLeft
    intro name member
    obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
    rcases List.mem_cons.mp present with rfl | earlier
    · rw [paired]
      exact keepRight List.mem_cons_self
    · rw [stable original earlier]
      exact keepRight (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨original,earlier,rfl⟩))
open Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming (chosen_output_related)

private theorem type_protected (kind : RawTypeQueries.Kind) (base : String) (subject : Atom)
    (supply : Supply) (live : List String) (keep : live ⊆ supply.used) :
    (RawTypeQueries.target kind base subject supply).output :: live ⊆
      (RawTypeQueries.target kind base subject supply).supply.used := by
  intro name member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (remember_old supply [subject] (keep earlier))

theorem type_target_related (p : Equiv.Perm String) (live : List String) (first second : Supply)
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used)
    (kind : RawTypeQueries.Kind) (base : String) (subject : Atom) (support : atomVariables subject ⊆ live) :
    RelatedTargets p live (RawTypeQueries.target kind base subject first)
      (RawTypeQueries.target kind base (renameTypeVars p subject) second) := by
  have visible : atomVariables (Value.ofAtom subject).erase ⊆ live := by simpa only [Value.erase_ofAtom] using support
  refine chosen_output_related p live _ _ kind.symbol (.ofAtom subject) visible rfl ?_ ?_ ?_
    (type_protected kind base subject first live left) (type_protected kind base _ second _ right)
  · change Value.expression .active [.symbol kind.symbol,.ofAtom (renameTypeVars p subject),.var _] =
      Value.expression .active [.symbol kind.symbol,(Value.ofAtom subject).rename p,.var _]
    rw [Value.rename_ofAtom]
    rfl
  · intro used
    exact RawTypeQueries.output_is_fresh kind base subject first (remember_old first [subject] (left used))
  · intro used
    exact RawTypeQueries.output_is_fresh kind base (renameTypeVars p subject) second
      (remember_old second [renameTypeVars p subject] (right used))

protected theorem equation_preserves_supply (call : Call) (before : Supply) :
    before.used ⊆ HERawSpaceQuery.protectedNames call before := by
  intro name member
  exact (Mettapedia.Machines.FirstAppearanceOrdinal.mem_scan _ _ name).mpr
    (.inl (List.mem_append_right _ member))
open Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming (equation_preserves_supply)

private theorem equation_protected (call : Call) (before : Supply) (live : List String) (keep : live ⊆ before.used) :
    (HERawSpaceQuery.queryTarget call before).output :: live ⊆ (HERawSpaceQuery.queryTarget call before).supply.used := by
  intro name member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (equation_preserves_supply call before (keep earlier))

theorem equation_target_related (p : Equiv.Perm String) (live : List String) (first second : Supply)
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used)
    (call : Call) (support : atomVariables call.input.erase ⊆ live) :
    RelatedTargets p live (HERawSpaceQuery.queryTarget call first) (HERawSpaceQuery.queryTarget (call.rename p) second) := by
  refine chosen_output_related p live _ _ "=" call.input support (HERawSpaceQuery.query_keeps_the_annotated_input call first)
    ?_ ?_ ?_ (equation_protected call first live left) (equation_protected (call.rename p) second _ right)
  · rw [HERawSpaceQuery.query_keeps_the_annotated_input,Call.input_renamed]
  · intro used
    exact HERawSpaceQuery.output_avoids_the_reached_scope call first (equation_preserves_supply call first (left used))
  · intro used
    exact HERawSpaceQuery.output_avoids_the_reached_scope (call.rename p) second
      (equation_preserves_supply (call.rename p) second (right used))

#print axioms type_target_related
#print axioms equation_target_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming
