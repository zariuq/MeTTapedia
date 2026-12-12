module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutSupport
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleOfferRenaming

/-!
# Support of the reached call and its equation request

The continuation keeps the reduced term, range, live types, scope,
and caller frame. Their names cannot change meaning when the equation
query extends its map, even when the materialized input no longer
mentions some of them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply variables_rename)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeFreshReadEquivalence (atom_rename_presentation)
open Spec.Eval.Entry (Value)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingScopeExit (graph names renameFrame)
open RawBindingReconciliation (termSupport term_rename_agrees frameSupport frame_rename_agrees classSupport
  termSupport_renamed frameSupport_renamed)
open RawBindingReadout (frame_slots_bounded materialize_support)
open Mettapedia.Machines.FirstAppearanceOrdinal (mem_scan)
open HERawSpaceQuery (protectedNames queryTarget query_keeps_the_annotated_input output_avoids_the_reached_scope)
open IndexedSpaceQuery (NameExtension)
open OrderedSpaceReads (RelatedRequest)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming (chosen_output_related equation_preserves_supply)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

def Call.support (call : Call) : List String :=
  call.scope ++ (termSupport call.reduced ++ (atomVariables call.range ++
    (call.live.flatMap atomVariables ++ frameSupport call.frame)))

theorem Call.reduced_supported (call : Call) : termSupport call.reduced ⊆ call.support :=
  fun _ seen => List.mem_append_right _ (List.mem_append_left _ seen)

theorem Call.range_supported (call : Call) : atomVariables call.range ⊆ call.support :=
  fun _ seen => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ seen))

theorem Call.frame_supported (call : Call) : frameSupport call.frame ⊆ call.support :=
  fun _ seen => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ seen)))

theorem Call.input_supported (call : Call) : termSupport call.input ⊆ call.support :=
  materialize_support (graph call.frame) call.reduced
    (fun name slot read _ mentioned => call.frame_supported (frame_slots_bounded call.frame name slot read mentioned))
    call.reduced_supported

theorem Call.support_renamed (p : Equiv.Perm String) (call : Call) : (call.rename p).support = call.support.map p := by
  have atomNames (atom : Atom) : atomVariables (renameTypeVars p atom) = (atomVariables atom).map p := by
    rw [← atom_rename_presentation, variables_rename]
  change call.scope.map p ++ (termSupport (call.reduced.rename p) ++ (atomVariables (renameTypeVars p call.range) ++
    ((call.live.map (renameTypeVars p)).flatMap atomVariables ++ frameSupport (renameFrame p call.frame)))) =
      call.support.map p
  simp only [Call.support, List.map_append, termSupport_renamed, atomNames, List.flatMap_map,
    List.map_flatMap, frameSupport_renamed]

theorem Call.rename_agrees {p q : Equiv.Perm String} {live : List String} (call : Call)
    (covered : call.support ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    call.rename p = call.rename q := by
  have typeAgrees (atom : Atom) (used : atomVariables atom ⊆ call.support) :
      renameTypeVars p atom = renameTypeVars q atom := by
    apply renameTypeVars_congr_on_typeVars
    intro name present
    rw [← atomVariables_eq_typeVars] at present
    exact same name (covered (used present))
  have head := term_rename_agrees call.reduced
    (fun _ member => covered (call.reduced_supported member)) same
  have range := typeAgrees call.range call.range_supported
  have types : call.live.map (renameTypeVars p) = call.live.map (renameTypeVars q) := by
    apply List.map_congr_left
    intro atom selected
    apply typeAgrees atom
    intro name present
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨atom,selected,present⟩))))
  have pins : call.scope.map p = call.scope.map q :=
    List.map_congr_left fun name present => same name (covered (List.mem_append_left _ present))
  have bindings := frame_rename_agrees call.frame (fun _ member => covered (call.frame_supported member)) same
  simp only [Call.rename, head, range, types, pins, bindings]

theorem Call.support_protected (call : Call) (before : Supply) :
    call.support ⊆ protectedNames call before := by
  intro name member
  apply (mem_scan _ _ name).mpr
  have inTypes (atom : Atom) (listed : atom ∈ call.reduced.erase :: call.live ++ [call.input.erase,call.range])
      (used : name ∈ atomVariables atom) :
      name ∈ atomListVariables (call.reduced.erase :: call.live ++ [call.input.erase,call.range]) := by
    rw [atomListVariables_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨atom,listed,used⟩
  simp only [Call.support, List.mem_append] at member
  rcases member with authored | reduced | returned | inferred | bindings
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ authored))))
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (inTypes call.reduced.erase List.mem_cons_self reduced)))))
  · have inside := inTypes call.range
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) returned
    exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inside))))
  · obtain ⟨atom,listed,used⟩ := List.mem_flatMap.mp inferred
    have inside := inTypes atom (List.mem_cons_of_mem _ (List.mem_append_left _ listed)) used
    exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inside))))
  · obtain ⟨group,listed,member⟩ := List.mem_flatMap.mp bindings
    rcases List.mem_append.mp member with memberName | other
    · have inside : name ∈ names call.frame := List.mem_flatMap.mpr ⟨group,listed,memberName⟩
      exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inside)))
    · rcases List.mem_cons.mp other with representative | payload
      · exact .inr (List.mem_map.mpr ⟨group,listed,representative.symm⟩)
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨group,listed,payload⟩)))

theorem prior_names_protected (call : Call) (before : Supply) : before.used ⊆ protectedNames call before :=
  equation_preserves_supply call before

private theorem protected_request_supply (call : Call) (before : Supply) (live : List String)
    (kept : live ⊆ protectedNames call before) :
    (queryTarget call before).output :: live ⊆ (queryTarget call before).supply.used := by
  intro name member
  rcases List.mem_cons.mp member with rfl | known
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (kept known)

theorem Call.query_request_related (p : Equiv.Perm String) (live : List String) (call : Call) (first second : Supply)
    (left : live ⊆ protectedNames call first) (right : live.map p ⊆ protectedNames (call.rename p) second)
    (covered : call.support ⊆ live) :
    ∃ next, NameExtension p live next ((queryTarget call first).output :: live) ∧
      RelatedRequest next ((queryTarget call first).output :: live) (queryTarget call first)
        (queryTarget (call.rename p) second) := by
  have input : termSupport call.input ⊆ live := fun _ member => covered (call.input_supported member)
  have keptLeft := protected_request_supply call first live left
  have keptRight := protected_request_supply (call.rename p) second (live.map p) right
  have rightShape : (queryTarget (call.rename p) second).term =
      .expression .active [.symbol "=",call.input.rename p,.var (queryTarget (call.rename p) second).output] := by
    rw [query_keeps_the_annotated_input, Call.input_renamed]
  obtain ⟨next,same,target,result,_⟩ := chosen_output_related p live _ _ "=" call.input input
    (query_keeps_the_annotated_input call first) rightShape
    (fun seen => output_avoids_the_reached_scope call first (left seen))
    (fun seen => output_avoids_the_reached_scope (call.rename p) second (right seen))
    keptLeft keptRight
  refine ⟨next,⟨fun _ name => List.mem_cons_of_mem _ name,same⟩,
    ⟨target,result,?_,List.mem_cons_self,keptLeft,?_⟩⟩
  · intro name member
    rw [termSupport, query_keeps_the_annotated_input] at member
    simp only [Value.erase, List.map_cons, List.map_nil, atomVariables, atomListVariables,
      List.nil_append, List.append_nil] at member
    rcases List.mem_append.mp member with fromInput | fromOutput
    · exact List.mem_cons_of_mem _ (input fromInput)
    · cases List.mem_singleton.mp fromOutput
      exact List.mem_cons_self
  · rw [List.map_cons, ← result]
    have carried : live.map next = live.map p := List.map_congr_left same
    rw [carried]
    exact keptRight

#print axioms Call.input_supported
#print axioms Call.support_renamed
#print axioms Call.rename_agrees
#print axioms Call.support_protected
#print axioms Call.query_request_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry
