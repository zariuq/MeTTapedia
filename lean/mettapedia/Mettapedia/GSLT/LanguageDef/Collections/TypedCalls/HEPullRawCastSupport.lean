module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastCoordinates
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming
import Batteries.Tactic.OpenPrivate
meta import Batteries.Tactic.OpenPrivate
import all Mettapedia.Languages.MeTTa.HE.EquationFreshening

@[expose] public section

/-!
# Coordinates retained by a reached raw cast

A later private allocation cannot reinterpret an earlier request or
mismatch. The raw comparison does not invent a name outside its two
types and incoming record, even when its merged result is cyclic.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Type (TypeMatchRel)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings specBindingVars)
open QueryBindingProjection.SourceSupport (match_support merge_support)
open Mettapedia.Machines.ReadOnlyQuery (run)
open HEImportedPullApplicability (TypeSource)
open TypeReadSupply (Supply)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

theorem atom_coordinates_agree (p q : Equiv.Perm String) (live : List String) (atom : Atom)
    (known : atomVariables atom ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    renameTypeVars p atom = renameTypeVars q atom := by
  apply renameTypeVars_congr_on_typeVars
  intro name member
  exact agrees name (known (by simpa only [atomVariables_eq_typeVars] using member))

theorem binding_coordinates_agree (p q : Equiv.Perm String) (live : List String) (record : Bindings)
    (known : specBindingVars record ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    renameBindings p record = renameBindings q record := by
  obtain ⟨values,edges⟩ := record
  simp only [renameBindings,Bindings.mk.injEq]
  constructor
  · apply List.map_congr_left
    rintro ⟨key,value⟩ stored
    have support : key :: TypeSubst.typeVars value ⊆ live := by
      intro name member
      apply known
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(key,value),stored,member⟩)
    exact Prod.ext (agrees key (support List.mem_cons_self))
      (renameTypeVars_congr_on_typeVars value (fun name member => agrees name (support (List.mem_cons_of_mem _ member))))
  · apply List.map_congr_left
    rintro ⟨left,right⟩ stored
    have support : [left,right] ⊆ live := by
      intro name member
      apply known
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(left,right),stored,member⟩)
    exact Prod.ext (agrees left (support List.mem_cons_self)) (agrees right (support (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem Request.term_protected (request : Request) {term : Atom}
    (used : term ∈ request.live ++ [request.original.erase,request.expected]) :
    atomVariables term ⊆ request.typeScope := by
  intro name member
  have listed := Spec.Type.Presentation.Freshness.typeVars_mem_typeVarsList_of_mem used name
    (show name ∈ TypeSubst.typeVars term from atomVariables_eq_typeVars term ▸ member)
  simp only [Request.typeScope,invocationTypeScope,List.mem_append]
  tauto

theorem Request.original_protected (request : Request) :
    atomVariables request.original.erase ⊆ request.typeScope :=
  request.term_protected (List.mem_append_right _ List.mem_cons_self)

theorem Request.expected_protected (request : Request) :
    atomVariables request.expected ⊆ request.typeScope :=
  request.term_protected (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem Request.before_protected (request : Request) :
    specBindingVars request.before ⊆ request.typeScope := by
  intro name member
  simp only [Request.typeScope,invocationTypeScope,List.mem_append]
  tauto

theorem Request.rename_agrees (request : Request) (p q : Equiv.Perm String) (live : List String)
    (known : request.typeScope ⊆ live) (agrees : ∀ name ∈ live, p name = q name) :
    request.rename p = request.rename q := by
  have scope : request.scope.map p = request.scope.map q := by
    apply List.map_congr_left
    intro name member
    apply agrees name
    apply known
    simp only [Request.typeScope,invocationTypeScope,List.mem_append]
    tauto
  have types : request.live.map (renameTypeVars p) = request.live.map (renameTypeVars q) := by
    apply List.map_congr_left
    intro term used
    exact atom_coordinates_agree p q live term
      (fun _ member => known (request.term_protected (List.mem_append_left _ used) member)) agrees
  have subject := RawBindingReconciliation.term_rename_agrees request.original
    (fun _ member => known (request.original_protected member)) agrees
  have expected := atom_coordinates_agree p q live request.expected
    (fun _ member => known (request.expected_protected member)) agrees
  have before := binding_coordinates_agree p q live request.before
    (fun _ member => known (request.before_protected member)) agrees
  simp only [Request.rename,scope,types,subject,expected,before]

theorem raw_comparison_support {before out : Bindings} {left right : Atom}
    (matched : TypeMatchRel left right before out) :
    specBindingVars out ⊆ specBindingVars before ++ (atomVariables left ++ atomVariables right) := by
  intro name member
  cases matched with
  | structural _ _ _ _ read merged =>
    rcases (merge_support merged name).mp member with earlier | fresh
    · exact List.mem_append_left _ earlier
    · apply List.mem_append_right
      simpa only [List.mem_append,atomVariables_eq_typeVars] using (match_support read name).mp fresh
  | undefinedLeft => exact List.mem_append_left _ member
  | undefinedRight => exact List.mem_append_left _ member
  | atomLeft => exact List.mem_append_left _ member
  | atomRight => exact List.mem_append_left _ member

theorem comparison_records_supported {Inference : Type} {store : Key → Reply} {source : TypeSource Inference}
    {limits : Limits} {request : Request} {actual : Atom} {names final : Supply} {records : List Bindings}
    (found : HEPullCast.Comparison store (ports source limits request)
      request.before request.expected actual names records final) :
    records.flatMap specBindingVars ⊆ request.typeScope ++ atomVariables actual := by
  obtain ⟨_,checked,_,rfl⟩ := (comparison_exact store source limits request actual names final records).mp found
  intro name seen
  obtain ⟨record,present,mentioned⟩ := List.mem_flatMap.mp seen
  have supported := raw_comparison_support (checked.source.occurrence record present) mentioned
  rcases List.mem_append.mp supported with incoming | typing
  · exact List.mem_append_left _ (request.before_protected incoming)
  · exact (List.mem_append.mp typing).elim (fun expected => List.mem_append_left _ (request.expected_protected expected))
        (fun actual => List.mem_append_right _ actual)

def decisionNames : Decision → List String
  | .exhausted rejected => atomListVariables rejected
  | .selected (.limit diagnostic) => atomVariables diagnostic
  | .selected (.matched actual first remaining) => atomVariables actual ++ (first :: remaining).flatMap specBindingVars

theorem prepend_names (actual : Atom) (decision : Decision) :
    decisionNames (decision.prepend actual) ⊆ atomVariables actual ++ decisionNames decision := by
  cases decision with
  | selected commit => exact fun _ member => List.mem_append_right _ member
  | exhausted rest => exact fun _ member => member

def resultNames (result : Result) : List String :=
  atomVariables result.1.erase ++ specBindingVars result.2

private theorem mismatch_names (subject expected actual : Atom) :
    atomVariables (mkError subject (.badType expected actual)) =
      atomVariables subject ++ (atomVariables expected ++ atomVariables actual) := by
  simp [mkError,Atom.error,ErrorCode.toAtom,atomVariables,atomListVariables]

theorem reports_supported (request : Request) (decision : Decision) :
    (reports request decision).flatMap resultNames ⊆ request.typeScope ++ decisionNames decision := by
  intro name member
  obtain ⟨entry,offered,support⟩ := List.mem_flatMap.mp member
  cases decision with
  | exhausted types =>
    obtain ⟨actual,visited,rfl⟩ := List.mem_map.mp offered
    simp only [resultNames,Value.erase_ofAtom,mismatch_names,List.mem_append] at support
    rcases support with (subjectName | expectedName | actualName) | frameName
    · exact List.mem_append_left _ (request.original_protected subjectName)
    · exact List.mem_append_left _ (request.expected_protected expectedName)
    · apply List.mem_append_right
      simp only [decisionNames,atomListVariables_eq_flatMap]
      exact List.mem_flatMap.mpr ⟨actual,visited,actualName⟩
    · exact List.mem_append_left _ (request.before_protected frameName)
  | selected commitment =>
    cases commitment with
    | limit diagnostic =>
      obtain rfl := List.mem_singleton.mp offered
      simp only [resultNames,Value.erase_ofAtom,List.mem_append] at support
      exact support.elim (fun fromError => List.mem_append_right _ fromError)
        (fun fromRecord => List.mem_append_left _ (request.before_protected fromRecord))
    | matched actual first remaining =>
      obtain ⟨record,visited,rfl⟩ := List.mem_map.mp offered
      rcases List.mem_append.mp support with fromSubject | fromRecord
      · exact List.mem_append_left _ (request.original_protected fromSubject)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨record,visited,fromRecord⟩))

#print axioms binding_coordinates_agree
#print axioms Request.rename_agrees
#print axioms comparison_records_supported
#print axioms reports_supported

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

end
