module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparisonCoordinates

@[expose] public section

/-!
# Coordinates of the actual raw cast request and replies

The cast request protects its full reached record, including names
in payloads. A cast of the renamed request cannot lose a diagnostic
or an occurrence of the chosen type's matching word.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Type (renamed_badType)
open Spec.Type.Presentation.ScopeObservation (typeVarsList_renameTypeVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings specBindingVars_renameBindings renameTypeVars_perm_inverse)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HEImportedPullApplicability (TypeSource)
open HEOrderedApplicability (Inferred isTypeSearchLimit)
open TypeReadSupply (Supply)

def Request.rename (p : Equiv.Perm String) (request : Request) : Request :=
  ⟨request.scope.map p,request.live.map (renameTypeVars p),request.original.rename p,
    renameTypeVars p request.expected,renameBindings p request.before⟩

theorem Request.typeScope_renamed (p : Equiv.Perm String) (request : Request) :
    (request.rename p).typeScope = request.typeScope.map p := by
  have terms : request.live.map (renameTypeVars p) ++
        [renameTypeVars p request.original.erase,renameTypeVars p request.expected] =
      (request.live ++ [request.original.erase,request.expected]).map (renameTypeVars p) := by
    simp
  simp only [Request.typeScope, Request.rename, Value.rename_erase, invocationTypeScope, specBindingVars_renameBindings]
  rw [terms,typeVarsList_renameTypeVars]
  simp only [List.map_append]

def renameInferred (p : Equiv.Perm String) : Inferred → Inferred
  | .type value => .type (renameTypeVars p value)
  | .failure ascribed diagnostic => .failure (renameTypeVars p ascribed) (renameTypeVars p diagnostic)

private theorem search_limit_exact (diagnostic : Atom) :
    isTypeSearchLimit diagnostic = true ↔ ∃ subject tail,
      diagnostic = .expression [.symbol "Error",subject,.expression (.symbol "TypeSearchLimit" :: tail)] := by
  unfold isTypeSearchLimit
  split
  · exact ⟨fun _ => ⟨_,_,rfl⟩,fun _ => rfl⟩
  · constructor
    · intro impossible
      cases impossible
    · rintro ⟨subject,tail,rfl⟩
      simp_all

theorem search_limit_renamed (p : Equiv.Perm String) (diagnostic : Atom) :
    isTypeSearchLimit (renameTypeVars p diagnostic) = isTypeSearchLimit diagnostic := by
  rw [Bool.eq_iff_iff,search_limit_exact,search_limit_exact]
  constructor
  · rintro ⟨subject,tail,shape⟩
    refine ⟨renameTypeVars p.symm subject,tail.map (renameTypeVars p.symm),?_⟩
    simpa only [renameTypeVars_perm_inverse,renameTypeVars,List.map_cons,List.map_nil] using congrArg (renameTypeVars p.symm) shape
  · rintro ⟨subject,tail,rfl⟩
    exact ⟨renameTypeVars p subject,tail.map (renameTypeVars p),by simp only [renameTypeVars,List.map_cons,List.map_nil]⟩

def renameCommitment (p : Equiv.Perm String) : HEPullCast.Commitment Bindings → HEPullCast.Commitment Bindings
  | .matched actual first remaining => .matched (renameTypeVars p actual) (renameBindings p first) (remaining.map (renameBindings p))
  | .limit diagnostic => .limit (renameTypeVars p diagnostic)

def renameDecision (p : Equiv.Perm String) : Decision → Decision
  | .selected commitment => .selected (renameCommitment p commitment)
  | .exhausted types => .exhausted (types.map (renameTypeVars p))

theorem prepend_renamed (p : Equiv.Perm String) (actual : Atom) (decision : Decision) :
    renameDecision p (decision.prepend actual) = (renameDecision p decision).prepend (renameTypeVars p actual) := by
  cases decision <;> rfl

def renameResult (p : Equiv.Perm String) (result : Result) : Result :=
  (result.1.rename p,renameBindings p result.2)

theorem reports_renamed (p : Equiv.Perm String) (request : Request) (decision : Decision) :
    reports (request.rename p) (renameDecision p decision) = (reports request decision).map (renameResult p) := by
  cases decision with
  | selected commitment =>
    cases commitment <;> simp [renameDecision,renameCommitment,Request.rename,reports,renameResult,List.map_map,Function.comp_def,
      Value.rename_ofAtom]
  | exhausted types =>
    simp [renameDecision,Request.rename,reports,renameResult,List.map_map,Function.comp_def,
      Value.rename_ofAtom,Value.rename_erase,renamed_badType]

/-- Local cast comparison uses the actual ordered matcher and the raw
certificate checker. Replaying a reached word does not inspect any
type provider or consume a name. The validator's bound is separate
from the preserved ordered-comparison depth. -/
theorem comparison_at_enough_depth {First Second : Type} (p : Equiv.Perm String)
    {firstStore secondStore : Key → Reply} {firstSource : TypeSource First} (secondSource : TypeSource Second)
    {limits : Limits} {request : Request} {actual : Atom} {names final : Supply}
    {records : List Bindings} (otherNames : Supply)
    (found : HEPullCast.Comparison firstStore (ports firstSource limits request)
      request.before request.expected actual names records final) :
    final = names ∧ ∃ needed, ∀ sourceDepth, needed ≤ sourceDepth →
      HEPullCast.Comparison secondStore (ports secondSource ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p))
        (request.rename p).before (request.rename p).expected (renameTypeVars p actual) otherNames
        (records.map (renameBindings p)) otherNames := by
  obtain ⟨rfl,compared,checked,rfl⟩ := (comparison_exact firstStore firstSource limits request actual names final records).mp found
  obtain ⟨needed, ready⟩ := HEPullRawComparison.compared_renamed_at_enough_depth p checked
  refine ⟨rfl,needed,fun depth enough => ?_⟩
  obtain ⟨word,ran,output⟩ := ready depth enough
  exact (comparison_exact _ secondSource ⟨limits.orderedDepth,depth⟩ (request.rename p) _ _ _ _).mpr ⟨rfl,word,ran,output⟩

#print axioms Request.typeScope_renamed
#print axioms search_limit_renamed
#print axioms reports_renamed
#print axioms comparison_at_enough_depth

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

end
