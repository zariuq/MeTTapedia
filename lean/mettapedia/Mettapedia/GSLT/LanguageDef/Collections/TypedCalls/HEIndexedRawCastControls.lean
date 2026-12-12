module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastCoordinates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls
-- Kernel cbv reduction needs Nat.repr from Init.Data.Repr.
import all Init.Data.Repr

/-!
# Casts over a live annotation and subtype index

The local annotation introduces an open variable. Both the local and
the imported subtype preserve that variable, adding new names of their
own. Exhaustion retains the three conflicting types in order; an early
match need not read either subtype. A missing import is not exhaustion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval.Entry (Value)
open IndexedSpaceQuery (NameExtension)
open HEPullRawCast
open TypeReadSupply (Supply)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (view views source subject base ground external p live first second keep_first keep_second)

protected def request : Request :=
  ⟨["only-request"],[.var "authored"],Value.ofAtom subject,.symbol "NoCompatibleType",Bindings.empty⟩
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (request)

protected def limits : Limits := ⟨12,12⟩
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)

protected def observed := (run view.read (plan source limits request 30 first)).answer
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (observed)

protected def rejected : List Atom :=
  match observed.1 with
  | .decided (.exhausted types) => types
  | _ => []
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (rejected)

protected def word := reports request (.exhausted rejected)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (word)

private theorem exhausted : observed.1 = .decided (.exhausted rejected) := by cbv

protected theorem reached_read : Read view.read source limits request first observed.2 word :=
  (read_exact view.read source limits request first observed.2 word).mpr
    ⟨30,.exhausted rejected,Prod.ext exhausted rfl,rfl⟩
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (reached_read)

protected def headName : Atom → String
  | .expression (.symbol head :: _) => head
  | _ => ""
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (headName)

protected def shared : Option String := (rejected.head?.map fun atom => (atomVariables atom).head?).getD none
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (shared)

theorem exhausted_diagnostics_keep_the_local_and_imported_types_in_order :
    rejected.map headName = ["Root","Local","Imported"] ∧ word.length = 3 :=
  ⟨by cbv,by cbv⟩

theorem the_earlier_mismatch_shares_its_variable_with_later_types :
    shared.isSome = true ∧ rejected.map (fun actual => (atomVariables actual).head?) = [shared,shared,shared] :=
  ⟨by cbv,by cbv⟩

theorem the_same_cast_reaches_an_ordered_word_with_a_grown_map :
    ∃ (q : Equiv.Perm String) (reached : List String) (depth : Nat) (final : Supply),
      NameExtension p (live ++ request.typeScope) q reached ∧ word.flatMap resultNames ⊆ reached ∧
      reached ⊆ observed.2.used ∧ reached.map q ⊆ final.used ∧
      Read view.read source ⟨limits.orderedDepth,depth⟩ (request.rename p) second final (word.map (renameResult q)) := by
  obtain ⟨q,reached,depth,final,extension,wordKept,left,right,pull⟩ :=
    indexed_symbol_cast_growing views ⟨"type-match"⟩ external base base ground 6 p live "task"
      (by cbv) keep_first keep_second reached_read
  exact ⟨q,reached,depth,final,extension,wordKept,left,right,pull depth (Nat.le_refl _)⟩

protected def accepted : HEPullCast.PlanResult Bindings → Bool
  | .decided (.selected (.matched (.expression (.symbol "Root" :: _)) _ _)) => true
  | _ => false
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (accepted)

protected def inspectedSubtype : Key × Reply → Bool
  | (.typeMatches _ .supertype _,_) => true
  | _ => false
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (inspectedSubtype)

protected def early := (run view.read (plan source limits {request with expected := .var "wanted"} 30 first))
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (early)

theorem first_compatible_type_does_not_inspect_the_subtype_suffix :
    accepted early.answer.1 = true ∧ early.reads.any inspectedSubtype = false :=
  ⟨by cbv,by cbv⟩

protected def unavailableImport : Key → Reply
  | .typeMatches (some _) .supertype _ => .typeMatches none
  | key => view.read key
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (unavailableImport)

private def unavailableImportExplicit : Key → Reply
  | .typeMatches (some _) .supertype _ => .typeMatches none
  | .typeMatches none kind demand => view.read (.typeMatches none kind demand)
  | .typeMatches (some origin) .assignment demand => view.read (.typeMatches (some origin) .assignment demand)
  | .searchDepth => view.read .searchDepth
  | .annotation key => view.read (.annotation key)
  | .localSubtypeDeclarations => view.read .localSubtypeDeclarations
  | .importedSubtypeDeclarations origin => view.read (.importedSubtypeDeclarations origin)

private theorem unavailableImport_eq_explicit : unavailableImport = unavailableImportExplicit := by
  funext key
  cases key with
  | typeMatches origin kind demand =>
    cases origin <;> cases kind <;> rfl
  | searchDepth => rfl
  | annotation _ => rfl
  | localSubtypeDeclarations => rfl
  | importedSubtypeDeclarations _ => rfl

theorem an_unavailable_later_import_does_not_publish_held_mismatches :
    (run unavailableImport (plan source limits request 30 first)).answer.1 = .unavailable := by
  rw [unavailableImport_eq_explicit]
  cbv

#print axioms exhausted_diagnostics_keep_the_local_and_imported_types_in_order
#print axioms the_earlier_mismatch_shares_its_variable_with_later_types
#print axioms the_same_cast_reaches_an_ordered_word_with_a_grown_map
#print axioms first_compatible_type_does_not_inspect_the_subtype_suffix
#print axioms an_unavailable_later_import_does_not_publish_held_mismatches

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls
