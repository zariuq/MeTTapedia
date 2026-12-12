module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedQueryCorrespondence
-- decide reduces Nat.repr in TypeReadSupply.freeSuffix
import all Init.Data.Repr

/-!
# Separating examples for the same indexed lookup with different names

The exact branch retains a repeated variable across two stored
tokens. Its duplicate occurrences come before the flexible branch,
even though that branch was entered first in the trie. A separate
grounded hook shows why a fixed host name needs protection at entry.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 3000000

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls

open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie)
open RawBindingScopeExit (Frame names renameFrame names_renamed)
open RawBindingReconciliation (Profile structural structural_renaming evaluate newlyAssigned renameReply renameWord
  termSupport)

protected def equal (first second : Value) : Option Bool := some (first.erase == second.erase)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (equal)
protected def alphabet : Alphabet := ⟨fun _ => .unifying,[(0,.symbol "get")],equal⟩
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (alphabet)
protected def target : Value := .expression .held [.symbol "get",.var "visible",.var "visible"]
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (target)
protected def trie : Trie := .fork [(.flexible (.var "whole"),.leaf [7]),
  (.opening 3,.fork [(.literal 0 (.symbol "get"),.fork [(.flexible (.var "x"),
    .fork [(.flexible (.var "x"),.leaf [8,2,8])])])])]
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (trie)
protected def firstSupply : Supply := ⟨["visible","x#0"],0⟩
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (firstSupply)
protected def secondSupply : Supply := ⟨["visible"],19⟩
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (secondSupply)

protected def firstResult := query alphabet structural 16 trie target firstSupply
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (firstResult)
protected def secondResult := query alphabet structural 16 trie target secondSupply
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (secondResult)

protected def positions (reply : Option (List Candidate × Supply)) : Option (List Nat) :=
  reply.map (List.map Prod.fst ∘ Prod.fst)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (positions)

protected def observedNames (reply : Option (List Candidate × Supply)) : Option (List (List String)) :=
  reply.map (List.map (names ∘ Prod.snd) ∘ Prod.fst)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (observedNames)

theorem literal_spelling_equality_would_reject_two_corresponding_scans :
    positions firstResult = some [8,2,8,7] ∧ positions secondResult = some [8,2,8,7] ∧
      observedNames firstResult ≠ observedNames secondResult := by
  cbv
  decide

private theorem structuralOn : ProfileRenamingOn (Equiv.refl String) ["visible"] structural structural :=
  fun p _ => structural_renaming p
private theorem visibleFirst : ["visible"] ⊆ firstSupply.used := by simp [firstSupply]
private theorem visibleSecond : ["visible"].map (Equiv.refl String) ⊆ secondSupply.used := by simp [secondSupply]

theorem one_map_renames_the_complete_word_and_fixes_the_caller :
    ∃ (p : Equiv.Perm String) (word : List Candidate) (first second : Supply),
      p "visible" = "visible" ∧ firstResult = some (word,first) ∧
      secondResult = some (word.map (renameCandidate p),second) ∧ word.map Prod.fst = [8,2,8,7] := by
  obtain ⟨p,reached,scope,_,answer⟩ := query_related alphabet trie 16 target structuralOn visibleFirst visibleSecond
  rw [show target.rename (Equiv.refl String) = target from Value.rename_id target] at answer
  change RelatedQueryWord candidateCoordinates p reached firstResult secondResult at answer
  generalize firstEq : firstResult = a at answer
  generalize secondEq : secondResult = b at answer
  cases answer with
  | unfinished =>
    have actual := literal_spelling_equality_would_reject_two_corresponding_scans.1
    rw [firstEq] at actual
    cases actual
  | @completed word first second _ _ _ =>
    refine ⟨p,word,first,second,scope.agrees "visible" (by simp),rfl,rfl,?_⟩
    have actual := literal_spelling_equality_would_reject_two_corresponding_scans.1
    rw [firstEq] at actual
    exact Option.some.inj actual

protected def hostName : String := "alias#0"
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (hostName)
protected def fixedFrame : Frame := [newlyAssigned hostName (.symbol "host-value")]
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (fixedFrame)
protected def withHost : Profile := {structural with matchGrounded := fun _ _ => some [fixedFrame]}
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (withHost)
protected def grounded : Value := .grounded (.custom "Grounded" "uses-fixed-name")
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (grounded)
protected def anchoredTrie : Trie := .fork [(.flexible (.var "alias"),.leaf [23]),(.flexible grounded,.leaf [31])]
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (anchoredTrie)
protected def request : Value := .symbol "ask"
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (request)
protected def hostFirst : Supply := ⟨[hostName],0⟩
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (hostFirst)
protected def hostSecond : Supply := ⟨[hostName],19⟩
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (hostSecond)

private theorem profiles_use_only_the_declared_host_coordinate :
    ProfileRenamingOn (Equiv.refl String) [hostName] withHost withHost := by
  intro p agrees
  have pinned : p hostName = hostName := agrees hostName List.mem_cons_self
  refine ⟨names_renamed p,(structural_renaming p).equality,?_⟩
  intro _ _
  simp [withHost, renameReply, renameWord, renameFrame, fixedFrame, newlyAssigned, pinned,
    RawBindingScopeExit.Class.rename, Value.rename_symbol]

protected def shares (reply : Option (List Candidate × Supply)) : Option (List Nat × Bool) :=
  reply.map fun (word,_) =>
    let displayed := word.map (fun (_,frame) => (names frame).headD "")
    (word.map Prod.fst,displayed[0]? == displayed[1]?)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls (shares)

theorem hiding_a_fixed_host_name_changes_sharing_in_the_actual_query :
    shares (query alphabet withHost 16 anchoredTrie request ⟨[],0⟩) = some ([23,31],true) ∧
      shares (query alphabet withHost 16 anchoredTrie request hostFirst) = some ([23,31],false) ∧
      shares (query alphabet withHost 16 anchoredTrie request hostSecond) = some ([23,31],false) := by cbv

theorem the_grounded_query_accepts_different_supplies_on_its_declared_interface :
    ∃ p reached, p hostName = hostName ∧
      RelatedQueryWord candidateCoordinates p reached (query alphabet withHost 16 anchoredTrie request hostFirst)
        (query alphabet withHost 16 anchoredTrie request hostSecond) := by
  have first : [hostName] ⊆ hostFirst.used := by simp [hostFirst]
  have second : [hostName].map (Equiv.refl String) ⊆ hostSecond.used := by simp [hostSecond]
  obtain ⟨p,reached,scope,_,answer⟩ :=
    query_related alphabet anchoredTrie 16 request profiles_use_only_the_declared_host_coordinate first second
  rw [show request.rename (Equiv.refl String) = request from Value.rename_id request] at answer
  exact ⟨p,reached,scope.agrees hostName (List.mem_append_left _ List.mem_cons_self),answer⟩

theorem an_unfinished_comparison_is_not_an_empty_match_word :
    let noMatch := .fork [(.flexible grounded,.leaf [6])]
    let seen := run (evaluate structural 0) (prepare alphabet noMatch [request] (beginQuery firstSupply request))
    seen.answer = none ∧ seen.reads.length = 1 ∧
      positions (query alphabet structural 16 noMatch request firstSupply) = some [] := by cbv

#print axioms literal_spelling_equality_would_reject_two_corresponding_scans
#print axioms one_map_renames_the_complete_word_and_fixes_the_caller
#print axioms hiding_a_fixed_host_name_changes_sharing_in_the_actual_query
#print axioms the_grounded_query_accepts_different_supplies_on_its_declared_interface
#print axioms an_unfinished_comparison_is_not_an_empty_match_word

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.CorrespondenceControls
