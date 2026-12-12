module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWholeIndexRenaming

@[expose] public section

/-!
# The public indexed word in corresponding coordinates

The query protects the declared host interface and the target before
traversal. Its answer forgets the opening cache, but not the supply.
The comparison service and all reached read occurrences use the same
final map as the returned match word.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember_old remember_new)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie)
open RawBindingReconciliation (Profile ProfileRenaming evaluate evaluate_renamed termSupport termSupport_renamed)

def ProfileRenamingOn (p : Equiv.Perm String) (interface : List String) (first second : Profile) : Prop :=
  ∀ next : Equiv.Perm String, (∀ name ∈ interface, next name = p name) → ProfileRenaming next first second

theorem ProfileRenamingOn.atDepth {p : Equiv.Perm String} {interface : List String} {first second : Profile}
    (profiles : ProfileRenamingOn p interface first second) (depth : Nat) :
    ReadRenamingOn p interface (evaluate first depth) (evaluate second depth) :=
  fun next same => evaluate_renamed (profiles next same) depth

private theorem begin_protects_target (state : Supply) (target : Value) :
    termSupport target ⊆ (beginQuery state target).supply.used := by
  intro name member
  refine remember_new state [target.erase] ?_
  simpa only [atomListVariables, List.append_nil, termSupport] using member

theorem begin_related_with_target {p : Equiv.Perm String} {live : List String} {first second : Supply}
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used) (target : Value) :
    RelatedOpening p (live ++ termSupport target) (beginQuery first target) (beginQuery second (target.rename p)) := by
  refine ⟨?_,?_,(fun _ member => by cases member),rfl⟩
  · intro name member
    rcases List.mem_append.mp member with prior | fromTarget
    · exact remember_old first [target.erase] (left prior)
    · exact begin_protects_target first target fromTarget
  · intro name member
    rw [List.map_append, ← termSupport_renamed] at member
    rcases List.mem_append.mp member with prior | fromTarget
    · exact remember_old second [(target.rename p).erase] (right prior)
    · exact begin_protects_target second (target.rename p) fromTarget

inductive RelatedQueryWord {A : Type} (output : OutputCoordinates A) (p : Equiv.Perm String) (live : List String) :
    Option (A × Supply) → Option (A × Supply) → Prop where
  | unfinished : RelatedQueryWord output p live none none
  | completed {word : A} {first second : Supply}
      (covered : output.support word ⊆ live) (firstProtected : live ⊆ first.used)
      (secondProtected : live.map p ⊆ second.used) :
      RelatedQueryWord output p live (some (word,first)) (some (output.rename p word,second))

/-- One map extends the incoming coordinates, transports the complete
ordered read trace, and agrees on the actual returned word and its
protected names. The suspended case is not identified with no matches. -/
theorem query_related (alphabet : Alphabet) (trie : Trie) (depth : Nat) (target : Value)
    {p : Equiv.Perm String} {live : List String} {first second : Supply} {left right : Profile}
    (profiles : ProfileRenamingOn p live left right)
    (leftProtected : live ⊆ first.used) (rightProtected : live.map p ⊆ second.used) :
    ∃ next names, NameExtension p (live ++ termSupport target) next names ∧
      RelatedReads next names
        (run (evaluate left depth) (prepare alphabet trie [target] (beginQuery first target))).reads
        (run (evaluate right depth) (prepare alphabet trie [target.rename p] (beginQuery second (target.rename p)))).reads ∧
      RelatedQueryWord candidateCoordinates next names (query alphabet left depth trie target first)
        (query alphabet right depth trie (target.rename p) second) := by
  have targeted : [target].flatMap termSupport ⊆ live ++ termSupport target := by
    intro name member
    exact List.mem_append_right _ (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using member)
  obtain ⟨next,names,grew,reads,answers⟩ := prepare_related alphabet trie [target]
    ((profiles.atDepth depth).extend (.expose p live (termSupport target)))
    (begin_related_with_target leftProtected rightProtected target) targeted
  refine ⟨next,names,grew,reads,?_⟩
  unfold query
  have paired : RelatedAnswer candidateCoordinates next names
      (run (evaluate left depth) (prepare alphabet trie [target] (beginQuery first target))).answer
      (run (evaluate right depth) (prepare alphabet trie [target.rename p] (beginQuery second (target.rename p)))).answer :=
    answers
  generalize (run (evaluate left depth) (prepare alphabet trie [target] (beginQuery first target))).answer = a at paired ⊢
  generalize (run (evaluate right depth) (prepare alphabet trie [target.rename p]
    (beginQuery second (target.rename p)))).answer = b at paired ⊢
  cases paired with
  | unfinished => exact .unfinished
  | completed named openings => exact .completed named openings.firstProtected openings.secondProtected

#print axioms begin_related_with_target
#print axioms query_related

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

end
