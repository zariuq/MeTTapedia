module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedQueryCorrespondence
public import Mettapedia.Languages.MeTTa.HE.RawBindingNarrowingRenaming

@[expose] public section

/-!
# What the space publishes after narrowing its indexed matches

The same map transports the ordered matches before and after
narrowing. The visit policy is part of that statement: changing only
the visit order can change the representative of an unbound class.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

open Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery (renameOffer)
open Spec.Eval.Entry (Value)
open IndexedSpaceQuery (Alphabet Candidate NameExtension OutputCoordinates candidateSupport candidateCoordinates
  renameCandidate ProfileRenamingOn RelatedQueryWord query query_related)
open IndexedQueryTrie (Trie)
open RawBindingScopeExit (Frame renameFrame)
open RawBindingReconciliation (Profile termSupport termSupport_renamed term_rename_agrees frameSupport frame_rename_agrees)
open RawBindingNarrowing (supportOrder supportOrder_visits_renamed narrow narrow_renamed project_support)

def VisitOrderRenamingOn (p : Equiv.Perm String) (live : List String) (first second : VisitOrder) : Prop :=
  ∀ next : Equiv.Perm String, (∀ name ∈ live, next name = p name) →
    ∀ (frame : Frame) (roots : List String),
      (second (renameFrame next frame) (roots.map next)).visits = (first frame roots).visits.map next

theorem supportOrder_renaming (p : Equiv.Perm String) (live : List String) :
    VisitOrderRenamingOn p live supportOrder supportOrder :=
  fun next _ => supportOrder_visits_renamed next

def offerSupport (word : List Offer) : List String := word.flatMap (frameSupport ∘ Offer.frame)

def offerCoordinates : OutputCoordinates (List Offer) where
  support := offerSupport
  rename p := List.map (renameOffer p)
  agrees p q _ word covered agrees := by
    apply List.map_congr_left
    intro offer found
    exact congrArg (Offer.mk offer.position) (frame_rename_agrees offer.frame
      (fun _ member => covered (List.mem_flatMap.mpr ⟨offer,found,member⟩)) agrees)

theorem projectIndexed_support (choose : VisitOrder) (target : QueryTarget) (candidate : Candidate) :
    frameSupport (projectIndexed choose target candidate).frame ⊆ frameSupport candidate.2 :=
  project_support candidate.2 (choose candidate.2 (termSupport target.term)).visits

private theorem projected_support (choose : VisitOrder) (target : QueryTarget) (word : List Candidate) :
    offerSupport (word.map (projectIndexed choose target)) ⊆ candidateSupport word := by
  intro name member
  obtain ⟨offer,listed,inOffer⟩ := List.mem_flatMap.mp member
  obtain ⟨candidate,found,rfl⟩ := List.mem_map.mp listed
  exact List.mem_flatMap.mpr ⟨candidate,found,projectIndexed_support choose target candidate inOffer⟩

theorem projectIndexed_renamed (p : Equiv.Perm String) (first second : VisitOrder) (left right : QueryTarget)
    (term : right.term = left.term.rename p)
    (visits : ∀ frame roots,
      (second (renameFrame p frame) (roots.map p)).visits = (first frame roots).visits.map p)
    (candidate : Candidate) :
    projectIndexed second right (renameCandidate p candidate) = renameOffer p (projectIndexed first left candidate) := by
  change Offer.mk candidate.1 (narrow (second (renameFrame p candidate.2) (termSupport right.term))) =
    Offer.mk candidate.1 (renameFrame p (narrow (first candidate.2 (termSupport left.term))))
  rw [term, termSupport_renamed]
  exact congrArg (Offer.mk candidate.1) (narrow_renamed p _ _ (visits ..))

theorem groundingReply_related (alphabet : Alphabet) (index : Trie) (depth : Nat)
    {p : Equiv.Perm String} {live : List String} {leftProfile rightProfile : Profile}
    {chooseLeft chooseRight : VisitOrder}
    (profiles : ProfileRenamingOn p live leftProfile rightProfile)
    (orders : VisitOrderRenamingOn p live chooseLeft chooseRight)
    (left right : QueryTarget) (term : right.term = left.term.rename p)
    (leftProtected : live ⊆ left.supply.used) (rightProtected : live.map p ⊆ right.supply.used) :
    ∃ next names, NameExtension p (live ++ termSupport left.term) next names ∧
      RelatedQueryWord offerCoordinates next names (groundingReply alphabet leftProfile depth index chooseLeft left)
        (groundingReply alphabet rightProfile depth index chooseRight right) := by
  obtain ⟨next,names,grew,_,paired⟩ := query_related alphabet index depth left.term profiles leftProtected rightProtected
  have still : right.term = left.term.rename next := term.trans
    (term_rename_agrees left.term (fun _ member => List.mem_append_right _ member) grew.agrees).symm
  rw [← term] at paired
  refine ⟨next,names,grew,?_⟩
  unfold groundingReply
  generalize (query alphabet leftProfile depth index left.term left.supply) = leftResult at paired ⊢
  generalize (query alphabet rightProfile depth index right.term right.supply) = rightResult at paired ⊢
  cases paired with
  | unfinished => exact .unfinished
  | @completed word first second named firstProtected secondProtected =>
    have projections :
        ((word.map (renameCandidate next)).map (projectIndexed chooseRight right)) =
          (word.map (projectIndexed chooseLeft left)).map (renameOffer next) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro candidate _
      exact projectIndexed_renamed next chooseLeft chooseRight left right still
        (orders next (fun name member => grew.agrees name (List.mem_append_left _ member))) candidate
    change RelatedQueryWord offerCoordinates next names (some (word.map (projectIndexed chooseLeft left),first))
      (some ((word.map (renameCandidate next)).map (projectIndexed chooseRight right),second))
    rw [projections]
    exact .completed (fun _ member => named (projected_support chooseLeft left word member))
      firstProtected secondProtected

#print axioms projectIndexed_renamed
#print axioms groundingReply_related

end Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

end
