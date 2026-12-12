module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleOfferRenaming
public import Mettapedia.Languages.MeTTa.HE.RawTypeQueryRenaming

@[expose] public section

/-!
# Reading an HE module's types in corresponding coordinates

The module read transports the offered classes in dependency order.
The type consumer reads their graphs at the same output coordinate.
Assignments and subtypes retain their different publication filters.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawTypeQueries

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery (renameOffer)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingReconciliation (Profile)
open RawBindingScopeExit (graph_reads_renamed)
open OrderedSpaceReads (Offer QueryTarget Reader RelatedRequest offerCoordinates ReaderRenamingOn moduleReader moduleReader_related)
open IndexedSpaceQuery (NameExtension RelatedQueryWord)

private theorem renamed_offers (p : Equiv.Perm String) (offers : List Offer) :
    List.Forall₂ (RenamedOffer p) offers (offers.map (renameOffer p)) := by
  induction offers with
  | nil => exact .nil
  | cons offer rest ih =>
    exact .cons ⟨rfl,graph_reads_renamed p offer.frame⟩ ih

/-- The observation is the readback word, not the layout of its binding
classes. A suspended space read cannot publish any type word. -/
theorem read_pair_related {p : Equiv.Perm String} {live : List String}
    {first second : Reader} {leftProfile rightProfile : Profile} {depth : Nat}
    (kind : Kind) {left right : QueryTarget} (output : right.output = p left.output)
    (paired : RelatedQueryWord offerCoordinates p live (first leftProfile depth left) (second rightProfile depth right)) :
    (read first leftProfile depth kind left = none ↔ read second rightProfile depth kind right = none) ∧
    ∀ types after, read first leftProfile depth kind left = some (types,after) →
      ∃ other, read second rightProfile depth kind right = some (types.map (renameTypeVars p),other) ∧
        live ⊆ after.used ∧ live.map p ⊆ other.used := by
  unfold read
  generalize first leftProfile depth left = firstOffers at paired ⊢
  generalize second rightProfile depth right = secondOffers at paired ⊢
  cases paired with
  | unfinished => simp
  | @completed offers beforeAfter otherAfter _ firstProtected secondProtected =>
    dsimp only
    refine ⟨by simp,?_⟩
    intro types after completed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj completed)
    refine ⟨otherAfter,?_,firstProtected,secondProtected⟩
    rw [output]
    exact congrArg (fun typeWord => some (typeWord,otherAfter))
      (word_renamed p kind left.output (renamed_offers p offers))

theorem read_module_related {p : Equiv.Perm String} {live : List String} {leftProfile rightProfile : Profile}
    {depth : Nat} {firstOwn secondOwn : Reader} {firstDependencies secondDependencies : List Reader}
    (own : ReaderRenamingOn p live leftProfile rightProfile depth firstOwn secondOwn)
    (dependencies : List.Forall₂ (ReaderRenamingOn p live leftProfile rightProfile depth) firstDependencies secondDependencies)
    (kind : Kind) {left right : QueryTarget} (request : RelatedRequest p live left right) :
    let first := moduleReader firstOwn firstDependencies
    let second := moduleReader secondOwn secondDependencies
    ∃ next reached, NameExtension p live next reached ∧
      (read first leftProfile depth kind left = none ↔ read second rightProfile depth kind right = none) ∧
      ∀ types after, read first leftProfile depth kind left = some (types,after) →
        ∃ other, read second rightProfile depth kind right = some (types.map (renameTypeVars next),other) ∧
          reached ⊆ after.used ∧ reached.map next ⊆ other.used := by
  obtain ⟨next,reached,growth,paired⟩ := moduleReader_related own dependencies request
  have output := request.output.trans (growth.agrees left.output request.outputKnown).symm
  exact ⟨next,reached,growth,read_pair_related kind output paired⟩

#print axioms read_pair_related
#print axioms read_module_related

end Mettapedia.Languages.MeTTa.HE.RawTypeQueries

end
