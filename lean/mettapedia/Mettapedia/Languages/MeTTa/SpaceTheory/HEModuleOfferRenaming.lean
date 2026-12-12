module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEOrderedOfferRenaming

@[expose] public section

/-!
# A single name map across a space and its ordered dependencies

Every source uses the original request and the reached supply.
Later sources extend the map without reinterpreting any earlier
offer. Completion concatenates the occurrence words; a suspended
source suspends the whole read instead of contributing an empty word.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

open Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery (renameOffer)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn RelatedQueryWord)
open RawBindingReconciliation (Profile termSupport term_rename_agrees)

structure RelatedRequest (p : Equiv.Perm String) (live : List String) (first second : QueryTarget) : Prop where
  term : second.term = first.term.rename p
  output : second.output = p first.output
  termNames : termSupport first.term ⊆ live
  outputKnown : first.output ∈ live
  firstProtected : live ⊆ first.supply.used
  secondProtected : live.map p ⊆ second.supply.used

theorem RelatedRequest.withSupplies {p next : Equiv.Perm String} {live reached : List String}
    {first second : QueryTarget} {a b : Supply}
    (request : RelatedRequest p live first second) (growth : NameExtension p live next reached)
    (left : reached ⊆ a.used) (right : reached.map next ⊆ b.used) :
    RelatedRequest next reached {first with supply := a} {second with supply := b} :=
  ⟨request.term.trans (term_rename_agrees first.term request.termNames growth.agrees).symm,
    request.output.trans (growth.agrees first.output request.outputKnown).symm,
    fun _ name => growth.keeps (request.termNames name),
    growth.keeps request.outputKnown,left,right⟩

/-- A pair of readers honors an interface whenever it receives the
reached map and the protected request. -/
def ReaderRenamingOn (basis : Equiv.Perm String) (interface : List String)
    (leftProfile rightProfile : Profile) (depth : Nat) (first second : Reader) : Prop :=
  ∀ next names, NameExtension basis interface next names →
    ∀ left right, RelatedRequest next names left right →
      ∃ later reached, NameExtension next names later reached ∧
        RelatedQueryWord offerCoordinates later reached (first leftProfile depth left) (second rightProfile depth right)

theorem editedReader_renaming {p : Equiv.Perm String} {live : List String} {leftProfile rightProfile : Profile}
    (profiles : ProfileRenamingOn p live leftProfile rightProfile) (depth : Nat)
    (capabilities : IndexedSpaceEdits.Capabilities) (snapshot : IndexedSpaceEdits.Snapshot) {first second : VisitOrder}
    (orders : VisitOrderRenamingOn p live first second) :
    ReaderRenamingOn p live leftProfile rightProfile depth
      (editedReader capabilities snapshot first) (editedReader capabilities snapshot second) := by
  intro next names grew left right request
  have comparison : ProfileRenamingOn next names leftProfile rightProfile :=
    fun later same => profiles later (fun name present => (same name (grew.keeps present)).trans (grew.agrees name present))
  have ordered : VisitOrderRenamingOn next names first second :=
    fun later same => orders later (fun name present => (same name (grew.keeps present)).trans (grew.agrees name present))
  obtain ⟨later,support,growth,answer⟩ := groundingReply_related (capabilities.alphabet snapshot.directory)
    snapshot.trie depth comparison ordered left right request.term request.firstProtected request.secondProtected
  exact ⟨later,support,(NameExtension.expose next names _).trans growth,answer⟩

theorem readSources_related {basis p : Equiv.Perm String} {interface live : List String}
    {leftProfile rightProfile : Profile} {depth : Nat} {first second : List Reader}
    (sources : List.Forall₂ (ReaderRenamingOn basis interface leftProfile rightProfile depth) first second)
    (already : NameExtension basis interface p live) {left right : QueryTarget}
    (request : RelatedRequest p live left right) :
    ∃ next reached, NameExtension p live next reached ∧
      RelatedQueryWord offerCoordinates next reached (readSources leftProfile depth first left)
        (readSources rightProfile depth second right) := by
  induction sources generalizing p live left right with
  | nil =>
    exact ⟨p,live,.refl _ _,.completed (word := []) (fun _ member => by cases member)
      request.firstProtected request.secondProtected⟩
  | @cons readLeft readRight tailLeft tailRight current _ ih =>
    obtain ⟨middle,names,opened,firstAnswer⟩ := current p live already left right request
    simp only [readSources]
    generalize readLeft leftProfile depth left = a at firstAnswer ⊢
    generalize readRight rightProfile depth right = b at firstAnswer ⊢
    cases firstAnswer with
    | unfinished => exact ⟨middle,names,opened,.unfinished⟩
    | @completed word leftSupply rightSupply wordNames leftProtected rightProtected =>
      obtain ⟨next,reached,later,more⟩ := ih (already.trans opened)
        (request.withSupplies opened leftProtected rightProtected)
      refine ⟨next,reached,opened.trans later,?_⟩
      simp only [Option.bind_some]
      generalize readSources leftProfile depth tailLeft {left with supply := leftSupply} = a at more ⊢
      generalize readSources rightProfile depth tailRight {right with supply := rightSupply} = b at more ⊢
      cases more with
      | unfinished => exact .unfinished
      | @completed suffix firstSupply secondSupply suffixNames firstProtected secondProtected =>
        have same := offerCoordinates.agrees middle next names word wordNames
          (fun name member => (later.agrees name member).symm)
        change RelatedQueryWord offerCoordinates next reached (some (word ++ suffix,firstSupply))
          (some (offerCoordinates.rename middle word ++ offerCoordinates.rename next suffix,secondSupply))
        rw [same]
        change RelatedQueryWord offerCoordinates next reached (some (word ++ suffix,firstSupply))
          (some (word.map (renameOffer next) ++ suffix.map (renameOffer next),secondSupply))
        rw [← List.map_append]
        refine .completed ?_ firstProtected secondProtected
        intro name member
        change name ∈ offerSupport (word ++ suffix) at member
        rw [offerSupport, List.flatMap_append] at member
        exact (List.mem_append.mp member).elim (fun inside => later.keeps (wordNames inside)) (fun inside => suffixNames inside)

theorem moduleReader_related {p : Equiv.Perm String} {live : List String} {leftProfile rightProfile : Profile}
    {depth : Nat} {firstOwn secondOwn : Reader} {firstDependencies secondDependencies : List Reader}
    (own : ReaderRenamingOn p live leftProfile rightProfile depth firstOwn secondOwn)
    (dependencies : List.Forall₂ (ReaderRenamingOn p live leftProfile rightProfile depth) firstDependencies secondDependencies)
    {left right : QueryTarget} (request : RelatedRequest p live left right) :
    ∃ next reached, NameExtension p live next reached ∧
      RelatedQueryWord offerCoordinates next reached
        (moduleReader firstOwn firstDependencies leftProfile depth left)
        (moduleReader secondOwn secondDependencies rightProfile depth right) :=
  readSources_related (.cons own dependencies) (.refl _ _) request

#print axioms editedReader_renaming
#print axioms readSources_related
#print axioms moduleReader_related

end Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

end
