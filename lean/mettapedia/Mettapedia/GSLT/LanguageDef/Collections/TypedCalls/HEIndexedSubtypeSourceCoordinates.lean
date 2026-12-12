module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorCoordinates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies
public import Mettapedia.Languages.MeTTa.HE.AtomComparisonCoordinates

/-!
# Corresponding reached spaces for the indexed HE type source

These are sufficient conditions on the actual module services and
the semantic depth policy. The indexed source uses these same
services for opening and for pulling; it does not re-freshen their
returned atoms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open TypeReadSupply (Supply)
open OrderedSpaceReads (ReaderRenamingOn)

structure RelatedViews (first second : Snapshot) : Prop where
  depth : first.comparisonDepth = second.comparisonDepth
  limit : first.limit = second.limit
  own : ∀ (p : Equiv.Perm String) (live : List String),
    ReaderRenamingOn p live first.profile second.profile first.comparisonDepth first.own second.own
  dependencies : ∀ (p : Equiv.Perm String) (live : List String),
    List.Forall₂ (ReaderRenamingOn p live first.profile second.profile first.comparisonDepth)
      (first.dependencies.map first.imports) (second.dependencies.map second.imports)

theorem RelatedViews.read {first second : Snapshot} (related : RelatedViews first second)
    (p : Equiv.Perm String) (live : List String) (kind : RawTypeQueries.Kind) (base otherBase : String)
    (subject : Atom) (a b : Supply) (known : atomVariables subject ⊆ live)
    (left : live ⊆ a.used) (right : live.map p ⊆ b.used) :
    DeclarationsRelated p live (run first.read (lookup base kind a subject)).answer
      (run second.read (lookup otherBase kind b (renameAtom p subject))).answer :=
  module_lookup_related first second related.depth related.own related.dependencies p live kind base otherBase
    subject a b known left right

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

open Mettapedia.Machines.ReadOnlyQuery (run)
open TypeReadSupply (Supply)

theorem step_family_related {First Second : Type} (firstSource : TypeSource First) (secondSource : TypeSource Second)
    (firstStore secondStore : HEImportedSymbolTypes.Key → HEImportedSymbolTypes.Value)
    (p : Equiv.Perm String) (live : List String) (word : List HEOrderedApplicability.Inferred) (a b : Supply)
    (known : (Cursor.family word).names ⊆ live) (left : live ⊆ a.used) (right : live.map p ⊆ b.used) :
    GrowingPull p live (run firstStore (step firstSource a (.family word))).answer
      (run secondStore (step secondSource b ((Cursor.family word).renameAt p b))).answer := by
  cases word with
  | nil => exact .exhausted p (fun _ _ => rfl) left right
  | cons offered rest =>
    have everything : live ++ ((Cursor.family rest).names ++ inferredNames offered) ⊆ live := by
      intro name member
      rcases List.mem_append.mp member with early | new
      · exact early
      · apply known
        simp only [Cursor.names,List.flatMap_cons,List.mem_append] at new ⊢
        exact new.symm
    exact .item p (fun _ _ => rfl) (fun _ member => left (everything member)) (by
      intro name member
      obtain ⟨prior,present,rfl⟩ := List.mem_map.mp member
      exact right (List.mem_map.mpr ⟨prior,everything present,rfl⟩))

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open HEImportedPullApplicability (Cursor GrowingOpen GrowingPull beginTypes step)
open TypeReadSupply (Supply)

abbrev indexedAt (view : HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base : String) (ground : AtomComparison.GroundEquality) (probes : Nat) :=
  indexedSource object view.profile view.comparisonDepth external base ground probes

theorem indexed_symbol_opening {first second : HEImportedRawTypes.Snapshot} (views : HEImportedRawTypes.RelatedViews first second)
    (object : RawReducedTypes.UndefinedObject) (external : RetainedTypePayloads.ExternalView)
    (base otherBase : String) (ground : AtomComparison.GroundEquality) (probes : Nat)
    (p : Equiv.Perm String) (live : List String) (subject : String) (a b : Supply)
    (left : live ⊆ a.used) (right : live.map p ⊆ b.used) :
    GrowingOpen p live
      (run first.read (beginTypes (indexedAt first object external base ground probes) a (.symbol subject))).answer
      (run second.read (beginTypes (indexedAt second object external otherBase ground probes) b (.symbol subject))).answer := by
  have limit : (first.read .searchDepth).asDepth = (second.read .searchDepth).asDepth := views.limit
  apply HEImportedPullApplicability.begin_indexed_symbol_related _ _ rfl rfl first.read second.read limit p live subject a b
  exact views.read p live .assignment base otherBase (.symbol subject) a b (by intro name found; cases found) left right

theorem indexed_cursor_pull {first second : HEImportedRawTypes.Snapshot} (views : HEImportedRawTypes.RelatedViews first second)
    (object : RawReducedTypes.UndefinedObject) (external : RetainedTypePayloads.ExternalView)
    (base otherBase : String) (ground : AtomComparison.GroundEquality) (probes : Nat)
    (p : Equiv.Perm String) (live : List String) (cursor : Cursor) (a b : Supply)
    (known : cursor.names ⊆ live) (left : live ⊆ a.used) (right : live.map p ⊆ b.used) :
    GrowingPull p live
      (run first.read (step (indexedAt first object external base ground probes) a cursor)).answer
      (run second.read (step (indexedAt second object external otherBase ground probes) b (cursor.renameAt p b))).answer := by
  cases cursor with
  | family word => exact HEImportedPullApplicability.step_family_related _ _ _ _ p live word a b known left right
  | symbolic subject limit frontier =>
    apply HEImportedPullApplicability.step_indexed_symbolic_related
      (indexedAt first object external base ground probes) (indexedAt second object external otherBase ground probes) rfl rfl rfl
      (fun p live subject a b => views.read p live .supertype base otherBase subject a b)
      (fun p l r => AtomComparison.literal_renamed p ground l r)
      (fun p l r => AtomComparison.equivalent_renamed p ground l r)
      p live subject limit frontier a b
    · exact fun _ member => known (List.mem_append_left _ member)
    · exact fun _ member => known (List.mem_append_right _ member)
    · exact left
    · exact right

#print axioms indexed_symbol_opening
#print axioms indexed_cursor_pull

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies
