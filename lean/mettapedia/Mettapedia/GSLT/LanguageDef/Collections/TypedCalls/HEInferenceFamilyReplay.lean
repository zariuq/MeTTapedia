module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilyWords
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies

@[expose] public section

/-!
# Replaying completed recursive inference with more comparison coverage

Recursive children and application branches preserve their complete
ordered words. At a fixed source view their enclosing observation
preserves the read trace and the reached fresh-name supply as well.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open HEOrderedApplicability (Inferred)
open TypeReadSupply (Supply)

namespace HEInferenceFamilies

theorem visitChildren_completed_replay {Key Reply : Type} (store : Key → Reply)
    (older newer : Supply → Atom → Program Key Reply Answer) (pending : List Atom) (supply : Supply)
    (covered : ∀ child ∈ pending, ∀ before family,
      (run store (older before child)).answer.1 = some family →
        run store (newer before child) = run store (older before child))
    {word : List ChildFamily} (completed : (run store (visitChildren older pending supply)).answer.1 = some word) :
    run store (visitChildren newer pending supply) = run store (visitChildren older pending supply) := by
  induction pending generalizing supply word with
  | nil => rfl
  | cons child later ih =>
    simp only [visitChildren,run_bind] at completed ⊢
    cases heard : (run store (older supply child)).answer.1 with
    | none => simp [heard,run] at completed
    | some family =>
      simp only [heard,run_map] at completed
      obtain ⟨_,rest,_⟩ := Option.map_eq_some_iff.mp completed
      have first := covered child List.mem_cons_self supply family heard
      have restEqual := ih (run store (older supply child)).answer.2
        (fun atom found => covered atom (List.mem_cons_of_mem _ found)) rest
      simp only [first,heard,run_map,restEqual]

theorem infer_completed_replay {Key Reply Presentation : Type} (store : Key → Reply)
    (source : SourceReads Key Reply) {older newer : Matcher Presentation} (coverage : older.Extends newer)
    (height : Nat) (supply : Supply) (subject : Atom) {word : List Inferred}
    (completed : (run store (infer source older height supply subject)).answer.1 = some word) :
    run store (infer source newer height supply subject) = run store (infer source older height supply subject) := by
  induction height generalizing supply subject word with
  | zero => rfl
  | succ height ih =>
    cases subject with
    | symbol | var | grounded => rfl
    | expression args =>
      cases args with
      | nil => rfl
      | cons head args =>
        simp only [infer,run_bind] at completed ⊢
        cases first : (run store (infer source older height supply head)).answer.1 with
        | none => simp [first,run] at completed
        | some heads =>
          simp only [first,run_bind] at completed
          let atHead := (run store (infer source older height supply head)).answer.2
          let oldChildren := run store (visitChildren (infer source older height) args atHead)
          change (run store (match oldChildren.answer.1 with
            | none => .pure (none,oldChildren.answer.2)
            | some words => expressionTypes source older (.expression (head :: args)) heads words oldChildren.answer.2)).answer.1 =
              some word at completed
          cases childrenDone : oldChildren.answer.1 with
          | none => simp [childrenDone,run] at completed
          | some children =>
            simp only [childrenDone] at completed
            have sameHead := ih supply head first
            have childrenKeep : (run store (visitChildren (infer source older height) args atHead)).answer.1 = some children :=
              childrenDone
            have sameChildren := visitChildren_completed_replay store (infer source older height)
              (infer source newer height) args atHead (fun child _ before _ proof => ih before child proof) childrenKeep
            have sameBody := expressionTypes_completed_replay store source coverage (.expression (head :: args))
              heads children oldChildren.answer.2 completed
            dsimp only [atHead,oldChildren] at sameChildren childrenKeep sameBody
            simp only [sameHead,first,run_bind,sameChildren,childrenKeep,sameBody]

#print axioms visitChildren_completed_replay
#print axioms infer_completed_replay

end HEInferenceFamilies

namespace HEImportedPullApplicability

theorem completed_family_replays {Presentation : Type} (store : HEImportedSymbolTypes.Key → HEImportedSymbolTypes.Value)
    (source : TypeSource Presentation) (extended : HEInferenceFamilies.Matcher Presentation)
    (coverage : source.matcher.Extends extended) (supply : Supply) (subject : Atom) {word : List Inferred}
    (completed : (run store (completeTypes source supply subject)).answer.1 = some word) :
    run store (completeTypes {source with matcher := extended} supply subject) =
      run store (completeTypes source supply subject) := by
  simp only [completeTypes,run_map] at completed ⊢
  obtain ⟨_,inferred,_⟩ := Option.map_eq_some_iff.mp completed
  have sameReads : inferenceReads {source with matcher := extended} = inferenceReads source := rfl
  rw [sameReads, HEInferenceFamilies.infer_completed_replay store (inferenceReads source) coverage
    (HEInferenceFamilies.syntaxHeight subject) supply subject inferred]

#print axioms completed_family_replays

end HEImportedPullApplicability

namespace HERawInferenceFamilies

theorem more_comparison_depth_extends (object : RawReducedTypes.UndefinedObject) (base : RawBindingReconciliation.Profile)
    (depth extra : Nat) : (matcher object base depth).Extends (matcher object base (depth + extra)) :=
  ⟨rfl,rfl,fun _ _ _ _ completed => RawReducedTypes.completed_stable completed extra⟩

theorem completed_imported_family_replays (object : RawReducedTypes.UndefinedObject) (base : RawBindingReconciliation.Profile)
    (depth extra : Nat) (external : RetainedTypePayloads.ExternalView) (fresh : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (view : HEImportedSymbolTypes.Snapshot) (supply : Supply) (subject : Atom) {word : List Inferred}
    (completed : (run view.read (HEImportedPullApplicability.completeTypes
      (source object base depth external fresh alpha probes) supply subject)).answer.1 = some word) :
    run view.read (HEImportedPullApplicability.completeTypes (source object base (depth + extra) external fresh alpha probes) supply subject) =
    run view.read (HEImportedPullApplicability.completeTypes (source object base depth external fresh alpha probes) supply subject) :=
  HEImportedPullApplicability.completed_family_replays view.read (source object base depth external fresh alpha probes) _
    (more_comparison_depth_extends object base depth extra) supply subject completed

#print axioms more_comparison_depth_extends
#print axioms completed_imported_family_replays

end HERawInferenceFamilies

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

end
