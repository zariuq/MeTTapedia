module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeRenaming
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming

/-!
# The checked range child starts from the names actually reached

The new return-check binder avoids the resumed arguments, the saved
and live scopes, and the binding frame. This is the fence in the
actual source constructor, so the map chosen for the child agrees
with the map used to decode the waiting chain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame names renameFrame)
open RawBindingReconciliation (termSupport term_rename_agrees frameSupport frameSupport_renamed classSupport)
open RawBindingNarrowing (payloadNames)

def rangeInputNames (resumed : Resumption) (original reached : List String) (frame : Frame) : List String :=
  resumed.returned :: (resumed.args.scope ++ (original ++ (reached ++ frameSupport frame)))

theorem rangeInputNames_renamed (p : Equiv.Perm String) (resumed : Resumption)
    (original reached : List String) (frame : Frame) :
    rangeInputNames (resumed.rename p) (original.map p) (reached.map p) (renameFrame p frame) =
      (rangeInputNames resumed original reached frame).map p := by
  simp only [rangeInputNames, List.map_cons, List.map_append, frameSupport_renamed, Resumption.rename, args_scope_renamed]

theorem Resumption.rename_agrees {p q : Equiv.Perm String} {live : List String} (resumed : Resumption)
    (known : resumed.returned :: resumed.args.scope ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    resumed.rename p = resumed.rename q := by
  have root := same resumed.returned (known List.mem_cons_self)
  have invocation := term_rename_agrees resumed.args.invocation
    (fun _ name => known (List.mem_cons_of_mem _ (List.mem_append_left _ name))) same
  have received := term_rename_agrees resumed.args.received
    (fun _ name => known (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ name)))) same
  have range := term_rename_agrees resumed.args.range
    (fun _ name => known (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ name))))) same
  simp only [Resumption.rename, Args.rename, root, invocation, received, range]

theorem prior_check_names_protected (before : Supply) (layout : ReturnLayout) (frame : Frame) :
    before.used ⊆ checkProtectedNames before layout frame := by
  intro name member
  apply (mem_protectRepresentatives ..).mpr
  exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ member))

theorem rangeInputNames_protected (before : Supply) (resumed : Resumption) (original reached : List String) (frame : Frame) :
    rangeInputNames resumed original reached frame ⊆ checkProtectedNames before (resumed.layout original reached) frame := by
  intro name member
  apply (mem_protectRepresentatives ..).mpr
  simp only [rangeInputNames, List.mem_cons, List.mem_append] at member
  rcases member with returned | argument | saved | live | bindings
  · exact .inl (List.mem_cons.mpr (.inl returned))
  · apply Or.inl
    simp only [Resumption.layout, List.mem_cons, List.mem_append]
    tauto
  · apply Or.inl
    simp only [Resumption.layout, List.mem_cons, List.mem_append]
    tauto
  · apply Or.inl
    simp only [Resumption.layout, List.mem_cons, List.mem_append]
    tauto
  · obtain ⟨group,present,mentioned⟩ := List.mem_flatMap.mp bindings
    rcases List.mem_append.mp mentioned with bound | representativeOrPayload
    · have kept : name ∈ names frame := List.mem_flatMap.mpr ⟨group,present,bound⟩
      apply Or.inl
      simp only [List.mem_cons, List.mem_append]
      tauto
    · rcases List.mem_cons.mp representativeOrPayload with representative | payload
      · exact .inr (List.mem_map.mpr ⟨group,present,representative.symm⟩)
      · have retained : name ∈ group.payload.toList.flatMap (fun value => atomVariables value.erase) := by
          cases stored : group.payload with
          | none => simp [payloadNames, stored] at payload
          | some value => simpa [payloadNames, stored, termSupport] using payload
        have kept : name ∈ frame.flatMap (fun group => group.payload.toList.flatMap (fun value => atomVariables value.erase)) :=
          List.mem_flatMap.mpr ⟨group,present,retained⟩
        apply Or.inl
        simp only [List.mem_cons, List.mem_append]
        tauto

#print axioms Resumption.rename_agrees
#print axioms rangeInputNames_protected

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open HELiveRawReturns (Site Session)
open HERawRangeContinuation (Resumption ReturnLayout ReturnAction rangeInputNames rangeInputNames_renamed rangeInputNames_protected
  prior_check_names_protected allocateCheck allocateCheck_related layout_renamed shortcut_renamed shortcutWord_renamed
  checkedChild_renamed checkedWord_renamed rangeMettaDepth reachedReadback reachedReadback_renamed reached_readback_exact
  resumeResumption)
open HERawFunctionFrames (Chain)
open Spec.Eval.Entry (Value)
open IndexedSpaceQuery (NameExtension)
open RawBindingScopeExit (Frame renameFrame)
open RawBindingReconciliation (frame_rename_agrees)

theorem prepareRangeCheck_related {Context World Parent : Type} (p : Equiv.Perm String) (live : List String)
    (first second : Session World Parent) (left : live ⊆ first.names.used) (right : live.map p ⊆ second.names.used)
    (leftSite rightSite : Site Context Parent)
    (depth : first.parentSourceDepth leftSite.parent = second.parentSourceDepth rightSite.parent)
    (resumed : Resumption) (original reached : List String) (frame : Frame) :
    let layout := resumed.layout original reached
    let saved := live ++ rangeInputNames resumed original reached frame
    let names := (allocateCheck first.names layout frame).binder :: saved
    let leftResult := prepareRangeCheck leftSite resumed layout frame first
    let rightResult := prepareRangeCheck rightSite (resumed.rename p)
      ((resumed.rename p).layout (original.map p) (reached.map p)) (renameFrame p frame) second
    ∃ next, NameExtension p saved next names ∧ rightResult.1 = leftResult.1.rename next ∧
      renameFrame next frame = renameFrame p frame ∧
      names ⊆ leftResult.2.names.used ∧ names.map next ⊆ rightResult.2.names.used := by
  dsimp only
  let leftLayout := resumed.layout original reached
  let rightLayout := (resumed.rename p).layout (original.map p) (reached.map p)
  let keepNames := live ++ rangeInputNames resumed original reached frame
  have protectedLeft : keepNames ⊆ HERawRangeContinuation.checkProtectedNames first.names leftLayout frame := by
    intro name member
    exact (List.mem_append.mp member).elim (fun old => prior_check_names_protected first.names leftLayout frame (left old))
      (fun found => rangeInputNames_protected first.names resumed original reached frame found)
  have protectedRight : keepNames.map p ⊆
      HERawRangeContinuation.checkProtectedNames second.names rightLayout (renameFrame p frame) := by
    intro name member
    change name ∈ (live ++ rangeInputNames resumed original reached frame).map p at member
    rw [List.map_append, ← rangeInputNames_renamed] at member
    exact (List.mem_append.mp member).elim (fun old => prior_check_names_protected second.names rightLayout _ (right old))
      (fun found => rangeInputNames_protected second.names (resumed.rename p) (original.map p) (reached.map p) _ found)
  let a := allocateCheck first.names leftLayout frame
  let b := allocateCheck second.names rightLayout (renameFrame p frame)
  obtain ⟨next,growth,binder,firstNames,secondNames⟩ :=
    allocateCheck_related p keepNames first.names second.names leftLayout rightLayout frame (renameFrame p frame)
      protectedLeft protectedRight
  have stayed (name : String) (member : name ∈ rangeInputNames resumed original reached frame) : next name = p name :=
    growth.agrees name (List.mem_append_right _ member)
  have argsSame : resumed.rename next = resumed.rename p := by
    refine resumed.rename_agrees ?_ growth.agrees
    intro name member
    apply List.mem_append_right _
    rcases List.mem_cons.mp member with returned | used
    · exact List.mem_cons.mpr (.inl returned)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ used)
  have savedSame : original.map next = original.map p :=
    List.map_congr_left fun name member => stayed name
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ member)))
  have liveSame : reached.map next = reached.map p :=
    List.map_congr_left fun name member => stayed name
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member))))
  have frameSame : renameFrame next frame = renameFrame p frame :=
    frame_rename_agrees frame
      (fun _ member => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ member))))) growth.agrees
  have layoutSame : leftLayout.rename next = rightLayout := by
    rw [← layout_renamed next resumed original reached, argsSame, savedSame, liveSame]
  refine ⟨next,growth,?_,frameSame,firstNames,secondNames⟩
  change PendingRange.mk (resumed.rename p).args
      (rightLayout.checkedChild (resumed.rename p).args b.binder).scope
      ((second.parentSourceDepth rightSite.parent).map rangeMettaDepth)
      (rightLayout.checkedWord (resumed.rename p).args b.binder) =
    PendingRange.mk (resumed.args.rename next)
      ((leftLayout.checkedChild resumed.args a.binder).scope.map next)
      ((first.parentSourceDepth leftSite.parent).map rangeMettaDepth)
      ((leftLayout.checkedWord resumed.args a.binder).map (ReturnAction.rename next))
  rw [← argsSame, ← layoutSame, ← binder, ← depth]
  simp only [Resumption.rename, checkedChild_renamed, Chain.rename, checkedWord_renamed]
  rfl

theorem prepareRange_related {Context World Parent : Type} (p : Equiv.Perm String) (live : List String)
    (first second : Session World Parent) (left : live ⊆ first.names.used) (right : live.map p ⊆ second.names.used)
    (leftSite rightSite : Site Context Parent) (firstDemand secondDemand : ReturnDemand)
    (depth : first.parentSourceDepth leftSite.parent = second.parentSourceDepth rightSite.parent)
    (resumed : Resumption) (original reached : List String) (frame : Frame) :
    let leftResult := prepareRange leftSite firstDemand resumed (resumed.layout original reached) frame first
    let rightResult := prepareRange rightSite secondDemand (resumed.rename p)
      ((resumed.rename p).layout (original.map p) (reached.map p)) (renameFrame p frame) second
    ∃ next names, NameExtension p (live ++ rangeInputNames resumed original reached frame) next names ∧
      RelatedRangeWork next leftSite rightSite firstDemand secondDemand leftResult.1 rightResult.1 ∧
      (resumed.args.shortcut = none → names ⊆ leftResult.2.names.used ∧ names.map next ⊆ rightResult.2.names.used) := by
  dsimp only
  let leftLayout := resumed.layout original reached
  let rightLayout := (resumed.rename p).layout (original.map p) (reached.map p)
  let keepNames := live ++ rangeInputNames resumed original reached frame
  have moved : rightLayout = leftLayout.rename p := layout_renamed p resumed original reached
  cases chose : resumed.args.shortcut with
  | some value =>
    have other : (resumed.rename p).args.shortcut = some (value.rename p) := by
      simp only [Resumption.rename, shortcut_renamed, chose, Option.map_some]
    refine ⟨p,keepNames,.refl _ _,?_,?_⟩
    · rw [prepare_stopped_range chose, prepare_stopped_range other]
      change RelatedRangeWork p leftSite rightSite firstDemand secondDemand
        (.rangeReadback leftSite leftLayout.shortcutWord value frame)
        (.rangeReadback rightSite rightLayout.shortcutWord (value.rename p) (renameFrame p frame))
      rw [moved, shortcutWord_renamed]
      exact .readback _ _ _
    · intro contradiction
      cases contradiction
  | none =>
    have other : (resumed.rename p).args.shortcut = none := by
      simp only [Resumption.rename, shortcut_renamed, chose, Option.map_none]
    obtain ⟨next,growth,nextWork,frameSame,firstNames,secondNames⟩ :=
      prepareRangeCheck_related p live first second left right leftSite rightSite depth resumed original reached frame
    refine ⟨next,_,growth,?_,?_⟩
    · rw [prepare_checked_range chose, prepare_checked_range other]
      dsimp only
      rw [nextWork, ← frameSame]
      exact .checked _ _
    · intro _
      rw [prepare_checked_range chose, prepare_checked_range other]
      exact ⟨firstNames,secondNames⟩

/-- Match the actual resume: an absent address, malformed template or
wrong named space remains unavailable. Only a reached checked child
extends the map with another binder. -/
theorem resumeRange_related {Context World Parent : Type} (p : Equiv.Perm String) (live : List String)
    (env : Environment Context World) (first second : Session World Parent)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p))
    (leftSite rightSite : Site Context Parent) (firstDemand secondDemand : ReturnDemand)
    (space : env.services.contextPayload leftSite.typeContext = env.services.contextPayload rightSite.typeContext)
    (depth : first.parentSourceDepth leftSite.parent = second.parentSourceDepth rightSite.parent)
    (saved : Chain) (address : Nat) (value : Value) (frame : Frame) :
    let left := resumeRange env leftSite firstDemand saved address value frame first
    let right := resumeRange env rightSite secondDemand (saved.rename p) address (value.rename p) (renameFrame p frame) second
    (left = none ∧ right = none) ∨
      ∃ (resumed : Resumption) (reached : List String) (next : Equiv.Perm String) (names : List String)
        (a b : Work Context Parent × Session World Parent),
        first.sharedScopes[address]? = some reached ∧ resumeResumption saved value = some resumed ∧
        left = some a ∧ right = some b ∧
        NameExtension p (live ++ rangeInputNames resumed saved.scope reached frame) next names ∧
        RelatedRangeWork next leftSite rightSite firstDemand secondDemand a.1 b.1 ∧
        (resumed.args.shortcut = none → names ⊆ a.2.names.used ∧ names.map next ⊆ b.2.names.used) := by
  dsimp only
  have moved : reachedReadback (saved.rename p) second.sharedScopes address (value.rename p) =
      (reachedReadback saved first.sharedScopes address value).map
        (fun (resume,layout) => (resume.rename p,layout.rename p)) := by
    rw [scopes, reachedReadback_renamed]
  cases found : reachedReadback saved first.sharedScopes address value with
  | none => exact .inl ⟨by simp [resumeRange,found],by simp [resumeRange,moved,found]⟩
  | some pair =>
    obtain ⟨resumed,layout⟩ := pair
    have movedRead : reachedReadback (saved.rename p) second.sharedScopes address (value.rename p) =
        some (resumed.rename p,layout.rename p) := by
      simpa only [found, Option.map_some] using moved
    by_cases named : resumed.args.space = env.services.contextPayload leftSite.typeContext
    · obtain ⟨reached,available,decoded,original⟩ := reached_readback_exact.mp found
      have selected : (resumed.rename p).args.space = env.services.contextPayload rightSite.typeContext :=
        named.trans space
      let a := prepareRange leftSite firstDemand resumed (resumed.layout saved.scope reached) frame first
      let b := prepareRange rightSite secondDemand (resumed.rename p)
        ((resumed.rename p).layout (saved.scope.map p) (reached.map p)) (renameFrame p frame) second
      obtain ⟨next,names,growth,prepared,keptNames⟩ :=
        prepareRange_related p live first second leftNames rightNames leftSite rightSite firstDemand secondDemand
          depth resumed saved.scope reached frame
      refine .inr ⟨resumed,reached,next,names,a,b,available,decoded,?_,?_,growth,prepared,keptNames⟩
      · unfold resumeRange
        rw [found]
        change (if resumed.args.space = env.services.contextPayload leftSite.typeContext then
          some (prepareRange leftSite firstDemand resumed layout frame first) else none) = some a
        rw [ite_eq_left named, original]
      · unfold resumeRange
        rw [movedRead]
        change (if (resumed.rename p).args.space = env.services.contextPayload rightSite.typeContext then
          some (prepareRange rightSite secondDemand (resumed.rename p) (layout.rename p) (renameFrame p frame) second)
          else none) = some b
        rw [ite_eq_left selected, original, ← layout_renamed]
    · have unselected :
          (resumed.rename p).args.space ≠ env.services.contextPayload rightSite.typeContext :=
        fun same => named (same.trans space.symm)
      exact .inl ⟨by simp [resumeRange,found,named],by simp [resumeRange,movedRead,unselected]⟩

#print axioms prepareRangeCheck_related
#print axioms prepareRange_related
#print axioms resumeRange_related

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (SourceStep)
open Spec.Eval.Completed (Policy)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Reply Readback renameReturned)

/-- Renaming the reached readback changes neither its waiting jobs nor
the reports already published at that point. -/
theorem renamed_range_readback_at_suffix {Context World Parent : Type} [DecidableEq Parent]
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {before : Session World Parent}
    {word : List ReturnAction} {source result : Reply}
    (p : Equiv.Perm String) (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer))
    (reports : List Answer) (read : Readback word source result) :
    Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
      ⟨before,waiting ++ [.ordinary (.rangeReadback site (word.map (ReturnAction.rename p))
        (renameReturned p source).1 (renameReturned p source).2)],reports⟩
      ⟨before,waiting ++ [.ordinary (.returnValue site (renameReturned p result).1 (renameReturned p result).2)],reports⟩ :=
  range_readback_at_suffix waiting reports (read.renamed p)

#print axioms renamed_range_readback_at_suffix

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
