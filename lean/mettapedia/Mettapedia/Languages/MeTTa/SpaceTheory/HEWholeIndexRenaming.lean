module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryScanTransport

@[expose] public section

/-!
# One evolving name map for an indexed HE lookup

A comparison service can depend on fixed host names. It must commute
with every extension that agrees on its declared interface, not merely
with the initial permutation. The traversal extends that permutation
only at actual openings, while keeping earlier read and answer words.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember_old remember_new)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie Below unpack unifyingChildren)
open RawBindingScopeExit (Frame renameFrame_nil)
open RawBindingReconciliation (Query Request Reply Profile ProfileRenaming evaluate evaluate_renamed
  ReadRenaming Transports ask ask_transports continueWith termSupport term_rename_agrees
  frameSupport wordSupport word_rename_agrees readSupport renameRead renameWord nonLooping nonLooping_renamed)

/-- Comparison stability under changes outside the declared interface. -/
def ReadRenamingOn (p : Equiv.Perm String) (live : List String) (first second : Request → Reply) : Prop :=
  ∀ next : Equiv.Perm String, (∀ name ∈ live, next name = p name) → ReadRenaming next first second

namespace ReadRenamingOn

theorem current {p : Equiv.Perm String} {live : List String} {first second : Request → Reply}
    (related : ReadRenamingOn p live first second) : ReadRenaming p first second :=
  related p (fun _ _ => rfl)

theorem extend {p q : Equiv.Perm String} {live reached : List String} {first second : Request → Reply}
    (related : ReadRenamingOn p live first second) (growth : NameExtension p live q reached) :
    ReadRenamingOn q reached first second :=
  fun next agrees => related next (fun name member =>
    (agrees name (growth.keeps member)).trans (growth.agrees name member))

end ReadRenamingOn

theorem RelatedRun.reserving {A : Type} (action : OutputCoordinates A)
    {p : Equiv.Perm String} {live : List String} {first second : Opening} {readFirst readSecond : Request → Reply}
    {before after : Query (Option A)}
    (opened : RelatedOpening p live first second)
    (transported : Transports p readFirst readSecond (Option.map (action.rename p)) before after)
    (supported : ∀ word, (run readFirst before).answer = some word →
      action.support word ⊆ (run readFirst before).reads.flatMap readSupport) :
    RelatedRun action p live (run readFirst (reserveReads before first)) (run readSecond (reserveReads after second)) := by
  rw [run_reserveReads, run_reserveReads]
  let exposed := (run readFirst before).reads.flatMap readSupport
  refine ⟨p,live ++ exposed,.expose p live exposed,?_,?_⟩
  · exact ⟨fun _ found => List.mem_append_right _ found,transported.trace.symm⟩
  have answer := transported.result
  cases obtained : (run readFirst before).answer with
  | none =>
    have missing : (run readSecond after).answer = none := by
      simpa only [obtained, Option.map_none] using answer.symm
    simp only [obtained, missing, Option.map_none]
    exact .unfinished
  | some word =>
    have found : (run readSecond after).answer = some (action.rename p word) := by
      simpa only [obtained, Option.map_some] using answer.symm
    simp only [obtained, found, Option.map_some]
    refine .completed (fun _ member => List.mem_append_right _ (supported word obtained member)) ?_
    rw [← transported.trace]
    exact reserveTrace_related opened _

private theorem reserved_ask_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    {readFirst readSecond : Request → Reply}
    (opened : RelatedOpening p live first second) (reads : ReadRenaming p readFirst readSecond)
    (request : Request) :
    RelatedRun frameCoordinates p live (run readFirst (reserveReads (ask request) first))
      (run readSecond (reserveReads (ask (request.rename p)) second)) := by
  refine RelatedRun.reserving frameCoordinates opened (ask_transports reads request) ?_
  intro word found name member
  have read : readFirst request = some word := found
  change name ∈ [(request,readFirst request)].flatMap readSupport
  rw [read]
  exact List.mem_flatMap.mpr ⟨_,List.mem_singleton.mpr rfl,List.mem_append_right _ member⟩

private theorem discardLoops_renamed (p : Equiv.Perm String) (word : List Frame) :
    discardLoops (renameWord p word) = renameWord p (discardLoops word) :=
  nonLooping_renamed p word

theorem tryStored_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    {readFirst readSecond : Request → Reply}
    (reads : ReadRenamingOn p live readFirst readSecond)
    (opened : RelatedOpening p live first second) (stored target : Value) (targetNames : termSupport target ⊆ live)
    (tailFirst tailSecond : Opening → Query (Option Scan))
    (tails : ∀ next names, NameExtension p live next names → ∀ a b, RelatedOpening next names a b →
      RelatedRun candidateCoordinates next names (run readFirst (tailFirst a)) (run readSecond (tailSecond b))) :
    RelatedRun candidateCoordinates p live (run readFirst (tryStored first stored target tailFirst))
      (run readSecond (tryStored second stored (target.rename p) tailSecond)) := by
  obtain ⟨middle,active,keeps,same,coordinated,storedPair⟩ := instantiate_related opened stored
  have openedMore : NameExtension p live middle active := ⟨keeps,same⟩
  have compares := reads.extend openedMore
  let request := Request.atoms (instantiate first stored).1 target
  let resume (tail : Opening → Query (Option Scan)) : List Frame × Opening → Query (Option Scan) :=
    fun (raw,reserved) =>
      let front := discardLoops raw
      if front.isEmpty then .pure (some ([],reserved)) else
        continueWith (tail reserved) fun (later,names) => reserveReads (mergeSuffix front later) names
  change RelatedRun candidateCoordinates p live
    (run readFirst (continueWith (reserveReads (ask request) (instantiate first stored).2) (resume tailFirst)))
    (run readSecond (continueWith
      (reserveReads (ask (.atoms (instantiate second stored).1 (target.rename p))) (instantiate second stored).2)
      (resume tailSecond)))
  rw [storedPair, ← term_rename_agrees target targetNames same]
  refine RelatedRun.fromEarlier openedMore ?_
  refine (reserved_ask_related coordinated compares.current request).thenChecked ?_
  intro next names more raw a b protectedRaw states
  have rightEnd : (discardLoops (renameWord next raw)).isEmpty = (discardLoops raw).isEmpty := by
    rw [discardLoops_renamed]
    simp only [renameWord, List.isEmpty_map]
  dsimp only [resume, frameCoordinates] at protectedRaw ⊢
  rw [rightEnd]
  by_cases empty : (discardLoops raw).isEmpty = true
  · simp only [ite_eq_left empty]
    exact RelatedRun.publish candidateCoordinates readFirst readSecond (word := [])
      (fun _ member => by cases member) states
  · simp only [ite_eq_right empty]
    refine (tails next names (openedMore.trans more) a b states).thenChecked ?_
    intro final reached further suffix c d _ statesAfter
    dsimp only [candidateCoordinates]
    have stays := word_rename_agrees raw protectedRaw further.agrees
    rw [← stays, discardLoops_renamed]
    have licensed := (compares.extend more).extend further
    exact RelatedRun.reserving candidateCoordinates statesAfter
      (mergeSuffix_transports licensed.current (discardLoops raw) suffix)
      (fun _ => mergeSuffix_support readFirst (discardLoops raw) suffix)

theorem scanBranches_related {A : Type} (items : List A) {p : Equiv.Perm String} {live : List String}
    {first second : Opening} {readFirst readSecond : Request → Reply}
    (opened : RelatedOpening p live first second) (visitFirst visitSecond : A → Opening → Query (Option Scan))
    (visits : ∀ item next names, NameExtension p live next names → ∀ a b, RelatedOpening next names a b →
      RelatedRun candidateCoordinates next names (run readFirst (visitFirst item a)) (run readSecond (visitSecond item b))) :
    RelatedRun candidateCoordinates p live (run readFirst (scanBranches items first visitFirst))
      (run readSecond (scanBranches items second visitSecond)) := by
  induction items generalizing p live first second with
  | nil =>
    exact RelatedRun.publish candidateCoordinates readFirst readSecond (word := [])
      (fun _ member => by cases member) opened
  | cons item rest ih =>
    simp only [scanBranches]
    refine (visits item p live (.refl _ _) first second opened).thenChecked ?_
    intro next names more word a b known related
    exact RelatedRun.prepend word known
      (ih related (fun item last reached growth c d opened =>
        visits item last reached (more.trans growth) c d opened))

private theorem scanStored_related {A : Type} (items : List (Value × A))
    {p : Equiv.Perm String} {live : List String} {first second : Opening} {readFirst readSecond : Request → Reply}
    (reads : ReadRenamingOn p live readFirst readSecond) (opened : RelatedOpening p live first second)
    (target : Value) (targetNames : termSupport target ⊆ live)
    (tailFirst tailSecond : A → Opening → Query (Option Scan))
    (tails : ∀ child next names, NameExtension p live next names → ∀ a b, RelatedOpening next names a b →
      RelatedRun candidateCoordinates next names (run readFirst (tailFirst child a)) (run readSecond (tailSecond child b))) :
    RelatedRun candidateCoordinates p live
      (run readFirst (scanBranches items first fun branch state => tryStored state branch.1 target (tailFirst branch.2)))
      (run readSecond (scanBranches items second fun branch state =>
        tryStored state branch.1 (target.rename p) (tailSecond branch.2))) := by
  apply scanBranches_related items opened
  intro (stored,child) next names growth a b related
  dsimp only
  rw [← term_rename_agrees target targetNames growth.agrees]
  exact tryStored_related (reads.extend growth) related stored target (fun _ member => growth.keeps (targetNames member))
    (tailFirst child) (tailSecond child)
    (fun last seen more c d states => tails child last seen (growth.trans more) c d states)

private theorem pending_rename_agrees {p q : Equiv.Perm String} {live : List String}
    (pending : List Value) (covered : pending.flatMap termSupport ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) :
    pending.map (Value.rename p) = pending.map (Value.rename q) := by
  apply List.map_congr_left
  intro term member
  exact term_rename_agrees term (fun _ present => covered (List.mem_flatMap.mpr ⟨term,member,present⟩)) agrees

private theorem afterEqual_support (target : Value) (tail : List Value) :
    (afterEqual target tail).flatMap termSupport ⊆ (target :: tail).flatMap termSupport := by
  cases target with
  | expression status children =>
    have same : termSupport (.expression status children) = children.flatMap termSupport := by
      rw [termSupport, Value.erase, atomVariables, atomListVariables_eq_flatMap, List.flatMap_map]
      rfl
    rw [afterEqual, List.flatMap_cons, List.flatMap_append, same]
  | symbol | var | grounded =>
    exact fun _ member => List.mem_append_right _ member

private theorem leaf_word_renamed (p : Equiv.Perm String) (ids : List Nat) :
    candidateCoordinates.rename p (ids.map (·,[])) = ids.map (·,[]) := by
  simp only [candidateCoordinates, List.map_map, Function.comp_def, renameCandidate, renameFrame_nil]

private theorem leaf_names_empty (ids : List Nat) : candidateSupport (ids.map (·,[])) = [] := by
  induction ids with
  | nil => rfl
  | cons head tail ih =>
    change ([] : List String) ++ candidateSupport (tail.map (·,[])) = []
    rw [List.nil_append, ih]

/-- The actual trie run, including exact branches, token expansion, and
suffix-first merges, has one common final renaming. Unfinished runs
transport their reached reads and remain unfinished. -/
theorem prepare_related (alphabet : Alphabet) (trie : Trie) (pending : List Value)
    {p : Equiv.Perm String} {live : List String} {first second : Opening} {readFirst readSecond : Request → Reply}
    (reads : ReadRenamingOn p live readFirst readSecond) (opened : RelatedOpening p live first second)
    (pendingNames : pending.flatMap termSupport ⊆ live) :
    RelatedRun candidateCoordinates p live (run readFirst (prepare alphabet trie pending first))
      (run readSecond (prepare alphabet trie (pending.map (Value.rename p)) second)) := by
  cases pending with
  | nil =>
    cases trie with
    | fork children =>
      simpa only [List.map_nil, prepare.eq_def] using
        RelatedRun.missing candidateCoordinates p live readFirst readSecond
    | leaf ids =>
      have known : candidateCoordinates.support (ids.map (·,[])) ⊆ live := by
        change candidateSupport (ids.map (·,[])) ⊆ live
        rw [leaf_names_empty]
        exact fun _ member => by cases member
      have reported := RelatedRun.publish candidateCoordinates readFirst readSecond known opened
      simpa only [List.map_nil, prepare.eq_def, leaf_word_renamed] using reported
  | cons target tail =>
    have targetNames : termSupport target ⊆ live := fun _ member => pendingNames (List.mem_append_left _ member)
    have tailNames : tail.flatMap termSupport ⊆ live := fun _ member => pendingNames (List.mem_append_right _ member)
    rw [List.map_cons, prepare.eq_def alphabet trie (target :: tail) first,
      prepare.eq_def alphabet trie (target.rename p :: tail.map (Value.rename p)) second]
    dsimp only
    rw [classify_renamed]
    by_cases stopped : terminal trie = true
    · simp only [ite_eq_left stopped]
      exact RelatedRun.publish candidateCoordinates readFirst readSecond (word := [])
        (fun _ member => by cases member) opened
    · simp only [ite_eq_right stopped]
      by_cases flexible : classify alphabet target = .unifying
      · simp only [ite_eq_left flexible]
        refine scanStored_related (unpack trie) reads opened target targetNames
          (fun child => prepare alphabet child.1 tail) (fun child => prepare alphabet child.1 (tail.map (Value.rename p))) ?_
        intro child next names growth a b related
        rw [← pending_rename_agrees tail tailNames growth.agrees]
        exact prepare_related alphabet child.1 tail (reads.extend growth) related
          (fun _ member => growth.keeps (tailNames member))
      · simp only [ite_eq_right flexible, equalBranches_renamed alphabet trie p target flexible, afterEqual_renamed]
        cases equalBranches alphabet trie target with
        | none => exact RelatedRun.missing candidateCoordinates p live readFirst readSecond
        | some choices =>
          have exactNames : (afterEqual target tail).flatMap termSupport ⊆ live :=
            fun _ member => pendingNames (afterEqual_support target tail member)
          have exactScan := scanBranches_related choices opened
            (fun child => prepare alphabet child.1 (afterEqual target tail))
            (fun child => prepare alphabet child.1 ((afterEqual target tail).map (Value.rename p)))
            (fun child next names growth a b related => by
              rw [← pending_rename_agrees _ exactNames growth.agrees]
              exact prepare_related alphabet child.1 (afterEqual target tail) (reads.extend growth) related
                (fun _ member => growth.keeps (exactNames member)))
          dsimp only
          refine exactScan.thenChecked ?_
          intro next names growth word a b known related
          apply RelatedRun.prepend word known
          rw [← term_rename_agrees target targetNames growth.agrees,
            ← pending_rename_agrees tail tailNames growth.agrees]
          refine scanStored_related (unifyingChildren trie) (reads.extend growth) related target
            (fun _ member => growth.keeps (targetNames member))
            (fun child => prepare alphabet child.1 tail)
            (fun child => prepare alphabet child.1 (tail.map (Value.rename next))) ?_
          intro child last seen further c d states
          have stableScope := growth.trans further
          rw [← pending_rename_agrees tail (fun _ member => growth.keeps (tailNames member)) further.agrees]
          exact prepare_related alphabet child.1 tail (reads.extend stableScope) states
            (fun _ member => stableScope.keeps (tailNames member))
termination_by sizeOf trie
decreasing_by all_goals exact child.2

#print axioms RelatedRun.reserving
#print axioms tryStored_related
#print axioms scanBranches_related
#print axioms prepare_related

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

end
