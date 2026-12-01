import Mettapedia.Languages.MeTTa.HE.IndexedSpaceOpeningRenaming
import Mettapedia.Languages.MeTTa.HE.RawReducedTypesRenaming
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryConsumerRenaming
import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryOpeningRenaming

/-!
# Controls for coherent HE query coordinates

These distinguish an unavailable comparison from a completed failure,
unchecked reduced matching from checked unification, and reopening a
stored occurrence from reusing its cached coordinates.
-/

set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 3500000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryRenamingControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program run)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingReconciliation (Profile Request structural newlyAssigned evaluate looping
  ProfileRenaming evaluate_renamed structural_renaming renameReply)
open RawBindingScopeExit (Frame renameFrame)
open IndexedSpaceQuery (Opening RelatedOpening instantiate instantiate_related)
open HEQueryOpeningRenaming (RelatedTargets type_target_related equation_target_related)

private def swap : Equiv.Perm String := Equiv.swap "x" "shifted-x"
private def fixture : Value := .expression .held [.symbol "Pair",.var "x",
  .expression .active [.var "x",.var "public"]]
private def firstOpening : Opening := ⟨[],⟨["public"],0⟩⟩
private def secondOpening : Opening := ⟨[],⟨["public","unrelated"],19⟩⟩

theorem unequal_counters_extend_one_shared_coordinate_map :
    ((instantiate firstOpening fixture).1.erase == (instantiate secondOpening fixture).1.erase) = false ∧
      ∃ p : Equiv.Perm String, p "public" = "public" ∧
        (instantiate secondOpening fixture).1 = (instantiate firstOpening fixture).1.rename p := by
  refine ⟨by cbv,?_⟩
  have related : RelatedOpening (Equiv.refl String) ["public"] firstOpening secondOpening := by
    constructor
    · simp [firstOpening]
    · simp [secondOpening]
    · simp [firstOpening]
    · rfl
  obtain ⟨next,_,_,fixed,_,same⟩ := instantiate_related related fixture
  exact ⟨next,fixed "public" (by simp),same⟩

theorem ignoring_the_opening_cache_changes_a_previously_exposed_name :
    let opened := instantiate firstOpening fixture
    (instantiate opened.2 fixture).1 = opened.1 ∧
      ((instantiate {opened.2 with cache := []} fixture).1.erase == opened.1.erase) = false := by cbv

private def unaccountedName : String :=
  instanceName firstOpening.supply.used ["following"] firstOpening.supply.next "following"
private def extraFrame : Frame := [newlyAssigned unaccountedName (.symbol "witness")]
private def speakingHook : Profile := {structural with matchGrounded := fun _ _ => some [extraFrame]}

/-- A supplied raw reply does not itself reserve the names it introduces.
This control distinguishes the profile interface from a name supply. -/
theorem an_unaccounted_hook_name_can_overlap_the_following_opening :
    evaluate speakingHook 4 (.atoms (.grounded (.custom "Grounded" "offers-name")) (.symbol "ask")) =
      some [extraFrame] ∧
    RawBindingReconciliation.Partition extraFrame ∧
    unaccountedName ∉ firstOpening.supply.used ∧
    (IndexedSpaceQuery.allocate firstOpening "following").cache.lookup "following" = some unaccountedName := by
  refine ⟨by cbv,?_,instanceName_not_mem _ _ _ _,?_⟩
  · constructor
    · simp [extraFrame,RawBindingScopeExit.names,newlyAssigned]
    · intro group listed
      have same := List.mem_singleton.mp listed
      subst group
      simp [newlyAssigned]
  · rfl

private def afterHook : Option (List Nat) :=
  let query := IndexedSpaceQuery.tryStored firstOpening (.grounded (.custom "Grounded" "offers-name"))
    (.symbol "ask") fun state =>
      let opened := IndexedSpaceQuery.allocate state "following"
      let chosen := (opened.cache.lookup "following").getD "missing"
      .pure (some ([(9,[newlyAssigned chosen (.symbol "next")])],opened))
  (run (evaluate speakingHook 14) query).answer.map fun (word,_) => word.map Prod.fst

/-- A merge against a suffix that had reused the hook's name loses the
occurrence. The actual index hands that suffix a protected supply. -/
theorem the_index_suffix_keeps_the_occurrence_after_a_grounded_reply :
    let unprotectedSuffix := [(9,[newlyAssigned unaccountedName (.symbol "next")])]
    ((run (evaluate speakingHook 14) (IndexedSpaceQuery.mergeSuffix [extraFrame] unprotectedSuffix)).answer.map
      (List.map Prod.fst)) = some [] ∧ afterHook = some [9] := by cbv

private def loopingFrame : Frame :=
  [newlyAssigned "self" (.expression .held [.symbol "F",.var "self",.var unaccountedName])]
private def loopingHook : Profile := {structural with matchGrounded := fun _ _ => some [loopingFrame]}

theorem a_discarded_reply_still_protects_its_payload_names :
    let tried := IndexedSpaceQuery.tryStored firstOpening (.grounded (.custom "Grounded" "offers-loop"))
      (.symbol "ask") (fun _ => .pure none)
    (run (evaluate loopingHook 14) tried).answer.map
      (fun (word,reached) => (word.isEmpty,reached.supply.used.contains unaccountedName,reached.supply.next)) =
        some (true,true,0) := by cbv

private def mergeFront : Frame := [newlyAssigned "z" (.grounded (.custom "Grounded" "offers-name"))]
private def mergeTail : Frame := [newlyAssigned "z" (.symbol "ask")]

private def nextSibling (reserve : Bool) : Option (List Nat × Bool) :=
  let scan := IndexedSpaceQuery.scanBranches [true,false] firstOpening fun first state =>
    if first then
      let compared := IndexedSpaceQuery.mergeSuffix [mergeFront] [(7,mergeTail)]
      if reserve then IndexedSpaceQuery.reserveReads compared state
      else Mettapedia.Machines.ReadOnlyQuery.map (Option.map (·,state)) compared
    else
      let opened := IndexedSpaceQuery.allocate state "following"
      let chosen := (opened.cache.lookup "following").getD "missing"
      .pure (some ([(8,[newlyAssigned chosen (.symbol "next")])],opened))
  (run (evaluate speakingHook 14) scan).answer.map fun (word,reached) =>
    (word.map Prod.fst, reached.cache.lookup "following" == some unaccountedName)

theorem a_merge_reply_protects_a_name_before_the_next_sibling :
    nextSibling false = some ([7,8],true) ∧ nextSibling true = some ([7,8],false) := by cbv

private def namesAcrossBranches (opening : Opening) : Option (List Nat × Bool) :=
  let scan := IndexedSpaceQuery.scanBranches [true,false] opening fun first state =>
    if first then IndexedSpaceQuery.tryStored state (.var "following") (.symbol "next")
      (fun reached => .pure (some ([(7,[])],reached)))
    else IndexedSpaceQuery.tryStored state (.grounded (.custom "Grounded" "offers-name")) (.symbol "ask")
      (fun reached => .pure (some ([(8,[])],reached)))
  (run (evaluate speakingHook 14) scan).answer.map fun (word,_) =>
    let names := word.map fun (_,frame) => (RawBindingScopeExit.names frame).headD ""
    (word.map Prod.fst,names[0]? == names[1]?)

/-- A hook may refer to a fixed host name. If that name is hidden until
after a private allocation, protection at the reply cannot undo the
collision. The shared-name pattern itself differs between the runs. -/
theorem a_fixed_host_coordinate_must_be_protected_before_its_first_conflicting_opening :
    namesAcrossBranches firstOpening = some ([7,8],true) ∧
    namesAcrossBranches secondOpening = some ([7,8],false) ∧
    namesAcrossBranches (IndexedSpaceQuery.reserve firstOpening [unaccountedName]) = some ([7,8],false) := by cbv

private def publicTypeSubject : Atom := .expression [.symbol "Tag",.var "public"]
private def authoredCall : HERawEquationEntry.Call :=
  ⟨.expression .held [.symbol "lookup",.var "public"],Atom.atomType,[],["public"],[]⟩
private theorem leftProtected : ["public"] ⊆ firstOpening.supply.used := by simp [firstOpening]
private theorem rightProtected : ["public"].map (Equiv.refl String) ⊆ secondOpening.supply.used := by simp [secondOpening]

theorem the_real_query_constructors_pair_their_distinct_fresh_outputs :
    let oldType := RawTypeQueries.target .assignment "annotation" publicTypeSubject firstOpening.supply
    let newType := RawTypeQueries.target .assignment "annotation"
      (renameTypeVars (Equiv.refl String) publicTypeSubject) secondOpening.supply
    let oldCall := HERawSpaceQuery.queryTarget authoredCall firstOpening.supply
    let newCall := HERawSpaceQuery.queryTarget (authoredCall.rename (Equiv.refl String)) secondOpening.supply
    (oldType.output == newType.output) = false ∧ RelatedTargets (Equiv.refl String) ["public"] oldType newType ∧
      (oldCall.output == newCall.output) = false ∧ RelatedTargets (Equiv.refl String) ["public"] oldCall newCall := by
  refine ⟨by cbv,?_,by cbv,?_⟩
  · exact type_target_related (Equiv.refl String) ["public"] _ _ leftProtected rightProtected
      .assignment "annotation" publicTypeSubject (by intro name member; exact member)
  · exact equation_target_related (Equiv.refl String) ["public"] _ _ leftProtected rightProtected
      authoredCall (by
        have support : atomVariables authoredCall.input.erase = ["public"] := by cbv
        rw [support]
        exact fun _ member => member)

private def unresolved : Profile := {structural with sameAtom := fun _ _ => none}
private theorem unresolved_renames : ProfileRenaming swap unresolved unresolved :=
  ⟨RawBindingScopeExit.names_renamed swap,fun _ _ => rfl,fun _ _ => rfl⟩
private def conflict : Request := .edit [newlyAssigned "x" (.symbol "old")] (.binding "x" (.symbol "new"))

theorem unavailable_comparison_and_completed_failure_remain_distinct :
    evaluate unresolved 12 (conflict.rename swap) = none ∧
      evaluate structural 12 (conflict.rename swap) = some [] := by
  constructor
  · rw [evaluate_renamed unresolved_renames 12 conflict]
    cbv
  · rw [evaluate_renamed (structural_renaming swap) 12 conflict]
    cbv

private def internal : RawReducedTypes.UndefinedObject := ⟨"rename-control"⟩
private def cyclicCaller : Frame := [newlyAssigned "y" (.expression .held [.symbol "F",.var "x"])]
private def newCaller := renameFrame swap cyclicCaller

theorem reduced_inference_keeps_the_cycle_that_unify_rejects_after_renaming :
    (RawReducedTypes.compare internal structural 20 newCaller
      (renameTypeVars swap (.var "x")) (renameTypeVars swap (.var "y"))).map (List.map looping) = some [true] ∧
    HERawUnify.capture structural newCaller ((Value.var "x").rename swap) ((Value.var "y").rename swap) 20 = some [] := by
  constructor
  · rw [show newCaller = renameFrame swap cyclicCaller from rfl,RawReducedTypes.compare_renamed internal (structural_renaming swap)]
    cbv
  · rw [show newCaller = renameFrame swap cyclicCaller from rfl,HERawUnify.capture_renamed (structural_renaming swap)]
    cbv

private def fromValue (position : Nat) (value : Value) : OrderedSpaceReads.Offer :=
  ⟨position,[newlyAssigned "out" value]⟩

private def offered : Option (List OrderedSpaceReads.Offer) :=
  some [fromValue 8 fixture,fromValue 2 (.symbol "later"),fromValue 8 fixture]

theorem captured_duplicates_keep_order_and_use_the_same_run_ordinal :
    let moved := offered.map (List.map (HERawSpaceQuery.renameOffer swap))
    (HERawSpaceQuery.capture structural 12 [] (swap "out") moved).map
        (List.map HERawSpaceQuery.Hit.position) = some [8,2,8] ∧
      HERawSpaceQuery.captureReadouts structural 12 [] (swap "out") moved .ready ["public"] (["out"].map swap) =
      HERawSpaceQuery.captureReadouts structural 12 [] "out" offered .ready ["public"] ["out"] := by
  refine ⟨by cbv,?_⟩
  have fixed : MachineReports.UpToRenaming.Fixes (↑(["public"] : List String).toFinset : Set String) swap := by
    intro name known
    have publicName : name = "public" := by simpa using known
    subst name
    cbv
  exact HERawSpaceQuery.captureReadouts_renamed (structural_renaming swap) 12 [] "out" offered .ready
    ["public"] ["out"] fixed

#print axioms unequal_counters_extend_one_shared_coordinate_map
#print axioms ignoring_the_opening_cache_changes_a_previously_exposed_name
#print axioms an_unaccounted_hook_name_can_overlap_the_following_opening
#print axioms the_index_suffix_keeps_the_occurrence_after_a_grounded_reply
#print axioms a_discarded_reply_still_protects_its_payload_names
#print axioms a_merge_reply_protects_a_name_before_the_next_sibling
#print axioms a_fixed_host_coordinate_must_be_protected_before_its_first_conflicting_opening
#print axioms the_real_query_constructors_pair_their_distinct_fresh_outputs
#print axioms unavailable_comparison_and_completed_failure_remain_distinct
#print axioms reduced_inference_keeps_the_cycle_that_unify_rejects_after_renaming
#print axioms captured_duplicates_keep_order_and_use_the_same_run_ordinal

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryRenamingControls
