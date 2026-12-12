module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastSupport
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeSourceCoordinates

/-!
# A raw cast retains the coordinates of earlier observations

New type pulls extend the scope, but do not change the already issued
request. Each proved mismatch extends the retained scope before the
next pull. Exhaustion can then report those mismatches in order under
one final map. A completed positive comparison still commits to that
type's full matching word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Bindings.ScopeObservation (renameBindings specBindingVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open HEImportedPullApplicability (Cursor TypeSource GrowingPull GrowingOpen inferredNames step)
open HEOrderedApplicability (Inferred)
open HEPullApplicability (Pull)
open IndexedSpaceQuery (NameExtension)
open TypeReadSupply (Supply)

def GrowingTypeService {First Second : Type} (firstStore secondStore : Key → Reply)
    (firstSource : TypeSource First) (secondSource : TypeSource Second) : Prop :=
  ∀ (p : Equiv.Perm String) (live : List String) (cursor : Cursor) (first second : Supply),
    cursor.names ⊆ live → live ⊆ first.used → live.map p ⊆ second.used →
    GrowingPull p live (run firstStore (step firstSource first cursor)).answer
      (run secondStore (step secondSource second (cursor.renameAt p second))).answer

private abbrev reachedNames (live : List String) (cursor : Cursor) (offer : Inferred) : List String :=
  live ++ (cursor.names ++ inferredNames offer)

private theorem cursor_kept (live : List String) (cursor : Cursor) (offer : Inferred) :
    cursor.names ⊆ reachedNames live cursor offer :=
  fun _ member => List.mem_append_right _ (List.mem_append_left _ member)

private theorem offer_kept (live : List String) (cursor : Cursor) (offer : Inferred) :
    inferredNames offer ⊆ reachedNames live cursor offer :=
  fun _ member => List.mem_append_right _ (List.mem_append_right _ member)

private theorem growing_item {p : Equiv.Perm String} {live : List String}
    {first second : Pull Inferred Cursor × Supply} {offer : Inferred} {cursor : Cursor} {after : Supply}
    (pair : GrowingPull p live first second) (item : first = (.item offer cursor,after)) :
    ∃ (q : Equiv.Perm String) (later : Supply), NameExtension p live q (reachedNames live cursor offer) ∧
      reachedNames live cursor offer ⊆ after.used ∧ (reachedNames live cursor offer).map q ⊆ later.used ∧
      second = (.item (renameInferred q offer) (cursor.renameAt q later),later) := by
  rw [item] at pair
  cases pair with
  | item q agrees left right =>
    exact ⟨q,_,⟨fun _ member => List.mem_append_left _ member,agrees⟩,left,right,rfl⟩

private theorem growing_end {p : Equiv.Perm String} {live : List String}
    {first second : Pull Inferred Cursor × Supply} {after : Supply}
    (pair : GrowingPull p live first second) (ended : first = (.endOfStream,after)) :
    ∃ (q : Equiv.Perm String) (later : Supply), NameExtension p live q live ∧
      live ⊆ after.used ∧ live.map q ⊆ later.used ∧ second = (.endOfStream,later) := by
  rw [ended] at pair
  cases pair with
  | exhausted q agrees left right => exact ⟨q,_,⟨fun _ member => member,agrees⟩,left,right,rfl⟩

private theorem service_pull {First Second : Type} {firstStore secondStore : Key → Reply}
    {firstSource : TypeSource First} {secondSource : TypeSource Second}
    (service : GrowingTypeService firstStore secondStore firstSource secondSource) (limits otherLimits : Limits)
    (request : Request) (p : Equiv.Perm String) (live : List String) (cursor : Cursor) (names otherNames : Supply)
    (known : cursor.names ⊆ live) (first : live ⊆ names.used) (second : live.map p ⊆ otherNames.used) :
    GrowingPull p live
      (run firstStore ((ports firstSource limits request).pullType names cursor)).answer
      (run secondStore ((ports secondSource otherLimits (request.rename p)).pullType otherNames
        (cursor.renameAt p otherNames))).answer :=
  service p live cursor names otherNames known first second

theorem walk_replay_growing {First Second : Type} {firstStore secondStore : Key → Reply}
    {firstSource : TypeSource First} {secondSource : TypeSource Second}
    (service : GrowingTypeService firstStore secondStore firstSource secondSource)
    {limits : Limits} {request : Request} {names cursor decision final}
    (trace : HEPullCast.Walk firstStore (ports firstSource limits request) request.before request.expected
      names cursor decision final) :
    ∀ (p : Equiv.Perm String) (live : List String) (otherNames : Supply), request.typeScope ⊆ live →
      cursor.names ⊆ live → live ⊆ names.used → live.map p ⊆ otherNames.used →
      ∃ (q : Equiv.Perm String) (reached : List String) (bound : Nat) (otherFinal : Supply),
        NameExtension p live q reached ∧ decisionNames decision ⊆ reached ∧ reached ⊆ final.used ∧
        reached.map q ⊆ otherFinal.used ∧
        ∀ sourceDepth, bound ≤ sourceDepth →
          HEPullCast.Walk secondStore (ports secondSource ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p))
            (request.rename p).before (request.rename p).expected otherNames (cursor.renameAt p otherNames)
            (renameDecision q decision) otherFinal := by
  induction trace with
  | @exhausted names cursor reached ended =>
    intro p live otherNames _ known left right
    obtain ⟨q,otherFinal,growth,ready,paired,returned⟩ := growing_end
      (service_pull service limits ⟨limits.orderedDepth,0⟩ request p live cursor names otherNames known left right) ended
    exact ⟨q,live,0,otherFinal,growth,(fun _ member => by cases member),ready,paired,fun _ _ => .exhausted returned⟩
  | @invalid names cursor reached ascribed diagnostic later decision final offered invalid _ ih =>
    intro p live otherNames requestKnown known left right
    obtain ⟨mid,otherReached,firstGrowth,leftMore,rightMore,returned⟩ := growing_item
      (service_pull service limits ⟨limits.orderedDepth,0⟩ request p live cursor names otherNames known left right) offered
    let fence := reachedNames live later (.failure ascribed diagnostic)
    obtain ⟨q,after,bound,otherFinal,secondGrowth,decisionKnown,firstKeeps,secondKeeps,walk⟩ :=
      ih mid fence otherReached (fun _ member => firstGrowth.keeps (requestKnown member))
        (cursor_kept live later _) leftMore rightMore
    rw [request.rename_agrees mid p live requestKnown firstGrowth.agrees] at walk
    refine ⟨q,after,bound,otherFinal,firstGrowth.trans secondGrowth,decisionKnown,firstKeeps,secondKeeps,?_⟩
    intro depth enough
    refine .invalid returned ?_ (walk depth enough)
    rw [search_limit_renamed]
    exact invalid
  | @limit names cursor reached ascribed diagnostic later offered fatal =>
    intro p live otherNames _ known left right
    obtain ⟨mid,otherReached,growth,leftMore,rightMore,returned⟩ := growing_item
      (service_pull service limits ⟨limits.orderedDepth,0⟩ request p live cursor names otherNames known left right) offered
    refine ⟨mid,reachedNames live later (.failure ascribed diagnostic),0,otherReached,growth,
      (fun _ member => offer_kept live later (.failure ascribed diagnostic) (List.mem_append_right _ member)),
      leftMore,rightMore,?_⟩
    intro _ _
    refine .limit returned ?_
    rw [search_limit_renamed]
    exact fatal
  | @rejects names cursor reached actual later compared decision final offered absent _ ih =>
    intro p live otherNames requestKnown known left right
    obtain ⟨mid,otherReached,firstGrowth,leftMore,rightMore,returned⟩ := growing_item
      (service_pull service limits ⟨limits.orderedDepth,0⟩ request p live cursor names otherNames known left right) offered
    let fence := reachedNames live later (.type actual)
    obtain ⟨noAllocation,compareBound,comparison⟩ := comparison_at_enough_depth (p := mid)
      (secondStore := secondStore) secondSource otherReached absent
    subst compared
    obtain ⟨q,after,nextBound,otherFinal,secondGrowth,decisionKnown,firstKeeps,secondKeeps,walk⟩ :=
      ih mid fence otherReached (fun _ member => firstGrowth.keeps (requestKnown member))
        (cursor_kept live later _) leftMore rightMore
    have same := request.rename_agrees mid p live requestKnown firstGrowth.agrees
    rw [same] at walk comparison
    have typeKnown : atomVariables actual ⊆ fence := offer_kept live later (.type actual)
    have still := atom_coordinates_agree q mid fence actual typeKnown secondGrowth.agrees
    refine ⟨q,after,max compareBound nextBound,otherFinal,firstGrowth.trans secondGrowth,
      ?_,firstKeeps,secondKeeps,?_⟩
    · intro name member
      exact (List.mem_append.mp (prepend_names actual decision member)).elim
        (fun earlier => secondGrowth.keeps (typeKnown earlier)) (fun remaining => decisionKnown remaining)
    · intro depth enough
      rw [prepend_renamed,still]
      exact .rejects returned (comparison depth ((Nat.le_max_left ..).trans enough))
        (walk depth ((Nat.le_max_right ..).trans enough))
  | @selects names cursor reached actual later first remaining final offered checked =>
    intro p live otherNames requestKnown known left right
    obtain ⟨mid,otherReached,growth,leftMore,rightMore,returned⟩ := growing_item
      (service_pull service limits ⟨limits.orderedDepth,0⟩ request p live cursor names otherNames known left right) offered
    let fence := reachedNames live later (.type actual)
    have bindings := comparison_records_supported checked
    obtain ⟨noAllocation,compareBound,comparison⟩ := comparison_at_enough_depth (p := mid)
      (secondStore := secondStore) secondSource otherReached checked
    subst final
    rw [request.rename_agrees mid p live requestKnown growth.agrees] at comparison
    have typeKnown : atomVariables actual ⊆ fence := offer_kept live later (.type actual)
    refine ⟨mid,fence,compareBound,otherReached,growth,?_,leftMore,rightMore,
      fun depth enough => .selects returned (comparison depth enough)⟩
    · intro name member
      exact (List.mem_append.mp member).elim (fun atom => typeKnown atom)
        (fun record => (List.mem_append.mp (bindings record)).elim (fun old => growth.keeps (requestKnown old))
          (fun fresh => typeKnown fresh))

theorem read_replay_growing {First Second : Type} {firstStore secondStore : Key → Reply}
    {firstSource : TypeSource First} {secondSource : TypeSource Second}
    (service : GrowingTypeService firstStore secondStore firstSource secondSource)
    (p : Equiv.Perm String) (live : List String) {request : Request} {limits : Limits} {names otherNames final} {word : List Result}
    (requestKnown : request.typeScope ⊆ live)
    (opening : GrowingOpen p live
      (run firstStore ((ports firstSource limits request).beginTypes names request.before request.original.erase request.expected)).answer
      (run secondStore ((ports secondSource ⟨limits.orderedDepth,0⟩ (request.rename p)).beginTypes otherNames
        (request.rename p).before (request.rename p).original.erase (request.rename p).expected)).answer)
    (read : Read firstStore firstSource limits request names final word) :
    ∃ (q : Equiv.Perm String) (reached : List String) (bound : Nat) (otherFinal : Supply),
      NameExtension p live q reached ∧ word.flatMap resultNames ⊆ reached ∧
      reached ⊆ final.used ∧ reached.map q ⊆ otherFinal.used ∧
      ∀ sourceDepth, bound ≤ sourceDepth →
        Read secondStore secondSource ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p)
          otherNames otherFinal (word.map (renameResult q)) := by
  obtain ⟨decision,⟨cursor,reached,opened,trace⟩,rfl⟩ := read
  rw [opened] at opening
  generalize paired : (run secondStore ((ports secondSource ⟨limits.orderedDepth,0⟩ (request.rename p)).beginTypes otherNames
    (request.rename p).before (request.rename p).original.erase (request.rename p).expected)).answer = a at opening
  cases opening with
  | opened mid holds left right =>
    let fence := live ++ cursor.names
    have before : NameExtension p live mid fence := ⟨fun _ member => List.mem_append_left _ member,holds⟩
    obtain ⟨q,after,bound,otherFinal,later,decisionKnown,leftKeeps,rightKeeps,replay⟩ :=
      walk_replay_growing service trace mid fence _ (fun _ member => before.keeps (requestKnown member))
        (fun _ member => List.mem_append_right _ member) left right
    have growth := before.trans later
    rw [request.rename_agrees mid p live requestKnown holds] at replay
    have output := reports_renamed q request decision
    rw [request.rename_agrees q p live requestKnown growth.agrees] at output
    have wordKnown : (reports request decision).flatMap resultNames ⊆ after := by
      intro name member
      exact (List.mem_append.mp (reports_supported request decision member)).elim
        (fun earlier => growth.keeps (requestKnown earlier)) (fun returned => decisionKnown returned)
    exact ⟨q,after,bound,otherFinal,growth,wordKnown,leftKeeps,rightKeeps,
      fun depth enough => ⟨renameDecision q decision,⟨_,_,paired,replay depth enough⟩,output.symm⟩⟩

#print axioms walk_replay_growing
#print axioms read_replay_growing

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast
